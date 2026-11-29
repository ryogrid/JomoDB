#include "log_manager.hpp"

#include <algorithm>
#include <utility>

namespace jomodb {

LogManager::LogManager(DiskManager& disk, std::uint64_t start_lsn,
                       std::size_t buffer_capacity)
    : disk_(disk),
      capacity_(buffer_capacity),
      buffer_base_lsn_(start_lsn),
      next_lsn_(start_lsn),
      written_lsn_(start_lsn),
      flushed_lsn_(start_lsn) {
    buffer_.reserve(capacity_);
}

std::optional<ErrorState> LogManager::sticky_error() const {
    std::lock_guard<std::mutex> lock(append_mutex_);
    return sticky_;
}

Lsn LogManager::next_lsn() const {
    std::lock_guard<std::mutex> lock(append_mutex_);
    return next_lsn_;
}

Lsn LogManager::written_lsn() const {
    std::lock_guard<std::mutex> lock(append_mutex_);
    return written_lsn_;
}

Lsn LogManager::flushed_lsn() const {
    std::lock_guard<std::mutex> lock(append_mutex_);
    return flushed_lsn_;
}

LogManager::Watermarks LogManager::watermarks() const {
    std::lock_guard<std::mutex> lock(append_mutex_);
    return Watermarks{flushed_lsn_, written_lsn_, next_lsn_,
                      buffer_base_lsn_, write_in_flight_,
                      in_flight_begin_, in_flight_end_};
}

void LogManager::drop_flushed_prefix_locked() {
    if (flushed_lsn_ <= buffer_base_lsn_) return;  // nothing to drop
    // If a claim swapped the buffer during a flush's write, the base
    // moved past flushed_lsn_ and the drop is a no-op (the check
    // above); the min() covers a buffer shorter than the flushed
    // span for the same reason.
    const std::size_t drop = static_cast<std::size_t>(std::min(
        flushed_lsn_ - buffer_base_lsn_,
        static_cast<std::uint64_t>(buffer_.size())));
    buffer_.erase(buffer_.begin(),
                  buffer_.begin() + static_cast<std::ptrdiff_t>(drop));
    buffer_base_lsn_ += drop;
}

Result<Lsn> LogManager::append(std::span<const std::byte> record) {
    std::unique_lock<std::mutex> lock(append_mutex_);
    for (;;) {
        if (sticky_) {
            return Result<Lsn>::error(sticky_->error, sticky_->os_error);
        }
        if (record.size() <= capacity_ - buffer_.size()) {
            // Reserve + copy-in, atomically: the record's LSN is
            // next_lsn_ and the bytes are in the buffer before the
            // mutex is released, so the two can never be reordered.
            const Lsn lsn = next_lsn_;
            buffer_.insert(buffer_.end(), record.begin(), record.end());
            next_lsn_ += record.size();
            return Result<Lsn>::ok(lsn);
        }
        if (write_in_flight_) {
            // Claim discipline: at most one out-of-buffer write is
            // in flight; a spiller waits for it to complete.
            cv_.wait(lock);
            continue;  // re-checks the sticky error at the top
        }
        if (buffer_.empty()) {
            // Oversized record (larger than the whole buffer):
            // written directly at its reserved offset. The buffer
            // is empty and no write is in flight, so by the claim
            // discipline written_lsn_ == next_lsn_ here: the direct
            // write starts exactly at the end of the written
            // prefix, like a claim write.
            const Lsn lsn = next_lsn_;
            const std::uint64_t end = lsn + record.size();
            next_lsn_ = end;
            write_in_flight_ = true;
            in_flight_begin_ = lsn;
            in_flight_end_ = end;
            const std::vector<std::byte> bytes(record.begin(), record.end());
            lock.unlock();
            auto written = disk_.wal_write_at(lsn, bytes);
            lock.lock();
            write_in_flight_ = false;
            if (!written) {
                // The range stays an unwritten hole; the sticky
                // error fails every later append and flush fast.
                // Waiters are woken so they observe it too.
                set_sticky_locked(written);
                cv_.notify_all();
                return Result<Lsn>::error(written.error(),
                                          written.error_code());
            }
            // written_lsn_ is monotone: it is only ever advanced,
            // never assigned. A flush copy-write can already have
            // carried it past this range's end while the write was
            // in flight (the flush duplicates buffered bytes), so
            // an unconditional assignment here could move it
            // backwards, below flushed_lsn_. (For a direct write
            // the range's bytes exist only in this write, so the
            // guard is defensive — it keeps the monotonicity
            // argument local to every assignment site.)
            if (written_lsn_ < end) written_lsn_ = end;
            buffer_base_lsn_ = end;  // the empty buffer starts here
            cv_.notify_all();
            return Result<Lsn>::ok(lsn);
        }
        // Spill: claim the whole current buffer. The swap advances
        // buffer_base_lsn_ past the claimed bytes while the mutex
        // is held; the write itself happens outside the mutex.
        std::vector<std::byte> claimed;
        claimed.swap(buffer_);
        const std::uint64_t claim_begin = buffer_base_lsn_;
        const std::uint64_t claim_end = claim_begin + claimed.size();
        buffer_base_lsn_ = claim_end;
        write_in_flight_ = true;
        in_flight_begin_ = claim_begin;
        in_flight_end_ = claim_end;
        lock.unlock();
        auto written = disk_.wal_write_at(claim_begin, claimed);
        lock.lock();
        write_in_flight_ = false;
        if (!written) {
            set_sticky_locked(written);
            cv_.notify_all();
            return Result<Lsn>::error(written.error(),
                                      written.error_code());
        }
        // Ranges are claimed in LSN order and only one is in
        // flight, so the written prefix advances past exactly this
        // range — but not necessarily FROM the value it had when
        // the claim was taken: a flush copy-write is not part of
        // the claim discipline and can already have written this
        // range's bytes (copied from the buffer before the claim
        // swapped it) and advanced written_lsn_ past claim_end
        // while this write was in flight. The completion therefore
        // advances written_lsn_ with a max, never an assignment:
        // written_lsn_ is monotone, which is what makes
        // flushed_lsn_ <= written_lsn_ hold at every instant (a
        // late claim completion otherwise regressed it below
        // flushed_lsn_ — caught by the log_concurrency monitor).
        if (written_lsn_ < claim_end) written_lsn_ = claim_end;
        cv_.notify_all();
        // Retry the append from the top: the buffer is empty now.
    }
}

Result<void> LogManager::flush_up_to(Lsn target) {
    // Flushers are serialized before any of them looks at the
    // position state; the flush mutex is held for the whole call,
    // including waits and the sync. Appends never take it.
    std::lock_guard<std::mutex> flush_lock(flush_mutex_);
    std::unique_lock<std::mutex> lock(append_mutex_);
    if (sticky_) {
        return Result<void>::error(sticky_->error, sticky_->os_error);
    }
    if (flushed_lsn_ >= target) return Result<void>::ok();
    // A flush never reaches for bytes that have not been appended.
    const std::uint64_t goal = std::min<std::uint64_t>(target, next_lsn_);
    if (goal <= flushed_lsn_) return Result<void>::ok();

    // Wait for an in-flight out-of-buffer write whose range
    // intersects (flushed_lsn_, goal): bytes not yet written to the
    // file cannot be made durable, so a flush never syncs or raises
    // flushed_lsn past written_lsn.
    while (written_lsn_ < goal && write_in_flight_ &&
           in_flight_begin_ < goal && in_flight_end_ > flushed_lsn_) {
        cv_.wait(lock);
        if (sticky_) {
            return Result<void>::error(sticky_->error, sticky_->os_error);
        }
    }

    if (written_lsn_ >= goal) {
        // Everything up to the goal is already in the file (claim
        // or direct writes); written is not durable until synced,
        // so the sync still runs.
        lock.unlock();
        auto synced = disk_.wal_flush();
        lock.lock();
        if (!synced) {
            set_sticky_locked(synced);
            cv_.notify_all();
            return synced;
        }
        if (flushed_lsn_ < std::min(goal, written_lsn_)) {
            flushed_lsn_ = std::min(goal, written_lsn_);
        }
        drop_flushed_prefix_locked();
        return Result<void>::ok();
    }

    // No out-of-buffer write is in flight over the unwritten span,
    // so the bytes [written_lsn_, goal) are all in the buffer (the
    // buffer may also hold a copy of already-written bytes below
    // written_lsn_, down to buffer_base_lsn_; copying from the base
    // rewrites identical bytes at identical offsets, which is
    // harmless). Copy out [buffer_base_lsn_, goal), then write and
    // sync without the append mutex.
    const std::uint64_t copy_base = buffer_base_lsn_;
    const std::size_t copy_len =
        static_cast<std::size_t>(goal - copy_base);
    const std::vector<std::byte> bytes(
        buffer_.begin(), buffer_.begin() + static_cast<std::ptrdiff_t>(copy_len));
    lock.unlock();
    auto written = disk_.wal_write_at(copy_base, bytes);
    Result<void> synced = Result<void>::ok();
    if (written) synced = disk_.wal_flush();
    lock.lock();
    if (!written || !synced) {
        const Result<void>& failure = !written ? written : synced;
        set_sticky_locked(failure);
        cv_.notify_all();
        return failure;
    }
    // The position state may have moved while the mutex was
    // released; re-read it rather than reusing the values observed
    // before the write. The written range starts at the copy-time
    // buffer_base_lsn_, which equalled a prefix end then, and
    // written_lsn_ never moves backwards, so covering the range is
    // a max(); if a claim completed during the write it already
    // carried written_lsn_ past the range and this is a no-op.
    if (written_lsn_ < copy_base + copy_len) {
        written_lsn_ = copy_base + copy_len;
    }
    if (flushed_lsn_ < std::min(goal, written_lsn_)) {
        flushed_lsn_ = std::min(goal, written_lsn_);
    }
    drop_flushed_prefix_locked();
    return Result<void>::ok();
}

}  // namespace jomodb

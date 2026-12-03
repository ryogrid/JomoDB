#include "wal/log_manager.hpp"

#include <algorithm>
#include <array>
#include <cstdio>
#include <filesystem>
#include <utility>

#include <fcntl.h>

namespace jomodb {
namespace {

// Syncs the directory containing `path`, so a file creation or
// unlink inside it is durable. Segment files are created at
// rollover and at open, and unlinked by truncation; without the
// directory sync a crash could resurrect or lose the name even
// though the file's own bytes were synced.
std::expected<void, ErrorState> sync_parent_directory(
    const std::string& path) {
    const std::filesystem::path parent =
        std::filesystem::path(path).parent_path();
    const std::string dir = parent.empty() ? "." : parent.string();
    auto file = File::open(dir, O_RDONLY);
    if (!file) return std::unexpected(file.error());
    return file->sync();
}

bool segment_file_exists(const std::string& db_path,
                         std::uint64_t index) {
    std::error_code ec;
    return std::filesystem::exists(wal_segment_file_name(db_path, index),
                                   ec);
}

}  // namespace

std::string wal_segment_file_name(const std::string& db_path,
                                  std::uint64_t segment_index) {
    // 10 digits hold any index a uint64_t segment counter reaches
    // in practice (at 16 MiB per segment, index 10^10 is 160 PiB
    // of log); snprintf truncates safely beyond that.
    char suffix[32];
    std::snprintf(suffix, sizeof(suffix), ".wal.%010llu",
                  static_cast<unsigned long long>(segment_index));
    return db_path + suffix;
}

LogManager::LogManager(std::string db_path, std::uint64_t segment_size,
                       Lsn start_lsn, std::size_t buffer_capacity)
    : db_path_(std::move(db_path)),
      segment_size_(segment_size),
      capacity_(buffer_capacity) {
    buffer_.reserve(capacity_);
    if (segment_size_ == 0 || segment_size_ < kPageSize ||
        capacity_ == 0) {
        // A segment must hold at least one page image record, and
        // the append buffer must hold at least one byte; anything
        // else is a configuration error, latched sticky like an
        // I/O failure so every operation fails fast with it.
        sticky_ = ErrorState{Error::InvalidArgument};
        return;
    }
    current_segment_index_ = start_lsn / segment_size_ + 1;
    buffer_base_lsn_ = start_lsn;
    next_lsn_ = start_lsn;
    written_lsn_ = start_lsn;
    flushed_lsn_ = start_lsn;

    // The log start is the first byte of the oldest segment still
    // present: walk down from the resume segment while the
    // previous segment file exists. (A hole below the resume
    // segment — an earlier segment missing while an even earlier
    // one exists — is corruption the LogReader reports at open;
    // the writer's walk simply stops at the hole, which is safe:
    // truncation only ever unlinks from this start upward.)
    std::uint64_t first = current_segment_index_;
    if (!segment_file_exists(db_path_, first) && first > 1) {
        --first;  // the resume segment may not have been created yet
    }
    while (first > 1 && segment_file_exists(db_path_, first - 1)) {
        --first;
    }
    log_start_lsn_ = segment_begin(first);

    // A mid-segment resume requires the segment to already exist:
    // creating it here would fabricate a zero-filled hole where
    // records were lost, and zeros decode as padding — silently
    // truncating the log. Refuse (sticky) instead.
    if (!segment_file_exists(db_path_, current_segment_index_) &&
        start_lsn % segment_size_ != 0) {
        sticky_ = ErrorState{Error::Corrupt};
        return;
    }
    const bool creating =
        !segment_file_exists(db_path_, current_segment_index_);
    auto file = File::open(
        wal_segment_file_name(db_path_, current_segment_index_),
        O_RDWR | O_CREAT);
    if (!file) {
        sticky_ = file.error();
        return;
    }
    segment_file_ = std::move(*file);
    if (creating) {
        // Make the new segment's name durable before any record
        // can be flushed into it.
        auto synced = sync_parent_directory(db_path_);
        if (!synced) sticky_ = synced.error();
    }
}

std::optional<ErrorState> LogManager::sticky_error() const {
    std::lock_guard<std::mutex> lock(append_mutex_);
    return sticky_;
}

void LogManager::close() {
    std::lock_guard<std::mutex> lock(append_mutex_);
    segment_file_.close();
    if (!sticky_) sticky_ = ErrorState{Error::DbClosed};
    append_cv_.notify_all();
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

Lsn LogManager::log_start_lsn() const {
    std::lock_guard<std::mutex> lock(append_mutex_);
    return log_start_lsn_;
}

LogManager::Watermarks LogManager::watermarks() const {
    std::lock_guard<std::mutex> lock(append_mutex_);
    return Watermarks{next_lsn_, written_lsn_, flushed_lsn_,
                      log_start_lsn_};
}

void LogManager::poison_locked(Error error) {
    if (!sticky_) sticky_ = ErrorState{error};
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

std::expected<void, ErrorState> LogManager::claim_buffer_locked(
    std::unique_lock<std::mutex>& lock) {
    // Claim the whole current buffer: the swap advances
    // buffer_base_lsn_ past the claimed bytes while the mutex is
    // held; the write itself happens outside the mutex, to the
    // current segment (the buffer never spans a segment boundary:
    // rollover only happens with an empty buffer).
    std::vector<std::byte> claimed;
    claimed.swap(buffer_);
    const std::uint64_t claim_begin = buffer_base_lsn_;
    const std::uint64_t claim_end = claim_begin + claimed.size();
    buffer_base_lsn_ = claim_end;
    write_in_flight_ = true;
    in_flight_base_ = claim_begin;
    in_flight_end_ = claim_end;
    const std::uint64_t file_offset =
        claim_begin - segment_begin(current_segment_index_);
    lock.unlock();
    auto written = segment_file_.write_at(file_offset, claimed);
    lock.lock();
    write_in_flight_ = false;
    if (!written) {
        // The range stays an unwritten hole; the sticky error
        // fails every later append and flush fast. Waiters are
        // woken so they observe it too.
        poison_locked(written.error().error);
        append_cv_.notify_all();
        return std::unexpected(written.error());
    }
    // Ranges are claimed in LSN order and only one is in flight,
    // so the written prefix advances past exactly this range —
    // but not necessarily FROM the value it had when the claim
    // was taken: a flush copy-write can already have written this
    // range's bytes (copied from the buffer before the claim
    // swapped it) and advanced written_lsn_ past claim_end while
    // this write was in flight. The completion therefore advances
    // written_lsn_ with a max, never an assignment: written_lsn_
    // is monotone, which is what makes
    // flushed_lsn_ <= written_lsn_ hold at every instant.
    if (written_lsn_ < claim_end) written_lsn_ = claim_end;
    append_cv_.notify_all();
    return {};
}

std::expected<void, ErrorState> LogManager::roll_segment_locked() {
    // The current segment is sealed: every byte in it is written
    // (the buffer is empty and no write is in flight), so one
    // sync makes the whole segment durable before it is closed.
    auto synced = segment_file_.sync();
    if (!synced) {
        poison_locked(synced.error().error);
        append_cv_.notify_all();
        return std::unexpected(synced.error());
    }
    segment_file_.close();
    const std::uint64_t next_index = current_segment_index_ + 1;
    auto file = File::open(wal_segment_file_name(db_path_, next_index),
                           O_RDWR | O_CREAT);
    if (!file) {
        poison_locked(file.error().error);
        append_cv_.notify_all();
        return std::unexpected(file.error());
    }
    segment_file_ = std::move(*file);
    current_segment_index_ = next_index;
    auto dir_synced = sync_parent_directory(db_path_);
    if (!dir_synced) {
        poison_locked(dir_synced.error().error);
        append_cv_.notify_all();
        return std::unexpected(dir_synced.error());
    }
    return {};
}

std::expected<void, ErrorState> LogManager::pad_and_roll_locked(
    std::unique_lock<std::mutex>& lock) {
    const std::uint64_t seg_end = segment_end(current_segment_index_);
    for (;;) {
        if (sticky_) return std::unexpected(*sticky_);
        if (write_in_flight_ || flush_in_flight_) {
            // The roll closes the segment file; no write of any
            // kind may be running against it.
            append_cv_.wait(lock);
            continue;
        }
        if (next_lsn_ == seg_end) {
            if (!buffer_.empty()) {
                // The padding (or the segment's tail records) is
                // still only in the buffer: write it out first.
                auto claimed = claim_buffer_locked(lock);
                if (!claimed) return claimed;
                continue;
            }
            return roll_segment_locked();
        }
        // next_lsn_ < seg_end: stage zero padding up to the
        // segment end. The padding consumes LSNs exactly like
        // record bytes, which is what makes the next segment
        // start at its boundary offset.
        const std::size_t room = capacity_ - buffer_.size();
        if (room == 0) {
            auto claimed = claim_buffer_locked(lock);
            if (!claimed) return claimed;
            continue;
        }
        const std::size_t n = static_cast<std::size_t>(
            std::min<std::uint64_t>(seg_end - next_lsn_, room));
        buffer_.insert(buffer_.end(), n, std::byte{0});
        next_lsn_ += n;
    }
}

std::expected<Lsn, ErrorState> LogManager::append(
    std::span<const std::byte> record) {
    std::unique_lock<std::mutex> lock(append_mutex_);
    if (sticky_) return std::unexpected(*sticky_);
    if (record.size() > segment_size_) {
        // Records never straddle segments (03 section 5.2), so a
        // record larger than a whole segment can never be placed.
        // This is a caller bug, not an I/O failure: it does not
        // poison the log.
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    for (;;) {
        if (sticky_) return std::unexpected(*sticky_);
        if (record.size() >
            segment_end(current_segment_index_) - next_lsn_) {
            // The record does not fit the current segment's
            // remainder: pad the segment out with zeros and roll,
            // then retry. The check sits inside the loop because
            // the remainder can shrink while this append waits:
            // other appends reserve space concurrently, and only
            // the state at reservation time decides placement.
            auto rolled = pad_and_roll_locked(lock);
            if (!rolled) return std::unexpected(rolled.error());
            continue;
        }
        if (record.size() <= capacity_ - buffer_.size()) {
            // Reserve + copy-in, atomically: the record's LSN is
            // next_lsn_ and the bytes are in the buffer before the
            // mutex is released, so the two can never be reordered.
            const Lsn lsn = next_lsn_;
            buffer_.insert(buffer_.end(), record.begin(), record.end());
            next_lsn_ += record.size();
            return lsn;
        }
        if (write_in_flight_) {
            // Claim discipline: at most one out-of-buffer write
            // is in flight; a spiller waits for it to complete.
            append_cv_.wait(lock);
            continue;  // re-checks the sticky error at the top
        }
        if (buffer_.empty()) {
            // Oversized record (larger than the whole buffer):
            // written directly at its reserved offset. The buffer
            // is empty and no write is in flight, so written_lsn_
            // == next_lsn_ here: the direct write starts exactly
            // at the end of the written prefix, like a claim write.
            const Lsn lsn = next_lsn_;
            const std::uint64_t end = lsn + record.size();
            next_lsn_ = end;
            write_in_flight_ = true;
            in_flight_base_ = lsn;
            in_flight_end_ = end;
            const std::uint64_t file_offset =
                lsn - segment_begin(current_segment_index_);
            const std::vector<std::byte> bytes(record.begin(),
                                               record.end());
            lock.unlock();
            auto written = segment_file_.write_at(file_offset, bytes);
            lock.lock();
            write_in_flight_ = false;
            if (!written) {
                poison_locked(written.error().error);
                append_cv_.notify_all();
                return std::unexpected(written.error());
            }
            // written_lsn_ is monotone (see claim_buffer_locked):
            // advance with a max, never an assignment.
            if (written_lsn_ < end) written_lsn_ = end;
            buffer_base_lsn_ = end;  // the empty buffer starts here
            append_cv_.notify_all();
            return lsn;
        }
        // Spill: claim the whole current buffer, then retry.
        auto claimed = claim_buffer_locked(lock);
        if (!claimed) return std::unexpected(claimed.error());
    }
}

std::expected<void, ErrorState> LogManager::flush_up_to(Lsn target) {
    // Flushers are serialized before any of them looks at the
    // position state; the flush mutex is held for the whole call,
    // including waits and the sync. Appends never take it.
    std::lock_guard<std::mutex> flush_lock(flush_mutex_);
    std::unique_lock<std::mutex> lock(append_mutex_);
    if (sticky_) return std::unexpected(*sticky_);
    if (flushed_lsn_ >= target) return {};
    // A flush never reaches for bytes that have not been appended.
    const std::uint64_t goal = std::min<std::uint64_t>(target, next_lsn_);
    if (goal <= flushed_lsn_) return {};

    // Wait for an in-flight out-of-buffer write whose range
    // intersects (flushed_lsn_, goal): bytes not yet written to
    // the file cannot be made durable, so a flush never syncs or
    // raises flushed_lsn_ past written_lsn_.
    while (written_lsn_ < goal && write_in_flight_ &&
           in_flight_base_ < goal && in_flight_end_ > flushed_lsn_) {
        append_cv_.wait(lock);
        if (sticky_) return std::unexpected(*sticky_);
    }

    if (written_lsn_ >= goal) {
        // Everything up to the goal is already in a segment file
        // (claim or direct writes). Sealed segments were synced
        // at rollover, so syncing the current segment makes the
        // whole prefix up to the goal durable. flush_in_flight_
        // bars rollover while the sync runs outside the lock:
        // the roll closes this file.
        flush_in_flight_ = true;
        lock.unlock();
        auto synced = segment_file_.sync();
        lock.lock();
        flush_in_flight_ = false;
        append_cv_.notify_all();  // a roll may be waiting for this
        if (!synced) {
            poison_locked(synced.error().error);
            append_cv_.notify_all();
            return synced;
        }
        if (flushed_lsn_ < std::min(goal, written_lsn_)) {
            flushed_lsn_ = std::min(goal, written_lsn_);
        }
        drop_flushed_prefix_locked();
        return {};
    }

    // No out-of-buffer write is in flight over the unwritten
    // span, so the bytes [written_lsn_, goal) are all in the
    // buffer (the buffer may also hold a copy of already-written
    // bytes below written_lsn_, down to buffer_base_lsn_; copying
    // from the base rewrites identical bytes at identical
    // offsets, which is harmless). The range lies wholly in the
    // current segment — the buffer never spans a rollover — so
    // one positioned write plus one sync of the current segment
    // covers it. flush_in_flight_ bars rollover while the write
    // runs outside the lock.
    const std::uint64_t copy_base = buffer_base_lsn_;
    const std::size_t copy_len = static_cast<std::size_t>(goal - copy_base);
    const std::vector<std::byte> bytes(
        buffer_.begin(),
        buffer_.begin() + static_cast<std::ptrdiff_t>(copy_len));
    const std::uint64_t file_offset =
        copy_base - segment_begin(current_segment_index_);
    flush_in_flight_ = true;
    lock.unlock();
    auto written = segment_file_.write_at(file_offset, bytes);
    std::expected<void, ErrorState> synced = {};
    if (written) synced = segment_file_.sync();
    lock.lock();
    flush_in_flight_ = false;
    append_cv_.notify_all();  // a roll may be waiting for this
    if (!written || !synced) {
        const std::expected<void, ErrorState>& failure =
            !written ? written : synced;
        poison_locked(failure.error().error);
        append_cv_.notify_all();
        return failure;
    }
    // The position state may have moved while the mutex was
    // released; re-read it rather than reusing the values observed
    // before the write. written_lsn_ never moves backwards, so
    // covering the written range is a max().
    if (written_lsn_ < copy_base + copy_len) {
        written_lsn_ = copy_base + copy_len;
    }
    if (flushed_lsn_ < std::min(goal, written_lsn_)) {
        flushed_lsn_ = std::min(goal, written_lsn_);
    }
    drop_flushed_prefix_locked();
    return {};
}

Lsn LogManager::log_start_for_bound(Lsn bound) const {
    // The unlink walk of truncate_below, minus the unlinking:
    // same locks (flush mutex before append mutex), same clip by
    // the durable watermark, same whole-segment and
    // never-the-current-segment rules.
    std::lock_guard<std::mutex> flush_lock(flush_mutex_);
    std::lock_guard<std::mutex> lock(append_mutex_);
    const std::uint64_t limit = std::min(bound, flushed_lsn_);
    Lsn start = log_start_lsn_;
    while (start < limit) {
        const std::uint64_t index = start / segment_size_ + 1;
        if (index >= current_segment_index_) break;
        const std::uint64_t end = segment_end(index);
        if (end > limit) break;
        start = end;
    }
    return start;
}

std::expected<Lsn, ErrorState> LogManager::truncate_below(Lsn bound) {
    // Same lock order as flush_up_to (flush mutex before append
    // mutex): truncation must not race a flush's watermark
    // advance, and it only unlinks segments the durable watermark
    // has already passed.
    std::lock_guard<std::mutex> flush_lock(flush_mutex_);
    std::lock_guard<std::mutex> lock(append_mutex_);
    const std::uint64_t limit = std::min(bound, flushed_lsn_);
    bool removed_any = false;
    while (log_start_lsn_ < limit) {
        const std::uint64_t index = log_start_lsn_ / segment_size_ + 1;
        if (index >= current_segment_index_) break;  // never current
        const std::uint64_t end = segment_end(index);
        if (end > limit) break;  // only whole segments below the bound
        std::error_code ec;
        std::filesystem::remove(wal_segment_file_name(db_path_, index),
                                ec);
        if (ec) {
            // Segments already unlinked stay unlinked and
            // log_start_lsn_ already reflects them; the failure
            // is reported without poisoning the writer (the log
            // bytes themselves are intact).
            return std::unexpected(
                ErrorState{Error::Io, std::error_code(ec)});
        }
        log_start_lsn_ = end;
        removed_any = true;
    }
    if (removed_any) {
        // The unlinks themselves must be durable, or a crash
        // could resurrect a segment the meta page no longer
        // expects (the reader would still accept it — the run
        // stays contiguous — but the truncation bound is a
        // recovery promise, so persist it).
        auto synced = sync_parent_directory(db_path_);
        if (!synced) return std::unexpected(synced.error());
    }
    return log_start_lsn_;
}

// ----------------------------------------------------------------
// LogReader
// ----------------------------------------------------------------

std::expected<LogReader, ErrorState> LogReader::open(
    const std::string& db_path, std::uint64_t segment_size) {
    if (segment_size == 0) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    const std::filesystem::path db(db_path);
    const std::filesystem::path dir =
        db.has_parent_path() ? db.parent_path() : std::filesystem::path(".");
    const std::string prefix = db.filename().string() + ".wal.";
    std::vector<std::uint64_t> indices;
    std::error_code ec;
    for (std::filesystem::directory_iterator it(dir, ec), end;
         !ec && it != end; it.increment(ec)) {
        const std::string name = it->path().filename().string();
        if (name.size() != prefix.size() + 10 ||
            name.compare(0, prefix.size(), prefix) != 0) {
            continue;
        }
        const std::string digits = name.substr(prefix.size());
        if (digits.find_first_not_of("0123456789") !=
            std::string::npos) {
            continue;
        }
        indices.push_back(std::stoull(digits));
    }
    if (ec) {
        return std::unexpected(ErrorState{Error::Io, std::error_code(ec)});
    }
    std::sort(indices.begin(), indices.end());
    indices.erase(std::unique(indices.begin(), indices.end()),
                  indices.end());
    if (indices.empty()) {
        return LogReader(db_path, segment_size, {}, 0, 0);
    }
    // The segments present must be one contiguous run: a missing
    // middle segment is a hole in the logical stream, and no
    // recovery pass may paper over it.
    for (std::size_t i = 1; i < indices.size(); ++i) {
        if (indices[i] != indices[i - 1] + 1) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
    }
    // Every segment file must fit its segment's range; the last
    // segment's file size fixes the stream's end. A NON-final
    // segment must be exactly full: a sealed segment was padded
    // and written to its whole range before the writer rolled
    // past it (03 section 5.2), so a short one is a gap in the
    // logical stream — Corrupt, not padding the reader may
    // paper over with zeros.
    std::uint64_t stream_size = 0;
    for (std::size_t i = 0; i < indices.size(); ++i) {
        std::error_code fec;
        const std::uint64_t size = std::filesystem::file_size(
            wal_segment_file_name(db_path, indices[i]), fec);
        if (fec) {
            return std::unexpected(
                ErrorState{Error::Io, std::error_code(fec)});
        }
        if (size > segment_size) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        if (i + 1 < indices.size() && size != segment_size) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        if (i + 1 == indices.size()) {
            stream_size = (indices[i] - 1) * segment_size + size;
        }
    }
    const Lsn first_lsn = (indices.front() - 1) * segment_size;
    return LogReader(db_path, segment_size, std::move(indices),
                     stream_size, first_lsn);
}

std::expected<const File*, ErrorState> LogReader::segment_file(
    std::uint64_t index) const {
    auto [it, inserted] = open_segments_.try_emplace(index);
    if (inserted) {
        auto file = File::open(wal_segment_file_name(db_path_, index),
                               O_RDONLY);
        if (!file) return std::unexpected(file.error());
        it->second = std::move(*file);
    }
    return &it->second;
}

std::expected<void, ErrorState> LogReader::read_at(
    Lsn offset, std::span<std::byte> out) const {
    if (offset + out.size() > stream_size_) {
        // A short read: the caller asked for bytes the stream
        // does not have (same contract as File::read_at).
        return std::unexpected(ErrorState{Error::Io});
    }
    std::size_t done = 0;
    while (done < out.size()) {
        const std::uint64_t pos = offset + done;
        const std::uint64_t index = pos / segment_size_ + 1;
        const std::uint64_t in_seg = pos - (index - 1) * segment_size_;
        const std::size_t chunk = static_cast<std::size_t>(std::min<
            std::uint64_t>(out.size() - done, segment_size_ - in_seg));
        auto file = segment_file(index);
        if (!file) return std::unexpected(file.error());
        const auto file_size = (*file)->size();
        if (!file_size) return std::unexpected(file_size.error());
        // Bytes past the segment file's actual size but inside
        // its range are unwritten padding (a crash before the
        // padding write completed): they read as zeros.
        const std::size_t from_file =
            in_seg < *file_size
                ? static_cast<std::size_t>(
                      std::min<std::uint64_t>(chunk, *file_size - in_seg))
                : 0;
        if (from_file > 0) {
            auto read = (*file)->read_at(
                in_seg, out.subspan(done, from_file));
            if (!read) return read;
        }
        for (std::size_t i = from_file; i < chunk; ++i) {
            out[done + i] = std::byte{0};
        }
        done += chunk;
    }
    return {};
}

std::expected<std::optional<LogReader::Scanner::Item>, ErrorState>
LogReader::Scanner::next() {
    const LogReader& reader = *reader_;
    const std::uint64_t seg_size = reader.segment_size_;
    for (;;) {
        if (pos_ >= reader.stream_size_) return std::nullopt;
        const std::uint64_t seg_end = (pos_ / seg_size + 1) * seg_size;
        const std::uint64_t window_end =
            std::min(reader.stream_size_, seg_end);
        if (window_end - pos_ < kLogRecordMinSize) {
            // Fewer bytes remain in this segment than the
            // smallest record: segment-tail padding (or a torn
            // tail). Continue at the next segment, if any.
            if (seg_end >= reader.stream_size_) return std::nullopt;
            pos_ = seg_end;
            continue;
        }
        // Peek the record's total-length field.
        std::array<std::byte, 4> length_bytes{};
        auto read = reader.read_at(pos_, length_bytes);
        if (!read) return std::unexpected(read.error());
        const std::uint32_t total =
            std::to_integer<std::uint32_t>(length_bytes[0]) |
            (std::to_integer<std::uint32_t>(length_bytes[1]) << 8) |
            (std::to_integer<std::uint32_t>(length_bytes[2]) << 16) |
            (std::to_integer<std::uint32_t>(length_bytes[3]) << 24);
        if (total == 0) {
            // A zero length field claims the rest of the segment
            // is padding (03 section 5.2) — verify that claim:
            // every remaining byte of the segment inside the
            // stream must be zero. A nonzero byte means the
            // "padding" is really a hole with data beyond it,
            // which no prefix of the log may skip over: the
            // valid stream ends here (the torn tail), exactly
            // like an undecodable record.
            bool all_zero = true;
            std::uint64_t at = pos_;
            std::array<std::byte, 4096> chunk{};
            while (at < window_end) {
                const std::size_t n = static_cast<std::size_t>(
                    std::min<std::uint64_t>(chunk.size(),
                                            window_end - at));
                auto zread = reader.read_at(
                    at, std::span<std::byte>(chunk.data(), n));
                if (!zread) return std::unexpected(zread.error());
                for (std::size_t i = 0; i < n; ++i) {
                    if (chunk[i] != std::byte{0}) {
                        all_zero = false;
                        break;
                    }
                }
                if (!all_zero) break;
                at += n;
            }
            if (!all_zero) return std::nullopt;
            // Verified zero padding to the segment end: skip the
            // segment.
            if (seg_end >= reader.stream_size_) return std::nullopt;
            pos_ = seg_end;
            continue;
        }
        if (total < kLogRecordMinSize || pos_ + total > window_end) {
            // A length that cannot describe a record inside this
            // segment: the torn tail. The valid stream ends here.
            return std::nullopt;
        }
        std::vector<std::byte> bytes(total);
        read = reader.read_at(pos_, bytes);
        if (!read) return std::unexpected(read.error());
        auto decoded = decode_log_record(bytes);
        if (!decoded) return std::nullopt;  // torn tail (CRC/body)
        Item item{pos_, std::move(*decoded)};
        pos_ += total;
        return item;
    }
}

std::expected<LogRecord, ErrorState> read_record_at(const LogReader& reader,
                                                    Lsn lsn) {
    if (lsn >= reader.stream_size()) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    const std::uint64_t available = reader.stream_size() - lsn;
    const std::uint64_t want = std::min(available, reader.segment_size());
    std::vector<std::byte> bytes(want);
    auto read = reader.read_at(lsn, bytes);
    if (!read) return std::unexpected(read.error());
    auto decoded = decode_log_record(bytes);
    if (!decoded) return std::unexpected(decoded.error());
    return std::move(decoded.value().record);
}

}  // namespace jomodb

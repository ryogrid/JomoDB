#pragma once

// Log manager (05-wal-and-recovery.md section 4): owns the WAL
// append buffer and the position state, and is the only writer of
// the WAL file above the disk manager's positioned-write primitive.
//
// Two mutexes with disjoint roles (decision D15): the append mutex
// guards the buffer and all position state and is held only for
// in-memory work (reserve + copy-in are atomic under it); the flush
// mutex serializes flushers and may be held across a write+sync, so
// a sync never blocks an append.
//
// Invariant: flushed_lsn <= written_lsn <= next_lsn. flushed_lsn is
// the durable watermark: flush_up_to never raises it past
// written_lsn, because bytes not yet written to the file cannot be
// made durable. All three counters are monotone — every update
// advances with a max, never an assignment — which is load-bearing
// for the invariant: a flush copy-write is outside the claim
// discipline and can carry written_lsn past an in-flight claim's
// end (it duplicates the claim's bytes from the buffer), so the
// claim's completion must not be allowed to move written_lsn
// backwards when it lands afterwards. A failed out-of-buffer write or flush write/sync
// records a sticky I/O error; from then on appends and flushes fail
// fast with it (a hole in the log can never become part of the
// contiguous written prefix, so the database cannot safely
// continue), and the transaction layer poisons the database on it
// (07 section 2).

#include <condition_variable>
#include <cstddef>
#include <cstdint>
#include <mutex>
#include <optional>
#include <span>
#include <vector>

#include "storage/disk_manager.hpp"
#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"

namespace jomodb {

inline constexpr std::size_t kDefaultLogBufferSize = 256 * 1024;

class LogManager {
  public:
    // `start_lsn` is the offset the log continues from: 0 for a new
    // database, or recovery's valid_log_end when reopening (the
    // caller has synced the file, so the whole prefix below
    // start_lsn is durable: all four watermarks start there).
    LogManager(DiskManager& disk, std::uint64_t start_lsn,
               std::size_t buffer_capacity = kDefaultLogBufferSize);
    LogManager(const LogManager&) = delete;
    LogManager& operator=(const LogManager&) = delete;

    // Appends one pre-encoded record and returns its LSN.
    // Reservation and copy-in are atomic under the append mutex.
    // A record that does not fit the buffer's free space spills:
    // the current buffer is claimed and written out (no sync)
    // first. A record larger than the whole buffer is written
    // directly at its reserved offset once the buffer is empty.
    // Performs no sync, ever (flush points are commit, the WAL
    // rule, shutdown, and close).
    std::expected<Lsn, ErrorState> append(std::span<const std::byte> record);

    // Makes the log durable up to min(target, next_lsn): waits for
    // an in-flight out-of-buffer write covering the target range
    // if necessary, writes any buffered bytes in between, syncs
    // the WAL file, and only then advances flushed_lsn — capped at
    // written_lsn, re-read after the sync.
    std::expected<void, ErrorState> flush_up_to(Lsn target);

    // The sticky I/O error, once a write or flush failure has
    // latched it; nullopt while the log is healthy. The
    // transaction layer consults it to poison the database
    // (07 section 2): a transaction whose commit failed was
    // aborted without runtime rollback — its outcome is decided
    // by the WAL at the next recovery — so from then on no
    // in-memory state may be observed or extended.
    std::optional<ErrorState> sticky_error() const;

    // Position state snapshots (Db::close flushes up to next_lsn;
    // the tests assert the watermark invariant directly).
    Lsn next_lsn() const;
    Lsn written_lsn() const;
    Lsn flushed_lsn() const;

    // A consistent snapshot of the whole position state, taken
    // under a single hold of the append mutex. The three accessors
    // above lock separately, so a sequence of them can combine
    // values from different instants; this one cannot. Used by
    // tests that assert the watermark invariant under concurrency
    // (and by Db::close-style diagnostics).
    struct Watermarks {
        Lsn flushed;
        Lsn written;
        Lsn next;
        Lsn buffer_base;      // buffer_base_lsn_: buffer holds
                              // [buffer_base, next)
        bool write_in_flight;
        Lsn in_flight_begin;  // meaningful only when
        Lsn in_flight_end;    // write_in_flight is set
    };
    Watermarks watermarks() const;

  private:
    // Precondition: append_mutex_ held.
    void set_sticky_locked(const std::expected<void, ErrorState>& failure) {
        sticky_ = failure.error();
    }
    // Drops the flushed prefix from the append buffer by offset
    // (05 section 4). Precondition: append_mutex_ held.
    void drop_flushed_prefix_locked();

    DiskManager& disk_;
    const std::size_t capacity_;

    mutable std::mutex append_mutex_;
    std::mutex flush_mutex_;
    // Signalled (with append_mutex_ released by the waiter) when an
    // out-of-buffer write completes or fails.
    std::condition_variable cv_;

    // All position state below is guarded by append_mutex_.
    std::vector<std::byte> buffer_;  // bytes [buffer_base_lsn_, next_lsn_)
    std::uint64_t buffer_base_lsn_ = 0;
    std::uint64_t next_lsn_ = 0;
    std::uint64_t written_lsn_ = 0;
    std::uint64_t flushed_lsn_ = 0;
    // At most one out-of-buffer write is in flight (claim
    // discipline); its range is [in_flight_begin_, in_flight_end_).
    bool write_in_flight_ = false;
    std::uint64_t in_flight_begin_ = 0;
    std::uint64_t in_flight_end_ = 0;
    std::optional<ErrorState> sticky_;
};

}  // namespace jomodb

#pragma once

// The write-ahead log of the enhanced design
// (03-wal-checkpoint-meta.md section 5): a logical byte stream
// stored as segment files
//
//     <database path>.wal.NNNNNNNNNN       (N = 1, 2, 3, ...)
//
// Segment N covers the stream offsets
// [(N-1)*segment_size, N*segment_size). A record's LSN is its
// start offset in the logical stream. Records never straddle
// segments: a record that does not fit the current segment's
// remainder is preceded by zero padding up to the segment end
// and written at the next segment's first byte. A record larger
// than a whole segment is refused at append time.
//
// append/flush semantics are the ones the codebase already
// relies on (steal / no-force, 03 section 2.2): append() copies
// the record into an in-memory buffer and returns its LSN;
// durability comes only from flush_up_to(), which the commit
// path calls with the commit record's end LSN. The first write
// or sync failure poisons the log manager with a sticky error:
// subsequent appends and flushes fail fast with the stored
// error, because once the byte stream has a hole, no later
// record can be trusted.
//
// The manager owns only the current (tail) segment file; sealed
// segments are synced before they are closed at rollover, so
// flush_up_to() syncs at most the current segment. Truncation
// (03 section 5.1) unlinks sealed segments that lie entirely
// below a caller-supplied bound and never past the durable
// watermark.

#include <condition_variable>
#include <cstddef>
#include <cstdint>
#include <map>
#include <mutex>
#include <optional>
#include <span>
#include <string>
#include <vector>

#include "jomodb/jomodb.hpp"
#include "storage/disk_manager.hpp"
#include "storage/file.hpp"
#include "storage/page.hpp"
#include "wal/log_record.hpp"

namespace jomodb {

// Default segment size: the compiled-in default of
// wal.segment_size_bytes (03 section 7.2). Callers that read the
// configuration pass the configured value to the constructor.
inline constexpr std::uint64_t kDefaultWalSegmentSize =
    16ull * 1024 * 1024;

// The on-disk name of segment `segment_index` (1-based) of the
// log belonging to the database file at `db_path`:
// "<db_path>.wal." followed by the index zero-padded to 10
// digits (03 section 5.2).
std::string wal_segment_file_name(const std::string& db_path,
                                  std::uint64_t segment_index);

// 256 KiB: with records appended one page change at a time this
// holds hundreds of records, so a typical commit group flushes
// once for many appends. The buffer is the only log memory that
// scales with nothing else, and it is bounded by construction.
inline constexpr std::size_t kDefaultLogBufferSize = 256 * 1024;

class LogManager {
  public:
    // Opens (creating if needed) the segment containing
    // `start_lsn` — for a fresh database, 0 and segment 1. The
    // segment size comes from wal.segment_size_bytes (03 section
    // 5.2); it is taken as a plain value so the log layer does
    // not depend on the configuration type. The caller passes
    // the log start the meta page recorded (03 section 5.2);
    // segments below it may already be truncated away, and the
    // manager never looks at them.
    //
    // Construction cannot fail outwardly: an invalid segment
    // size or an I/O failure while creating the segment is
    // latched as the sticky error, and every operation then
    // fails fast with it (the same contract as the flush path).
    LogManager(std::string db_path, std::uint64_t segment_size,
               Lsn start_lsn,
               std::size_t buffer_capacity = kDefaultLogBufferSize);

    LogManager(const LogManager&) = delete;
    LogManager& operator=(const LogManager&) = delete;

    // Appends one encoded record and returns its LSN. If the
    // record does not fit the current segment's remainder, zero
    // padding to the segment end is appended first (it consumes
    // LSNs like any other stream bytes) and the record lands at
    // the next segment's first byte. A record larger than the
    // segment size is Error::InvalidArgument. The record is NOT
    // durable when this returns; see flush_up_to.
    std::expected<Lsn, ErrorState> append(std::span<const std::byte> record);

    // Makes every byte with offset < `lsn` durable: writes out
    // any buffered prefix up to that point and syncs the current
    // segment file (sealed segments were synced at rollover).
    // Idempotent and safe to call concurrently with append and
    // with other flushes. A target beyond the durable watermark
    // already reached is a no-op.
    std::expected<void, ErrorState> flush_up_to(Lsn lsn);

    // The sticky error, if a write or sync has failed. Once set
    // it never clears; Db::open recovery is the only way forward.
    std::optional<ErrorState> sticky_error() const;

    // Watermarks. Invariant at all times, even under concurrency:
    //     log_start_lsn() <= flushed_lsn() <= written_lsn() <= next_lsn()
    Lsn next_lsn() const;     // offset the next append will get
    Lsn written_lsn() const;  // bytes handed to the OS
    Lsn flushed_lsn() const;  // bytes known durable
    // The first LSN still present in the log: the start of the
    // oldest surviving segment. Raised by truncate_below.
    Lsn log_start_lsn() const;

    // Deletes whole segments lying entirely below `bound` (03
    // section 5.1): a segment is unlinked only if its end offset
    // is <= min(bound, flushed_lsn()) — never an unflushed byte,
    // never the current segment — so the caller (the checkpoint
    // protocol) supplies the truncation bound T and the durable
    // watermark clips it further. Returns the new log start LSN.
    // A bound at or below the current log start is a no-op.
    std::expected<Lsn, ErrorState> truncate_below(Lsn bound);

    // The log start truncate_below(bound) would produce, without
    // unlinking anything. The checkpoint protocol publishes this
    // value in the meta page (step 5) BEFORE it unlinks (step 6):
    // no segment is ever deleted on the strength of a meta state
    // that is not itself durable (03 section 6.3). The prediction
    // is exact for the checkpoint's bound: the bound never
    // exceeds the BeginCheckpoint LSN, which step 4's flush has
    // already made durable, so the flushed-watermark clip inside
    // truncate_below evaluates identically at prediction time and
    // at unlink time for every segment the bound can reach.
    Lsn log_start_for_bound(Lsn bound) const;

    std::uint64_t segment_size() const { return segment_size_; }

    // A consistent snapshot of all watermarks under one lock
    // acquisition — the tuple the tests assert the invariant on,
    // since separate calls can straddle an append and appear
    // (spuriously) out of order.
    struct Watermarks {
        Lsn next;
        Lsn written;
        Lsn flushed;
        Lsn log_start;
    };
    Watermarks watermarks() const;

    // Closes the current segment file and latches a DbClosed
    // sticky error, so a shut-down DbInner releases the WAL's
    // descriptor while the object still lives (DbInner's
    // shutdown/close protocol; the File member's destructor would
    // close it eventually regardless). Idempotent.
    void close();

  private:
    // LSN geometry of segment `index` (1-based).
    Lsn segment_begin(std::uint64_t index) const {
        return (index - 1) * segment_size_;
    }
    Lsn segment_end(std::uint64_t index) const {
        return index * segment_size_;
    }

    // Caller holds append_mutex_ (via `lock`) and has observed
    // the sticky error state it cares about. Performs one claim
    // cycle: the current buffer content is claimed, written to
    // the current segment outside the lock, and the claim is
    // completed (watermarks advanced, waiters woken).
    // Precondition: the buffer is non-empty and no write is in
    // flight. On failure the sticky error is set.
    std::expected<void, ErrorState> claim_buffer_locked(
        std::unique_lock<std::mutex>& lock);

    // Caller holds append_mutex_ (via `lock`). Pads the current
    // segment's remainder with zeros and rolls to the next
    // segment, so that on success next_lsn_ is the first byte of
    // a fresh segment. Waits for in-flight writes (claims, direct
    // writes, and flush copy-writes) to finish first: the roll
    // closes the segment file they are writing to.
    std::expected<void, ErrorState> pad_and_roll_locked(
        std::unique_lock<std::mutex>& lock);

    // Caller holds append_mutex_; the buffer is empty, no write
    // is in flight, and next_lsn_ is at a segment boundary.
    // Syncs and closes the current segment, then creates the
    // next one (with a directory sync, so the new segment's name
    // is durable before any record can be flushed into it). On
    // failure the sticky error is set.
    std::expected<void, ErrorState> roll_segment_locked();

    // Drops the flushed prefix from the append buffer by offset.
    // Caller holds append_mutex_.
    void drop_flushed_prefix_locked();

    // Sets the sticky error if unset and wakes every waiter.
    // Caller holds append_mutex_.
    void poison_locked(Error error);

    std::string db_path_;
    std::uint64_t segment_size_;
    std::size_t capacity_;
    std::uint64_t current_segment_index_ = 1;
    File segment_file_;  // the current segment, open for writing

    mutable std::mutex append_mutex_;
    std::condition_variable append_cv_;
    std::vector<std::byte> buffer_;  // staged, not yet written
    Lsn buffer_base_lsn_ = 0;        // stream offset of buffer_[0]
    Lsn next_lsn_ = 0;
    Lsn written_lsn_ = 0;
    Lsn log_start_lsn_ = 0;
    // A write claimed under the lock and running outside it
    // (the claim discipline the legacy manager established):
    // while set, other appends wait rather than pile onto the
    // buffer, so file writes stay in LSN order.
    bool write_in_flight_ = false;
    Lsn in_flight_base_ = 0;  // stream range of the in-flight
    Lsn in_flight_end_ = 0;   // write: [in_flight_base_, in_flight_end_)
    // A flush copy-write (flush_up_to) is outside the claim
    // discipline; while one runs, segment rollover must wait,
    // because the roll closes the file the flush is writing to.
    bool flush_in_flight_ = false;
    std::optional<ErrorState> sticky_;

    mutable std::mutex flush_mutex_;
    Lsn flushed_lsn_ = 0;
};

// Read access to the segment files, for recovery (03 section 5.2)
// and for the truncation bookkeeping of the checkpoint protocol.
// A LogReader snapshots the segment set at open() time; bytes are
// read from the segment files on demand. Recovery opens its
// reader on a quiescent log (before the writer starts), so the
// snapshot never has to track concurrent appends.
class LogReader {
  public:
    // Enumerates the segments of the log at `db_path`. The
    // segments present must form a contiguous run of indices;
    // a gap (a middle segment missing) is Error::Corrupt, as is
    // a segment file larger than the segment size. No segments
    // at all is an empty stream, not an error.
    static std::expected<LogReader, ErrorState> open(
        const std::string& db_path, std::uint64_t segment_size);

    // Total logical length of the stream: the last segment's end
    // is taken from its file size, so a torn tail segment simply
    // ends the stream where the file ends.
    std::uint64_t stream_size() const { return stream_size_; }
    // The first LSN present (0 until a truncation removes
    // segment 1).
    Lsn first_lsn() const { return first_lsn_; }
    std::uint64_t segment_size() const { return segment_size_; }

    // Copies `out.size()` stream bytes starting at `offset`.
    // Reading past the stream end is Error::Io (a short read).
    // Bytes inside a segment's range but past that segment
    // file's actual size read as zeros: they are unwritten
    // padding (a crash before the padding write completed), and
    // records are CRC-protected, so zeros can never be mistaken
    // for a record.
    std::expected<void, ErrorState> read_at(
        Lsn offset, std::span<std::byte> out) const;

    // Forward record iteration starting at an arbitrary LSN —
    // the entry point recovery uses to begin at the redo start
    // LSN of the last EndCheckpoint (03 section 6.2) rather than
    // at the log start. The start LSN must be a record boundary
    // (or a segment start); starting mid-record surfaces as a
    // decode failure, i.e. the end of the scan.
    class Scanner {
      public:
        struct Item {
            Lsn lsn;  // the record's start offset
            DecodedRecord decoded;
        };
        // The next record, or nullopt at the end of the valid
        // stream: the torn tail, segment-tail padding with no
        // following segment, or the stream end. A read failure
        // is Error::Io, distinct from a clean end.
        std::expected<std::optional<Item>, ErrorState> next();

      private:
        friend class LogReader;
        Scanner(const LogReader& reader, Lsn start)
            : reader_(&reader), pos_(start) {}
        const LogReader* reader_;
        Lsn pos_;
    };
    Scanner scanner_from(Lsn start) const { return Scanner(*this, start); }
  private:
    LogReader(std::string db_path, std::uint64_t segment_size,
              std::vector<std::uint64_t> segments,
              std::uint64_t stream_size, Lsn first_lsn)
        : db_path_(std::move(db_path)),
          segment_size_(segment_size),
          segments_(std::move(segments)),
          stream_size_(stream_size),
          first_lsn_(first_lsn) {}

    // Opens (and caches) the file of one segment for reading.
    std::expected<const File*, ErrorState> segment_file(
        std::uint64_t index) const;

    std::string db_path_;
    std::uint64_t segment_size_;
    std::vector<std::uint64_t> segments_;  // sorted, contiguous
    std::uint64_t stream_size_ = 0;
    Lsn first_lsn_ = 0;
    mutable std::map<std::uint64_t, File> open_segments_;
};

// Random access to one record: reads the bytes starting at
// `lsn` (at most one segment's worth — a record never crosses a
// segment boundary, 03 section 5.2) and decodes the first record
// in them. The chain walks of runtime rollback (core/tx.cpp) and
// recovery (recovery/) use it to follow prev-LSN pointers. An
// LSN at or past the stream end, or bytes that do not decode, is
// Error::Corrupt.
std::expected<LogRecord, ErrorState> read_record_at(const LogReader& reader,
                                                    Lsn lsn);

}  // namespace jomodb

#pragma once

// WAL record codec (03-wal-checkpoint-meta.md section 2): the
// ARIES record set. A record is a self-describing byte string:
// total length, type, transaction ID, prev LSN (the previous
// record of the same transaction, 0 for its first), a
// type-specific body, and a trailing CRC-32C over all preceding
// bytes. The record's LSN is its byte offset in the logical log
// stream (03 section 5.2); it is not stored inside the record.
//
// All integers are little-endian, assembled byte by byte like the
// page layer, so the format does not depend on host layout.

#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <vector>

#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"

namespace jomodb {

enum class LogRecordType : std::uint8_t {
    kUpdate = 1,          // one page changed, as byte spans (03 section 2.3)
    kCommit = 2,          // empty body
    kAbort = 3,           // empty body
    kEnd = 4,             // empty body; commit/abort fully processed
    kCLR = 5,             // undo compensation (03 section 2.4)
    kPageImage = 6,       // full-page pre-image / first publication (03 section 3)
    kBeginCheckpoint = 7, // empty body
    kEndCheckpoint = 8,   // ATT/DPT snapshot + redo point (03 section 4.2)
    kFsmSnapshot = 9,     // one chunk of the free-space-map snapshot (03 section 2.6)
    kPageRewrite = 10,    // full-page post-image, system operation (03 section 2.6)
};

// One contiguous byte range changed within a page (03 section
// 2.3). The before-image is the range's content before the
// change, the after-image its content after; their lengths may
// differ (an insert grows the range, a delete shrinks it). Redo
// writes the after-images in span order; undo writes the
// before-images in reverse order.
struct LogSpan {
    std::uint16_t offset = 0;  // byte offset within the 4 KiB page
    std::vector<std::byte> before;
    std::vector<std::byte> after;
    bool operator==(const LogSpan&) const = default;
};

// Transaction status in an EndCheckpoint ATT snapshot (03
// section 4.1). The values are the on-disk encoding.
enum class AttStatus : std::uint8_t {
    kRunning = 0,
    kCommitting = 1,
    kAborting = 2,
};

// One active-transaction-table entry of an EndCheckpoint record:
// the transaction's status and the LSN span undo may still walk
// (first LSN is what the truncation bound of 03 section 5.1
// needs, last LSN is where undo starts).
struct AttEntry {
    TxId tx_id = 0;
    AttStatus status = AttStatus::kRunning;
    Lsn first_lsn = 0;
    Lsn last_lsn = 0;
    bool operator==(const AttEntry&) const = default;
};

// One dirty-page-table entry of an EndCheckpoint record: the
// oldest record whose effect on the page might not be on disk.
struct DptEntry {
    PageId page_id = 0;
    Lsn rec_lsn = 0;
    bool operator==(const DptEntry&) const = default;
};

// One free-space-map entry inside an FsmSnapshot chunk, in the
// serialized form of 05-vacuum-and-fsm.md section 2: two byte
// figures plus the kind and state bytes (6 bytes per page). The
// kind/state values are owned by the FSM (05 section 2); the
// codec carries them as bytes.
struct FsmSnapshotEntry {
    std::uint16_t free_bytes = 0;
    std::uint16_t garbage_bytes = 0;
    std::uint8_t kind = 0;
    std::uint8_t state = 0;
    bool operator==(const FsmSnapshotEntry&) const = default;
};
inline constexpr std::size_t kFsmSnapshotEntrySize = 6;

struct LogRecord {
    LogRecordType type = LogRecordType::kUpdate;
    TxId tx_id = 0;    // 0 for checkpoint and system records
    Lsn prev_lsn = 0;  // 0 = first record of the transaction

    // Update and CLR bodies: the page changed and the byte spans
    // changed within it, in ascending offset order, never
    // overlapping. An Update carries at least one span; a CLR may
    // carry none (the dummy CLR that closes a nested top action,
    // 03 section 2.6).
    PageId page_id = 0;
    std::vector<LogSpan> spans;
    // CLR only: the LSN undo must process next for this
    // transaction (the undone record's prev LSN); 0 = nothing
    // left to undo.
    Lsn undo_next_lsn = 0;

    // PageImage and PageRewrite bodies: the complete page,
    // exactly as it would be written to the DB file (page_id
    // above names it). PageImage is the pre-modification (or
    // as-published) image; PageRewrite is vacuum's post-image.
    PageImage page_image{};

    // EndCheckpoint body (03 section 4.2).
    Lsn begin_checkpoint_lsn = 0;  // LSN of the BeginCheckpoint
    Lsn redo_start_lsn = 0;        // min recLSN over the DPT
    PageId root_page_id = 0;       // tree root at snapshot time
    std::uint64_t page_count = 0;  // page-ID high-water mark
    std::vector<AttEntry> att;
    std::vector<DptEntry> dpt;

    // FsmSnapshot body (03 section 2.6): one chunk of the
    // snapshot. The chunks of one snapshot are consecutive in
    // the log; chunk_index counts from 0, chunk_count is the
    // total, and the last chunk has final_chunk set. The entries
    // cover the contiguous PageID range starting at
    // fsm_first_page_id.
    std::uint32_t chunk_index = 0;
    std::uint32_t chunk_count = 0;
    bool final_chunk = false;
    PageId fsm_first_page_id = 0;
    std::vector<FsmSnapshotEntry> fsm_entries;
};

// Fixed part: 4 (length) + 1 (type) + 8 (tx id) + 8 (prev LSN) +
// 4 (CRC). Commit, Abort, End and BeginCheckpoint records are
// exactly this long.
inline constexpr std::size_t kLogRecordHeaderSize = 21;
inline constexpr std::size_t kLogRecordMinSize = kLogRecordHeaderSize + 4;
// The producer-side size discipline for Update and CLR records
// (03 section 2.3): a record holds at most a page of before- and
// after-images, and the encoder of a page change coalesces spans
// (or falls back to one whole-page span) to stay below this.
// The codec itself imposes no cap — EndCheckpoint and FsmSnapshot
// records are legitimately larger — but every record must fit
// one WAL segment (03 section 5.2).
inline constexpr std::size_t kMaxUpdateRecordSize = 9 * 1024;

// Serializes the record, filling in the length and CRC fields.
std::vector<std::byte> encode_log_record(const LogRecord& record);

struct DecodedRecord {
    LogRecord record;
    std::uint32_t total_length = 0;  // bytes the record occupies
};

// Parses the first record in `bytes`. The span may be longer than
// the record (the scanner steps by total_length); the record's own
// length field must fit inside the span. Any structural defect —
// short span, impossible length, CRC mismatch, unknown type, body
// fields running past the record end, spans leaving the page or
// overlapping — is Error::Corrupt, which the recovery scanner
// treats as the torn tail (03 section 2.1).
std::expected<DecodedRecord, ErrorState> decode_log_record(std::span<const std::byte> bytes);

}  // namespace jomodb

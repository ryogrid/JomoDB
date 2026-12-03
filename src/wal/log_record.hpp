#pragma once

// WAL record codec (05-wal-and-recovery.md section 2). A record is
// a self-describing byte string: total length, type, transaction
// ID, prev LSN (the previous record of the same transaction, 0 for
// its first), a type-specific body, and a trailing CRC-32C over all
// preceding bytes. The record's LSN is its byte offset in the WAL
// file; it is not stored inside the record.
//
// All integers are little-endian, assembled byte by byte like the
// page layer, so the format does not depend on host layout.

#include <cstddef>
#include <cstdint>
#include <optional>
#include <vector>

#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"

namespace jomodb {

enum class LogRecordType : std::uint8_t {
    kUpdate = 1,
    kCommit = 2,
    kAbort = 3,
    kCheckpoint = 4,
};

struct LogRecord {
    LogRecordType type = LogRecordType::kUpdate;
    TxId tx_id = 0;
    Lsn prev_lsn = 0;  // 0 = first record of the transaction

    // Update records only: the key operated on, and the key's state
    // before and after the operation. A nullopt before-image means
    // the key did not exist; a nullopt after-image means the key is
    // deleted. Commit and Abort records have empty bodies.
    std::vector<std::byte> key;
    std::optional<std::vector<std::byte>> before;
    std::optional<std::vector<std::byte>> after;

    // Checkpoint records only: the recovery-point LSN — the log
    // end up to which the DB file was made durable by the
    // Db::shutdown that wrote the record (05 section 2). It equals
    // the record's own LSN, because shutdown appends the record
    // immediately after syncing the DB file, when the log end is
    // exactly that watermark. The transaction ID and prev LSN of
    // a Checkpoint record are 0: it belongs to no transaction.
    Lsn checkpoint_lsn = 0;
};

// Fixed part: 4 (length) + 1 (type) + 8 (tx id) + 8 (prev LSN) +
// 4 (CRC). Commit and Abort records are exactly this long.
inline constexpr std::size_t kLogRecordHeaderSize = 21;
inline constexpr std::size_t kLogRecordMinSize = kLogRecordHeaderSize + 4;
// A Checkpoint record is the fixed part plus its 8-byte body.
inline constexpr std::size_t kCheckpointRecordSize = kLogRecordMinSize + 8;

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
// fields running past the record end — is Error::Corrupt, which the
// recovery scanner treats as the torn tail (05 section 5).
std::expected<DecodedRecord, ErrorState> decode_log_record(std::span<const std::byte> bytes);

}  // namespace jomodb

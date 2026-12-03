// Unit tests for the enhanced WAL layer
// (03-wal-checkpoint-meta.md sections 2 and 5): the ARIES record
// codec, the segment-file log manager (append / flush /
// truncate), and the LogReader recovery scans from. Plain main()
// + checks, in the style of the other suites.

#include <algorithm>
#include <atomic>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <string>
#include <thread>
#include <vector>

#include <sys/resource.h>
#include <unistd.h>

#include "common/crc32c.hpp"
#include "jomodb/jomodb.hpp"
#include "wal/log_manager.hpp"
#include "wal/log_record.hpp"

namespace {

int failures = 0;

#define CHECK(cond)                                                     \
    do {                                                                \
        if (!(cond)) {                                                  \
            std::fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__,          \
                         __LINE__, #cond);                              \
            ++failures;                                                 \
        }                                                               \
    } while (0)

using namespace jomodb;

// A scratch directory per test: the segment files of one test
// live under it and are removed wholesale at cleanup.
struct Scratch {
    std::string dir;
    std::string db;  // dir + "/db"; segments are db + ".wal.NNN..."
};

Scratch make_scratch(const char* name) {
    Scratch scratch;
    scratch.dir = "/tmp/jomodb-log-test-" +
                  std::to_string(static_cast<long>(::getpid())) + "-" +
                  name;
    scratch.db = scratch.dir + "/db";
    std::error_code ec;
    std::filesystem::remove_all(scratch.dir, ec);
    std::filesystem::create_directories(scratch.dir);
    return scratch;
}

void cleanup(const Scratch& scratch) {
    std::error_code ec;
    std::filesystem::remove_all(scratch.dir, ec);
}

bool segment_exists(const Scratch& scratch, std::uint64_t index) {
    return std::filesystem::exists(
        wal_segment_file_name(scratch.db, index));
}

std::uint64_t segment_file_size(const Scratch& scratch,
                                std::uint64_t index) {
    return std::filesystem::file_size(
        wal_segment_file_name(scratch.db, index));
}

std::vector<std::byte> bytes_of(const std::string& s) {
    std::vector<std::byte> out(s.size());
    if (!s.empty()) std::memcpy(out.data(), s.data(), s.size());
    return out;
}

PageImage patterned_image(std::uint8_t seed) {
    PageImage image{};
    for (std::size_t i = 0; i < image.size(); ++i) {
        image[i] = static_cast<std::byte>(seed + i * 7);
    }
    return image;
}

bool records_equal(const LogRecord& a, const LogRecord& b) {
    return a.type == b.type && a.tx_id == b.tx_id &&
           a.prev_lsn == b.prev_lsn && a.page_id == b.page_id &&
           a.spans == b.spans && a.undo_next_lsn == b.undo_next_lsn &&
           a.page_image == b.page_image &&
           a.begin_checkpoint_lsn == b.begin_checkpoint_lsn &&
           a.redo_start_lsn == b.redo_start_lsn &&
           a.root_page_id == b.root_page_id &&
           a.page_count == b.page_count && a.att == b.att &&
           a.dpt == b.dpt && a.chunk_index == b.chunk_index &&
           a.chunk_count == b.chunk_count &&
           a.final_chunk == b.final_chunk &&
           a.fsm_first_page_id == b.fsm_first_page_id &&
           a.fsm_entries == b.fsm_entries;
}

// Encodes, decodes, compares field by field, and checks the
// encoding is canonical (a decoded record re-encodes to the
// exact same bytes).
void check_round_trip(const LogRecord& record) {
    const auto encoded = encode_log_record(record);
    auto decoded = decode_log_record(encoded);
    CHECK(decoded.has_value());
    if (!decoded) return;
    CHECK(decoded->total_length == encoded.size());
    CHECK(records_equal(decoded->record, record));
    CHECK(encode_log_record(decoded->record) == encoded);
}

void expect_corrupt(std::span<const std::byte> bytes) {
    auto decoded = decode_log_record(bytes);
    CHECK(!decoded && decoded.error().error == Error::Corrupt);
}

// Recomputes the trailing CRC after a byte-level edit, so a
// crafted record is structurally (not checksum-) invalid.
void fix_crc(std::vector<std::byte>& bytes) {
    const std::uint32_t crc =
        crc32c(std::span<const std::byte>(bytes).first(bytes.size() - 4));
    const std::size_t at = bytes.size() - 4;
    bytes[at] = static_cast<std::byte>(crc & 0xFF);
    bytes[at + 1] = static_cast<std::byte>((crc >> 8) & 0xFF);
    bytes[at + 2] = static_cast<std::byte>((crc >> 16) & 0xFF);
    bytes[at + 3] = static_cast<std::byte>((crc >> 24) & 0xFF);
}

LogRecord page_image_record(PageId page, std::uint8_t seed) {
    LogRecord record;
    record.type = LogRecordType::kPageImage;
    record.tx_id = 3;
    record.page_id = page;
    record.page_image = patterned_image(seed);
    return record;
}

// ----------------------------------------------------------------
// Codec
// ----------------------------------------------------------------

void codec_round_trips() {
    // Update: several spans, with growing, shrinking and
    // insert-only (empty before-image) changes.
    {
        LogRecord record;
        record.type = LogRecordType::kUpdate;
        record.tx_id = 7;
        record.prev_lsn = 12345;
        record.page_id = 42;
        record.spans.push_back(LogSpan{100, bytes_of("ab"),
                                       bytes_of("abc")});
        record.spans.push_back(LogSpan{200, {}, bytes_of("x")});
        LogSpan tail;
        tail.offset = 4000;
        tail.before.assign(96, std::byte{0x5A});
        record.spans.push_back(tail);
        check_round_trip(record);
    }
    // The empty-body types are exactly the minimum size.
    for (LogRecordType type :
         {LogRecordType::kCommit, LogRecordType::kAbort,
          LogRecordType::kEnd, LogRecordType::kBeginCheckpoint}) {
        LogRecord record;
        record.type = type;
        record.tx_id = 9;
        record.prev_lsn = 77;
        CHECK(encode_log_record(record).size() == kLogRecordMinSize);
        check_round_trip(record);
    }
    // CLR with spans, and the dummy CLR (no spans, undo-next 0)
    // that closes a nested top action.
    {
        LogRecord record;
        record.type = LogRecordType::kCLR;
        record.tx_id = 4;
        record.prev_lsn = 500;
        record.undo_next_lsn = 250;
        record.page_id = 3;
        record.spans.push_back(LogSpan{0, bytes_of("old"),
                                       bytes_of("new!")});
        check_round_trip(record);

        LogRecord dummy;
        dummy.type = LogRecordType::kCLR;
        check_round_trip(dummy);
    }
    // PageImage (pre-image) and PageRewrite (post-image, system).
    check_round_trip(page_image_record(9, 1));
    {
        LogRecord record;
        record.type = LogRecordType::kPageRewrite;
        record.page_id = 10;
        record.page_image = patterned_image(2);
        check_round_trip(record);
    }
    // EndCheckpoint: ATT entries in all three states, DPT
    // entries, and the snapshot scalars.
    {
        LogRecord record;
        record.type = LogRecordType::kEndCheckpoint;
        record.begin_checkpoint_lsn = 555;
        record.redo_start_lsn = 111;
        record.root_page_id = 2;
        record.page_count = 77;
        record.att = {{5, AttStatus::kRunning, 100, 200},
                      {6, AttStatus::kCommitting, 300, 400},
                      {7, AttStatus::kAborting, 500, 600}};
        record.dpt = {{2, 111}, {9, 222}};
        check_round_trip(record);
    }
    // FsmSnapshot: a middle chunk and the final chunk.
    {
        LogRecord record;
        record.type = LogRecordType::kFsmSnapshot;
        record.chunk_index = 0;
        record.chunk_count = 2;
        record.final_chunk = false;
        record.fsm_first_page_id = 2;
        record.fsm_entries = {{100, 0, 1, 1}, {200, 50, 3, 2}};
        check_round_trip(record);
        record.chunk_index = 1;
        record.final_chunk = true;
        record.fsm_first_page_id = 4;
        record.fsm_entries = {{0, 0, 1, 3}};
        check_round_trip(record);
    }
}

void codec_rejects() {
    const LogRecord commit = [] {
        LogRecord r;
        r.type = LogRecordType::kCommit;
        return r;
    }();
    const auto good = encode_log_record(commit);

    expect_corrupt({});  // empty span
    expect_corrupt(std::span<const std::byte>(good).first(10));

    {  // a flipped body byte breaks the CRC
        auto bytes = good;
        bytes[10] = bytes[10] ^ std::byte{0xFF};
        expect_corrupt(bytes);
    }
    {  // length field below the minimum, CRC fixed
        auto bytes = good;
        bytes[0] = std::byte{20};
        fix_crc(bytes);
        expect_corrupt(bytes);
    }
    {  // unknown type 11, CRC fixed
        auto bytes = good;
        bytes[4] = std::byte{11};
        fix_crc(bytes);
        expect_corrupt(bytes);
    }
    {  // an empty-body type with a trailing body byte: the
       // encoding is not canonical, so decode rejects it
        auto bytes = good;
        bytes.insert(bytes.end() - 4, std::byte{0});
        bytes[0] = static_cast<std::byte>(bytes.size());
        fix_crc(bytes);
        expect_corrupt(bytes);
    }
    {  // a span whose BEFORE-image range runs past the page end
        LogRecord record;
        record.type = LogRecordType::kUpdate;
        record.page_id = 1;
        record.spans.push_back(
            LogSpan{4090, bytes_of("0123456789abcdef"), {}});
        expect_corrupt(encode_log_record(record));
    }
    {  // overlapping spans (second starts inside the first's
       // before-image range)
        LogRecord record;
        record.type = LogRecordType::kUpdate;
        record.page_id = 1;
        record.spans.push_back(
            LogSpan{100, bytes_of("0123456789"), {}});
        record.spans.push_back(LogSpan{105, {}, bytes_of("x")});
        expect_corrupt(encode_log_record(record));
    }
    {  // a length-changing span list the splice model admits:
       // an early delete (100 bytes at offset 0) makes room for
       // a later span whose after length runs past the page end
       // in BEFORE-image coordinates (3900 + 200 > 4096) but
       // lands at 3800 in the after image. The codec accepts
       // it; only the splice onto a concrete page judges total
       // length.
        LogRecord record;
        record.type = LogRecordType::kUpdate;
        record.page_id = 1;
        record.spans.push_back(
            LogSpan{0, std::vector<std::byte>(100), {}});
        record.spans.push_back(LogSpan{
            3900, std::vector<std::byte>(100),
            std::vector<std::byte>(200)});
        auto decoded = decode_log_record(encode_log_record(record));
        CHECK(decoded.has_value());
        if (decoded) CHECK(decoded.value().record.spans.size() == 2);
    }
    {  // an Update with no spans is not a page change
        LogRecord record;
        record.type = LogRecordType::kUpdate;
        record.page_id = 1;
        expect_corrupt(encode_log_record(record));
    }
    {  // FsmSnapshot: chunk index out of range
        LogRecord record;
        record.type = LogRecordType::kFsmSnapshot;
        record.chunk_index = 2;
        record.chunk_count = 2;
        record.final_chunk = true;
        expect_corrupt(encode_log_record(record));
    }
    {  // FsmSnapshot: final marker on a non-final chunk
        LogRecord record;
        record.type = LogRecordType::kFsmSnapshot;
        record.chunk_index = 0;
        record.chunk_count = 2;
        record.final_chunk = true;
        expect_corrupt(encode_log_record(record));
    }
    {  // FsmSnapshot: entry bytes not a whole number of entries
        LogRecord record;
        record.type = LogRecordType::kFsmSnapshot;
        record.chunk_index = 0;
        record.chunk_count = 1;
        record.final_chunk = true;
        record.fsm_entries = {{1, 2, 3, 4}};
        auto bytes = encode_log_record(record);
        bytes.erase(bytes.end() - 5);  // drop one entry byte
        bytes[0] = static_cast<std::byte>(bytes.size());
        fix_crc(bytes);
        expect_corrupt(bytes);
    }
}

// ----------------------------------------------------------------
// Log manager + reader
// ----------------------------------------------------------------

constexpr std::uint64_t kSeg = 16 * 1024;  // test segment size

void manager_append_flush_scan() {
    auto scratch = make_scratch("basic");
    std::uint64_t stream_bytes = 0;
    {
        LogManager log(scratch.db, kSeg, 0, /*buffer_capacity=*/256);
        CHECK(!log.sticky_error());
        CHECK(log.log_start_lsn() == 0);
        LogRecord update;
        update.type = LogRecordType::kUpdate;
        update.tx_id = 1;
        update.page_id = 2;
        update.spans.push_back(LogSpan{0, {}, bytes_of("v1")});
        const auto update_bytes = encode_log_record(update);
        LogRecord commit;
        commit.type = LogRecordType::kCommit;
        commit.tx_id = 1;
        commit.prev_lsn = 0;
        const auto commit_bytes = encode_log_record(commit);

        auto first = log.append(update_bytes);
        CHECK(first && *first == 0);
        auto second = log.append(commit_bytes);
        CHECK(second && *second == update_bytes.size());
        CHECK(log.next_lsn() == update_bytes.size() + commit_bytes.size());
        stream_bytes = log.next_lsn();
        CHECK(log.flush_up_to(log.next_lsn()).has_value());
        const auto wm = log.watermarks();
        CHECK(wm.flushed == wm.next && wm.written == wm.next);
        CHECK(wm.log_start == 0);
    }
    // Read back through the reader: both records, at their LSNs.
    auto reader = LogReader::open(scratch.db, kSeg);
    CHECK(reader.has_value());
    if (reader) {
        CHECK(reader->stream_size() == stream_bytes);
        auto scanner = reader->scanner_from(0);
        auto item1 = scanner.next();
        CHECK(item1 && *item1 && (*item1)->lsn == 0 &&
              (*item1)->decoded.record.type == LogRecordType::kUpdate);
        auto item2 = scanner.next();
        CHECK(item2 && *item2 &&
              (*item2)->decoded.record.type == LogRecordType::kCommit);
        auto item3 = scanner.next();
        CHECK(item3 && !*item3);  // clean end of stream
    }
    cleanup(scratch);
}

void manager_reopen_resumes() {
    auto scratch = make_scratch("reopen");
    std::uint64_t end = 0;
    {
        LogManager log(scratch.db, kSeg, 0, 256);
        const auto bytes = encode_log_record(page_image_record(2, 3));
        CHECK(log.append(bytes).has_value());
        CHECK(log.append(bytes).has_value());
        CHECK(log.flush_up_to(log.next_lsn()).has_value());
        end = log.next_lsn();
    }
    {
        // Resume mid-segment where the previous incarnation
        // stopped: appends continue at that LSN.
        LogManager log(scratch.db, kSeg, end, 256);
        CHECK(!log.sticky_error());
        CHECK(log.next_lsn() == end);
        CHECK(log.log_start_lsn() == 0);
        const auto bytes = encode_log_record(page_image_record(2, 4));
        auto lsn = log.append(bytes);
        CHECK(lsn && *lsn == end);
        CHECK(log.flush_up_to(log.next_lsn()).has_value());
    }
    auto reader = LogReader::open(scratch.db, kSeg);
    CHECK(reader && reader->stream_size() == end + 4129);
    cleanup(scratch);
}

void rollover_and_padding() {
    auto scratch = make_scratch("rollover");
    std::vector<std::vector<std::byte>> encoded;
    {
        LogManager log(scratch.db, kSeg, 0, /*buffer_capacity=*/4096);
        for (int i = 0; i < 5; ++i) {
            encoded.push_back(
                encode_log_record(page_image_record(2 + i, i)));
            auto lsn = log.append(encoded.back());
            CHECK(lsn.has_value());
        }
        // PageImage records are 4129 bytes: three fit segment 1
        // (12387 bytes), the fourth would straddle, so it is
        // preceded by 3997 padding bytes and lands at 16384.
        CHECK(log.next_lsn() == 16384 + 2 * 4129);
        CHECK(log.flush_up_to(log.next_lsn()).has_value());
    }
    CHECK(segment_exists(scratch, 1));
    CHECK(segment_exists(scratch, 2));
    CHECK(!segment_exists(scratch, 3));
    CHECK(segment_file_size(scratch, 1) == kSeg);
    CHECK(segment_file_size(scratch, 2) == 2 * 4129);

    auto reader = LogReader::open(scratch.db, kSeg);
    CHECK(reader.has_value());
    if (!reader) { cleanup(scratch); return; }
    CHECK(reader->stream_size() == 16384 + 2 * 4129);
    // The padding range reads as zeros.
    std::vector<std::byte> padding(3997);
    CHECK(reader->read_at(12387, padding).has_value());
    CHECK(std::all_of(padding.begin(), padding.end(),
                      [](std::byte b) { return b == std::byte{0}; }));
    // A read straddling the segment boundary stitches padding
    // and the next record's bytes together.
    std::vector<std::byte> stitch(200);
    CHECK(reader->read_at(16300, stitch).has_value());
    CHECK(std::all_of(stitch.begin(), stitch.begin() + 84,
                      [](std::byte b) { return b == std::byte{0}; }));
    CHECK(std::equal(stitch.begin() + 84, stitch.end(),
                     encoded[3].begin()));
    // The scanner skips the padding and yields all five records
    // at their LSNs.
    const std::uint64_t want_lsns[5] = {0, 4129, 8258, 16384, 20513};
    auto scanner = reader->scanner_from(0);
    for (int i = 0; i < 5; ++i) {
        auto item = scanner.next();
        CHECK(item && *item && (*item)->lsn == want_lsns[i] &&
              (*item)->decoded.record.type ==
                  LogRecordType::kPageImage &&
              (*item)->decoded.record.page_id ==
                  static_cast<PageId>(2 + i));
    }
    auto end = scanner.next();
    CHECK(end && !*end);
    cleanup(scratch);
}

void mid_stream_scan() {
    auto scratch = make_scratch("midstream");
    {
        LogManager log(scratch.db, kSeg, 0, 4096);
        for (int i = 0; i < 5; ++i) {
            CHECK(log.append(encode_log_record(page_image_record(2 + i, i)))
                      .has_value());
        }
        CHECK(log.flush_up_to(log.next_lsn()).has_value());
    }
    auto reader = LogReader::open(scratch.db, kSeg);
    CHECK(reader.has_value());
    if (!reader) { cleanup(scratch); return; }
    // Starting at the second record yields exactly records 2..5.
    auto scanner = reader->scanner_from(4129);
    const std::uint64_t want[4] = {4129, 8258, 16384, 20513};
    for (std::uint64_t lsn : want) {
        auto item = scanner.next();
        CHECK(item && *item && (*item)->lsn == lsn);
    }
    auto end = scanner.next();
    CHECK(end && !*end);
    // Starting at a segment start works too, and starting at the
    // stream end is an immediate clean end.
    auto at_segment = reader->scanner_from(16384);
    auto first = at_segment.next();
    CHECK(first && *first && (*first)->lsn == 16384);
    auto at_end = reader->scanner_from(reader->stream_size());
    auto nothing = at_end.next();
    CHECK(nothing && !*nothing);
    // Reading past the stream end is a short read: Error::Io.
    std::vector<std::byte> buf(16);
    auto past = reader->read_at(reader->stream_size() - 8, buf);
    CHECK(!past && past.error().error == Error::Io);
    cleanup(scratch);
}

void truncation_unlinks_whole_segments() {
    auto scratch = make_scratch("truncate");
    LogManager log(scratch.db, kSeg, 0, /*buffer_capacity=*/4096);
    // Nine PageImage records: segments 1 and 2 hold three each
    // (with tail padding), segment 3 holds three and is current.
    for (int i = 0; i < 9; ++i) {
        CHECK(log.append(encode_log_record(page_image_record(2 + i, i)))
                  .has_value());
    }
    CHECK(log.next_lsn() == 45155);
    // Nothing is durable yet: truncation is clipped by the
    // flushed watermark and unlinks nothing.
    auto start = log.truncate_below(1'000'000);
    CHECK(start && *start == 0);
    CHECK(segment_exists(scratch, 1));
    CHECK(log.flush_up_to(log.next_lsn()).has_value());
    // A bound inside segment 2 unlinks only segment 1.
    start = log.truncate_below(20000);
    CHECK(start && *start == 16384);
    CHECK(log.log_start_lsn() == 16384);
    CHECK(!segment_exists(scratch, 1));
    CHECK(segment_exists(scratch, 2));
    CHECK(segment_exists(scratch, 3));
    // A bound below the log start is a no-op.
    start = log.truncate_below(100);
    CHECK(start && *start == 16384);
    // A bound past everything unlinks segment 2 as well, but
    // never the current segment (3), even though it is fully
    // flushed.
    start = log.truncate_below(1'000'000);
    CHECK(start && *start == 32768);
    CHECK(!segment_exists(scratch, 2));
    CHECK(segment_exists(scratch, 3));
    // The surviving stream still scans, from its new start.
    auto reader = LogReader::open(scratch.db, kSeg);
    CHECK(reader && reader->first_lsn() == 32768);
    if (reader) {
        auto scanner = reader->scanner_from(32768);
        for (std::uint64_t want : {32768ull, 36897ull, 41026ull}) {
            auto item = scanner.next();
            CHECK(item && *item && (*item)->lsn == want);
        }
        auto end_item = scanner.next();
        CHECK(end_item && !*end_item);
    }
    cleanup(scratch);
}

void oversized_record_rejected() {
    auto scratch = make_scratch("oversized");
    LogManager log(scratch.db, kSeg, 0, 4096);
    LogRecord big;
    big.type = LogRecordType::kFsmSnapshot;
    big.chunk_index = 0;
    big.chunk_count = 1;
    big.final_chunk = true;
    big.fsm_entries.assign(3000, FsmSnapshotEntry{1, 2, 3, 4});
    const auto bytes = encode_log_record(big);
    CHECK(bytes.size() > kSeg);
    // A record larger than a segment can never be placed; the
    // refusal is InvalidArgument and does not poison the log.
    auto refused = log.append(bytes);
    CHECK(!refused && refused.error().error == Error::InvalidArgument);
    CHECK(!log.sticky_error());
    LogRecord commit;
    commit.type = LogRecordType::kCommit;
    auto lsn = log.append(encode_log_record(commit));
    CHECK(lsn && *lsn == 0);
    cleanup(scratch);
}

void direct_write_large_record() {
    auto scratch = make_scratch("direct");
    // The buffer (1 KiB) is smaller than a PageImage record
    // (4129 bytes): the record bypasses the buffer in a direct
    // write, and a following small record buffers after it.
    LogManager log(scratch.db, 64 * 1024, 0, /*buffer_capacity=*/1024);
    const auto image = encode_log_record(page_image_record(5, 9));
    auto first = log.append(image);
    CHECK(first && *first == 0);
    LogRecord commit;
    commit.type = LogRecordType::kCommit;
    const auto commit_bytes = encode_log_record(commit);
    auto second = log.append(commit_bytes);
    CHECK(second && *second == image.size());
    CHECK(log.flush_up_to(log.next_lsn()).has_value());
    auto reader = LogReader::open(scratch.db, 64 * 1024);
    CHECK(reader.has_value());
    if (reader) {
        auto scanner = reader->scanner_from(0);
        auto item = scanner.next();
        CHECK(item && *item &&
              (*item)->decoded.record.type == LogRecordType::kPageImage);
        item = scanner.next();
        CHECK(item && *item &&
              (*item)->decoded.record.type == LogRecordType::kCommit);
    }
    cleanup(scratch);
}

void sticky_on_construction_failure() {
    // The segment's directory does not exist: construction
    // latches the failure as the sticky error and every operation
    // fails fast with it.
    const std::string db = "/tmp/jomodb-log-test-" +
                           std::to_string(static_cast<long>(::getpid())) +
                           "-nodir/db";
    LogManager log(db, kSeg, 0, 256);
    CHECK(log.sticky_error().has_value());
    LogRecord commit;
    commit.type = LogRecordType::kCommit;
    auto appended = log.append(encode_log_record(commit));
    CHECK(!appended && appended.error().error == Error::Io);
    auto flushed = log.flush_up_to(0);
    CHECK(!flushed && flushed.error().error == Error::Io);
}

void sticky_on_flush_failure() {
    auto scratch = make_scratch("full");
    LogManager log(scratch.db, kSeg, 0, /*buffer_capacity=*/128);
    LogRecord commit;
    commit.type = LogRecordType::kCommit;
    commit.tx_id = 1;
    const auto record = encode_log_record(commit);
    // The append is buffered: no write has happened yet.
    CHECK(log.append(record).has_value());
    // Cap the file size at 0 so the flush's write fails (EFBIG),
    // the RLIMIT_FSIZE injection the other suites use.
    struct rlimit saved {};
    CHECK(::getrlimit(RLIMIT_FSIZE, &saved) == 0);
    const auto old_handler = std::signal(SIGXFSZ, SIG_IGN);
    struct rlimit capped = saved;
    capped.rlim_cur = 0;
    CHECK(::setrlimit(RLIMIT_FSIZE, &capped) == 0);
    auto flushed = log.flush_up_to(log.next_lsn());
    CHECK(::setrlimit(RLIMIT_FSIZE, &saved) == 0);
    std::signal(SIGXFSZ, old_handler);
    CHECK(!flushed && flushed.error().error == Error::Io);
    CHECK(flushed.error().os_error ==
          std::error_code(EFBIG, std::generic_category()));
    // From now on everything fails fast with the same error.
    auto appended = log.append(record);
    CHECK(!appended && appended.error().error == Error::Io);
    auto flushed2 = log.flush_up_to(0);
    CHECK(!flushed2 && flushed2.error().error == Error::Io);
    CHECK(log.flushed_lsn() == 0);
    cleanup(scratch);
}

// The watermark invariant under concurrent appends, spills,
// claims and flushes — the racing pattern of the legacy suite,
// run against the segment manager: snapshots taken under one
// lock hold must always satisfy
//     log_start <= flushed <= written <= next
// and the final stream must scan back as exactly the appended
// records, contiguously.
void concurrency_watermark_invariant() {
    for (int round = 0; round < 20; ++round) {
        auto scratch = make_scratch("conc");
        LogManager log(scratch.db, 1024 * 1024, 0,
                       /*buffer_capacity=*/512);
        constexpr int kAppenders = 4;
        constexpr int kRecords = 800;
        std::atomic<bool> done{false};
        std::atomic<bool> ok{true};
        std::thread monitor([&] {
            while (!done.load()) {
                const auto wm = log.watermarks();
                if (!(wm.log_start <= wm.flushed &&
                      wm.flushed <= wm.written &&
                      wm.written <= wm.next)) {
                    ok.store(false);
                    return;
                }
                std::this_thread::yield();
            }
        });
        std::vector<std::thread> appenders;
        for (int t = 0; t < kAppenders; ++t) {
            appenders.emplace_back([&, t] {
                for (int i = 0; i < kRecords; ++i) {
                    LogRecord record;
                    record.type = LogRecordType::kUpdate;
                    record.tx_id = static_cast<TxId>(t + 1);
                    record.page_id = 2;
                    record.spans.push_back(
                        LogSpan{0, {}, bytes_of("value")});
                    if (!log.append(encode_log_record(record))) {
                        ok.store(false);
                        return;
                    }
                }
            });
        }
        std::thread flusher([&] {
            while (!done.load()) {
                if (!log.flush_up_to(log.next_lsn())) {
                    ok.store(false);
                    return;
                }
                std::this_thread::yield();
            }
        });
        for (auto& thread : appenders) thread.join();
        done.store(true);
        flusher.join();
        monitor.join();
        CHECK(ok.load());
        CHECK(log.flush_up_to(log.next_lsn()).has_value());
        // The whole stream scans back: exactly the appended
        // records, contiguous from 0 to next_lsn.
        auto reader = LogReader::open(scratch.db, 1024 * 1024);
        CHECK(reader.has_value());
        if (reader) {
            auto scanner = reader->scanner_from(0);
            std::uint64_t expect_lsn = 0;
            int count = 0;
            for (;;) {
                auto item = scanner.next();
                CHECK(item.has_value());
                if (!item || !*item) break;
                CHECK((*item)->lsn == expect_lsn);
                expect_lsn += (*item)->decoded.total_length;
                ++count;
            }
            CHECK(count == kAppenders * kRecords);
            CHECK(expect_lsn == log.next_lsn());
        }
        cleanup(scratch);
        if (failures) return;  // one failing round is enough
    }
}

}  // namespace

int main() {
    codec_round_trips();
    codec_rejects();
    manager_append_flush_scan();
    manager_reopen_resumes();
    rollover_and_padding();
    mid_stream_scan();
    truncation_unlinks_whole_segments();
    oversized_record_rejected();
    direct_write_large_record();
    sticky_on_construction_failure();
    sticky_on_flush_failure();
    concurrency_watermark_invariant();
    if (failures != 0) {
        std::fprintf(stderr, "log_test: %d failure(s)\n", failures);
        return 1;
    }
    std::printf("log_test: all checks passed\n");
    return 0;
}

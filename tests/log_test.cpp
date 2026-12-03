// Phase 3 unit tests: the WAL record codec (05 section 2) and the
// log manager's watermark discipline (05 section 4). Plain main()
// + checks, in the style of the other suites.

#include <algorithm>
#include <atomic>
#include <csignal>
#include <cstdio>
#include <cstring>
#include <string>
#include <thread>
#include <vector>

#include <fcntl.h>
#include <sys/resource.h>
#include <unistd.h>

#include "common/crc32c.hpp"
#include "storage/disk_manager.hpp"
#include "storage/file.hpp"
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

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-log-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    ::unlink(base.c_str());
    ::unlink((base + ".wal").c_str());
}

std::vector<std::byte> bytes_of(const std::string& s) {
    std::vector<std::byte> out(s.size());
    if (!s.empty()) {
        std::memcpy(out.data(), s.data(), s.size());
    }
    return out;
}

LogRecord update_record(TxId tx, Lsn prev, const std::string& key,
                        std::optional<std::string> before,
                        std::optional<std::string> after) {
    LogRecord record;
    record.type = LogRecordType::kUpdate;
    record.tx_id = tx;
    record.prev_lsn = prev;
    record.key = bytes_of(key);
    if (before) record.before = bytes_of(*before);
    if (after) record.after = bytes_of(*after);
    return record;
}

void check_round_trip(const LogRecord& record) {
    const auto encoded = encode_log_record(record);
    auto decoded = decode_log_record(encoded);
    CHECK(decoded.has_value());
    if (!decoded) return;
    CHECK(decoded.value().total_length == encoded.size());
    const LogRecord& back = decoded.value().record;
    CHECK(back.type == record.type);
    CHECK(back.tx_id == record.tx_id);
    CHECK(back.prev_lsn == record.prev_lsn);
    CHECK(back.key == record.key);
    CHECK(back.before == record.before);
    CHECK(back.after == record.after);
    // Decoding must also succeed when the span runs past the
    // record (the scanner steps by total_length).
    auto longer = encoded;
    longer.push_back(std::byte{0xAB});
    auto decoded2 = decode_log_record(longer);
    CHECK(decoded2.has_value());
    if (decoded2) CHECK(decoded2.value().total_length == encoded.size());
}

void record_codec() {
    // Commit / Abort: header + CRC only.
    LogRecord commit;
    commit.type = LogRecordType::kCommit;
    commit.tx_id = 7;
    commit.prev_lsn = 12345;
    check_round_trip(commit);
    CHECK(encode_log_record(commit).size() == kLogRecordMinSize);

    LogRecord abort;
    abort.type = LogRecordType::kAbort;
    abort.tx_id = 8;
    check_round_trip(abort);

    // All four before/after combinations.
    check_round_trip(update_record(3, 0, "k", std::nullopt, "v"));
    check_round_trip(update_record(3, 25, "k", "old", "v"));
    check_round_trip(update_record(3, 50, "k", "old", std::nullopt));
    check_round_trip(update_record(3, 75, "k", std::nullopt,
                                   std::nullopt));  // never produced at
    // runtime, but the codec round-trips it
    check_round_trip(update_record(3, 100, "k", "old", ""));  // empty value
    check_round_trip(update_record(3, 125, "k", "", "v"));    // empty before

    // Maximum sizes: 1024-byte key, 4025-byte images.
    const std::string big_key(kMaxKeySize, 'K');
    const std::string big_val(kAbsoluteMaxValueSize, 'V');
    auto big = update_record(9, 0, big_key, big_val, big_val);
    check_round_trip(big);
    CHECK(encode_log_record(big).size() ==
          21 + 2 + 1024 + 1 + 2 + 4025 + 1 + 2 + 4025 + 4);
}

void record_decode_rejects() {
    const auto encoded =
        encode_log_record(update_record(3, 0, "key", "old", "new"));

    // Truncated span.
    auto truncated = decode_log_record(
        std::span<const std::byte>(encoded.data(), encoded.size() - 1));
    CHECK(!truncated && truncated.error().error == Error::Corrupt);
    // Span shorter than a minimum record.
    auto tiny = decode_log_record(
        std::span<const std::byte>(encoded.data(), 10));
    CHECK(!tiny && tiny.error().error == Error::Corrupt);
    // Corrupted payload byte -> CRC mismatch.
    auto flipped = encoded;
    flipped[10] = flipped[10] ^ std::byte{0xFF};
    auto bad_crc = decode_log_record(flipped);
    CHECK(!bad_crc && bad_crc.error().error == Error::Corrupt);
    // Length field smaller than the minimum record.
    auto short_len = encoded;
    short_len[0] = std::byte{20};
    short_len[1] = std::byte{0};
    short_len[2] = std::byte{0};
    short_len[3] = std::byte{0};
    auto bad_len = decode_log_record(short_len);
    CHECK(!bad_len && bad_len.error().error == Error::Corrupt);
    // Unknown type byte, with a repaired CRC so only the type
    // check can reject it.
    auto bad_type = encoded;
    bad_type[4] = std::byte{9};
    const std::uint32_t crc =
        crc32c(std::span<const std::byte>(bad_type.data(),
                                          bad_type.size() - 4));
    bad_type[bad_type.size() - 4] = static_cast<std::byte>(crc & 0xFF);
    bad_type[bad_type.size() - 3] =
        static_cast<std::byte>((crc >> 8) & 0xFF);
    bad_type[bad_type.size() - 2] =
        static_cast<std::byte>((crc >> 16) & 0xFF);
    bad_type[bad_type.size() - 1] =
        static_cast<std::byte>((crc >> 24) & 0xFF);
    auto bad_type_result = decode_log_record(bad_type);
    CHECK(!bad_type_result && bad_type_result.error().error == Error::Corrupt);
}

// A DiskManager over two fresh scratch files.
struct ScratchDisk {
    std::string base;
    DiskManager disk;
};

ScratchDisk make_disk(const char* name) {
    const std::string base = scratch_path(name);
    cleanup(base);
    auto db = File::open(base, O_RDWR | O_CREAT);
    auto wal = File::open(base + ".wal", O_RDWR | O_CREAT);
    CHECK(db.has_value() && wal.has_value());
    return ScratchDisk{base, DiskManager(std::move(db).value(),
                                         std::move(wal).value(), 0)};
}

std::vector<std::byte> read_wal_bytes(const std::string& base,
                                      std::uint64_t size) {
    auto wal = File::open(base + ".wal", O_RDONLY);
    CHECK(wal.has_value());
    std::vector<std::byte> bytes(size);
    if (wal && size > 0) {
        CHECK(wal.value().read_at(0, bytes).has_value());
    }
    return bytes;
}

std::uint64_t wal_file_size(const std::string& base) {
    auto wal = File::open(base + ".wal", O_RDONLY);
    CHECK(wal.has_value());
    if (!wal) return 0;
    auto size = wal.value().size();
    CHECK(size.has_value());
    return size ? size.value() : 0;
}

void watermark_basics() {
    auto scratch = make_disk("basic");
    LogManager log(scratch.disk, 0);
    const auto r1 = encode_log_record(update_record(1, 0, "a", std::nullopt, "1"));
    const auto r2 = encode_log_record(update_record(1, 0, "b", std::nullopt, "2"));
    const auto r3 = encode_log_record(update_record(1, 0, "c", std::nullopt, "3"));

    auto a1 = log.append(r1);
    CHECK(a1.has_value() && a1.value() == 0);
    auto a2 = log.append(r2);
    CHECK(a2.has_value() && a2.value() == r1.size());
    // Appends alone never write or sync: everything is buffered.
    CHECK(log.next_lsn() == r1.size() + r2.size());
    CHECK(log.written_lsn() == 0);
    CHECK(log.flushed_lsn() == 0);
    CHECK(wal_file_size(scratch.base) == 0);

    // Flush to the end of r1 only.
    CHECK(log.flush_up_to(r1.size()).has_value());
    CHECK(log.flushed_lsn() == r1.size());
    CHECK(log.written_lsn() == r1.size());
    CHECK(read_wal_bytes(scratch.base, r1.size()) == r1);
    CHECK(wal_file_size(scratch.base) == r1.size());

    // A flush target past the end of the log is capped at
    // next_lsn: it makes durable what exists, nothing more.
    CHECK(log.flush_up_to(1'000'000).has_value());
    CHECK(log.flushed_lsn() == r1.size() + r2.size());
    CHECK(log.written_lsn() == r1.size() + r2.size());

    // Appending after a flush dropped the flushed prefix: the LSN
    // sequence continues seamlessly.
    auto a3 = log.append(r3);
    CHECK(a3.has_value() && a3.value() == r1.size() + r2.size());
    CHECK(log.flush_up_to(log.next_lsn()).has_value());
    auto all = r1;
    all.insert(all.end(), r2.begin(), r2.end());
    all.insert(all.end(), r3.begin(), r3.end());
    CHECK(read_wal_bytes(scratch.base, all.size()) == all);
    cleanup(scratch.base);
}

// The central invariant, exercised over a mixed sequence of
// appends (with a small buffer, so spills/claims happen) and
// flushes: flushed <= written <= next at all times, and the file
// always holds exactly the first written_lsn bytes of the appended
// record stream — a flush never exposes unwritten bytes.
void watermark_invariant_under_spills() {
    auto scratch = make_disk("spills");
    LogManager log(scratch.disk, 0, /*buffer_capacity=*/160);
    std::vector<std::byte> stream;  // every appended record, in order
    std::vector<Lsn> record_ends;   // end offset of each record
    std::uint64_t rng = 0x123456789abcdef0ull;
    auto next_rand = [&rng] {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        return rng;
    };
    for (int i = 0; i < 200; ++i) {
        const std::string key = "key" + std::to_string(i % 17);
        const std::string val(next_rand() % 40, 'x');
        const auto record = encode_log_record(
            update_record(1, 0, key, std::nullopt, val));
        auto appended = log.append(record);
        CHECK(appended.has_value());
        if (appended) {
            CHECK(appended.value() ==
                  stream.size());  // LSN = stream offset
            stream.insert(stream.end(), record.begin(), record.end());
            record_ends.push_back(stream.size());
        }
        if (i % 3 == 0) {
            // Real callers (commit, the WAL rule, shutdown) always
            // pass record end offsets; flush to a random one.
            const Lsn target =
                record_ends[next_rand() % record_ends.size()];
            CHECK(log.flush_up_to(target).has_value());
        }
        CHECK(log.flushed_lsn() <= log.written_lsn());
        CHECK(log.written_lsn() <= log.next_lsn());
        CHECK(log.next_lsn() == stream.size());
        // The file content is exactly the written prefix.
        CHECK(wal_file_size(scratch.base) == log.written_lsn());
        const auto on_disk =
            read_wal_bytes(scratch.base, log.written_lsn());
        CHECK(on_disk.size() == log.written_lsn());
        CHECK(std::equal(on_disk.begin(), on_disk.end(),
                         stream.begin()));
        // And the durable prefix decodes as whole records.
        std::uint64_t offset = 0;
        while (offset < log.flushed_lsn()) {
            auto decoded = decode_log_record(std::span<const std::byte>(
                stream.data() + offset, stream.size() - offset));
            CHECK(decoded.has_value());
            if (!decoded) break;
            offset += decoded.value().total_length;
        }
        CHECK(offset == log.flushed_lsn());
    }
    CHECK(log.flush_up_to(log.next_lsn()).has_value());
    CHECK(log.flushed_lsn() == stream.size());
    cleanup(scratch.base);
}

// A record larger than the whole buffer is written directly at its
// reserved offset; if the buffer is non-empty it is claimed first.
void oversized_direct_write() {
    auto scratch = make_disk("direct");
    LogManager log(scratch.disk, 0, /*buffer_capacity=*/64);
    const auto small =
        encode_log_record(update_record(1, 0, "a", std::nullopt, "1"));
    CHECK(small.size() <= 64);
    const auto big = encode_log_record(update_record(
        1, 0, "big", std::nullopt, std::string(200, 'B')));
    CHECK(big.size() > 64);

    auto a1 = log.append(small);  // buffered
    CHECK(a1.has_value() && a1.value() == 0);
    CHECK(log.written_lsn() == 0);
    // The oversized append claims the buffered record, then writes
    // directly at its reserved offset.
    auto a2 = log.append(big);
    CHECK(a2.has_value() && a2.value() == small.size());
    CHECK(log.written_lsn() == small.size() + big.size());
    CHECK(log.next_lsn() == small.size() + big.size());
    auto expected = small;
    expected.insert(expected.end(), big.begin(), big.end());
    CHECK(read_wal_bytes(scratch.base, expected.size()) == expected);
    // A following small record buffers after the direct write, and
    // a flush makes the whole stream durable.
    auto a3 = log.append(small);
    CHECK(a3.has_value() && a3.value() == expected.size());
    CHECK(log.flush_up_to(log.next_lsn()).has_value());
    CHECK(log.flushed_lsn() == log.next_lsn());
    expected.insert(expected.end(), small.begin(), small.end());
    CHECK(read_wal_bytes(scratch.base, expected.size()) == expected);
    cleanup(scratch.base);
}

// A write failure sets the sticky error: the failing call and
// every later append/flush fail fast with Error::Io. The failure
// is injected with /dev/full on Linux (refuses every write with
// ENOSPC); macOS has no /dev/full, so there the WAL is a real
// file and the failure is injected with RLIMIT_FSIZE capped at
// the file's current size (the tx/shutdown test technique), and
// the write fails with EFBIG.
void sticky_error_on_write_failure() {
    const std::string base = scratch_path("full");
    cleanup(base);
    auto db = File::open(base, O_RDWR | O_CREAT);
#if defined(__APPLE__)
    auto wal = File::open(base + ".wal", O_RDWR | O_CREAT);
#else
    auto wal = File::open("/dev/full", O_RDWR);
#endif
    CHECK(db.has_value() && wal.has_value());
    if (!db || !wal) return;
    DiskManager disk(std::move(db).value(), std::move(wal).value(), 0);
    LogManager log(disk, 0, /*buffer_capacity=*/128);
    const auto record =
        encode_log_record(update_record(1, 0, "a", std::nullopt, "1"));
    // Buffered appends succeed: no write has happened yet.
    CHECK(log.append(record).has_value());
    // The flush must write -> fails -> sticky.
#if defined(__APPLE__)
    struct rlimit saved {};
    CHECK(::getrlimit(RLIMIT_FSIZE, &saved) == 0);
    const auto old_handler = std::signal(SIGXFSZ, SIG_IGN);
    struct rlimit capped = saved;
    capped.rlim_cur = 0;  // the WAL file is empty: any write fails
    CHECK(::setrlimit(RLIMIT_FSIZE, &capped) == 0);
    auto flushed = log.flush_up_to(log.next_lsn());
    CHECK(::setrlimit(RLIMIT_FSIZE, &saved) == 0);
    std::signal(SIGXFSZ, old_handler);
    const std::error_code expected_code(EFBIG, std::generic_category());
#else
    auto flushed = log.flush_up_to(log.next_lsn());
    const std::error_code expected_code(ENOSPC, std::generic_category());
#endif
    CHECK(!flushed && flushed.error().error == Error::Io);
    CHECK(flushed.error().os_error == expected_code);
    // From now on everything fails fast with the same error.
    auto appended = log.append(record);
    CHECK(!appended && appended.error().error == Error::Io);
    auto flushed2 = log.flush_up_to(0);
    CHECK(!flushed2 && flushed2.error().error == Error::Io);
    CHECK(log.flushed_lsn() == 0);
    cleanup(base);
}

// Regression test for the watermark regression caught by the
// Phase 4 log_concurrency monitor (flushed_lsn observed above
// written_lsn in roughly 1 of 40 loaded runs). The interleaving:
// a flush takes the copy branch and writes the buffered bytes
// itself; an appender then claims the SAME bytes in a spill claim
// (flush writes are outside the claim discipline) and its write
// completes only after a second flush has already advanced
// written_lsn — via its own copy of the range — past the claim's
// end and raised flushed_lsn to match. The claim completion used
// to assign written_lsn_ = claim_end unconditionally, moving it
// backwards below flushed_lsn_. written_lsn_ is now advanced with
// a max at every site. The exact interleaving needs a flush write
// to overlap a claim write with the claim landing last, which has
// no deterministic timing seam, so this test runs the racing
// pattern for many rounds and asserts the invariant from
// consistent snapshots throughout; the pre-fix code fails it
// within a handful of rounds under load.
void watermark_claim_flush_overlap() {
    for (int round = 0; round < 100; ++round) {
        auto scratch = make_disk("overlap");
        LogManager log(scratch.disk, 0, /*buffer_capacity=*/512);
        constexpr int kAppenders = 4;
        constexpr int kRecords = 800;
        std::atomic<bool> done{false};
        std::atomic<bool> ok{true};
        std::thread monitor([&] {
            while (!done.load()) {
                const auto wm = log.watermarks();
                if (!(wm.flushed <= wm.written &&
                      wm.written <= wm.next)) {
                    std::fprintf(stderr,
                                 "overlap round %d: flushed=%llu "
                                 "written=%llu next=%llu\n",
                                 round,
                                 static_cast<unsigned long long>(
                                     wm.flushed),
                                 static_cast<unsigned long long>(
                                     wm.written),
                                 static_cast<unsigned long long>(
                                     wm.next));
                    ok.store(false);
                    return;
                }
                std::this_thread::yield();
            }
        });
        std::vector<std::thread> flushers;
        for (int i = 0; i < 2; ++i) {
            flushers.emplace_back([&] {
                while (!done.load()) {
                    if (!log.flush_up_to(log.next_lsn())) {
                        ok.store(false);
                        return;
                    }
                    std::this_thread::yield();
                }
            });
        }
        std::vector<std::thread> appenders;
        for (int t = 0; t < kAppenders; ++t) {
            appenders.emplace_back([&, t] {
                for (int seq = 0; seq < kRecords; ++seq) {
                    const std::size_t size =
                        (t == 0 && seq % 50 == 49) ? 1500 : 64;
                    std::vector<std::byte> rec(size, std::byte{0x5A});
                    if (!log.append(rec)) {
                        ok.store(false);
                        return;
                    }
                }
            });
        }
        for (auto& th : appenders) th.join();
        done.store(true);
        for (auto& th : flushers) th.join();
        monitor.join();
        CHECK(ok.load());
        CHECK(!log.sticky_error().has_value());
        const Lsn total = log.next_lsn();
        CHECK(log.flush_up_to(total).has_value());
        const auto wm = log.watermarks();
        CHECK(wm.flushed == total && wm.written == total &&
              wm.next == total);
        cleanup(scratch.base);
        if (!ok.load()) break;  // one failing round is enough
    }
}

}  // namespace

int main() {
    record_codec();
    record_decode_rejects();
    watermark_basics();
    watermark_invariant_under_spills();
    oversized_direct_write();
    sticky_error_on_write_failure();
    watermark_claim_flush_overlap();
    if (failures == 0) {
        std::printf("log_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "log_test: %d failure(s)\n", failures);
    return 1;
}

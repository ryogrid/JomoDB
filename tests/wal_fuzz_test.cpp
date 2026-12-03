// Phase 6 tests: WAL scanner fuzzing (09 Phase 6). Hand-rolled —
// random truncation/corruption in a test loop, std only, no
// fuzzing framework. Two levels:
//
//   Part A fuzzes analyze_wal (the recovery scanner) directly
//   over synthetic WAL byte streams: random transaction scripts
//   encoded with the real codec, then damaged by truncation,
//   byte flips, zeroed spans, and garbage tails. The scanner must
//   stop cleanly at the first invalid record: its valid_log_end,
//   committed/loser sets, and max tx id must match an independent
//   walk over the damaged bytes (decode_log_record is the codec
//   under test elsewhere; the walk re-implements only the
//   scanner's stepping/bounds logic of 05 section 5). For
//   truncation damage the walked prefix is additionally checked
//   against the construction — the records whose bytes survive
//   whole — so the walk itself is anchored.
//
//   Part B fuzzes recovery end to end through Db::open: a real
//   baseline database is closed, extra transactions are appended
//   to its WAL by hand (their pages never reach the DB file),
//   and the appended region — the torn tail — is truncated or
//   corrupted. The reopened database must contain exactly the
//   state the valid prefix implies (redo of committed
//   after-images, per-key undo for loser-only keys), and must
//   keep working: a new commit lands on top of the overwritten
//   tail and survives another reopen. Damage is confined to the
//   appended region because the baseline pages in the DB file
//   were written under the WAL rule against the baseline prefix;
//   tearing that prefix away would model media corruption of
//   already-synced log, not a torn tail.

#include <cstdio>
#include <cstring>
#include <map>
#include <optional>
#include <random>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

#include "storage/file.hpp"
#include "jomodb/jomodb.hpp"
#include "wal/log_record.hpp"
#include "recovery/recovery.hpp"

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
    return "/tmp/jomodb-walfuzz-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    ::unlink(base.c_str());
    ::unlink((base + ".wal").c_str());
}

std::vector<std::byte> bytes_of(std::string_view s) {
    const auto chars = std::as_bytes(
        std::span<const char>(s.data(), s.size()));
    return {chars.begin(), chars.end()};
}

std::string string_of(const std::vector<std::byte>& v) {
    return {reinterpret_cast<const char*>(v.data()), v.size()};
}

// ----------------------------------------------------------------
// Script builder: a random sequence of transactions, encoded with
// the real codec, with Checkpoint records interleaved between
// transactions (as Db::shutdown writes them). Before-images are
// what a sequential runtime execution would have logged: the
// committed state plus the transaction's own earlier writes.
// ----------------------------------------------------------------

struct Script {
    std::vector<LogRecord> records;      // in log order
    std::vector<std::size_t> ends;       // end offset of each record
    std::vector<std::byte> bytes;        // concatenated encodings
    // Committed state after the whole script (before-images and
    // undo expectations derive from the walk, not from this).
    std::map<std::string, std::string> committed_model;
};

Script build_script(std::mt19937_64& rng, int tx_count,
                    const std::vector<std::string>& key_pool,
                    std::map<std::string, std::string> committed,
                    TxId first_tx_id, int value_counter_base,
                    bool insert_checkpoints = true) {
    Script script;
    script.committed_model = committed;
    TxId next_tx = first_tx_id;
    int value_counter = value_counter_base;
    std::size_t offset = 0;
    for (int t = 0; t < tx_count; ++t) {
        const TxId tx = next_tx;
        next_tx += 1 + rng() % 3;
        // The transaction's visible state: committed + own writes.
        std::map<std::string, std::optional<std::string>> visible;
        for (const auto& [k, v] : script.committed_model) {
            visible[k] = v;
        }
        std::map<std::string, std::optional<std::string>> overlay;
        Lsn prev_lsn = 0;
        auto append = [&](LogRecord rec) {
            rec.tx_id = tx;
            rec.prev_lsn = prev_lsn;
            const auto encoded = encode_log_record(rec);
            prev_lsn = offset + encoded.size();
            offset += encoded.size();
            script.bytes.insert(script.bytes.end(), encoded.begin(),
                                encoded.end());
            script.ends.push_back(offset);
            script.records.push_back(std::move(rec));
        };
        const int updates = static_cast<int>(rng() % 4);  // 0..3
        for (int u = 0; u < updates; ++u) {
            const std::string& key =
                key_pool[rng() % key_pool.size()];
            LogRecord rec;
            rec.type = LogRecordType::kUpdate;
            rec.key = bytes_of(key);
            const auto seen = visible.find(key);
            if (seen != visible.end() && seen->second) {
                rec.before = bytes_of(*seen->second);
            }
            if (rng() % 4 == 0) {
                rec.after = std::nullopt;  // delete
                visible[key] = std::nullopt;
                overlay[key] = std::nullopt;
            } else {
                std::string value = "v" +
                    std::to_string(value_counter++) + "-" +
                    std::string(rng() % 24, 'x');
                if (rng() % 16 == 0) value.clear();  // empty value
                rec.after = bytes_of(value);
                visible[key] = value;
                overlay[key] = value;
            }
            append(std::move(rec));
        }
        const unsigned ending = static_cast<unsigned>(rng() % 100);
        if (ending < 55) {
            LogRecord rec;
            rec.type = LogRecordType::kCommit;
            append(std::move(rec));
            for (const auto& [k, v] : overlay) {
                if (v) {
                    script.committed_model[k] = *v;
                } else {
                    script.committed_model.erase(k);
                }
            }
        } else if (ending < 70) {
            LogRecord rec;
            rec.type = LogRecordType::kAbort;
            append(std::move(rec));
        }
        // Otherwise the transaction is a silent loser: no ending
        // record at all.

        // With probability 1/3, a Checkpoint record between
        // transactions, as Db::shutdown writes (05 section 2):
        // no transaction and no chain (tx id and prev LSN are
        // 0), its payload its own LSN (start offset) within this
        // stream.
        // The per-transaction append lambda above would stamp
        // the current transaction's ID and chain head, so the
        // record is appended manually here. Analysis, the codec
        // fuzz, and the recovered-state model must all step over
        // it without bookkeeping.
        // Suppressed for the Part B recovery rounds
        // (insert_checkpoints == false): a Checkpoint record
        // certifies that the DB file was synced through its LSN
        // (05 section 2), and recovery now starts its replay at
        // the last one (D18) — but a round's DB file is the
        // frozen baseline, which no mid-script shutdown ever
        // synced, so a script checkpoint there would be a false
        // certificate no real execution can produce. The rounds
        // still exercise checkpoint-start replay at the one
        // checkpoint a real WAL can hold against that file: the
        // baseline's own, written by make_baseline's shutdown.
        if (insert_checkpoints && rng() % 3 == 0) {
            LogRecord rec;
            rec.type = LogRecordType::kCheckpoint;
            rec.checkpoint_lsn = offset;
            const auto encoded = encode_log_record(rec);
            offset += encoded.size();
            script.bytes.insert(script.bytes.end(), encoded.begin(),
                                encoded.end());
            script.ends.push_back(offset);
            script.records.push_back(std::move(rec));
        }
    }
    return script;
}

// ----------------------------------------------------------------
// The independent walk: the scanner's stepping rules of 05
// section 5 re-implemented over a byte span. Everything the fuzz
// expects — the valid prefix, the committed/loser sets, and (in
// Part B) the recovered state — is derived from the walked
// records, so even a freak decode of damaged bytes yields the
// correct expectation by construction.
// ----------------------------------------------------------------

struct Walk {
    std::vector<DecodedRecord> records;
    std::uint64_t valid_end = 0;
};

Walk walk_wal(std::span<const std::byte> bytes) {
    Walk walk;
    std::uint64_t offset = 0;
    for (;;) {
        if (offset + kLogRecordMinSize > bytes.size()) break;
        const std::uint32_t total =
            std::to_integer<std::uint32_t>(bytes[offset]) |
            (std::to_integer<std::uint32_t>(bytes[offset + 1]) << 8) |
            (std::to_integer<std::uint32_t>(bytes[offset + 2]) << 16) |
            (std::to_integer<std::uint32_t>(bytes[offset + 3]) << 24);
        if (total < kLogRecordMinSize || offset + total > bytes.size()) {
            break;
        }
        auto decoded = decode_log_record(bytes.subspan(offset, total));
        if (!decoded) break;
        offset += decoded.value().total_length;
        walk.records.push_back(std::move(decoded).value());
    }
    walk.valid_end = offset;
    return walk;
}

// ----------------------------------------------------------------
// Damage. `region_lo` confines flips/zeroing to a byte region
// (Part B's appended tail); truncation and garbage apply to the
// whole stream. Returns the truncation length when one was
// applied (before any garbage append), for the construction
// cross-check.
// ----------------------------------------------------------------

std::optional<std::size_t> apply_damage(
    std::vector<std::byte>& bytes, std::mt19937_64& rng, int mode,
    std::size_t region_lo) {
    const std::size_t size = bytes.size();
    switch (mode) {
        case 0:  // truncate at a random offset
            if (size > region_lo) {
                const std::size_t cut =
                    region_lo + rng() % (size - region_lo + 1);
                bytes.resize(cut);
                return cut;
            }
            return std::nullopt;
        case 1: {  // flip 1..6 bytes inside the region
            const int flips = 1 + static_cast<int>(rng() % 6);
            for (int i = 0; i < flips && size > region_lo; ++i) {
                const std::size_t at =
                    region_lo + rng() % (size - region_lo);
                bytes[at] = bytes[at] ^ static_cast<std::byte>(
                    1 + rng() % 255);
            }
            return std::nullopt;
        }
        case 2: {  // zero a random span inside the region
            if (size > region_lo) {
                const std::size_t at =
                    region_lo + rng() % (size - region_lo);
                const std::size_t len =
                    std::min<std::size_t>(1 + rng() % 32, size - at);
                std::memset(bytes.data() + at, 0, len);
            }
            return std::nullopt;
        }
        case 3: {  // append a garbage tail
            const int n = 1 + static_cast<int>(rng() % 64);
            for (int i = 0; i < n; ++i) {
                bytes.push_back(static_cast<std::byte>(rng() % 256));
            }
            return std::nullopt;
        }
        case 4: {  // truncate, then garbage over the torn end
            std::optional<std::size_t> cut;
            if (size > region_lo) {
                const std::size_t c =
                    region_lo + rng() % (size - region_lo + 1);
                bytes.resize(c);
                cut = c;
            }
            const int n = 1 + static_cast<int>(rng() % 32);
            for (int i = 0; i < n; ++i) {
                bytes.push_back(static_cast<std::byte>(rng() % 256));
            }
            return cut;
        }
        default:  // flip bytes anywhere, header fields included
            return apply_damage(bytes, rng, 1, 0);
    }
}

void write_whole_file(const std::string& path,
                      std::span<const std::byte> bytes) {
    auto file = File::open(path, O_RDWR | O_CREAT | O_TRUNC);
    CHECK(file.has_value());
    if (!file) return;
    if (!bytes.empty()) {
        CHECK(file.value().write_at(0, bytes).has_value());
    }
    file.value().close();
}

std::vector<std::byte> read_whole_file(const std::string& path) {
    auto file = File::open(path, O_RDONLY);
    CHECK(file.has_value());
    if (!file) return {};
    auto size = file.value().size();
    CHECK(size.has_value());
    std::vector<std::byte> bytes(size ? size.value() : 0);
    if (!bytes.empty()) {
        CHECK(file.value().read_at(0, bytes).has_value());
    }
    file.value().close();
    return bytes;
}

// ----------------------------------------------------------------
// Part A: analyze_wal over synthetic streams.
// ----------------------------------------------------------------

void check_analysis(const std::string& wal_path,
                    const std::vector<std::byte>& damaged,
                    const Script& script,
                    const std::optional<std::size_t>& truncated_to) {
    write_whole_file(wal_path, damaged);
    auto file = File::open(wal_path, O_RDONLY);
    CHECK(file.has_value());
    if (!file) return;
    auto size = file.value().size();
    CHECK(size.has_value());
    auto analysis = analyze_wal(file.value(), size ? size.value() : 0);
    CHECK(analysis.has_value());
    if (!analysis) return;

    const Walk walk = walk_wal(damaged);
    CHECK(analysis.value().valid_log_end == walk.valid_end);
    // The valid end is a record boundary of the original stream
    // (or the point where appended garbage began).
    bool on_boundary = walk.valid_end == 0;
    for (const std::size_t end : script.ends) {
        if (end == walk.valid_end) on_boundary = true;
    }
    CHECK(on_boundary);

    std::unordered_set<TxId> committed;
    std::unordered_set<TxId> has_update;
    TxId max_tx = 0;
    for (const auto& decoded : walk.records) {
        const LogRecord& rec = decoded.record;
        max_tx = std::max(max_tx, rec.tx_id);
        if (rec.type == LogRecordType::kCommit) {
            committed.insert(rec.tx_id);
        } else if (rec.type == LogRecordType::kUpdate) {
            has_update.insert(rec.tx_id);
        }
    }
    std::unordered_set<TxId> losers;
    for (const TxId tx : has_update) {
        if (!committed.count(tx)) losers.insert(tx);
    }
    CHECK(analysis.value().committed == committed);
    CHECK(analysis.value().losers == losers);
    CHECK(analysis.value().max_tx_id == max_tx);

    // Construction cross-check for truncation: the walked prefix
    // is exactly the records that survive whole.
    if (truncated_to) {
        std::size_t whole = 0;
        for (const std::size_t end : script.ends) {
            if (end <= *truncated_to) ++whole;
        }
        CHECK(walk.records.size() == whole);
    }

    // Deterministic: a second scan of the same file agrees.
    auto again = analyze_wal(file.value(), size ? size.value() : 0);
    CHECK(again.has_value());
    if (again) {
        CHECK(again.value().valid_log_end ==
              analysis.value().valid_log_end);
        CHECK(again.value().committed == analysis.value().committed);
        CHECK(again.value().losers == analysis.value().losers);
    }
    file.value().close();
}

void scanner_fuzz() {
    const std::string wal_path = scratch_path("scan") + ".wal";
    const std::vector<std::string> keys = {"aa", "ab", "b", "c",
                                           "dd", "e", "fg", "h"};
    for (std::uint64_t seed = 1; seed <= 400; ++seed) {
        std::mt19937_64 rng(seed * 0x9E3779B97F4A7C15ull + 11);
        Script script = build_script(
            rng, 1 + static_cast<int>(rng() % 8), keys, {}, 1, 0);
        std::vector<std::byte> damaged = script.bytes;
        const int mode = static_cast<int>(seed % 6);
        // Damage confined to the stream from some record boundary
        // onward in half the runs, anywhere in the rest.
        std::size_t region_lo = 0;
        if (!script.ends.empty() && seed % 2 == 0) {
            region_lo = script.ends[rng() % script.ends.size()];
        }
        auto cut = apply_damage(damaged, rng, mode, region_lo);
        check_analysis(wal_path, damaged, script, cut);
        if (failures > 20) return;  // fail fast, keep output sane
    }
    ::unlink(wal_path.c_str());
}

// ----------------------------------------------------------------
// Part C: decode_log_record over mutated records — never crashes
// (the sanitizer pass is the real check), and any record it
// accepts re-encodes to exactly the bytes it consumed
// (canonical form).
// ----------------------------------------------------------------

void decode_fuzz() {
    std::mt19937_64 rng(0xDEC0DE);
    const std::vector<std::string> keys = {"a", "key", "zz"};
    for (int iter = 0; iter < 3000; ++iter) {
        Script script = build_script(rng, 1, keys, {}, 7, iter);
        if (script.bytes.empty()) continue;
        std::vector<std::byte> bytes = script.bytes;
        // Mutate 0..4 bytes anywhere.
        const int mutations = static_cast<int>(rng() % 5);
        for (int i = 0; i < mutations; ++i) {
            bytes[rng() % bytes.size()] ^= static_cast<std::byte>(
                1 + rng() % 255);
        }
        auto decoded = decode_log_record(bytes);
        if (decoded) {
            const auto reencoded =
                encode_log_record(decoded.value().record);
            CHECK(reencoded.size() == decoded.value().total_length);
            CHECK(std::memcmp(reencoded.data(), bytes.data(),
                              reencoded.size()) == 0);
        }
    }
}

// ----------------------------------------------------------------
// Part B: recovery through Db::open over a fuzzed tail.
// ----------------------------------------------------------------

void commit_kv(Db& db, const std::string& key, const std::string& val) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    CHECK(tx.value().put(key, std::as_bytes(
        std::span<const char>(val.data(), val.size()))).has_value());
    CHECK(tx.value().commit().has_value());
}

std::map<std::string, std::string> scan_all(Db& db) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    std::map<std::string, std::string> out;
    if (!tx) return out;
    auto entries = tx.value().scan_range("", "");
    CHECK(entries.has_value());
    if (entries) {
        for (const auto& e : entries.value()) {
            out[e.key] = string_of(e.value);
        }
    }
    CHECK(tx.value().commit().has_value());
    return out;
}

// The state the valid prefix of `damaged` implies, by the
// recovery semantics of 05 section 5: redo committed
// after-images in log order (absolute images, so starting from
// empty reproduces the baseline too), then per-key undo for
// keys no committed transaction wrote.
std::map<std::string, std::string> expected_state(
    const std::vector<std::byte>& damaged) {
    const Walk walk = walk_wal(damaged);
    std::unordered_set<TxId> committed;
    for (const auto& decoded : walk.records) {
        if (decoded.record.type == LogRecordType::kCommit) {
            committed.insert(decoded.record.tx_id);
        }
    }
    std::map<std::string, std::string> state;
    std::unordered_set<std::string> committed_keys;
    std::map<std::string,
             std::optional<std::vector<std::byte>>> loser_first_before;
    for (const auto& decoded : walk.records) {
        const LogRecord& rec = decoded.record;
        if (rec.type != LogRecordType::kUpdate) continue;
        const std::string key = string_of(rec.key);
        if (committed.count(rec.tx_id)) {
            committed_keys.insert(key);
            if (rec.after) {
                state[key] = string_of(*rec.after);
            } else {
                state.erase(key);
            }
        } else if (!loser_first_before.count(key)) {
            loser_first_before[key] = rec.before;
        }
    }
    for (const auto& [key, before] : loser_first_before) {
        if (committed_keys.count(key)) continue;
        if (before) {
            state[key] = string_of(*before);
        } else {
            state.erase(key);
        }
    }
    return state;
}

struct Baseline {
    std::string base;
    std::map<std::string, std::string> model;
    std::vector<std::byte> db_bytes;
    std::vector<std::byte> wal_bytes;
};

Baseline make_baseline(const char* name,
                       const std::vector<std::string>& keys) {
    Baseline baseline;
    baseline.base = scratch_path(name);
    cleanup(baseline.base);
    auto db = Db::open(baseline.base);
    CHECK(db.has_value());
    if (!db) return baseline;
    // Three committed transactions over the key pool.
    for (int t = 0; t < 3; ++t) {
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        if (!tx) return baseline;
        for (std::size_t i = t; i < keys.size(); i += 3) {
            const std::string value =
                "base-" + keys[i] + "-" + std::to_string(t);
            CHECK(tx.value().put(keys[i], std::as_bytes(std::span<
                const char>(value.data(), value.size()))).has_value());
            baseline.model[keys[i]] = value;
        }
        CHECK(tx.value().commit().has_value());
    }
    CHECK(db.value().shutdown().has_value());
    baseline.db_bytes = read_whole_file(baseline.base);
    baseline.wal_bytes = read_whole_file(baseline.base + ".wal");
    return baseline;
}

// Resets both files to the pristine baseline and installs
// `damaged_wal` as the WAL, so every round starts from the same
// on-disk state regardless of what earlier rounds wrote.
void reset_files(const Baseline& baseline,
                 const std::vector<std::byte>& damaged_wal) {
    write_whole_file(baseline.base, baseline.db_bytes);
    write_whole_file(baseline.base + ".wal", damaged_wal);
}

// One damaged-recovery round: append `script` to the baseline
// WAL, damage the appended region per `mode`, reopen, and check
// the recovered state plus continued operation.
void recovery_round(const Baseline& baseline, const Script& script,
                    std::mt19937_64& rng, int mode,
                    const char* tag) {
    std::vector<std::byte> damaged = baseline.wal_bytes;
    damaged.insert(damaged.end(), script.bytes.begin(),
                   script.bytes.end());
    const std::size_t region_lo = baseline.wal_bytes.size();
    apply_damage(damaged, rng, mode, region_lo);
    reset_files(baseline, damaged);

    const auto expected = expected_state(damaged);
    auto db = Db::open(baseline.base);
    CHECK(db.has_value());
    if (!db) {
        std::fprintf(stderr, "round %s: open failed\n", tag);
        return;
    }
    CHECK(scan_all(db.value()) == expected);
    // The database keeps working on top of the overwritten tail.
    auto with_post = expected;
    const std::string post_key = std::string("post-") + tag;
    commit_kv(db.value(), post_key, "after");
    with_post[post_key] = "after";
    CHECK(db.value().shutdown().has_value());
    auto db2 = Db::open(baseline.base);
    CHECK(db2.has_value());
    if (db2) {
        CHECK(scan_all(db2.value()) == with_post);
        CHECK(db2.value().shutdown().has_value());
    }
}

void recovery_fuzz() {
    const std::vector<std::string> keys = {"aa", "ab", "b", "c",
                                           "dd", "e"};
    const Baseline baseline = make_baseline("rec", keys);
    CHECK(!baseline.wal_bytes.empty());

    // Structured cases over a fixed appended script: tx A commits
    // two writes, tx B is a loser on a baseline key.
    {
        Script script;
        std::map<std::string, std::string> visible = baseline.model;
        std::size_t offset = 0;
        auto append = [&](LogRecord rec, TxId tx, Lsn& prev) {
            rec.tx_id = tx;
            rec.prev_lsn = prev;
            const auto encoded = encode_log_record(rec);
            prev = offset + encoded.size();
            offset += encoded.size();
            script.bytes.insert(script.bytes.end(), encoded.begin(),
                                encoded.end());
            script.ends.push_back(offset);
            script.records.push_back(std::move(rec));
        };
        Lsn prev_a = 0, prev_b = 0;
        LogRecord a1;
        a1.type = LogRecordType::kUpdate;
        a1.key = bytes_of("aa");
        a1.before = bytes_of(visible["aa"]);
        a1.after = bytes_of("A1");
        append(a1, 500, prev_a);
        LogRecord a2;
        a2.type = LogRecordType::kUpdate;
        a2.key = bytes_of("newkey");
        a2.after = bytes_of("A2");
        append(a2, 500, prev_a);
        LogRecord ac;
        ac.type = LogRecordType::kCommit;
        append(ac, 500, prev_a);
        LogRecord b1;
        b1.type = LogRecordType::kUpdate;
        b1.key = bytes_of("b");
        b1.before = bytes_of(visible["b"]);
        b1.after = bytes_of("B1");
        append(b1, 501, prev_b);
        // No commit for tx 501.

        const std::size_t base_len = baseline.wal_bytes.size();
        auto run_case = [&](const std::vector<std::byte>& damaged,
                            const std::map<std::string, std::string>&
                                want,
                            const char* tag) {
            reset_files(baseline, damaged);
            auto db = Db::open(baseline.base);
            CHECK(db.has_value());
            if (!db) return;
            CHECK(scan_all(db.value()) == want);
            CHECK(db.value().shutdown().has_value());
            (void)tag;
        };
        std::vector<std::byte> full = baseline.wal_bytes;
        full.insert(full.end(), script.bytes.begin(),
                    script.bytes.end());
        // Case 0: whole appended region torn away.
        run_case(baseline.wal_bytes, baseline.model, "s0");
        // Case 1: intact tail — A's writes land, B is a loser
        // whose key has no committed writer, so its before-image
        // (the baseline value) is what the model keeps.
        {
            auto want = baseline.model;
            want["aa"] = "A1";
            want["newkey"] = "A2";
            run_case(full, want, "s1");
        }
        // Case 2: one flipped byte in the first appended record
        // stops the scan there — nothing appended survives.
        {
            auto damaged = full;
            damaged[base_len + 10] ^= std::byte{0x40};
            run_case(damaged, baseline.model, "s2");
        }
        // Case 3: truncation exactly at A's Commit end.
        {
            std::vector<std::byte> damaged(
                full.begin(),
                full.begin() + static_cast<std::ptrdiff_t>(
                    base_len + script.ends[2]));
            auto want = baseline.model;
            want["aa"] = "A1";
            want["newkey"] = "A2";
            run_case(damaged, want, "s3");
        }
        // Case 4: a flipped byte inside B's record — A still
        // commits; the scan stops at B, which changes nothing.
        {
            auto damaged = full;
            const std::size_t at = base_len + script.ends[2] + 8;
            damaged[at] ^= std::byte{0x01};
            auto want = baseline.model;
            want["aa"] = "A1";
            want["newkey"] = "A2";
            run_case(damaged, want, "s4");
        }
    }

    // Case 5 (its own appended script): the committed-writer
    // rule of per-key undo (05 section 5), pinned
    // deterministically. Loser tx 600 writes key "c" and ends
    // by runtime abort; committed tx 601 then writes the same
    // key — its before-image is the baseline value, which is
    // what 600's rollback restored before releasing the key —
    // and commits. The loser's before-image for "c" is stale:
    // per-key undo must skip "c" because it has a committed
    // writer. The pre-Phase-3 chain-walking undo applied the
    // loser's before-image unconditionally and clobbered the
    // committed value with the baseline value (the crash
    // harness caught exactly this interleaving); this case
    // fails under that rule and passes only under the per-key
    // rule. The random rounds below reach the same shape only
    // by chance, so it is pinned here with an explicit
    // expectation rather than through the generic oracle.
    {
        Script script;
        std::map<std::string, std::string> visible = baseline.model;
        std::size_t offset = 0;
        auto append = [&](LogRecord rec, TxId tx, Lsn& prev) {
            rec.tx_id = tx;
            rec.prev_lsn = prev;
            const auto encoded = encode_log_record(rec);
            prev = offset + encoded.size();
            offset += encoded.size();
            script.bytes.insert(script.bytes.end(), encoded.begin(),
                                encoded.end());
            script.ends.push_back(offset);
            script.records.push_back(std::move(rec));
        };
        Lsn prev_l = 0, prev_w = 0;
        LogRecord l1;
        l1.type = LogRecordType::kUpdate;
        l1.key = bytes_of("c");
        l1.before = bytes_of(visible["c"]);
        l1.after = bytes_of("L1");
        append(l1, 600, prev_l);
        LogRecord la;
        la.type = LogRecordType::kAbort;
        append(la, 600, prev_l);
        // No commit for tx 600.
        LogRecord w1;
        w1.type = LogRecordType::kUpdate;
        w1.key = bytes_of("c");
        w1.before = bytes_of(visible["c"]);
        w1.after = bytes_of("W1");
        append(w1, 601, prev_w);
        LogRecord wc;
        wc.type = LogRecordType::kCommit;
        append(wc, 601, prev_w);

        std::vector<std::byte> full = baseline.wal_bytes;
        full.insert(full.end(), script.bytes.begin(),
                    script.bytes.end());
        reset_files(baseline, full);
        auto db = Db::open(baseline.base);
        CHECK(db.has_value());
        if (db) {
            // Explicit expectation: "c" holds the committed
            // value "W1" — not the loser's after-image (never
            // committed) and not the baseline value the loser's
            // stale before-image would restore.
            auto want = baseline.model;
            want["c"] = "W1";
            const auto state = scan_all(db.value());
            CHECK(state == want);
            const auto it = state.find("c");
            CHECK(it != state.end() && it->second == "W1");
            CHECK(db.value().shutdown().has_value());
        }
    }

    // Random rounds.
    for (std::uint64_t seed = 1; seed <= 150; ++seed) {
        std::mt19937_64 rng(seed * 0xD1B54A32D192ED03ull + 7);
        Script script = build_script(rng,
                                     1 + static_cast<int>(rng() % 4),
                                     keys, baseline.model, 10000,
                                     static_cast<int>(seed * 100),
                                     /*insert_checkpoints=*/false);
        const int mode = static_cast<int>(rng() % 5);
        char tag[32];
        std::snprintf(tag, sizeof(tag), "r%llu",
                      static_cast<unsigned long long>(seed));
        recovery_round(baseline, script, rng, mode, tag);
        if (failures > 20) break;
    }
    cleanup(baseline.base);
}

}  // namespace

int main() {
    scanner_fuzz();
    decode_fuzz();
    recovery_fuzz();
    if (failures == 0) {
        std::printf("wal_fuzz_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "wal_fuzz_test: %d failure(s)\n", failures);
    return 1;
}

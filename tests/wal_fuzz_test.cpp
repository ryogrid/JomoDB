// WAL fuzz tests (design-mvcc/04): hand-rolled random
// truncation/corruption loops, std only, no fuzzing framework.
// Three parts:
//
//   Part A fuzzes analyze_log (the ARIES analysis pass) over
//   synthetic physiological streams: random transaction scripts
//   encoded with the real codec into a segment file, then
//   damaged by truncation, byte flips, zeroed spans, and garbage
//   tails. The result must match an independent walk that
//   re-implements the analysis rules of 04 sections 2–3 over the
//   damaged bytes (decode_log_record is the codec under test in
//   Part C; the walk re-implements only the stepping and the
//   ATT/DPT bookkeeping).
//
//   Part C fuzzes decode_log_record over mutated records: never
//   crashes, and any record it accepts re-encodes to exactly the
//   bytes it consumed (canonical form).
//
//   Part B fuzzes recovery end to end through Db::open: a real
//   baseline database is shut down cleanly; a second session
//   runs a random script of transactions (commits, rollbacks,
//   and losers left open) and its files are frozen mid-session;
//   the frozen log's tail — only the second session's region —
//   is truncated or corrupted. The reopened database must hold
//   exactly the baseline model plus the session transactions
//   whose Commit records lie inside the valid prefix (found by
//   walking the damaged stream with a LogReader), losers never
//   visible; and it must keep working: a new commit lands on top
//   of the overwritten tail and survives another reopen.

#include <algorithm>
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

#include "core/db_inner.hpp"
#include "storage/file.hpp"
#include "jomodb/jomodb.hpp"
#include "storage/meta_page.hpp"
#include "wal/log_manager.hpp"
#include "wal/log_record.hpp"
#include "recovery/recovery.hpp"
#include "test_cleanup.hpp"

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
    jomodb_test::remove_db_files(base);
}

std::string string_of(const std::vector<std::byte>& v) {
    return {reinterpret_cast<const char*>(v.data()), v.size()};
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
// Damage. `region_lo` confines flips/zeroing to a byte region;
// truncation and garbage apply to the whole stream. Returns the
// truncation length when one was applied.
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

// ----------------------------------------------------------------
// The stepping walk over a byte stream, re-implemented from the
// format (the scanner's rules of 03 section 2.1): stop at the
// first record that is short, impossibly sized, or fails to
// decode. Everything the fuzz expects is derived from the walked
// records, so even a freak decode of damaged bytes yields the
// correct expectation by construction.
// ----------------------------------------------------------------

struct Walk {
    std::vector<std::pair<Lsn, LogRecord>> records;  // in LSN order
    std::uint64_t valid_end = 0;
};

Walk walk_stream(std::span<const std::byte> bytes) {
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
        walk.records.emplace_back(offset, std::move(decoded.value().record));
        offset += decoded.value().total_length;
    }
    walk.valid_end = offset;
    return walk;
}

// ----------------------------------------------------------------
// Part A: analyze_log over synthetic streams.
// ----------------------------------------------------------------

// A random physiological script: transactions writing spans and
// page images over a few pages, with the endings a real runtime
// produces (commit, commit without End, abort with CLRs and
// End, silent loser), and checkpoint pairs whose EndCheckpoint
// snapshots are small and self-consistent.
struct AScript {
    std::vector<std::byte> bytes;
    std::vector<Lsn> ends;             // end offset of each record
    std::vector<Lsn> checkpoint_lsns;  // EndCheckpoint LSNs, in order
};

LogSpan random_span(std::mt19937_64& rng) {
    LogSpan span;
    span.offset = static_cast<std::uint16_t>(rng() % 3800);
    const std::size_t before_len = rng() % 40;
    const std::size_t after_len = rng() % 3 == 0 ? rng() % 40 : before_len;
    for (std::size_t i = 0; i < before_len; ++i) {
        span.before.push_back(static_cast<std::byte>(rng() % 256));
    }
    for (std::size_t i = 0; i < after_len; ++i) {
        span.after.push_back(static_cast<std::byte>(rng() % 256));
    }
    return span;
}

AScript build_analysis_script(std::mt19937_64& rng, int tx_count) {
    AScript script;
    Lsn offset = 0;
    TxId next_tx = 1;
    auto emit = [&](LogRecord rec) {
        const auto encoded = encode_log_record(rec);
        script.bytes.insert(script.bytes.end(), encoded.begin(),
                            encoded.end());
        offset += encoded.size();
        script.ends.push_back(offset);
        return offset - encoded.size();
    };
    // An initial checkpoint pair, so the meta page has one to
    // name from the very start.
    {
        LogRecord begin;
        begin.type = LogRecordType::kBeginCheckpoint;
        const Lsn begin_lsn = emit(begin);
        LogRecord end;
        end.type = LogRecordType::kEndCheckpoint;
        end.begin_checkpoint_lsn = begin_lsn;
        end.redo_start_lsn = offset;  // its own LSN
        end.root_page_id = kFirstTreePageId;
        end.page_count = 8;
        script.checkpoint_lsns.push_back(emit(end));
    }
    for (int t = 0; t < tx_count; ++t) {
        const TxId tx = next_tx;
        next_tx += 1 + rng() % 3;
        Lsn prev = 0;
        Lsn first = 0;
        std::vector<Lsn> own;
        auto emit_tx = [&](LogRecord rec) {
            rec.tx_id = tx;
            rec.prev_lsn = prev;
            const Lsn lsn = emit(std::move(rec));
            if (first == 0) first = lsn;
            prev = lsn;
            own.push_back(lsn);
            return lsn;
        };
        const int writes = static_cast<int>(rng() % 4);  // 0..3
        for (int w = 0; w < writes; ++w) {
            LogRecord rec;
            if (rng() % 5 == 0) {
                rec.type = LogRecordType::kPageImage;
                rec.page_id = 2 + rng() % 5;
                for (auto& b : rec.page_image) {
                    b = static_cast<std::byte>(rng() % 256);
                }
            } else {
                rec.type = LogRecordType::kUpdate;
                rec.page_id = 2 + rng() % 5;
                rec.spans.push_back(random_span(rng));
                if (rng() % 3 == 0) {
                    // A second span, kept ascending and disjoint
                    // by construction: place it past the first.
                    LogSpan second = random_span(rng);
                    const LogSpan& first_span = rec.spans.front();
                    second.offset = static_cast<std::uint16_t>(
                        first_span.offset + first_span.before.size() +
                        first_span.after.size() + 8 + rng() % 64);
                    if (second.offset + second.before.size() <=
                            kPageSize &&
                        second.offset + second.after.size() <=
                            kPageSize) {
                        rec.spans.push_back(std::move(second));
                    }
                }
            }
            emit_tx(std::move(rec));
        }
        const unsigned ending = static_cast<unsigned>(rng() % 100);
        if (ending < 45) {
            LogRecord commit;
            commit.type = LogRecordType::kCommit;
            emit_tx(std::move(commit));
            LogRecord end;
            end.type = LogRecordType::kEnd;
            emit_tx(std::move(end));
        } else if (ending < 60) {
            LogRecord commit;  // Committing: End never written
            commit.type = LogRecordType::kCommit;
            emit_tx(std::move(commit));
        } else if (ending < 80 && !own.empty()) {
            LogRecord abort;
            abort.type = LogRecordType::kAbort;
            emit_tx(std::move(abort));
            // Compensate in reverse, as a real rollback does.
            // (Index loop over a snapshot: emit_tx appends the
            // CLRs to `own` itself, which would invalidate any
            // iterators into it.)
            const std::vector<Lsn> written = own;
            for (std::size_t i = written.size(); i-- > 0;) {
                LogRecord clr;
                clr.type = LogRecordType::kCLR;
                clr.page_id = 2 + rng() % 5;
                clr.spans.push_back(random_span(rng));
                clr.undo_next_lsn = (i == 0) ? 0 : written[i - 1];
                // prev of the undone record is what a real chain
                // carries; approximate with the walk position —
                // analysis only reads undo_next_lsn from CLRs.
                emit_tx(std::move(clr));
            }
            LogRecord end;
            end.type = LogRecordType::kEnd;
            emit_tx(std::move(end));
        }
        // Otherwise: a silent loser.
        if (rng() % 3 == 0) {
            LogRecord begin;
            begin.type = LogRecordType::kBeginCheckpoint;
            const Lsn begin_lsn = emit(begin);
            LogRecord end;
            end.type = LogRecordType::kEndCheckpoint;
            end.begin_checkpoint_lsn = begin_lsn;
            end.redo_start_lsn = offset;
            end.root_page_id = kFirstTreePageId;
            end.page_count = 8;
            // Snapshots stay empty: this task's checkpoints are
            // sharp (no transaction spans one), and non-empty
            // snapshots are exercised by the oracle's adoption
            // path only through the meta-named record below.
            script.checkpoint_lsns.push_back(emit(end));
        }
    }
    return script;
}

// The independent analysis: the rules of 04 sections 2–3
// re-implemented over the walked records.
struct OracleAtt {
    AttStatus status = AttStatus::kRunning;
    Lsn first = 0;
    Lsn last = 0;
    Lsn undo_next = 0;
    bool operator==(const OracleAtt&) const = default;
};
struct Oracle {
    bool error = false;
    bool fast_path = false;
    Lsn valid_end = 0;
    Lsn scan_start = 0;
    Lsn redo_start = 0;
    Lsn last_ckpt = 0;
    TxId max_tx = 0;
    std::map<TxId, OracleAtt> att;
    std::map<PageId, Lsn> dpt;
};

bool oracle_touches_page(const LogRecord& rec) {
    switch (rec.type) {
        case LogRecordType::kUpdate:
        case LogRecordType::kPageImage:
        case LogRecordType::kPageRewrite:
            return true;
        case LogRecordType::kCLR:
            return !rec.spans.empty();
        default:
            return false;
    }
}

Oracle oracle_analyze(const Walk& walk, const MetaPage& meta,
                      std::uint64_t stream_size) {
    Oracle out;
    std::map<Lsn, const LogRecord*> by_lsn;
    for (const auto& [lsn, rec] : walk.records) by_lsn[lsn] = &rec;

    if (walk.records.empty() && stream_size == 0) {
        if (meta.clean_shutdown && meta.log_start_lsn == 0) {
            out.fast_path = true;
            out.redo_start = meta.redo_start_lsn;
            out.last_ckpt = meta.last_checkpoint_lsn;
            return out;
        }
        if (meta.last_checkpoint_lsn == 0) return out;
        out.error = true;
        return out;
    }
    // Adopt an EndCheckpoint's snapshot into the oracle tables.
    auto adopt = [&](const LogRecord& ckpt) -> bool {
        out.att.clear();
        out.dpt.clear();
        for (const AttEntry& e : ckpt.att) {
            OracleAtt state;
            state.status = e.status;
            state.first = e.first_lsn;
            state.last = e.last_lsn;
            if (e.status == AttStatus::kRunning) {
                state.undo_next = e.last_lsn;
            } else if (e.status == AttStatus::kAborting) {
                const auto it = by_lsn.find(e.last_lsn);
                if (it == by_lsn.end()) return false;
                if (it->second->type == LogRecordType::kCLR) {
                    state.undo_next = it->second->undo_next_lsn;
                } else if (it->second->type == LogRecordType::kAbort) {
                    state.undo_next = it->second->prev_lsn;
                } else {
                    state.undo_next = e.last_lsn;
                }
            }
            out.att[e.tx_id] = state;
            out.max_tx = std::max(out.max_tx, e.tx_id);
        }
        for (const DptEntry& e : ckpt.dpt) out.dpt[e.page_id] = e.rec_lsn;
        return true;
    };

    const LogRecord* named = nullptr;
    if (meta.last_checkpoint_lsn != 0) {
        const auto it = by_lsn.find(meta.last_checkpoint_lsn);
        if (it != by_lsn.end() &&
            it->second->type == LogRecordType::kEndCheckpoint) {
            named = it->second;
        }
    }
    if (named && meta.clean_shutdown &&
        stream_size == meta.log_end_at_shutdown && named->att.empty() &&
        named->dpt.empty()) {
        out.fast_path = true;
        out.valid_end = stream_size;
        out.scan_start = named->begin_checkpoint_lsn;
        out.redo_start = named->redo_start_lsn;
        out.last_ckpt = meta.last_checkpoint_lsn;
        return out;
    }
    bool seeded = false;
    bool reached = false;
    out.scan_start = 0;
    if (named) {
        if (!adopt(*named)) {
            out.error = true;
            return out;
        }
        out.scan_start = named->begin_checkpoint_lsn;
        out.last_ckpt = meta.last_checkpoint_lsn;
        seeded = true;
    }
    // The scan, with the restart rule of 04 section 4.2: an
    // EndCheckpoint newer than the one the scan started from
    // restarts the scan from that checkpoint's begin LSN with
    // its snapshots as the initial tables (adopt() clears them);
    // records between the begin and the End record are then
    // re-applied on top of the snapshot. The index is reset to
    // the first record at or after the new scan start.
    std::size_t index = 0;
    while (index < walk.records.size()) {
        const auto& [lsn, rec] = walk.records[index];
        if (lsn < out.scan_start) {
            ++index;
            continue;
        }
        out.valid_end = lsn + encode_log_record(rec).size();
        if (rec.type == LogRecordType::kEndCheckpoint) {
            if (seeded && lsn == meta.last_checkpoint_lsn) reached = true;
            if (lsn > out.last_ckpt) {
                if (!adopt(rec)) {
                    out.error = true;
                    return out;
                }
                out.last_ckpt = lsn;
                out.scan_start = rec.begin_checkpoint_lsn;
                index = static_cast<std::size_t>(std::lower_bound(
                            walk.records.begin(), walk.records.end(),
                            out.scan_start,
                            [](const std::pair<Lsn, LogRecord>& entry,
                               Lsn value) { return entry.first < value; }) -
                        walk.records.begin());
            } else {
                ++index;
            }
            continue;
        }
        if (rec.tx_id != 0) out.max_tx = std::max(out.max_tx, rec.tx_id);
        if (oracle_touches_page(rec) && !out.dpt.contains(rec.page_id)) {
            out.dpt[rec.page_id] = lsn;
        }
        if (rec.tx_id == 0) {
            ++index;
            continue;
        }
        switch (rec.type) {
            case LogRecordType::kUpdate:
            case LogRecordType::kPageImage:
            case LogRecordType::kPageRewrite: {
                OracleAtt& s = out.att[rec.tx_id];
                if (s.first == 0) s.first = lsn;
                s.last = lsn;
                if (s.status == AttStatus::kRunning) s.undo_next = lsn;
                break;
            }
            case LogRecordType::kCLR: {
                OracleAtt& s = out.att[rec.tx_id];
                if (s.first == 0) s.first = lsn;
                s.last = lsn;
                s.status = AttStatus::kAborting;
                s.undo_next = rec.undo_next_lsn;
                break;
            }
            case LogRecordType::kCommit: {
                OracleAtt& s = out.att[rec.tx_id];
                if (s.first == 0) s.first = lsn;
                s.last = lsn;
                s.status = AttStatus::kCommitting;
                break;
            }
            case LogRecordType::kAbort: {
                OracleAtt& s = out.att[rec.tx_id];
                if (s.first == 0) s.first = lsn;
                s.last = lsn;
                s.status = AttStatus::kAborting;
                s.undo_next = rec.prev_lsn;
                break;
            }
            case LogRecordType::kEnd:
                out.att.erase(rec.tx_id);
                break;
            default:
                break;
        }
        ++index;
    }
    if (seeded && !reached) {
        out.error = true;
        return out;
    }
    if (out.dpt.empty()) {
        out.redo_start = out.last_ckpt;
    } else {
        out.redo_start = out.dpt.begin()->second;
        for (const auto& [page, rec_lsn] : out.dpt) {
            out.redo_start = std::min(out.redo_start, rec_lsn);
        }
    }
    return out;
}

void check_analysis(const std::string& base,
                    const std::vector<std::byte>& damaged,
                    const MetaPage& meta) {
    write_whole_file(base + ".wal.0000000001", damaged);
    auto reader = LogReader::open(base, kLogSegmentSize);
    CHECK(reader.has_value());
    if (!reader) return;
    auto analysis = analyze_log(reader.value(), meta);
    const Walk walk = walk_stream(damaged);
    const Oracle oracle =
        oracle_analyze(walk, meta, reader.value().stream_size());
    CHECK(analysis.has_value() == !oracle.error);
    if (!analysis || oracle.error) return;
    CHECK(analysis.value().valid_log_end == oracle.valid_end);
    CHECK(analysis.value().scan_start_lsn == oracle.scan_start);
    CHECK(analysis.value().redo_start_lsn == oracle.redo_start);
    CHECK(analysis.value().last_checkpoint_end_lsn == oracle.last_ckpt);
    CHECK(analysis.value().max_tx_id == oracle.max_tx);
    CHECK(analysis.value().fast_path == oracle.fast_path);
    CHECK(analysis.value().dpt == oracle.dpt);
    CHECK(analysis.value().att.size() == oracle.att.size());
    for (const auto& [tx, want] : oracle.att) {
        const auto it = analysis.value().att.find(tx);
        CHECK(it != analysis.value().att.end());
        if (it == analysis.value().att.end()) continue;
        CHECK(it->second.status == want.status);
        CHECK(it->second.first_lsn == want.first);
        CHECK(it->second.last_lsn == want.last);
        CHECK(it->second.undo_next_lsn == want.undo_next);
    }
    // Deterministic: a second pass over the same bytes agrees.
    auto again = analyze_log(reader.value(), meta);
    CHECK(again.has_value());
    if (again) {
        CHECK(again.value().valid_log_end == analysis.value().valid_log_end);
        CHECK(again.value().att.size() == analysis.value().att.size());
    }
}

void scanner_fuzz() {
    const std::string base = scratch_path("scan");
    cleanup(base);
    for (std::uint64_t seed = 1; seed <= 300; ++seed) {
        std::mt19937_64 rng(seed * 0x9E3779B97F4A7C15ull + 11);
        AScript script = build_analysis_script(
            rng, 1 + static_cast<int>(rng() % 8));
        MetaPage meta;
        meta.log_segment_size = kLogSegmentSize;
        // Name the last EndCheckpoint (or an earlier one, or
        // none) as a real meta page would.
        if (!script.checkpoint_lsns.empty() && rng() % 4 != 0) {
            meta.last_checkpoint_lsn = script.checkpoint_lsns[
                rng() % script.checkpoint_lsns.size()];
        }
        std::vector<std::byte> damaged = script.bytes;
        const int mode = static_cast<int>(seed % 6);
        std::size_t region_lo = 0;
        if (!script.ends.empty() && seed % 2 == 0) {
            region_lo = script.ends[rng() % script.ends.size()];
        }
        apply_damage(damaged, rng, mode, region_lo);
        check_analysis(base, damaged, meta);
        if (failures > 20) return;  // fail fast, keep output sane
    }
    cleanup(base);
}

// ----------------------------------------------------------------
// Part C: decode_log_record over mutated records — never crashes
// (the sanitizer pass is the real check), and any record it
// accepts re-encodes to exactly the bytes it consumed
// (canonical form).
// ----------------------------------------------------------------

void decode_fuzz() {
    std::mt19937_64 rng(0xDEC0DE);
    for (int iter = 0; iter < 3000; ++iter) {
        AScript script = build_analysis_script(rng, 1);
        if (script.bytes.empty()) continue;
        std::vector<std::byte> bytes = script.bytes;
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

std::vector<std::string> segment_files(const std::string& base) {
    std::vector<std::string> out;
    for (int i = 1;; ++i) {
        char suffix[32];
        std::snprintf(suffix, sizeof suffix, ".wal.%010d", i);
        const std::string path = base + suffix;
        if (::access(path.c_str(), F_OK) != 0) break;
        out.push_back(path);
    }
    return out;
}

void copy_db_files(const std::string& base, const std::string& copy) {
    write_whole_file(copy, read_whole_file(base));
    int i = 1;
    for (const std::string& segment : segment_files(base)) {
        char suffix[32];
        std::snprintf(suffix, sizeof suffix, ".wal.%010d", i++);
        write_whole_file(copy + suffix, read_whole_file(segment));
    }
}

// One operation of a Part B session script: a put (value set) or
// a delete (value nullopt) on one key.
struct BOp {
    std::string key;
    std::optional<std::string> value;
};
// One scripted transaction and how it ended.
struct BTx {
    std::vector<BOp> ops;
    enum class Ending { kCommit, kRollback, kLoser } ending;
};

// Runs one Part B round: baseline session (committed keys, clean
// shutdown), script session (the BTx list, files frozen
// mid-session), tail damage, reopen-and-compare.
void recovery_round(std::mt19937_64& rng, std::uint64_t seed) {
    const std::vector<std::string> keys = {"aa", "ab", "b", "c",
                                           "dd", "e"};
    const std::string base = scratch_path("rec");
    const std::string copy = scratch_path("rec-copy");
    cleanup(base);
    cleanup(copy);

    // Baseline: three committed transactions, clean shutdown.
    std::map<std::string, std::string> model;
    std::uint64_t baseline_stream = 0;
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        for (int t = 0; t < 3; ++t) {
            auto tx = db.value().begin();
            CHECK(tx.has_value());
            if (!tx) return;
            for (std::size_t i = t; i < keys.size(); i += 3) {
                const std::string value =
                    "base-" + keys[i] + "-" + std::to_string(t);
                CHECK(tx.value().put(keys[i], std::as_bytes(std::span<
                    const char>(value.data(), value.size()))).has_value());
                model[keys[i]] = value;
            }
            CHECK(tx.value().commit().has_value());
        }
        CHECK(db.value().shutdown().has_value());
        auto reader = LogReader::open(base, kLogSegmentSize);
        CHECK(reader.has_value());
        if (reader) baseline_stream = reader.value().stream_size();
    }

    // The script for session 2.
    const int tx_count = 1 + static_cast<int>(rng() % 4);
    std::vector<BTx> script;
    for (int t = 0; t < tx_count; ++t) {
        BTx btx;
        const int ops = 1 + static_cast<int>(rng() % 3);
        for (int o = 0; o < ops; ++o) {
            BOp op;
            op.key = keys[rng() % keys.size()];
            if (rng() % 5 == 0) {
                op.value = std::nullopt;  // delete
            } else {
                op.value = "s" + std::to_string(seed) + "-" +
                           std::to_string(t) + "-" + std::to_string(o);
            }
            btx.ops.push_back(std::move(op));
        }
        const unsigned ending = static_cast<unsigned>(rng() % 100);
        btx.ending = ending < 60 ? BTx::Ending::kCommit
                     : ending < 80 ? BTx::Ending::kRollback
                                   : BTx::Ending::kLoser;
        script.push_back(std::move(btx));
    }

    // Which script transactions actually reach their ending
    // (a transaction killed by a lock conflict emits no Commit
    // record and must not consume one in the attribution below).
    std::vector<bool> reached_ending;

    // Session 2: run the script, freeze the files mid-session.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        std::vector<Tx> losers;  // kept alive until the freeze
        for (const BTx& btx : script) {
            auto tx = db.value().begin();
            CHECK(tx.has_value());
            if (!tx) return;
            // A transaction whose operation hits a live loser's
            // key lock dies with TxAborted (NoWait): it is
            // already rolled back, contributes no Commit record,
            // and its ending never happens. That is a legitimate
            // script outcome, not a failure.
            bool dead = false;
            for (const BOp& op : btx.ops) {
                if (op.value) {
                    auto put = tx.value().put(
                        op.key, std::as_bytes(std::span<const char>(
                            op.value->data(), op.value->size())));
                    if (!put) {
                        CHECK(put.error().error == Error::TxAborted);
                        dead = true;
                        break;
                    }
                } else {
                    auto deleted = tx.value().delete_(op.key);
                    if (!deleted) {
                        // Deleting an absent key is NotFound, not
                        // a failure of the round; a lock conflict
                        // kills the transaction (see above).
                        CHECK(deleted.error().error ==
                                  Error::NotFound ||
                              deleted.error().error ==
                                  Error::TxAborted);
                        if (deleted.error().error ==
                            Error::TxAborted) {
                            dead = true;
                            break;
                        }
                    }
                }
            }
            reached_ending.push_back(!dead);
            if (dead) continue;
            switch (btx.ending) {
                case BTx::Ending::kCommit:
                    CHECK(tx.value().commit().has_value());
                    break;
                case BTx::Ending::kRollback:
                    CHECK(tx.value().rollback().has_value());
                    break;
                case BTx::Ending::kLoser:
                    losers.push_back(std::move(tx.value()));
                    break;
            }
        }
        copy_db_files(base, copy);
        // The session and its losers are destroyed here without
        // shutdown — for the copies, this is the crash. (The
        // originals are abandoned; cleanup removes them.)
    }

    // Damage the frozen log's tail (session 2's region only).
    {
        auto segment = read_whole_file(copy + ".wal.0000000001");
        const int mode = static_cast<int>(rng() % 5);
        apply_damage(segment, rng, mode,
                     static_cast<std::size_t>(baseline_stream));
        write_whole_file(copy + ".wal.0000000001", segment);
    }

    // The expectation: walk the damaged stream; a script
    // transaction counts as committed iff its Commit record lies
    // within the valid prefix. Session 2 is single-threaded, so
    // its records are sequential and the Commit records appear
    // in script order — the n-th Commit record after the
    // baseline prefix belongs to the n-th committing transaction
    // of the script, and every record of that transaction
    // precedes it, hence is also in the prefix.
    {
        auto reader = LogReader::open(copy, kLogSegmentSize);
        CHECK(reader.has_value());
        if (!reader) return;
        auto scanner = reader.value().scanner_from(0);
        std::vector<Lsn> commit_lsns;
        Lsn valid_end = 0;
        for (;;) {
            auto item = scanner.next();
            CHECK(item.has_value());
            if (!item || !item.value()) break;
            valid_end = item.value()->lsn +
                        item.value()->decoded.total_length;
            if (item.value()->lsn < baseline_stream) continue;
            if (item.value()->decoded.record.type ==
                LogRecordType::kCommit) {
                commit_lsns.push_back(item.value()->lsn);
            }
        }
        // The first `commit_lsns.size()` committing transactions
        // of the script are exactly the ones whose Commit
        // records were walked.
        std::size_t walked_commits = commit_lsns.size();
        std::size_t script_index = 0;
        for (const BTx& btx : script) {
            const bool reached = reached_ending[script_index++];
            if (!reached || btx.ending != BTx::Ending::kCommit) {
                continue;
            }
            if (walked_commits == 0) break;
            --walked_commits;
            for (const BOp& op : btx.ops) {
                if (op.value) {
                    model[op.key] = *op.value;
                } else {
                    model.erase(op.key);
                }
            }
        }
        (void)valid_end;
    }

    auto db = Db::open(copy);
    CHECK(db.has_value());
    if (!db) {
        std::fprintf(stderr, "round seed %llu: open failed\n",
                     static_cast<unsigned long long>(seed));
        return;
    }
    CHECK(scan_all(db.value()) == model);
    // The database keeps working on top of the overwritten tail.
    const std::string post_key = "post-" + std::to_string(seed);
    commit_kv(db.value(), post_key, "after");
    model[post_key] = "after";
    CHECK(db.value().shutdown().has_value());
    auto db2 = Db::open(copy);
    CHECK(db2.has_value());
    if (db2) {
        CHECK(scan_all(db2.value()) == model);
        CHECK(db2.value().shutdown().has_value());
    }
    cleanup(base);
    cleanup(copy);
}

void recovery_fuzz() {
    for (std::uint64_t seed = 1; seed <= 120; ++seed) {
        std::mt19937_64 rng(seed * 0xD1B54A32D192ED03ull + 7);
        recovery_round(rng, seed);
        if (failures > 20) break;
    }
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

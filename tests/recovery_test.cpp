// Phase 3 tests: recovery (05 section 5) — torn WAL tails,
// hand-crafted WAL scenarios (committed survives, loser undone),
// transaction-ID non-reuse across crashes, and reopening after a
// clean shutdown as a no-op verification pass. The kill -9 scenarios
// live in crash_test.cpp; the in-process scenarios here corrupt or
// extend the WAL file directly between two opens. Plain main() +
// checks, in the style of the other suites.

#include <cstdio>
#include <cstring>
#include <optional>
#include <string>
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
    return "/tmp/jomodb-recovery-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    ::unlink(base.c_str());
    ::unlink((base + ".wal").c_str());
}

std::span<const std::byte> bytes_of(std::string_view s) {
    return std::as_bytes(std::span<const char>(s.data(), s.size()));
}

std::string string_of(const std::vector<std::byte>& v) {
    return {reinterpret_cast<const char*>(v.data()), v.size()};
}

void commit_kv(Db& db, const std::string& key, const std::string& val) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    CHECK(tx.value().put(key, bytes_of(val)).has_value());
    CHECK(tx.value().commit().has_value());
}

std::optional<std::string> committed_get(Db& db, const std::string& key) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return std::nullopt;
    auto value = tx.value().get(key);
    std::optional<std::string> out;
    if (value) {
        out = string_of(value.value());
    } else {
        CHECK(value.error().error == Error::NotFound);
    }
    CHECK(tx.value().commit().has_value());
    return out;
}

void append_to_wal(const std::string& base,
                   std::span<const std::byte> bytes) {
    auto wal = File::open(base + ".wal", O_RDWR);
    CHECK(wal.has_value());
    if (!wal) return;
    auto size = wal.value().size();
    CHECK(size.has_value());
    if (size) {
        CHECK(wal.value().write_at(size.value(), bytes).has_value());
    }
    wal.value().close();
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

std::uint64_t wal_size(const std::string& base) {
    auto wal = File::open(base + ".wal", O_RDONLY);
    CHECK(wal.has_value());
    if (!wal) return 0;
    auto size = wal.value().size();
    return size ? size.value() : 0;
}

// Builds a database with two committed keys and shuts it down
// cleanly (its WAL therefore ends with a Checkpoint record).
std::string make_db(const char* name) {
    const std::string base = scratch_path(name);
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (db) {
        commit_kv(db.value(), "alpha", "1");
        commit_kv(db.value(), "beta", "2");
        CHECK(db.value().shutdown().has_value());
    }
    return base;
}

void check_two_keys(const std::string& base) {
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(committed_get(db.value(), "alpha") == "1");
    CHECK(committed_get(db.value(), "beta") == "2");
    CHECK(db.value().shutdown().has_value());
}

// A torn tail (partial record, then garbage) is ignored; the
// database opens, the committed prefix is intact, and new appends
// overwrite the tail so the database keeps working.
void torn_tail_is_ignored() {
    const std::string base = make_db("torn");
    // A partial record: the first 10 bytes of a valid one.
    LogRecord partial;
    partial.type = LogRecordType::kUpdate;
    partial.tx_id = 99;
    partial.key = {std::byte{'x'}};
    partial.after = std::vector<std::byte>{std::byte{'y'}};
    const auto encoded = encode_log_record(partial);
    append_to_wal(base, std::span<const std::byte>(encoded.data(), 10));
    // Plus raw garbage after it.
    const std::string garbage = "\xde\xad\xbe\xef not a record at all";
    append_to_wal(base, std::as_bytes(
                            std::span<const char>(garbage.data(),
                                                  garbage.size())));
    check_two_keys(base);
    // New appends start at the valid end, overwriting the tail.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (db) {
            commit_kv(db.value(), "gamma", "3");
            CHECK(db.value().shutdown().has_value());
        }
    }
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (db) {
        CHECK(committed_get(db.value(), "gamma") == "3");
        CHECK(committed_get(db.value(), "alpha") == "1");
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// A full-length record whose CRC fails is a torn tail too — and
// scanning stops there even if valid records follow it.
void bad_crc_stops_the_scan() {
    const std::string base = make_db("badcrc");
    const std::uint64_t good_size = wal_size(base);
    // A validly-shaped Update record for tx 50 (would set alpha=99
    // if it were replayed — it must not be), with a broken CRC.
    LogRecord bad;
    bad.type = LogRecordType::kUpdate;
    bad.tx_id = 50;
    bad.key = std::vector<std::byte>{std::byte{'a'}, std::byte{'l'},
                                     std::byte{'p'}, std::byte{'h'},
                                     std::byte{'a'}};
    bad.after = std::vector<std::byte>{std::byte{'9'}, std::byte{'9'}};
    auto encoded = encode_log_record(bad);
    encoded[10] = encoded[10] ^ std::byte{0x01};  // break the CRC
    append_to_wal(base, encoded);
    // A fully valid committed transaction after the bad record:
    // unreachable, because the scan stops at the first bad record.
    LogRecord upd;
    upd.type = LogRecordType::kUpdate;
    upd.tx_id = 51;
    upd.key = bad.key;
    upd.after = std::vector<std::byte>{std::byte{'7'}};
    append_to_wal(base, encode_log_record(upd));
    LogRecord commit;
    commit.type = LogRecordType::kCommit;
    commit.tx_id = 51;
    append_to_wal(base, encode_log_record(commit));

    (void)good_size;
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (db) {
        CHECK(committed_get(db.value(), "alpha") == "1");  // not 99/7
        CHECK(db.value().shutdown().has_value());
    }
    // The scan still stops at the same record on the next open:
    // the value is unchanged (the file itself is never truncated;
    // the tail is simply never read and is overwritten by the
    // next append).
    auto db2 = Db::open(base);
    CHECK(db2.has_value());
    if (db2) {
        CHECK(committed_get(db2.value(), "alpha") == "1");
        CHECK(db2.value().shutdown().has_value());
    }
    cleanup(base);
}

// Hand-crafted WAL: a committed transaction whose pages never
// reached the DB file is redone, and a loser (updates, no Commit)
// that wrote the same key later in the log does not disturb the
// result: the key has a committed writer, so per-key undo skips
// it (05 section 5), and the final state is the winner's value,
// established by redo alone. (Undo over pages the loser actually
// stole is covered decisively by the crash harness, where the DB
// file really contains the loser's uncommitted values.)
void crafted_committed_redo_and_loser_undo() {
    const std::string base = scratch_path("crafted");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "k", "committed");
        CHECK(db.value().shutdown().has_value());
    }
    // Append, by hand, a second committed transaction (tx 100)
    // that the DB file has never seen, and a loser (tx 101) whose
    // update overwrote the same key later in the log.
    LogRecord win;
    win.type = LogRecordType::kUpdate;
    win.tx_id = 100;
    win.key = {std::byte{'k'}};
    win.before = std::vector<std::byte>{
        std::byte{'c'}, std::byte{'o'}, std::byte{'m'}, std::byte{'m'},
        std::byte{'i'}, std::byte{'t'}, std::byte{'t'}, std::byte{'e'},
        std::byte{'d'}};
    win.after = std::vector<std::byte>{std::byte{'w'}, std::byte{'i'},
                                       std::byte{'n'}};
    append_to_wal(base, encode_log_record(win));
    LogRecord win_commit;
    win_commit.type = LogRecordType::kCommit;
    win_commit.tx_id = 100;
    win_commit.prev_lsn = wal_size(base) - encode_log_record(win).size();
    append_to_wal(base, encode_log_record(win_commit));

    LogRecord lose;
    lose.type = LogRecordType::kUpdate;
    lose.tx_id = 101;
    lose.key = {std::byte{'k'}};
    lose.before = win.after;
    lose.after = std::vector<std::byte>{std::byte{'l'}, std::byte{'o'},
                                         std::byte{'s'}, std::byte{'e'}};
    append_to_wal(base, encode_log_record(lose));
    // No Commit record for tx 101: it is a loser.

    auto db = Db::open(base);
    CHECK(db.has_value());
    if (db) {
        // Redo applied the winner's after-image; the key has a
        // committed writer, so undo skipped it — the loser's
        // before-image was never applied.
        CHECK(committed_get(db.value(), "k") == "win");
        CHECK(db.value().shutdown().has_value());
    }
    // Recovery is idempotent: a second open sees the same state.
    auto db2 = Db::open(base);
    CHECK(db2.has_value());
    if (db2) {
        CHECK(committed_get(db2.value(), "k") == "win");
        CHECK(db2.value().shutdown().has_value());
    }
    cleanup(base);
}

// A transaction ID from the WAL must never be reused: if it were,
// a later loser's records would inherit an earlier incarnation's
// Commit record. Crafted: after the crafted scenario above, new
// transactions get fresh IDs and behave normally.
void tx_ids_not_reused() {
    const std::string base = scratch_path("txids");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "k", "v1");
        CHECK(db.value().shutdown().has_value());
    }
    // Hand-append a committed tx with a huge ID.
    LogRecord upd;
    upd.type = LogRecordType::kUpdate;
    upd.tx_id = 1'000'000;
    upd.key = {std::byte{'k'}};
    upd.before = std::vector<std::byte>{std::byte{'v'}, std::byte{'1'}};
    upd.after = std::vector<std::byte>{std::byte{'v'}, std::byte{'2'}};
    append_to_wal(base, encode_log_record(upd));
    LogRecord commit;
    commit.type = LogRecordType::kCommit;
    commit.tx_id = 1'000'000;
    append_to_wal(base, encode_log_record(commit));
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(committed_get(db.value(), "k") == "v2");
        // A new transaction that rolls back must stay rolled back
        // (it would wrongly "commit" at the next recovery if its
        // ID collided with 1000000's Commit record).
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put("k", bytes_of("v3")).has_value());
        CHECK(tx.value().rollback().has_value());
        CHECK(db.value().shutdown().has_value());
    }
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (db) {
        CHECK(committed_get(db.value(), "k") == "v2");
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// An aborted-at-runtime transaction whose undo pages reached the
// DB file (forced by a tiny buffer pool and the flush at
// shutdown) stays aborted after reopen: recovery undoes it from
// the WAL.
void runtime_abort_survives_reopen() {
    const std::string base = scratch_path("abortreopen");
    cleanup(base);
    {
        auto db = Db::open_with_options(base, Options{.frame_count = 4});
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "k", "orig");
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put("k", bytes_of("changed")).has_value());
        // Many more keys, to force the changed page out of the
        // small pool during the transaction.
        for (int i = 0; i < 200; ++i) {
            char key[16];
            std::snprintf(key, sizeof(key), "filler%03d", i);
            CHECK(tx.value().put(key, bytes_of("f")).has_value());
        }
        CHECK(tx.value().rollback().has_value());
        CHECK(db.value().shutdown().has_value());
    }
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (db) {
        CHECK(committed_get(db.value(), "k") == "orig");
        CHECK(committed_get(db.value(), "filler000") == std::nullopt);
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// ----------------------------------------------------------------
// Checkpoint-start recovery (D18), the end-to-end form: session
// 1 commits data and shuts down cleanly, so the WAL holds a
// Checkpoint record and the DB file is durable through it.
// Session 2 adds a committed write and an uncommitted one, then
// "crashes" — the crash state is frozen by copying both files
// mid-session, the checkpoint_then_more_work technique of
// shutdown_test.cpp. Reopening the copies must show the
// pre-checkpoint data intact, the post-checkpoint commit
// present, and the uncommitted write absent.
// ----------------------------------------------------------------
void checkpoint_start_recovers_post_checkpoint_work() {
    const std::string base = scratch_path("ckptstart");
    const std::string copy = scratch_path("ckptstart-copy");
    cleanup(base);
    cleanup(copy);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "pre", "old");
        commit_kv(db.value(), "keep", "1");
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        auto ghost = db.value().begin();
        CHECK(ghost.has_value());
        if (!ghost) return;
        CHECK(ghost.value().put("ghost", bytes_of("x")).has_value());
        // A commit after the ghost's put: its flush carries the
        // ghost's Update record into the file copy below, so the
        // loser is genuinely present in the crash state's WAL.
        commit_kv(db.value(), "post", "new");
        write_whole_file(copy, read_whole_file(base));
        write_whole_file(copy + ".wal", read_whole_file(base + ".wal"));
        // The session is destroyed without shutdown — for the
        // copies, this is the crash.
    }
    // The frozen WAL really has a checkpoint to start from, with
    // records after it.
    {
        auto wal = File::open(copy + ".wal", O_RDONLY);
        CHECK(wal.has_value());
        if (!wal) return;
        auto size = wal.value().size();
        CHECK(size.has_value());
        auto analysis = analyze_wal(wal.value(), size.value());
        CHECK(analysis.has_value());
        if (analysis) {
            CHECK(analysis.value().last_checkpoint_lsn > 0);
            CHECK(analysis.value().last_checkpoint_lsn <
                  analysis.value().valid_log_end);
        }
        wal.value().close();
    }
    auto db = Db::open(copy);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(committed_get(db.value(), "pre") == "old");
    CHECK(committed_get(db.value(), "keep") == "1");
    CHECK(committed_get(db.value(), "post") == "new");
    CHECK(committed_get(db.value(), "ghost") == std::nullopt);
    CHECK(db.value().shutdown().has_value());
    cleanup(base);
    cleanup(copy);
}

// ----------------------------------------------------------------
// Checkpoint-start recovery (D18), the discriminating form:
// pre-checkpoint records are NOT replayed. The DB file holds
// "victim" at its checkpointed value; the WAL is then replaced
// wholesale with a crafted one holding a committed PUT of
// "victim" to a STALE value BEFORE a Checkpoint record, and
// nothing after it. Opening must yield the checkpointed value:
// full replay would wrongly resurrect the stale one. (The
// crafted checkpoint's payload is its own offset, exactly as
// shutdown writes it.)
// ----------------------------------------------------------------
void checkpoint_start_skips_stale_replay() {
    const std::string base = scratch_path("ckptstale");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "victim", "good");
        commit_kv(db.value(), "other", "x");
        CHECK(db.value().shutdown().has_value());
    }
    // The crafted WAL: [Update tx7 victim=stale][Commit tx7]
    // [Checkpoint]. It certifies nothing about "other" — that
    // key's value comes from the DB file alone.
    LogRecord upd;
    upd.type = LogRecordType::kUpdate;
    upd.tx_id = 7;
    upd.key = {std::byte{'v'}, std::byte{'i'}, std::byte{'c'},
               std::byte{'t'}, std::byte{'i'}, std::byte{'m'}};
    upd.after = {std::byte{'s'}, std::byte{'t'}, std::byte{'a'},
                 std::byte{'l'}, std::byte{'e'}};
    const auto upd_enc = encode_log_record(upd);
    LogRecord commit;
    commit.type = LogRecordType::kCommit;
    commit.tx_id = 7;
    commit.prev_lsn = 0;  // the update is at offset 0
    const auto commit_enc = encode_log_record(commit);
    LogRecord ckpt;
    ckpt.type = LogRecordType::kCheckpoint;
    ckpt.tx_id = 0;
    ckpt.prev_lsn = 0;
    ckpt.checkpoint_lsn = upd_enc.size() + commit_enc.size();
    const auto ckpt_enc = encode_log_record(ckpt);
    std::vector<std::byte> crafted;
    crafted.insert(crafted.end(), upd_enc.begin(), upd_enc.end());
    crafted.insert(crafted.end(), commit_enc.begin(),
                   commit_enc.end());
    crafted.insert(crafted.end(), ckpt_enc.begin(), ckpt_enc.end());
    write_whole_file(base + ".wal", crafted);
    // Analysis sees the crafted checkpoint as the replay start.
    {
        auto wal = File::open(base + ".wal", O_RDONLY);
        CHECK(wal.has_value());
        if (!wal) return;
        auto analysis = analyze_wal(wal.value(), crafted.size());
        CHECK(analysis.has_value());
        if (analysis) {
            CHECK(analysis.value().last_checkpoint_lsn ==
                  ckpt.checkpoint_lsn);
            CHECK(analysis.value().valid_log_end == crafted.size());
        }
        wal.value().close();
    }
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(committed_get(db.value(), "victim") == "good");
    CHECK(committed_get(db.value(), "other") == "x");
    CHECK(db.value().shutdown().has_value());
    cleanup(base);
}

}  // namespace

int main() {
    torn_tail_is_ignored();
    bad_crc_stops_the_scan();
    crafted_committed_redo_and_loser_undo();
    tx_ids_not_reused();
    runtime_abort_survives_reopen();
    checkpoint_start_recovers_post_checkpoint_work();
    checkpoint_start_skips_stale_replay();
    if (failures == 0) {
        std::printf("recovery_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "recovery_test: %d failure(s)\n", failures);
    return 1;
}

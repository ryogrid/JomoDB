// Phase 3 tests: the public transaction API — the operation
// protocol, no-wait conflicts between interleaved transactions on
// one thread, forced aborts, runtime rollback (including multiple
// writes to the same key in one transaction), and the
// TxNotActive / validation-error contract (06, 07). Plain main()
// + checks, in the style of the other suites.

#include <cstdio>
#include <csignal>
#include <cstring>
#include <optional>
#include <string>

#include <sys/resource.h>
#include <unistd.h>

#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"  // kAbsoluteMaxValueSize (02 section 5)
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

// Checks that a result holds exactly this error.
#define CHECK_ERR(result, err)                                          \
    do {                                                                \
        const auto& r_ = (result);                                      \
        if (!(!r_.has_value() && r_.error().error == (err))) {                \
            std::fprintf(stderr, "FAIL %s:%d: %s -> %s, want %s\n",     \
                         __FILE__, __LINE__, #result,                   \
                         r_.has_value() ? "<value>"                     \
                                        : to_string(r_.error().error),        \
                         to_string(err));                               \
            ++failures;                                                 \
        }                                                               \
    } while (0)

using namespace jomodb;

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-tx-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
}

std::span<const std::byte> bytes_of(std::string_view s) {
    return std::as_bytes(std::span<const char>(s.data(), s.size()));
}

std::string string_of(const std::vector<std::byte>& v) {
    return {reinterpret_cast<const char*>(v.data()), v.size()};
}

// get() as an optional<string>: nullopt = NotFound; any other
// error is a test failure reported by the caller via CHECK.
std::optional<std::string> get_opt(Tx& tx, const std::string& key) {
    auto value = tx.get(key);
    if (!value) {
        CHECK(value.error().error == Error::NotFound);
        return std::nullopt;
    }
    return string_of(value.value());
}

Db open_fresh(const char* name, Options options = {}) {
    const std::string base = scratch_path(name);
    cleanup(base);
    auto db = Db::open_with_options(base, options);
    CHECK(db.has_value());
    return std::move(db).value();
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
    auto out = get_opt(tx.value(), key);
    CHECK(tx.value().commit().has_value());
    return out;
}

long wal_file_size(const std::string& base) {
    // The log stream's size: these scenarios fit in segment 1,
    // whose file size is the stream size.
    auto f = ::fopen((base + ".wal.0000000001").c_str(), "rb");
    CHECK(f != nullptr);
    if (!f) return -1;
    ::fseek(f, 0, SEEK_END);
    const long size = ::ftell(f);
    ::fclose(f);
    return size;
}

void basic_commit_and_reopen() {
    const std::string base = scratch_path("basic");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "apple", "red");
        commit_kv(db.value(), "banana", "yellow");
        CHECK(committed_get(db.value(), "apple") == "red");
        CHECK(committed_get(db.value(), "missing") == std::nullopt);
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(committed_get(db.value(), "apple") == "red");
        CHECK(committed_get(db.value(), "banana") == "yellow");
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

void own_writes_visible_and_empty_value() {
    Db db = open_fresh("ownwrites");
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    CHECK(tx.value().put("k", bytes_of("v1")).has_value());
    CHECK(get_opt(tx.value(), "k") == "v1");
    CHECK(tx.value().put("k", bytes_of("v2")).has_value());
    CHECK(get_opt(tx.value(), "k") == "v2");
    // An empty value is a real value, distinct from NotFound.
    CHECK(tx.value().put("empty", bytes_of("")).has_value());
    auto empty = tx.value().get("empty");
    CHECK(empty.has_value() && empty.value().empty());
    CHECK(tx.value().commit().has_value());
    CHECK(db.shutdown().has_value());
}

void interleaved_conflicts() {
    Db db = open_fresh("conflicts");
    commit_kv(db, "shared", "base");

    // A writer's X lock aborts a concurrent reader (no-wait).
    {
        auto w = db.begin();
        auto r = db.begin();
        CHECK(w.has_value() && r.has_value());
        CHECK(w.value().put("shared", bytes_of("w")).has_value());
        CHECK_ERR(r.value().get("shared"), Error::TxAborted);
        // The aborted reader is finished.
        CHECK_ERR(r.value().get("shared"), Error::TxNotActive);
        CHECK(w.value().commit().has_value());
        CHECK(committed_get(db, "shared") == "w");
    }
    // A reader's S lock aborts a concurrent writer.
    {
        auto r = db.begin();
        auto w = db.begin();
        CHECK(r.has_value() && w.has_value());
        CHECK(get_opt(r.value(), "shared") == "w");
        CHECK_ERR(w.value().put("shared", bytes_of("x")),
                  Error::TxAborted);
        CHECK(r.value().commit().has_value());
    }
    // Two readers coexist.
    {
        auto r1 = db.begin();
        auto r2 = db.begin();
        CHECK(get_opt(r1.value(), "shared") == "w");
        CHECK(get_opt(r2.value(), "shared") == "w");
        CHECK(r1.value().commit().has_value());
        CHECK(r2.value().commit().has_value());
    }
    // S -> X upgrade succeeds for the sole holder...
    {
        auto tx = db.begin();
        CHECK(get_opt(tx.value(), "shared") == "w");
        CHECK(tx.value().put("shared", bytes_of("up")).has_value());
        CHECK(tx.value().commit().has_value());
    }
    // ...but not with a second reader present.
    {
        auto r1 = db.begin();
        auto r2 = db.begin();
        CHECK(get_opt(r1.value(), "shared") == "up");
        CHECK(get_opt(r2.value(), "shared") == "up");
        CHECK_ERR(r1.value().put("shared", bytes_of("no")),
                  Error::TxAborted);
        CHECK(r2.value().commit().has_value());
    }
    // Disjoint keys never conflict.
    {
        auto a = db.begin();
        auto b = db.begin();
        CHECK(a.value().put("ka", bytes_of("1")).has_value());
        CHECK(b.value().put("kb", bytes_of("2")).has_value());
        CHECK(a.value().commit().has_value());
        CHECK(b.value().commit().has_value());
    }
    CHECK(db.shutdown().has_value());
}

void forced_abort_rolls_back_earlier_writes() {
    Db db = open_fresh("forcedabort");
    commit_kv(db, "held", "by-other");
    // tx_other holds an X lock on "held" (uncommitted write).
    auto other = db.begin();
    CHECK(other.has_value());
    CHECK(other.value().put("held", bytes_of("other")).has_value());

    auto tx = db.begin();
    CHECK(tx.has_value());
    CHECK(tx.value().put("fresh", bytes_of("mine")).has_value());
    // The conflicting operation aborts the whole transaction...
    CHECK_ERR(tx.value().put("held", bytes_of("mine")),
              Error::TxAborted);
    // ...including its earlier, successful write.
    CHECK(committed_get(db, "fresh") == std::nullopt);
    CHECK(other.value().rollback().has_value());
    CHECK(committed_get(db, "held") == "by-other");
    CHECK(db.shutdown().has_value());
}

void rollback_correctness() {
    Db db = open_fresh("rollback");
    commit_kv(db, "k", "v0");
    commit_kv(db, "gone", "here");
    // Multiple writes to the same key in one transaction: the
    // earliest before-image wins (v0, not v1 or v2).
    {
        auto tx = db.begin();
        CHECK(tx.value().put("k", bytes_of("v1")).has_value());
        CHECK(tx.value().put("k", bytes_of("v2")).has_value());
        CHECK(tx.value().delete_("k").has_value());
        CHECK(tx.value().put("k", bytes_of("v3")).has_value());
        CHECK(tx.value().rollback().has_value());
        CHECK(committed_get(db, "k") == "v0");
    }
    // Insert-then-rollback: the key is gone.
    {
        auto tx = db.begin();
        CHECK(tx.value().put("new", bytes_of("n")).has_value());
        CHECK(tx.value().rollback().has_value());
        CHECK(committed_get(db, "new") == std::nullopt);
    }
    // Delete-then-rollback: the key is back with its old value.
    {
        auto tx = db.begin();
        CHECK(tx.value().delete_("gone").has_value());
        CHECK(get_opt(tx.value(), "gone") == std::nullopt);
        CHECK(tx.value().rollback().has_value());
        CHECK(committed_get(db, "gone") == "here");
    }
    // Mixed inserts, overwrites and deletes across keys.
    {
        auto tx = db.begin();
        CHECK(tx.value().put("k", bytes_of("changed")).has_value());
        CHECK(tx.value().delete_("gone").has_value());
        CHECK(tx.value().put("extra", bytes_of("e")).has_value());
        CHECK(tx.value().rollback().has_value());
        CHECK(committed_get(db, "k") == "v0");
        CHECK(committed_get(db, "gone") == "here");
        CHECK(committed_get(db, "extra") == std::nullopt);
    }
    CHECK(db.shutdown().has_value());
}

void finished_tx_is_inert() {
    Db db = open_fresh("inert");
    auto tx = db.begin();
    CHECK(tx.has_value());
    CHECK(tx.value().put("a", bytes_of("1")).has_value());
    CHECK(tx.value().commit().has_value());
    CHECK_ERR(tx.value().put("a", bytes_of("2")), Error::TxNotActive);
    CHECK_ERR(tx.value().get("a"), Error::TxNotActive);
    CHECK_ERR(tx.value().delete_("a"), Error::TxNotActive);
    CHECK_ERR(tx.value().scan_range("", ""), Error::TxNotActive);
    CHECK_ERR(tx.value().commit(), Error::TxNotActive);
    CHECK_ERR(tx.value().rollback(), Error::TxNotActive);

    auto tx2 = db.begin();
    CHECK(tx2.has_value());
    CHECK(tx2.value().rollback().has_value());
    CHECK_ERR(tx2.value().rollback(), Error::TxNotActive);
    CHECK_ERR(tx2.value().commit(), Error::TxNotActive);
    CHECK(db.shutdown().has_value());
}

void destructor_rolls_back() {
    Db db = open_fresh("dtor");
    commit_kv(db, "stable", "s");
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put("stable", bytes_of("changed")).has_value());
        CHECK(tx.value().put("temp", bytes_of("t")).has_value());
        // No commit: destroying the Tx rolls it back.
    }
    CHECK(committed_get(db, "stable") == "s");
    CHECK(committed_get(db, "temp") == std::nullopt);
    CHECK(db.shutdown().has_value());
}

void notfound_leaves_tx_active() {
    Db db = open_fresh("notfound");
    auto tx = db.begin();
    CHECK(tx.has_value());
    CHECK_ERR(tx.value().get("nope"), Error::NotFound);
    CHECK_ERR(tx.value().delete_("nope"), Error::NotFound);
    // The transaction is still alive and can do real work.
    CHECK(tx.value().put("nope", bytes_of("now")).has_value());
    CHECK(tx.value().commit().has_value());
    CHECK(committed_get(db, "nope") == "now");
    CHECK(db.shutdown().has_value());
}

void validation_leaves_tx_active() {
    Db db = open_fresh("validation");
    auto tx = db.begin();
    CHECK(tx.has_value());
    CHECK_ERR(tx.value().put("", bytes_of("v")),
              Error::InvalidArgument);
    const std::string big_key(kMaxKeySize + 1, 'k');
    CHECK_ERR(tx.value().put(big_key, bytes_of("v")),
              Error::KeyTooLarge);
    const std::vector<std::byte> big_val(kAbsoluteMaxValueSize + 1,
                                         std::byte{'v'});
    CHECK_ERR(tx.value().put("k", big_val), Error::ValueTooLarge);
    // Malformed UTF-8 in a key (a lone continuation byte).
    const std::string bad_utf8("\x80", 1);
    CHECK_ERR(tx.value().put(bad_utf8, bytes_of("v")),
              Error::InvalidArgument);
    CHECK_ERR(tx.value().get(""), Error::InvalidArgument);
    CHECK_ERR(tx.value().delete_(big_key), Error::KeyTooLarge);
    // Still active after all of that.
    CHECK(tx.value().put("k", bytes_of("fine")).has_value());
    CHECK(tx.value().commit().has_value());
    CHECK(committed_get(db, "k") == "fine");
    CHECK(db.shutdown().has_value());
}

void scan_range_semantics() {
    Db db = open_fresh("scan");
    for (const char* key : {"a1", "a2", "b1", "b2", "c1"}) {
        commit_kv(db, key, std::string("v-") + key);
    }
    auto tx = db.begin();
    CHECK(tx.has_value());
    auto all = tx.value().scan_range("", "");
    CHECK(all.has_value() && all.value().size() == 5);
    auto range = tx.value().scan_range("a2", "c1");
    CHECK(range.has_value() && range.value().size() == 3);
    if (range && range.value().size() == 3) {
        CHECK(range.value()[0].key == "a2");
        CHECK(range.value()[1].key == "b1");
        CHECK(range.value()[2].key == "b2");
        CHECK(string_of(range.value()[0].value) == "v-a2");
    }
    // start >= end (both non-empty) is an empty success.
    auto empty = tx.value().scan_range("b2", "b1");
    CHECK(empty.has_value() && empty.value().empty());
    // The scan sees the transaction's own writes.
    CHECK(tx.value().put("b15", bytes_of("own")).has_value());
    auto with_own = tx.value().scan_range("b1", "b2");
    CHECK(with_own.has_value() && with_own.value().size() == 2);
    CHECK(tx.value().commit().has_value());

    // Scan locks its returned keys: a concurrent writer aborts.
    auto reader = db.begin();
    auto writer = db.begin();
    CHECK(reader.has_value() && writer.has_value());
    auto scanned = reader.value().scan_range("a1", "a2");
    CHECK(scanned.has_value() && scanned.value().size() == 1);
    CHECK_ERR(writer.value().put("a1", bytes_of("blocked")),
              Error::TxAborted);
    CHECK(reader.value().commit().has_value());

    // A scan that reaches a key X-locked by another transaction
    // aborts and discards the partial result.
    auto holder = db.begin();
    CHECK(holder.has_value());
    CHECK(holder.value().put("b1", bytes_of("held")).has_value());
    auto scanner = db.begin();
    CHECK(scanner.has_value());
    CHECK_ERR(scanner.value().scan_range("", ""), Error::TxAborted);
    CHECK(holder.value().rollback().has_value());
    CHECK(db.shutdown().has_value());
}

void read_only_commit_writes_no_wal() {
    const std::string base = scratch_path("readonly");
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    commit_kv(db.value(), "k", "v");
    const auto wal_size = [&] {
        auto f = ::fopen((base + ".wal.0000000001").c_str(), "rb");
        CHECK(f != nullptr);
        if (!f) return -1L;
        ::fseek(f, 0, SEEK_END);
        const long size = ::ftell(f);
        ::fclose(f);
        return size;
    };
    const long before = wal_size();
    auto tx = db.value().begin();
    CHECK(tx.has_value());
    CHECK(get_opt(tx.value(), "k") == "v");
    CHECK(tx.value().commit().has_value());
    CHECK(wal_size() == before);  // read-only txs are invisible
    CHECK(db.value().shutdown().has_value());
    cleanup(base);
}

void closed_db_answers() {
    Db db = open_fresh("closed");
    auto tx = db.begin();
    CHECK(tx.has_value());
    CHECK(tx.value().put("k", bytes_of("v")).has_value());
    // shutdown() aborts the still-active transaction.
    CHECK(db.shutdown().has_value());
    CHECK_ERR(tx.value().get("k"), Error::DbClosed);
    CHECK_ERR(tx.value().commit(), Error::DbClosed);
    CHECK_ERR(db.begin(), Error::DbClosed);
    CHECK(db.shutdown().has_value());  // idempotent
    // The uncommitted write did not survive.
    const std::string base = scratch_path("closed");
    auto reopened = Db::open(base);
    CHECK(reopened.has_value());
    if (reopened) {
        CHECK(committed_get(reopened.value(), "k") == std::nullopt);
        CHECK(reopened.value().shutdown().has_value());
    }
    cleanup(base);
}

// A WAL I/O failure during commit poisons the Db (07 section 2):
// the failed transaction is aborted without runtime rollback —
// the WAL at the next recovery decides its outcome — so its
// applied values must never be observed in-process, and no new
// work may start. The fault is deterministic: the process
// file-size limit is capped at the current WAL size (with
// SIGXFSZ ignored, so the write fails instead of killing the
// process), which makes the commit flush's write fail with
// EFBIG and latch the log manager's sticky error. The limit is
// restored immediately after the commit call.
void wal_failure_poisons_db() {
    const std::string base = scratch_path("poison");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "base", "1");
        CHECK(db.value().shutdown().has_value());
    }
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    const long wal_bytes = wal_file_size(base);
    CHECK(wal_bytes > 0);
    // A bystander transaction, alive and working before the fault.
    auto bystander = db.value().begin();
    CHECK(bystander.has_value());
    if (!bystander) return;
    CHECK(get_opt(bystander.value(), "base") == "1");
    {
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        if (!tx) return;
        // Buffered WAL append only: no file write happens yet.
        CHECK(tx.value().put("phantom", bytes_of("evil")).has_value());
        struct rlimit saved {};
        CHECK(::getrlimit(RLIMIT_FSIZE, &saved) == 0);
        const auto old_handler = std::signal(SIGXFSZ, SIG_IGN);
        struct rlimit capped = saved;
        capped.rlim_cur = static_cast<rlim_t>(wal_bytes);
        CHECK(::setrlimit(RLIMIT_FSIZE, &capped) == 0);
        auto committed = tx.value().commit();
        CHECK(::setrlimit(RLIMIT_FSIZE, &saved) == 0);
        std::signal(SIGXFSZ, old_handler);
        CHECK_ERR(committed, Error::Io);
        // The transaction is aborted; from here on the poison
        // checks below are what keep its value invisible.
    }
    // No new transactions on a poisoned Db.
    CHECK_ERR(db.value().begin(), Error::Io);
    // The still-active bystander can neither read the phantom (or
    // anything else) nor write or commit: every operation answers
    // Error::Io, so the uncommitted value is never readable.
    CHECK_ERR(bystander.value().get("phantom"), Error::Io);
    CHECK_ERR(bystander.value().get("base"), Error::Io);
    CHECK_ERR(bystander.value().put("x", bytes_of("y")), Error::Io);
    CHECK_ERR(bystander.value().commit(), Error::Io);
    // Shutdown still runs its protocol and honestly reports the
    // WAL failure (Error::Io, pinned in shutdown_test.cpp);
    // reopening is the documented way back, not exercised here.
    (void)db.value().shutdown();
    cleanup(base);
}

// Larger-scale sanity through the public API: many keys, splits,
// a small buffer pool (write-backs exercise the WAL rule), then
// verify and reopen.
void many_keys_with_small_pool() {
    Db db = open_fresh("many", Options{.frame_count = 8});
    constexpr int kCount = 600;
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        for (int i = 0; i < kCount; ++i) {
            char key[16];
            std::snprintf(key, sizeof(key), "key%04d", i);
            CHECK(tx.value()
                      .put(key, bytes_of("val" + std::to_string(i)))
                      .has_value());
        }
        CHECK(tx.value().commit().has_value());
    }
    {
        auto tx = db.begin();
        CHECK(tx.has_value());
        auto all = tx.value().scan_range("", "");
        CHECK(all.has_value() &&
              all.value().size() == static_cast<std::size_t>(kCount));
        CHECK(tx.value().commit().has_value());
    }
    CHECK(db.shutdown().has_value());
    // Reopen (recovery runs over the WAL) and spot-check.
    const std::string base = scratch_path("many");
    auto reopened = Db::open(base);
    CHECK(reopened.has_value());
    if (reopened) {
        CHECK(committed_get(reopened.value(), "key0000") == "val0");
        CHECK(committed_get(reopened.value(), "key0599") == "val599");
        CHECK(reopened.value().shutdown().has_value());
    }
    cleanup(base);
}

}  // namespace

int main() {
    basic_commit_and_reopen();
    own_writes_visible_and_empty_value();
    interleaved_conflicts();
    forced_abort_rolls_back_earlier_writes();
    rollback_correctness();
    finished_tx_is_inert();
    destructor_rolls_back();
    notfound_leaves_tx_active();
    validation_leaves_tx_active();
    scan_range_semantics();
    read_only_commit_writes_no_wal();
    closed_db_answers();
    wal_failure_poisons_db();
    many_keys_with_small_pool();
    if (failures == 0) {
        std::printf("tx_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "tx_test: %d failure(s)\n", failures);
    return 1;
}

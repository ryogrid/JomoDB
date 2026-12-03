// Phase 7 tests: the D8(b) torn-page rebuild (05 section 7).
// A DB file page whose checksum fails — data page, internal
// page, or the meta page itself — no longer fails Db::open when
// the WAL certifies a non-empty valid prefix: open rebuilds a
// fresh DB file by replaying the committed transactions from
// the log, swaps it in atomically, and opens normally. The
// scenarios here corrupt the DB file's bytes directly between
// two opens (in the style of recovery_test.cpp), plus the
// refusal cases where no rebuild may happen (a WAL that
// certifies nothing must never let open fabricate an empty
// database). Plain main() + checks, in the style of the other
// suites.

#include <cstdio>
#include <cstring>
#include <map>
#include <optional>
#include <string>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

#include "storage/file.hpp"
#include "jomodb/jomodb.hpp"
#include "wal/log_record.hpp"
#include "storage/page.hpp"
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
    return "/tmp/jomodb-rebuild-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    ::unlink(base.c_str());
    ::unlink((base + ".wal").c_str());
    ::unlink((base + ".rebuild").c_str());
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

// The full committed content, by a range scan over everything.
std::map<std::string, std::string> scan_all(Db& db) {
    std::map<std::string, std::string> out;
    auto tx = db.begin();
    CHECK(tx.has_value());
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

std::vector<std::byte> read_whole_file(const std::string& path) {
    auto file = File::open(path, O_RDONLY);
    CHECK(file.has_value());
    if (!file) return {};
    auto size = file.value().size();
    CHECK(size.has_value());
    if (!size) return {};
    std::vector<std::byte> bytes(size.value());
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

// Flips every bit of the byte at `offset` in the DB file: the
// page containing it now fails its checksum, wherever the byte
// sits (content or the stored checksum itself).
void flip_db_byte(const std::string& base, std::uint64_t offset) {
    auto file = File::open(base, O_RDWR);
    CHECK(file.has_value());
    if (!file) return;
    std::array<std::byte, 1> b{};
    CHECK(file.value().read_at(offset, b).has_value());
    b[0] = b[0] ^ std::byte{0xFF};
    CHECK(file.value().write_at(offset, b).has_value());
    file.value().close();
}

std::uint64_t db_file_size(const std::string& base) {
    auto file = File::open(base, O_RDONLY);
    CHECK(file.has_value());
    if (!file) return 0;
    auto size = file.value().size();
    file.value().close();
    return size ? size.value() : 0;
}

bool file_exists(const std::string& path) {
    return ::access(path.c_str(), F_OK) == 0;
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

// Builds a small database with three committed keys and ends
// the session by handle destruction: the internal close
// protocol flushes everything and — unlike shutdown() — writes
// no Checkpoint record. These scenarios predate checkpoints,
// and their WALs must stay checkpoint-free so the open-time
// detection and replay they exercise are the ones 05 section 7
// originally specified; the checkpoint-present rebuild has its
// own scenario (torn_page_with_checkpoint_rebuilds below).
std::string make_small_db(const char* name) {
    const std::string base = scratch_path(name);
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (db) {
        commit_kv(db.value(), "alpha", "1");
        commit_kv(db.value(), "beta", "2");
        commit_kv(db.value(), "gamma", "3");
    }
    return base;
}

const std::map<std::string, std::string> kSmallModel = {
    {"alpha", "1"}, {"beta", "2"}, {"gamma", "3"}};

// ----------------------------------------------------------------
// (a) A torn data page (the root leaf of a small database):
// open rebuilds, the full committed content is present, the
// database keeps working, and the .rebuild file is gone (the
// rename consumed it).
// ----------------------------------------------------------------
void torn_data_page_rebuilds() {
    const std::string base = make_small_db("data");
    flip_db_byte(base, kPageSize + 128);  // inside page 1
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(scan_all(db.value()) == kSmallModel);
    CHECK(!file_exists(base + ".rebuild"));
    // Keeps working: a new commit, then another reopen.
    commit_kv(db.value(), "delta", "4");
    CHECK(db.value().shutdown().has_value());
    auto db2 = Db::open(base);
    CHECK(db2.has_value());
    if (db2) {
        auto model = kSmallModel;
        model["delta"] = "4";
        CHECK(scan_all(db2.value()) == model);
        CHECK(db2.value().shutdown().has_value());
    }
    cleanup(base);
}

// ----------------------------------------------------------------
// (b) A torn meta page: the meta checksum fails before any page
// of the tree is read. The WAL alone certifies the content;
// open rebuilds and the database is whole.
// ----------------------------------------------------------------
void torn_meta_page_rebuilds() {
    const std::string base = make_small_db("meta");
    flip_db_byte(base, 200);  // inside page 0, the meta page
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(scan_all(db.value()) == kSmallModel);
    commit_kv(db.value(), "delta", "4");
    CHECK(db.value().shutdown().has_value());
    cleanup(base);
}

// ----------------------------------------------------------------
// (c) A torn internal page (the root of a grown, multi-level
// tree — verified internal through the page layer before it is
// corrupted), and then, after that rebuild, a torn non-root
// page. Both rebuild to the full model.
// ----------------------------------------------------------------
void torn_internal_and_leaf_pages_rebuild() {
    const std::string base = scratch_path("grown");
    cleanup(base);
    std::map<std::string, std::string> model;
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        for (int batch = 0; batch < 8; ++batch) {
            auto tx = db.value().begin();
            CHECK(tx.has_value());
            if (!tx) return;
            for (int i = 0; i < 100; ++i) {
                const int n = batch * 100 + i;
                char key[16];
                std::snprintf(key, sizeof(key), "key%04d", n);
                const std::string value(100, static_cast<char>('a' + n % 26));
                CHECK(tx.value().put(key, bytes_of(value)).has_value());
                model[key] = value;
            }
            CHECK(tx.value().commit().has_value());
        }
        // Session ends by destruction (no Checkpoint record):
        // the reopens below must replay the whole log, which is
        // what reads — and so detects — the torn pages.
    }
    // The root page (from the meta page) must be internal: the
    // tree really is multi-level, so corrupting it is case (c).
    PageId root_id = 0;
    {
        auto file = File::open(base, O_RDONLY);
        CHECK(file.has_value());
        if (!file) return;
        PageImage meta_image;
        CHECK(file.value().read_at(0, meta_image).has_value());
        auto meta = decode_meta_page(meta_image);
        CHECK(meta.has_value());
        if (!meta) return;
        root_id = meta.value().root_page_id;
        PageImage root_image;
        CHECK(file.value()
                  .read_at(root_id * kPageSize, root_image)
                  .has_value());
        CHECK(TreePage(root_image).type() == PageType::kInternal);
        file.value().close();
    }
    flip_db_byte(base, root_id * kPageSize + 500);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(scan_all(db.value()) == model);
        // Destruction again, not shutdown(): a Checkpoint here
        // would move the next open's replay start past every
        // record, and the torn page below would go unread — and
        // undetected — at open (05 section 7's narrowed
        // detection coverage under D18).
    }
    // A torn non-root page (the file's last page) rebuilds too.
    const std::uint64_t pages = db_file_size(base) / kPageSize;
    CHECK(pages > 2);
    flip_db_byte(base, (pages - 1) * kPageSize + 42);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(scan_all(db.value()) == model);
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// ----------------------------------------------------------------
// (d) A stale .rebuild file — the residue of an interrupted
// earlier attempt — is ignored by a healthy open and discarded
// by a rebuilding one.
// ----------------------------------------------------------------
void stale_rebuild_file_is_ignored() {
    const std::string base = make_small_db("stale");
    const std::string garbage = "interrupted rebuild residue";
    write_whole_file(base + ".rebuild",
                     std::as_bytes(std::span<const char>(
                         garbage.data(), garbage.size())));
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(scan_all(db.value()) == kSmallModel);
        CHECK(db.value().shutdown().has_value());
    }
    // Now with a torn page as well: the leftover must not break
    // the rebuild (it is removed/truncated before replay).
    write_whole_file(base + ".rebuild",
                     std::as_bytes(std::span<const char>(
                         garbage.data(), garbage.size())));
    flip_db_byte(base, kPageSize + 64);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(scan_all(db.value()) == kSmallModel);
    CHECK(!file_exists(base + ".rebuild"));
    CHECK(db.value().shutdown().has_value());
    cleanup(base);
}

// ----------------------------------------------------------------
// (e) A torn DB page and a torn WAL tail together: the rebuild
// replays the valid prefix exactly as normal recovery defines
// it, and the result is the prefix's committed state.
// ----------------------------------------------------------------
void torn_page_and_torn_tail() {
    const std::string base = make_small_db("bothtorn");
    // Torn tail: a partial record, then garbage.
    LogRecord partial;
    partial.type = LogRecordType::kUpdate;
    partial.tx_id = 99;
    partial.key = {std::byte{'x'}};
    partial.after = std::vector<std::byte>{std::byte{'y'}};
    const auto encoded = encode_log_record(partial);
    append_to_wal(base, std::span<const std::byte>(encoded.data(), 10));
    const std::string garbage = "\xde\xad\xbe\xef not a record at all";
    append_to_wal(base, std::as_bytes(std::span<const char>(
                            garbage.data(), garbage.size())));
    flip_db_byte(base, kPageSize + 128);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(scan_all(db.value()) == kSmallModel);
    // The tail is overwritten by the next append, as usual.
    commit_kv(db.value(), "delta", "4");
    CHECK(db.value().shutdown().has_value());
    auto db2 = Db::open(base);
    CHECK(db2.has_value());
    if (db2) {
        CHECK(committed_get(db2.value(), "delta") == "4");
        CHECK(committed_get(db2.value(), "alpha") == "1");
        CHECK(db2.value().shutdown().has_value());
    }
    cleanup(base);
}

// ----------------------------------------------------------------
// (f) No rebuild without WAL evidence: an emptied or missing
// WAL certifies no committed state, so a corrupt DB file still
// fails the open with Error::Corrupt — open must never
// fabricate an empty database. (The missing-WAL cases are the
// pre-existing exactly-one-file rule of 02 section 1.)
// ----------------------------------------------------------------
void no_wal_evidence_no_rebuild() {
    // WAL emptied, DB page torn.
    {
        const std::string base = make_small_db("emptywal");
        CHECK(::truncate((base + ".wal").c_str(), 0) == 0);
        flip_db_byte(base, kPageSize + 128);
        auto db = Db::open(base);
        CHECK(!db.has_value());
        if (!db) CHECK(db.error().error == Error::Corrupt);
        cleanup(base);
    }
    // WAL missing, DB page torn.
    {
        const std::string base = make_small_db("nowal");
        ::unlink((base + ".wal").c_str());
        flip_db_byte(base, kPageSize + 128);
        auto db = Db::open(base);
        CHECK(!db.has_value());
        if (!db) CHECK(db.error().error == Error::Corrupt);
        cleanup(base);
    }
    // WAL missing, DB healthy: still Corrupt (exactly one file).
    {
        const std::string base = make_small_db("nowalok");
        ::unlink((base + ".wal").c_str());
        auto db = Db::open(base);
        CHECK(!db.has_value());
        if (!db) CHECK(db.error().error == Error::Corrupt);
        cleanup(base);
    }
}

// ----------------------------------------------------------------
// Transaction IDs after a rebuild continue from the WAL's
// maximum (the WAL is unchanged by the rebuild, and the open
// re-derives the seed from it): a transaction begun after the
// rebuild that rolls back stays rolled back across a reopen —
// it would wrongly "commit" at recovery if its ID collided
// with the hand-appended Commit record's ID.
// ----------------------------------------------------------------
void tx_ids_fresh_after_rebuild() {
    const std::string base = scratch_path("txids");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "k", "v1");
        // Destruction, not shutdown(): the crafted records
        // below must directly follow this session's own.
    }
    // Hand-append a committed transaction with a huge ID.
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

    flip_db_byte(base, kPageSize + 128);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        // The rebuild replayed the crafted commit too.
        CHECK(committed_get(db.value(), "k") == "v2");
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

// ----------------------------------------------------------------
// The Phase 6 CHECKPOINT semantics survive a rebuild: a
// database that was rebuilt at open can be shut down, the
// Checkpoint record lands last in the (unchanged, still
// appending) WAL with payload == its own LSN, and the content
// reopens whole.
// ----------------------------------------------------------------

struct WalkedRecord {
    std::uint64_t offset;
    DecodedRecord decoded;
};

std::vector<WalkedRecord> walk_wal_image(
    const std::vector<std::byte>& wal) {
    std::vector<WalkedRecord> out;
    std::uint64_t offset = 0;
    while (offset < wal.size()) {
        auto decoded = decode_log_record(
            std::span<const std::byte>(wal.data() + offset,
                                       wal.size() - offset));
        if (!decoded) break;
        out.push_back(WalkedRecord{offset, decoded.value()});
        offset += decoded.value().total_length;
    }
    return out;
}

void checkpoint_after_rebuild() {
    const std::string base = make_small_db("ckptre");
    flip_db_byte(base, kPageSize + 128);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(scan_all(db.value()) == kSmallModel);
        CHECK(db.value().shutdown().has_value());
    }
    const auto wal = read_whole_file(base + ".wal");
    CHECK(!wal.empty());
    const auto records = walk_wal_image(wal);
    int checkpoints = 0;
    for (const auto& [offset, decoded] : records) {
        if (decoded.record.type != LogRecordType::kCheckpoint) {
            continue;
        }
        ++checkpoints;
        CHECK(decoded.record.checkpoint_lsn == offset);
        CHECK(offset + decoded.total_length == wal.size());
    }
    CHECK(checkpoints == 1);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (db) {
        CHECK(scan_all(db.value()) == kSmallModel);
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// ----------------------------------------------------------------
// (h) A torn page with a Checkpoint record in the WAL (D18):
// the session below commits its data and shuts down cleanly,
// so the WAL ends with a Checkpoint and the DB file holds the
// full committed state. Tearing the root leaf is detected by
// the open's root pre-check — a trigger that does not depend
// on replay — and the rebuild recovers the PRE-checkpoint
// committed data. That is the discriminating point: the
// rebuild always replays the full log from offset 0, so the
// data is there; a rebuild that (wrongly) started at the
// checkpoint like normal recovery would produce an empty
// database, because no post-checkpoint records exist.
// ----------------------------------------------------------------
void torn_page_with_checkpoint_rebuilds() {
    const std::string base = scratch_path("ckpttorn");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "alpha", "1");
        commit_kv(db.value(), "beta", "2");
        commit_kv(db.value(), "gamma", "3");
        CHECK(db.value().shutdown().has_value());
    }
    flip_db_byte(base, kPageSize + 128);  // page 1: the root leaf
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(scan_all(db.value()) == kSmallModel);
    CHECK(!file_exists(base + ".rebuild"));
    CHECK(db.value().shutdown().has_value());
    cleanup(base);
}

}  // namespace

int main() {
    torn_data_page_rebuilds();
    torn_meta_page_rebuilds();
    torn_internal_and_leaf_pages_rebuild();
    stale_rebuild_file_is_ignored();
    torn_page_and_torn_tail();
    no_wal_evidence_no_rebuild();
    tx_ids_fresh_after_rebuild();
    checkpoint_after_rebuild();
    torn_page_with_checkpoint_rebuilds();
    if (failures == 0) {
        std::printf("rebuild_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "rebuild_test: %d failure(s)\n", failures);
    return 1;
}

// Phase 1 unit tests: Db::open create path and plain open path,
// create/shutdown/reopen identity of the meta and root pages, corrupt
// file detection, Options handling, and the page allocator via
// DbInner (09 Phase 1 acceptance). Plain main() + checks.

#include <cstdio>
#include <string>

#include <fcntl.h>
#include <unistd.h>

#include "core/db_inner.hpp"
#include "storage/file.hpp"
#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"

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
    return "/tmp/jomodb-db-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    ::unlink(base.c_str());
    ::unlink((base + ".wal").c_str());
}

bool exists(const std::string& path) { return ::access(path.c_str(), F_OK) == 0; }

PageImage read_raw_page(const std::string& db_path, PageId id) {
    auto file = File::open(db_path, O_RDONLY);
    CHECK(file.has_value());
    PageImage image{};
    if (file) {
        CHECK(file.value().read_at(id * kPageSize, image).has_value());
    }
    return image;
}

void flip_byte(const std::string& path, std::uint64_t offset) {
    auto file = File::open(path, O_RDWR);
    CHECK(file.has_value());
    if (!file) return;
    std::byte b{};
    CHECK(file.value().read_at(offset, std::span<std::byte>(&b, 1))
              .has_value());
    b = b ^ std::byte{0xFF};
    CHECK(file.value().write_at(offset, std::span<const std::byte>(&b, 1))
              .has_value());
    file.value().close();
}

void create_shutdown_reopen_identity() {
    const std::string base = scratch_path("identity");
    cleanup(base);
    PageImage meta_before, root_before;
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        CHECK(exists(base));
        CHECK(exists(base + ".wal"));
        if (db) {
            CHECK(db.value().shutdown().has_value());
            CHECK(db.value().shutdown().has_value());  // idempotent
        }
    }
    meta_before = read_raw_page(base, 0);
    root_before = read_raw_page(base, 1);
    {
        auto meta = decode_meta_page(meta_before);
        CHECK(meta.has_value());
        if (meta) {
            CHECK(meta.value().root_page_id == 1);
            CHECK(meta.value().page_count == 2);
            CHECK(meta.value().next_tx_id == 1);
        }
        TreePage root(root_before);
        CHECK(TreePage::verify_checksum(root_before));
        CHECK(root.type() == PageType::kLeaf);
        CHECK(root.level() == 0);
        CHECK(root.cell_count() == 0);
    }
    // Reopen (plain open path) and shut down again: nothing may change.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (db) CHECK(db.value().shutdown().has_value());
    }
    CHECK(read_raw_page(base, 0) == meta_before);
    CHECK(read_raw_page(base, 1) == root_before);
    cleanup(base);
}

void exactly_one_file_is_corrupt() {
    const std::string base = scratch_path("onefile");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (db) CHECK(db.value().shutdown().has_value());
    }
    ::unlink((base + ".wal").c_str());
    auto missing_wal = Db::open(base);
    CHECK(!missing_wal.has_value());
    CHECK(missing_wal.error().error == Error::Corrupt);

    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (db) CHECK(db.value().shutdown().has_value());
    }
    ::unlink(base.c_str());
    auto missing_db = Db::open(base);
    CHECK(!missing_db.has_value());
    CHECK(missing_db.error().error == Error::Corrupt);
    cleanup(base);
}

void flipped_bytes_are_corrupt() {
    const std::string base = scratch_path("flip");
    cleanup(base);
    // The setup sessions end by handle destruction, NOT
    // shutdown(): the scenario's premise is a WAL that certifies
    // nothing (empty valid prefix), so the D8(b) rebuild gate
    // refuses and the corruption stands. A shutdown would append
    // a Checkpoint record — a non-empty valid prefix certifying
    // an empty committed state — and the rebuild would then
    // legitimately succeed.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
    }
    // A flipped byte in the meta page (inside the reserved area; the
    // checksum catches it).
    flip_byte(base, 100);
    auto bad_meta = Db::open(base);
    CHECK(!bad_meta.has_value());
    CHECK(bad_meta.error().error == Error::Corrupt);

    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
    }
    // A flipped byte in the root page: the plain open path verifies
    // the root checksum.
    flip_byte(base, 1 * kPageSize + 8);
    auto bad_root = Db::open(base);
    CHECK(!bad_root.has_value());
    CHECK(bad_root.error().error == Error::Corrupt);
    cleanup(base);
}

void options_and_allocator() {
    const std::string base = scratch_path("alloc");
    cleanup(base);

    auto bad_options = Db::open_with_options(base, Options{.frame_count = 0});
    CHECK(!bad_options.has_value());
    CHECK(bad_options.error().error == Error::InvalidArgument);
    CHECK(!exists(base));  // validation happens before any file is made

    {
        auto inner = DbInner::create(base, Options{.frame_count = 4});
        CHECK(inner.has_value());
        if (inner) {
            DbInner& db = *inner.value();
            CHECK(db.root_page_id() == 1);
            CHECK(db.page_count() == 2);
            auto page = db.allocate_page();
            CHECK(page.has_value());
            CHECK(page.value() == 2);
            CHECK(db.page_count() == 3);
            CHECK(db.shutdown().has_value());
        }
    }
    // The allocation is durable in the meta page.
    {
        auto meta = decode_meta_page(read_raw_page(base, 0));
        CHECK(meta.has_value());
        if (meta) CHECK(meta.value().page_count == 3);
    }
    // Reopening sees the grown page count and can allocate further.
    {
        auto inner = DbInner::open_existing(base, Options{});
        CHECK(inner.has_value());
        if (inner) {
            DbInner& db = *inner.value();
            CHECK(db.page_count() == 3);
            auto page = db.allocate_page();
            CHECK(page.has_value());
            CHECK(page.value() == 3);
            CHECK(db.shutdown().has_value());
        }
    }
    cleanup(base);
}

}  // namespace

int main() {
    create_shutdown_reopen_identity();
    exactly_one_file_is_corrupt();
    flipped_bytes_are_corrupt();
    options_and_allocator();

    if (failures != 0) {
        std::fprintf(stderr, "db_test: %d check(s) failed\n", failures);
        return 1;
    }
    std::puts("db_test: all checks passed");
    return 0;
}

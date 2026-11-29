// Phase 1 unit tests: buffer pool fetch/new_page, Clock victim
// selection under a scripted access pattern, dirty write-back,
// BufferFull, and checksum rejection on load (09 Phase 1 acceptance).
// Plain main() + checks, standard library only.

#include <cstdio>
#include <string>
#include <utility>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

#include "buffer_pool.hpp"
#include "disk_manager.hpp"
#include "file.hpp"
#include "page.hpp"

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
    return "/tmp/jomodb-pool-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    ::unlink(base.c_str());
    ::unlink((base + ".wal").c_str());
}

// A fresh disk manager over fresh files, with the given pages
// pre-written as sealed empty leaves carrying page LSN = id * 10, so
// tests can tell pages (and versions of pages) apart.
struct Fixture {
    std::string base;
    DiskManager disk;
};

Fixture make_fixture(const char* name, const std::vector<PageId>& pages) {
    const std::string base = scratch_path(name);
    cleanup(base);
    auto db_file = File::open(base, O_RDWR | O_CREAT | O_TRUNC);
    auto wal_file = File::open(base + ".wal", O_RDWR | O_CREAT | O_TRUNC);
    CHECK(db_file.has_value() && wal_file.has_value());
    DiskManager disk(std::move(db_file).value(),
                     std::move(wal_file).value(), /*wal_end=*/0);
    for (const PageId id : pages) {
        PageImage image;
        TreePage::init(image, PageType::kLeaf, 0,
                       std::span<const std::byte>{});
        TreePage page(image);
        page.set_page_lsn(id * 10);
        page.seal_checksum();
        CHECK(disk.write_page(id, image).has_value());
    }
    return Fixture{base, std::move(disk)};
}

Lsn disk_page_lsn(DiskManager& disk, PageId id) {
    PageImage image;
    auto read = disk.read_page(id, image);
    CHECK(read.has_value());
    return TreePage(image).page_lsn();
}

Lsn guard_page_lsn(PageGuard& guard) {
    return TreePage(guard.bytes()).page_lsn();
}

// Scripted Clock scenario on 3 frames (04 section 4). Load order
// fills frames 0,1,2 with pages 1,2,3 (hand back at 0, all ref bits
// set by the loads). The next miss sweeps a full revolution clearing
// ref bits, then evicts frame 0 (page 1). The miss after that starts
// at hand 1 and evicts page 2 — observable because page 2 is dirty:
// its new content reaches the disk exactly at that eviction. A
// recording WAL hook verifies it is called with page 2's LSN before
// the write lands. A final beat makes Clock's second chance
// decisive: the sweep reaches a just-touched page first, clears its
// ref bit, and evicts the next frame instead.
void clock_eviction_order() {
    Fixture fx = make_fixture("clock", {1, 2, 3, 4, 5});
    // Recording WAL hook: remembers every LSN it was called with,
    // plus the on-disk LSN of page 2 at the moment it was called
    // for page 2's write-back (LSN 222).
    std::vector<Lsn> hook_lsns;
    Lsn disk_lsn_at_hook_222 = 0;
    auto recording_hook = [&](Lsn lsn) -> Result<void> {
        hook_lsns.push_back(lsn);
        if (lsn == 222) {
            PageImage image;
            if (fx.disk.read_page(2, image).has_value()) {
                disk_lsn_at_hook_222 = TreePage(image).page_lsn();
            }
        }
        return Result<void>::ok();
    };
    BufferPool pool(fx.disk, 3, recording_hook);

    {
        auto g = pool.fetch(1, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 10);
    }
    {
        auto g = pool.fetch(2, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 20);
    }
    {
        auto g = pool.fetch(3, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 30);
    }
    // Make page 2 dirty with a new LSN; the cached copy shows the
    // new content, the disk copy stays at the old one.
    {
        auto g = pool.fetch(2, LatchMode::kWrite);
        CHECK(g.has_value());
        TreePage(g.value().bytes()).set_page_lsn(222);
        g.value().mark_dirty();
    }
    {
        auto g = pool.fetch(2, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 222);
    }
    CHECK(disk_page_lsn(fx.disk, 2) == 20);
    // Miss on page 4: the sweep clears all three ref bits on its
    // first revolution, then evicts frame 0 (page 1, clean — nothing
    // is written back).
    {
        auto g = pool.fetch(4, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 40);
    }
    CHECK(disk_page_lsn(fx.disk, 2) == 20);
    // A probe hit on page 3 (still cached; sets its ref bit). The
    // hand is at frame 1, whose ref bit was cleared by the sweep.
    {
        auto g = pool.fetch(3, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 30);
    }
    // Miss on page 1 (it was evicted above): the hand reaches frame
    // 1 first and evicts page 2 — dirty, so it is written back now.
    {
        auto g = pool.fetch(1, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 10);
    }
    CHECK(disk_page_lsn(fx.disk, 2) == 222);
    // The WAL hook ran exactly once so far — for page 2's
    // write-back, with the page's LSN — and at hook time the
    // on-disk page still carried the old LSN 20: the hook runs
    // before the write (04 section 5).
    CHECK(hook_lsns.size() == 1);
    if (!hook_lsns.empty()) CHECK(hook_lsns[0] == 222);
    CHECK(disk_lsn_at_hook_222 == 20);
    // Pages 3 and 4 were never evicted.
    {
        auto g = pool.fetch(3, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 30);
    }
    {
        auto g = pool.fetch(4, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 40);
    }
    // Second chance, decisively. Make page 1 dirty, then force a
    // sweep (miss on page 5) that passes page 1's frame and clears
    // its ref bit while evicting page 3. Then touch page 4, setting
    // its ref bit. The next miss starts the sweep at page 4's
    // frame: Clock clears the ref bit the touch just set and evicts
    // the NEXT frame — page 1, observable by its write-back — while
    // page 4 stays cached. A FIFO pool would evict page 4 (the
    // oldest load) at that miss and fail the write-back check.
    {
        auto g = pool.fetch(1, LatchMode::kWrite);
        CHECK(g.has_value());
        TreePage(g.value().bytes()).set_page_lsn(1111);
        g.value().mark_dirty();
    }
    {
        auto g = pool.fetch(5, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 50);
    }
    CHECK(disk_page_lsn(fx.disk, 1) == 10);
    {
        auto g = pool.fetch(4, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 40);
    }
    {
        auto g = pool.fetch(3, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 30);
    }
    CHECK(disk_page_lsn(fx.disk, 1) == 1111);
    {
        auto g = pool.fetch(4, LatchMode::kRead);
        CHECK(g.has_value());
        CHECK(guard_page_lsn(g.value()) == 40);
    }
    fx.disk.close_files();
    cleanup(fx.base);
}

void buffer_full_when_all_pinned() {
    Fixture fx = make_fixture("full", {1, 2, 3});
    BufferPool pool(fx.disk, 2, nullptr);

    auto r1 = pool.fetch(1, LatchMode::kWrite);
    auto r2 = pool.fetch(2, LatchMode::kWrite);
    CHECK(r1.has_value() && r2.has_value());
    PageGuard g1 = std::move(r1).value();
    PageGuard g2 = std::move(r2).value();
    CHECK(g1.active() && g2.active());
    auto g3 = pool.fetch(3, LatchMode::kRead);
    CHECK(!g3.has_value());
    CHECK(g3.error() == Error::BufferFull);

    // Releasing a pin makes room again.
    g1 = PageGuard{};
    auto g4 = pool.fetch(3, LatchMode::kRead);
    CHECK(g4.has_value());
    fx.disk.close_files();
    cleanup(fx.base);
}

void new_page_and_flush_all() {
    Fixture fx = make_fixture("newpage", {1, 2});
    BufferPool pool(fx.disk, 2, nullptr);

    // new_page: zero-filled, marked dirty by the pool itself.
    {
        auto g = pool.new_page(9, LatchMode::kWrite);
        CHECK(g.has_value());
        bool all_zero = true;
        for (const std::byte b : g.value().bytes()) {
            if (b != std::byte{0}) all_zero = false;
        }
        CHECK(all_zero);
        TreePage(g.value().bytes()).set_page_lsn(99);
    }
    CHECK(pool.flush_all().has_value());
    CHECK(disk_page_lsn(fx.disk, 9) == 99);
    {
        PageImage image;
        CHECK(fx.disk.read_page(9, image).has_value());
        CHECK(TreePage::verify_checksum(image));
    }

    // A fetch-made dirty page reaches disk only at flush_all.
    {
        auto g = pool.fetch(1, LatchMode::kWrite);
        CHECK(g.has_value());
        TreePage(g.value().bytes()).set_page_lsn(111);
        g.value().mark_dirty();
    }
    CHECK(disk_page_lsn(fx.disk, 1) == 10);
    CHECK(pool.flush_all().has_value());
    CHECK(disk_page_lsn(fx.disk, 1) == 111);
    fx.disk.close_files();
    cleanup(fx.base);
}

void corrupt_page_rejected_on_load() {
    Fixture fx = make_fixture("corrupt", {1, 6});
    // Flip a byte in page 6's on-disk copy.
    auto raw = File::open(fx.base, O_RDWR);
    CHECK(raw.has_value());
    if (raw) {
        const std::byte flip = std::byte{0xAB};
        CHECK(raw.value()
                  .write_at(6 * kPageSize + 100,
                            std::span<const std::byte>(&flip, 1))
                  .has_value());
        raw.value().close();
    }
    BufferPool pool(fx.disk, 2, nullptr);
    auto bad = pool.fetch(6, LatchMode::kRead);
    CHECK(!bad.has_value());
    CHECK(bad.error() == Error::Corrupt);
    // The pool is still usable for good pages.
    auto good = pool.fetch(1, LatchMode::kRead);
    CHECK(good.has_value());
    fx.disk.close_files();
    cleanup(fx.base);
}

}  // namespace

int main() {
    clock_eviction_order();
    buffer_full_when_all_pinned();
    new_page_and_flush_all();
    corrupt_page_rejected_on_load();

    if (failures != 0) {
        std::fprintf(stderr, "buffer_pool_test: %d check(s) failed\n",
                     failures);
        return 1;
    }
    std::puts("buffer_pool_test: all checks passed");
    return 0;
}

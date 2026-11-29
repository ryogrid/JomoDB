#pragma once

// DbInner: the shared internal state behind the Db handle (decision
// D12). Holds the disk manager, the buffer pool, and the cached meta
// page fields; the page allocator lives here (02 section 6), and the
// root latch guards the in-memory root PageId (01 section 4). The
// log manager and lock manager join in later phases.

#include <atomic>
#include <memory>
#include <mutex>
#include <shared_mutex>
#include <string>

#include "buffer_pool.hpp"
#include "disk_manager.hpp"
#include "jomodb/jomodb.hpp"
#include "page.hpp"

namespace jomodb {

struct DbInner {
    // Create path: both files are new. Plain open path: both files
    // exist; reads back the meta page and verifies the meta and root
    // page checksums. No recovery yet (Phase 3).
    static Result<std::shared_ptr<DbInner>> create(const std::string& path,
                                                   const Options& options);
    static Result<std::shared_ptr<DbInner>> open_existing(
        const std::string& path, const Options& options);

    DbInner(DiskManager&& disk_manager, std::size_t frame_count,
            MetaPage meta, std::string path);
    DbInner(const DbInner&) = delete;
    DbInner& operator=(const DbInner&) = delete;
    // Best-effort close if close() was never called (07 section 1).
    ~DbInner();

    // The close protocol of 07 section 1 / D3, minus the transaction
    // force-rollback (no transactions exist before Phase 3): write
    // back all dirty pages, sync the DB file, flush the WAL, close
    // both files. Idempotent.
    Result<void> close();
    bool is_closed() const { return closed_.load(); }

    // Page allocator (02 section 6): hands out meta.page_count as
    // the new PageId, increments it and rewrites the meta page (a
    // direct positioned write, not through the buffer pool). The
    // caller formats the page itself via BufferPool::new_page.
    Result<PageId> allocate_page();

    // Root pointer (01 section 4): the in-memory copy is
    // authoritative while the DB is open and is guarded by the root
    // latch (a std::shared_mutex held only to copy or swap the ID —
    // it never guards page bytes). root_page_id() copies the ID out
    // under a shared lock.
    PageId root_page_id() const;
    // Root installation (03 section 5): under the root latch's
    // exclusive lock, if the current root is still `expected`, swap
    // it to `new_root` and rewrite the meta page; returns ok(true)
    // if the swap happened, ok(false) if the root had already
    // changed (the caller then posts its separator by re-descent
    // instead, and the prepared root page becomes unreachable).
    Result<bool> swap_root_page_id(PageId expected, PageId new_root);
    std::uint64_t page_count() const;

    DiskManager disk;
    BufferPool pool;

  private:
    // Precondition: allocator_mutex_ held (or the object is still
    // being constructed).
    Result<void> write_meta_locked();

    std::string path_;
    MetaPage meta_;
    PageId root_id_;
    mutable std::shared_mutex root_latch_;
    mutable std::mutex allocator_mutex_;
    std::mutex close_mutex_;
    std::atomic<bool> closed_{false};
    bool close_attempted_ = false;  // under close_mutex_
};

}  // namespace jomodb

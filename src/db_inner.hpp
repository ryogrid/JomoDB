#pragma once

// DbInner: the shared internal state behind the Db handle (decision
// D12). Holds the disk manager, the log manager, the buffer pool,
// and the lock manager; the page allocator lives here (02
// section 6), the root latch guards the in-memory root PageId
// (01 section 4), and a registry tracks live transactions so
// close() can force-roll-back the ones still active (06 section 1).

#include <atomic>
#include <memory>
#include <mutex>
#include <shared_mutex>
#include <string>
#include <unordered_set>

#include "buffer_pool.hpp"
#include "disk_manager.hpp"
#include "jomodb/jomodb.hpp"
#include "lock_manager.hpp"
#include "log_manager.hpp"
#include "page.hpp"
#include "tx_state.hpp"

namespace jomodb {

struct DbInner {
    // Create path: both files are new. Open path: both files
    // exist; reads back the meta page, analyzes the WAL, and runs
    // recovery (05 section 5) before returning.
    static Result<std::shared_ptr<DbInner>> create(const std::string& path,
                                                   const Options& options);
    static Result<std::shared_ptr<DbInner>> open_existing(
        const std::string& path, const Options& options);

    // `log_start` is the log manager's starting offset (0 for a new
    // database, recovery's valid_log_end when reopening) and
    // `tx_id_seed` the first transaction ID to hand out (past every
    // ID the WAL already mentions, so IDs never repeat while their
    // records are in the never-truncated log).
    DbInner(DiskManager&& disk_manager, std::size_t frame_count,
            MetaPage meta, std::string path, Lsn log_start,
            std::uint64_t tx_id_seed);
    DbInner(const DbInner&) = delete;
    DbInner& operator=(const DbInner&) = delete;
    // Best-effort close if close() was never called (07 section 1).
    ~DbInner();

    // The close protocol of 07 section 1 / D3: force-roll-back
    // every still-active transaction, write back all dirty pages,
    // sync the DB file, flush and sync the WAL, close both files.
    // Idempotent.
    Result<void> close();
    bool is_closed() const { return closed_.load(); }

    // Page allocator (02 section 6): hands out meta.page_count as
    // the new PageId, increments it and rewrites the meta page (a
    // direct positioned write, not through the buffer pool). The
    // caller formats the page itself via BufferPool::new_page.
    Result<PageId> allocate_page();

    // Transaction IDs come from this counter (06 section 1). The
    // meta page's next_tx_id is refreshed from it whenever the meta
    // page is rewritten, and the open path seeds the counter past
    // the WAL's maximum, so an ID is never reused.
    TxId allocate_tx_id() { return next_tx_id_.fetch_add(1); }

    // Live-transaction registry (06 section 1): Db::begin
    // registers, ~Tx unregisters. close() force-rolls-back every
    // registered transaction that is still active.
    void register_tx(TxState* state);
    void unregister_tx(TxState* state);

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
    LogManager log;
    BufferPool pool;
    LockManager locks;

  private:
    // Precondition: allocator_mutex_ held (or the object is still
    // being constructed).
    Result<void> write_meta_locked();
    // Snapshots the registry and aborts every still-active
    // transaction in it (the abort procedure of tx.cpp).
    void force_rollback_all();

    std::string path_;
    MetaPage meta_;
    PageId root_id_;
    mutable std::shared_mutex root_latch_;
    mutable std::mutex allocator_mutex_;
    std::mutex close_mutex_;
    std::atomic<bool> closed_{false};
    bool close_attempted_ = false;  // under close_mutex_
    std::atomic<std::uint64_t> next_tx_id_{1};
    mutable std::mutex registry_mutex_;
    std::unordered_set<TxState*> registry_;  // under registry_mutex_
};

}  // namespace jomodb

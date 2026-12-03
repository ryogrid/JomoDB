#pragma once

// DbInner: the shared internal state behind the Db handle (decision
// D12). Holds the disk manager, the log manager, the buffer pool,
// and the lock manager; the page allocator lives here (02
// section 6), the root latch guards the in-memory root PageId
// (01 section 4), and a registry tracks live transactions so
// the internal close() can force-roll-back the ones still
// active and shutdown() can abort and account for every one of
// them (06 section 1).

#include <atomic>
#include <memory>
#include <mutex>
#include <shared_mutex>
#include <string>
#include <unordered_set>

#include "storage/buffer_pool.hpp"
#include "storage/disk_manager.hpp"
#include "jomodb/jomodb.hpp"
#include "tx/lock_manager.hpp"
#include "wal/log_manager.hpp"
#include "storage/page.hpp"
#include "recovery/recovery.hpp"
#include "core/tx_state.hpp"

namespace jomodb {

// What one open attempt learned before it failed (or succeeded).
// The D8(b) rebuild decision (05 section 7) is made from this:
// whether the failure was a torn/corrupt DB page — the rebuild
// trigger — and, once analysis has run, the WAL facts a rebuild
// would replay from.
struct OpenDiagnostics {
    bool torn_page = false;
    bool have_analysis = false;
    WalAnalysis analysis;
};

struct DbInner {
    // Create path: both files are new. Open path: both files
    // exist; reads back the meta page, analyzes the WAL, and runs
    // recovery (05 section 5) before returning. If the attempt
    // trips over a torn DB page, open_existing falls back to the
    // D8(b) rebuild (05 section 7): a fresh DB file replayed
    // from the WAL, atomically swapped in, then opened normally.
    static std::expected<std::shared_ptr<DbInner>, ErrorState> create(const std::string& path,
                                                   const Options& options);
    static std::expected<std::shared_ptr<DbInner>, ErrorState> open_existing(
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
    // Best-effort internal close if shutdown() never succeeded
    // (07 section 1).
    ~DbInner();

    // The graceful shutdown protocol of 07 section 1 — since
    // D17 the ONLY public termination operation: enter the
    // closing state FIRST (so no new transaction can begin),
    // abort every still-active transaction, verify that none
    // remains active, write back all dirty pages and sync the
    // DB file, and only then append a Checkpoint record to the
    // WAL and flush the WAL — the record certifies a recovery
    // point that is already true when it lands (05 section 2).
    // On success the files are then closed and the instance is
    // fully terminated (the destructor's internal close()
    // becomes a no-op). A successful shutdown is idempotent; a
    // failed one returns the first error encountered, leaves
    // the Db closing WITH THE FILES STILL OPEN, and may be
    // retried.
    std::expected<void, ErrorState> shutdown();
    bool is_closed() const { return closed_.load(); }
    // The closing state (shutdown semantics, 07 section 1): set
    // before the abort pass, it refuses new transactions at the
    // transaction layer (Db::begin, Tx::check_usable) while the
    // tree layer — which refuses raw operations only once
    // closed_ is set — stays usable for the aborts' undo. closed_
    // is set when the abort pass is done, exactly as in close().
    bool is_closing() const { return closing_.load(); }

    // Page allocator (02 section 6): hands out meta.page_count as
    // the new PageId, increments it and rewrites the meta page (a
    // direct positioned write, not through the buffer pool). The
    // caller formats the page itself via BufferPool::new_page.
    std::expected<PageId, ErrorState> allocate_page();

    // Transaction IDs come from this counter (06 section 1). The
    // meta page's next_tx_id is refreshed from it whenever the meta
    // page is rewritten, and the open path seeds the counter past
    // the WAL's maximum, so an ID is never reused.
    TxId allocate_tx_id() { return next_tx_id_.fetch_add(1); }

    // Live-transaction registry (06 section 1): Db::begin
    // registers, ~Tx unregisters. The internal close()
    // force-rolls-back every registered transaction that is
    // still active; shutdown() aborts them and verifies through
    // active_tx_count() that none remains active. Registration
    // re-checks the closing / closed state under the registry
    // mutex: once shutdown() (or the internal close()) has set
    // it, no registration can slip in behind the abort pass — a
    // begin() that loses that race fails with
    // Error::DbClosed instead.
    bool try_register_tx(TxState* state);
    void unregister_tx(TxState* state);
    std::size_t active_tx_count();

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
    std::expected<bool, ErrorState> swap_root_page_id(PageId expected, PageId new_root);
    std::uint64_t page_count() const;

    DiskManager disk;
    LogManager log;
    BufferPool pool;
    LockManager locks;

  private:
    // The internal close protocol of 07 section 1 (D3, as
    // amended by D17): force-roll-back every still-active
    // transaction, write back all dirty pages, sync the DB
    // file, flush and sync the WAL, close both files.
    // Idempotent. Not part of the public API: it is the
    // destructor's best-effort fallback and the open paths'
    // cleanup; programs terminate a Db with shutdown().
    std::expected<void, ErrorState> close();

    // One open attempt against the files as they stand; fills
    // `diag` with the rebuild decision's inputs. open_existing
    // wraps this with the D8(b) fallback.
    static std::expected<std::shared_ptr<DbInner>, ErrorState> open_existing_once(
        const std::string& path, const Options& options,
        OpenDiagnostics& diag);
    // The D8(b) rebuild (05 section 7): build a fresh DB file at
    // path + ".rebuild" holding exactly the committed state of
    // `analysis`' valid prefix, sync it, and atomically rename
    // it over the original (plus a directory sync). The original
    // file is never modified in place; on any failure it stands
    // untouched and the partial .rebuild file is simply left for
    // the next attempt to discard.
    static std::expected<void, ErrorState> rebuild_from_log(
        const std::string& path, const Options& options,
        const WalAnalysis& analysis);

    // Precondition: allocator_mutex_ held (or the object is still
    // being constructed).
    std::expected<void, ErrorState> write_meta_locked();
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
    std::atomic<bool> closing_{false};
    bool close_attempted_ = false;     // under close_mutex_
    bool shutdown_done_ = false;       // under close_mutex_
    std::atomic<std::uint64_t> next_tx_id_{1};
    mutable std::mutex registry_mutex_;
    std::unordered_set<TxState*> registry_;  // under registry_mutex_
};

}  // namespace jomodb

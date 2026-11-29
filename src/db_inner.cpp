#include "db_inner.hpp"

#include <algorithm>
#include <utility>
#include <vector>

#include <fcntl.h>

#include "log_record.hpp"
#include "recovery.hpp"

namespace jomodb {
namespace {

// NOTES (Phase 1 choices, design-silent):
// - created-with version encodes the library version as
//   (major << 32) | minor in the meta page's 8-byte field.
// - next_tx_id starts at 1; TxId 0 stays unused so it can double as
//   a "none" sentinel in later phases.
// - The create path syncs both files once at the end, so a database
//   whose open() reported success is durable as initialized.
constexpr std::uint64_t kCreatedWithVersion =
    (static_cast<std::uint64_t>(kVersionMajor) << 32) |
    static_cast<std::uint64_t>(kVersionMinor);

constexpr PageId kInitialRootPageId = 1;

std::expected<void, ErrorState> check_options(const Options& options) {
    if (options.frame_count == 0) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    return {};
}

}  // namespace

DbInner::DbInner(DiskManager&& disk_manager, std::size_t frame_count,
                 MetaPage meta, std::string path, Lsn log_start,
                 std::uint64_t tx_id_seed)
    : disk(std::move(disk_manager)),
      log(disk, log_start),
      pool(disk, frame_count,
           // The WAL rule (04 section 5): before a dirty page is
           // written back, the WAL is flushed up to the page's LSN.
           // The lambda only runs on write-back, after construction
           // has completed and `log` exists.
           [this](Lsn lsn) { return log.flush_up_to(lsn); }),
      path_(std::move(path)),
      meta_(meta),
      root_id_(meta.root_page_id),
      next_tx_id_(tx_id_seed) {}

DbInner::~DbInner() {
    // Best-effort attempt at the close protocol; a destructor
    // cannot report errors, so the result is discarded (07
    // section 1). close() is idempotent, so this is unconditional:
    // after a shutdown() the closing state is already set, but the
    // file-closing half of the protocol is still owed, and only
    // close() performs it.
    auto result = close();
    (void)result;
}

std::expected<std::shared_ptr<DbInner>, ErrorState> DbInner::create(const std::string& path,
                                                 const Options& options) {
    auto valid = check_options(options);
    if (!valid) {
        return std::unexpected(valid.error());
    }
    auto db_file = File::open(path, O_RDWR | O_CREAT);
    if (!db_file) {
        return std::unexpected(db_file.error());
    }
    auto wal_file = File::open(path + ".wal", O_RDWR | O_CREAT);
    if (!wal_file) {
        return std::unexpected(wal_file.error());
    }

    MetaPage meta;
    meta.root_page_id = kInitialRootPageId;
    meta.page_count = kInitialRootPageId + 1;  // meta page + root leaf
    meta.next_tx_id = 1;
    meta.created_with_version = kCreatedWithVersion;

    PageImage meta_image;
    encode_meta_page(meta, meta_image);
    auto meta_written = db_file.value().write_at(0, meta_image);
    if (!meta_written) {
        return std::unexpected(meta_written.error());
    }

    PageImage root_image;
    TreePage::init(root_image, PageType::kLeaf, /*level=*/0,
                   std::span<const std::byte>{});
    TreePage(root_image).seal_checksum();
    auto root_written =
        db_file.value().write_at(kInitialRootPageId * kPageSize, root_image);
    if (!root_written) {
        return std::unexpected(root_written.error());
    }
    auto db_synced = db_file.value().sync();
    if (!db_synced) {
        return std::unexpected(db_synced.error());
    }
    auto wal_synced = wal_file.value().sync();
    if (!wal_synced) {
        return std::unexpected(wal_synced.error());
    }

    DiskManager disk_manager(std::move(db_file).value(),
                             std::move(wal_file).value(), /*wal_end=*/0);
    auto inner = std::make_shared<DbInner>(std::move(disk_manager),
                                           options.frame_count, meta, path,
                                           /*log_start=*/0, /*tx_id_seed=*/1);
    return inner;
}

std::expected<std::shared_ptr<DbInner>, ErrorState> DbInner::open_existing(
    const std::string& path, const Options& options) {
    auto valid = check_options(options);
    if (!valid) {
        return std::unexpected(valid.error());
    }
    auto db_file = File::open(path, O_RDWR);
    if (!db_file) {
        return std::unexpected(db_file.error());
    }
    auto wal_file = File::open(path + ".wal", O_RDWR);
    if (!wal_file) {
        return std::unexpected(wal_file.error());
    }

    auto db_size = db_file.value().size();
    if (!db_size) {
        return std::unexpected(db_size.error());
    }
    if (db_size.value() < kPageSize || db_size.value() % kPageSize != 0) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }

    PageImage meta_image;
    auto meta_read = db_file.value().read_at(0, meta_image);
    if (!meta_read) {
        return std::unexpected(meta_read.error());
    }
    auto meta_decoded = decode_meta_page(meta_image);
    if (!meta_decoded) {
        return std::unexpected(meta_decoded.error());
    }
    MetaPage meta = meta_decoded.value();
    // A crash may have lost the last meta write: the effective page
    // count is the larger of the two (02 section 2).
    const std::uint64_t file_pages = db_size.value() / kPageSize;
    if (file_pages > meta.page_count) meta.page_count = file_pages;
    if (meta.root_page_id == kMetaPageId ||
        meta.root_page_id >= meta.page_count) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }

    // Plain open path (no recovery until Phase 3): verify the root
    // page's checksum before trusting it.
    PageImage root_image;
    auto root_read = db_file.value().read_at(meta.root_page_id * kPageSize,
                                             root_image);
    if (!root_read) {
        return std::unexpected(root_read.error());
    }
    if (!TreePage::verify_checksum(root_image)) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }

    auto wal_size = wal_file.value().size();
    if (!wal_size) {
        return std::unexpected(wal_size.error());
    }

    // Recovery phase 1 — analysis (05 section 5): scan the WAL,
    // verify CRCs, find the committed set, the losers, and the end
    // of the valid prefix (the torn tail after it is ignored and
    // will be overwritten by the next append).
    auto analysis = analyze_wal(wal_file.value(), wal_size.value());
    if (!analysis) {
        return std::unexpected(analysis.error());
    }
    // The valid prefix is about to become the log manager's
    // starting watermark (written and flushed): sync the file once
    // so that claim is durable before recovery trusts it.
    auto wal_synced = wal_file.value().sync();
    if (!wal_synced) {
        return std::unexpected(wal_synced.error());
    }
    // Transaction IDs must never repeat while their records are in
    // the never-truncated WAL: seed past both the meta counter and
    // the largest ID the log mentions.
    const std::uint64_t tx_id_seed =
        std::max(meta.next_tx_id, analysis.value().max_tx_id + 1);

    DiskManager disk_manager(std::move(db_file).value(),
                             std::move(wal_file).value(),
                             analysis.value().valid_log_end);
    auto inner = std::make_shared<DbInner>(
        std::move(disk_manager), options.frame_count, meta, path,
        analysis.value().valid_log_end, tx_id_seed);

    // Recovery phases 2–3 — redo committed after-images, undo
    // losers (05 section 5). A checksum failure during replay is a
    // torn DB page: Error::Corrupt (05 section 7).
    auto recovered = run_recovery(*inner, analysis.value());
    if (!recovered) {
        return std::unexpected(recovered.error());
    }
    return inner;
}

std::expected<void, ErrorState> DbInner::write_meta_locked() {
    // Keep the persisted counter fresh from the live one, so a
    // reopen resumes past every ID handed out so far (the WAL scan
    // at open is the other, dominant term of the seed).
    meta_.next_tx_id = next_tx_id_.load();
    PageImage image;
    encode_meta_page(meta_, image);
    return disk.write_page(kMetaPageId, image);
}

bool DbInner::try_register_tx(TxState* state) {
    std::lock_guard<std::mutex> lock(registry_mutex_);
    // Re-checked under the mutex: shutdown() stores closing_
    // before it snapshots the registry under this same mutex, so
    // a registration either lands in that snapshot (and is
    // aborted with the rest) or observes the closing state and
    // fails. No third outcome is possible.
    if (closing_.load() || closed_.load()) return false;
    registry_.insert(state);
    return true;
}

void DbInner::unregister_tx(TxState* state) {
    std::lock_guard<std::mutex> lock(registry_mutex_);
    registry_.erase(state);
}

std::size_t DbInner::active_tx_count() {
    std::lock_guard<std::mutex> lock(registry_mutex_);
    std::size_t count = 0;
    for (const TxState* state : registry_) {
        if (state->phase == TxState::Phase::kActive) ++count;
    }
    return count;
}

void DbInner::force_rollback_all() {
    std::vector<TxState*> snapshot;
    {
        std::lock_guard<std::mutex> lock(registry_mutex_);
        snapshot.assign(registry_.begin(), registry_.end());
    }
    for (TxState* state : snapshot) {
        if (state->phase == TxState::Phase::kActive) {
            // Best-effort, like ~Tx: close proceeds regardless, and
            // recovery finishes any incomplete undo (06 section 4).
            auto aborted = abort_transaction(*state);
            (void)aborted;
        }
    }
}

std::expected<PageId, ErrorState> DbInner::allocate_page() {
    if (closed_.load()) return std::unexpected(ErrorState{Error::DbClosed});
    std::lock_guard<std::mutex> lock(allocator_mutex_);
    // Re-check under the mutex: close() may have run between the
    // fast-path check above and taking the allocator lock, and
    // allocating into a closing database must not slip through.
    if (closed_.load()) return std::unexpected(ErrorState{Error::DbClosed});
    const PageId id = meta_.page_count;
    meta_.page_count += 1;
    auto written = write_meta_locked();
    if (!written) {
        meta_.page_count -= 1;  // the allocation did not happen
        return std::unexpected(written.error());
    }
    return id;
}

PageId DbInner::root_page_id() const {
    std::shared_lock<std::shared_mutex> lock(root_latch_);
    return root_id_;
}

std::expected<bool, ErrorState> DbInner::swap_root_page_id(PageId expected, PageId new_root) {
    std::unique_lock<std::shared_mutex> lock(root_latch_);
    if (root_id_ != expected) return false;
    {
        // Persist the new root in the meta page (a direct positioned
        // write, like the allocator's). Lock order is root latch ->
        // allocator mutex; no path takes them in the reverse order.
        std::lock_guard<std::mutex> alloc_lock(allocator_mutex_);
        meta_.root_page_id = new_root;
        auto written = write_meta_locked();
        if (!written) {
            meta_.root_page_id = expected;  // the swap did not happen
            return std::unexpected(written.error());
        }
    }
    root_id_ = new_root;
    return true;
}

std::uint64_t DbInner::page_count() const {
    std::lock_guard<std::mutex> lock(allocator_mutex_);
    return meta_.page_count;
}

std::expected<void, ErrorState> DbInner::close() {
    std::lock_guard<std::mutex> lock(close_mutex_);
    if (close_attempted_) return {};
    close_attempted_ = true;

    // Enter the closing state first, so no new transaction can
    // begin while the roll-back below runs (the tree stays usable
    // for the undo until closed_ is set).
    closing_.store(true);
    // Force-roll-back first, while the tree and the WAL are still
    // usable (07 section 1); only then is the Db marked closed.
    force_rollback_all();
    closed_.store(true);

    std::expected<void, ErrorState> first_error = {};
    auto flushed = pool.flush_all();
    if (!flushed && first_error) first_error = flushed;
    auto synced = disk.sync_db();
    if (!synced && first_error) first_error = synced;
    // Flush and sync the WAL through the log manager: everything
    // appended up to next_lsn becomes durable.
    auto wal_flushed = log.flush_up_to(log.next_lsn());
    if (!wal_flushed && first_error) first_error = wal_flushed;
    disk.close_files();
    return first_error;
}

std::expected<void, ErrorState> DbInner::shutdown() {
    std::lock_guard<std::mutex> lock(close_mutex_);
    if (shutdown_done_) return {};
    if (close_attempted_) {
        // close() already ran its protocol and closed the files:
        // the verified protocol below — and in particular its
        // Checkpoint record — can no longer be performed.
        return std::unexpected(ErrorState{Error::DbClosed});
    }

    // Step 1a: enter the closing state FIRST, before any abort.
    // From here on Db::begin fails with Error::DbClosed (and
    // try_register_tx closes the registration race) and every Tx
    // operation answers DbClosed through check_usable. The tree
    // layer is deliberately NOT sealed yet — it refuses raw
    // operations only once closed_ is set, and the aborts below
    // still need it for their undo (the same reason close()
    // rolls back before marking closed). closed_ is set right
    // after the verification in step 1c.
    closing_.store(true);

    std::expected<void, ErrorState> first_error = {};

    // Step 1b: abort every still-active transaction, with the
    // same procedure close()'s force-roll-back uses (Abort
    // record, write-set undo, lock release — tx.cpp). Unlike
    // force_rollback_all, errors are collected: a transaction is
    // finished regardless of them (recovery completes any partial
    // undo), but shutdown reports the first one rather than
    // claiming a clean stop. On a poisoned Db the aborts' WAL
    // appends are exactly what fails; the flush below is still
    // owed its honest attempt.
    {
        std::vector<TxState*> snapshot;
        {
            std::lock_guard<std::mutex> registry_lock(registry_mutex_);
            snapshot.assign(registry_.begin(), registry_.end());
        }
        for (TxState* state : snapshot) {
            if (state->phase == TxState::Phase::kActive) {
                auto aborted = abort_transaction(*state);
                if (!aborted && first_error) first_error = aborted;
            }
        }
    }

    // Step 1c: confirm the active count is zero — verified, not
    // inferred from step 1b. Unreachable by construction
    // (registrations are refused once the closing state is set,
    // and abort_transaction marks every state it touches
    // kAborted); if it ever fired, flushing on a false premise
    // would be worse than refusing.
    const std::size_t remaining = active_tx_count();
    assert(remaining == 0);
    if (remaining != 0) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    // The abort pass is done and verified: seal the tree layer
    // before flushing, as close() does after its roll-back.
    closed_.store(true);

    // Step 2: write back all dirty pages (the buffer pool applies
    // the WAL rule per page, through the log manager) and sync
    // the DB file. After this the DB file is durable and holds
    // the full committed state up to the current log end.
    auto flushed = pool.flush_all();
    if (!flushed && first_error) first_error = flushed;
    auto synced = disk.sync_db();
    if (!synced && first_error) first_error = synced;

    // Step 3: only now — with the claim already true — append the
    // Checkpoint record and flush the WAL so the certificate is
    // durable. Its payload is the recovery point: the log end the
    // DB file was just made durable through, which is also the
    // record's own LSN (nothing can append after the closing
    // state was set and the last active transaction aborted).
    // Written only when step 2 succeeded: a certificate for a
    // flush that failed would be a durable falsehood, while a
    // missing certificate is always safe — recovery ignores the
    // record and replays the log in full (05 section 5).
    if (flushed && synced) {
        LogRecord record;
        record.type = LogRecordType::kCheckpoint;
        record.tx_id = 0;
        record.prev_lsn = 0;
        record.checkpoint_lsn = log.next_lsn();
        const auto encoded = encode_log_record(record);
        auto appended = log.append(encoded);
        if (!appended) {
            if (first_error) {
                first_error = std::unexpected(appended.error());
            }
        } else {
            assert(appended.value() == record.checkpoint_lsn);
            auto wal_flushed =
                log.flush_up_to(appended.value() + encoded.size());
            if (!wal_flushed && first_error) first_error = wal_flushed;
        }
    }

    if (!first_error) return first_error;
    shutdown_done_ = true;
    return {};
}

}  // namespace jomodb

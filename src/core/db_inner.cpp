#include "core/db_inner.hpp"

#include <algorithm>
#include <cerrno>
#include <filesystem>
#include <system_error>
#include <utility>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

#include "wal/log_record.hpp"
#include "recovery/recovery.hpp"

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
    // Best-effort attempt at the internal close protocol; a
    // destructor cannot report errors, so the result is
    // discarded (07 section 1). close() is idempotent, so this
    // is unconditional: after a successful shutdown(),
    // close_attempted_ is already set and this is a no-op;
    // after a failed shutdown — or none — the flush-and-release
    // half of termination is still owed, and only close()
    // performs it.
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

std::expected<std::shared_ptr<DbInner>, ErrorState> DbInner::open_existing_once(
    const std::string& path, const Options& options,
    OpenDiagnostics& diag) {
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
        // File geometry, not a torn page: the rebuild trigger of
        // 05 section 7 does not cover it (a page-multiple size is
        // a precondition of the page layer itself).
        return std::unexpected(ErrorState{Error::Corrupt});
    }

    auto wal_size = wal_file.value().size();
    if (!wal_size) {
        return std::unexpected(wal_size.error());
    }

    // Recovery phase 1 — analysis (05 section 5) runs before the
    // meta page is trusted, so the diagnostics carry the WAL
    // facts even when the meta page turns out to be torn (the
    // D8(b) rebuild decision needs them, and analysis is a pure
    // read scan): scan the WAL, verify CRCs, find the committed
    // set, the losers, and the end of the valid prefix (the torn
    // tail after it is ignored and will be overwritten by the
    // next append).
    auto analysis = analyze_wal(wal_file.value(), wal_size.value());
    if (!analysis) {
        return std::unexpected(analysis.error());
    }
    diag.have_analysis = true;
    diag.analysis = analysis.value();

    PageImage meta_image;
    auto meta_read = db_file.value().read_at(0, meta_image);
    if (!meta_read) {
        return std::unexpected(meta_read.error());
    }
    auto meta_decoded = decode_meta_page(meta_image);
    if (!meta_decoded) {
        // A torn meta page (checksum/magic/version failure) —
        // a D8(b) rebuild trigger (05 section 7).
        diag.torn_page = true;
        return std::unexpected(meta_decoded.error());
    }
    MetaPage meta = meta_decoded.value();
    // A crash may have lost the last meta write: the effective page
    // count is the larger of the two (02 section 2).
    const std::uint64_t file_pages = db_size.value() / kPageSize;
    if (file_pages > meta.page_count) meta.page_count = file_pages;
    if (meta.root_page_id == kMetaPageId ||
        meta.root_page_id >= meta.page_count) {
        // Structural inconsistency in a checksum-valid meta page:
        // not a torn page, no rebuild (05 section 7).
        return std::unexpected(ErrorState{Error::Corrupt});
    }

    // Verify the root page's checksum before trusting it; a
    // failure here is a torn data page — a D8(b) rebuild trigger.
    PageImage root_image;
    auto root_read = db_file.value().read_at(meta.root_page_id * kPageSize,
                                             root_image);
    if (!root_read) {
        return std::unexpected(root_read.error());
    }
    if (!TreePage::verify_checksum(root_image)) {
        diag.torn_page = true;
        return std::unexpected(ErrorState{Error::Corrupt});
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
    // losers (05 section 5). A checksum failure during replay is
    // a torn DB page: Error::Corrupt, and a D8(b) rebuild
    // trigger (05 section 7).
    auto recovered = run_recovery(*inner, analysis.value());
    if (!recovered) {
        if (recovered.error().error == Error::Corrupt) {
            diag.torn_page = true;
        }
        return std::unexpected(recovered.error());
    }
    return inner;
}

std::expected<void, ErrorState> DbInner::rebuild_from_log(
    const std::string& path, const Options& options,
    const WalAnalysis& analysis) {
    const std::string rebuild_path = path + ".rebuild";
    // A leftover .rebuild file from an interrupted earlier
    // attempt is garbage by definition (it was never renamed
    // over the original): discard it before starting.
    {
        std::error_code ec;
        std::filesystem::remove(rebuild_path, ec);
    }
    auto rebuild_file = File::open(rebuild_path, O_RDWR | O_CREAT | O_TRUNC);
    if (!rebuild_file) {
        return std::unexpected(rebuild_file.error());
    }
    auto wal_file = File::open(path + ".wal", O_RDWR);
    if (!wal_file) {
        return std::unexpected(wal_file.error());
    }

    // Initialize the fresh file exactly as the create path does
    // (meta page + empty root leaf). The meta's next_tx_id is
    // seeded past the WAL's maximum: the rebuilt database's
    // history is the WAL's, so its IDs continue from there (the
    // open that follows re-derives the same seed from the scan).
    MetaPage meta;
    meta.root_page_id = kInitialRootPageId;
    meta.page_count = kInitialRootPageId + 1;  // meta page + root leaf
    meta.next_tx_id = analysis.max_tx_id + 1;
    meta.created_with_version = kCreatedWithVersion;

    PageImage meta_image;
    encode_meta_page(meta, meta_image);
    auto meta_written = rebuild_file.value().write_at(0, meta_image);
    if (!meta_written) {
        return std::unexpected(meta_written.error());
    }
    PageImage root_image;
    TreePage::init(root_image, PageType::kLeaf, /*level=*/0,
                   std::span<const std::byte>{});
    TreePage(root_image).seal_checksum();
    auto root_written = rebuild_file.value().write_at(
        kInitialRootPageId * kPageSize, root_image);
    if (!root_written) {
        return std::unexpected(root_written.error());
    }
    auto synced = rebuild_file.value().sync();
    if (!synced) {
        return std::unexpected(synced.error());
    }

    // Replay over a temporary DbInner whose DB file is the fresh
    // file and whose log manager starts at valid_log_end against
    // the SAME WAL. Page LSN rule (05 section 7): replay stamps
    // pages with the applied records' end offsets (≤
    // valid_log_end), exactly as recovery's redo does, so every
    // rebuilt page's LSN is already covered by the durable
    // prefix — the WAL rule accepts the pages for write-back
    // with no flush, and appends continue at valid_log_end into
    // the same, never-truncated WAL.
    DiskManager disk_manager(std::move(rebuild_file).value(),
                             std::move(wal_file).value(),
                             analysis.valid_log_end);
    auto inner = std::make_shared<DbInner>(
        std::move(disk_manager), options.frame_count, meta, path,
        analysis.valid_log_end, analysis.max_tx_id + 1);
    auto replayed = replay_committed(*inner, analysis);
    if (!replayed) {
        inner.reset();  // destructor: benign close of the temp file
        return std::unexpected(replayed.error());
    }
    auto flushed = inner->pool.flush_all();
    if (!flushed) {
        inner.reset();
        return std::unexpected(flushed.error());
    }
    auto db_synced = inner->disk.sync_db();
    if (!db_synced) {
        inner.reset();
        return std::unexpected(db_synced.error());
    }
    // Release both files before the rename. Destroying the temp
    // inner runs the close protocol over the rebuild file —
    // a flush of an already-clean pool and a WAL flush up to
    // valid_log_end, both no-ops in effect.
    inner.reset();

    // The atomic swap, then a directory sync so the swap itself
    // is durable. A crash before the rename leaves the original
    // file untouched and the next open retries the rebuild.
    std::error_code ec;
    std::filesystem::rename(rebuild_path, path, ec);
    if (ec) {
        return std::unexpected(ErrorState{Error::Io, ec});
    }
    const std::filesystem::path parent =
        std::filesystem::path(path).parent_path();
    const std::string dir = parent.empty() ? "." : parent.string();
    const int dir_fd = ::open(dir.c_str(), O_RDONLY | O_DIRECTORY);
    if (dir_fd < 0) {
        return std::unexpected(ErrorState{
            Error::Io, {errno, std::generic_category()}});
    }
    const int sync_rc = ::fsync(dir_fd);
    const int sync_errno = errno;
    ::close(dir_fd);
    if (sync_rc != 0) {
        return std::unexpected(ErrorState{
            Error::Io, {sync_errno, std::generic_category()}});
    }
    return {};
}

std::expected<std::shared_ptr<DbInner>, ErrorState> DbInner::open_existing(
    const std::string& path, const Options& options) {
    OpenDiagnostics diag;
    auto inner = open_existing_once(path, options, diag);
    if (inner) return inner;
    if (inner.error().error != Error::Corrupt || !diag.torn_page) {
        return inner;
    }
    // D8(b) torn-page fallback (05 section 7). The gate: the WAL
    // must certify a non-empty valid prefix. With valid_log_end
    // == 0 the log attests no committed state at all, and a
    // rebuild could only fabricate an empty database over a file
    // whose corruption says it may have held data — refuse, and
    // the original Corrupt stands.
    if (!diag.have_analysis || diag.analysis.valid_log_end == 0) {
        return inner;
    }
    auto rebuilt = rebuild_from_log(path, options, diag.analysis);
    if (!rebuilt) {
        // The original file stands untouched; the rebuild's own
        // error is the more specific failure.
        return std::unexpected(rebuilt.error());
    }
    // Open the rebuilt file normally — full recovery runs over
    // it (idempotent redo; the per-key undo is a no-op in effect
    // on a file losers never wrote). A failure here is final:
    // no second rebuild.
    OpenDiagnostics diag2;
    return open_existing_once(path, options, diag2);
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

// The internal close protocol (07 section 1): no longer part
// of the public API since D17 — Db::shutdown is the only public
// termination — but still the destructor's fallback and the
// open paths' cleanup.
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
        // The internal close() already ran its protocol and
        // closed the files (reachable only from the destructor
        // or an open-path cleanup racing this call — the public
        // API has no close since D17): the verified protocol
        // below — and in particular its Checkpoint record — can
        // no longer be performed.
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
    // missing certificate is always safe — recovery then simply
    // starts its replay at the previous Checkpoint record, or
    // at offset 0 when there is none, and reaches the same
    // state (05 section 5).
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

    // Step 4: the protocol is complete and its certificate is
    // durable — release the files, exactly as the internal
    // close() would. This is what makes shutdown() the only
    // public termination operation (D17): a successful shutdown
    // leaves nothing open. close_attempted_ is set so the
    // destructor's internal close() becomes a no-op — it must
    // never flush to already-closed files. A FAILED shutdown
    // does not reach this step: it returns above with the files
    // still open, so it may be retried, exactly as before.
    disk.close_files();
    close_attempted_ = true;
    shutdown_done_ = true;
    return {};
}

}  // namespace jomodb

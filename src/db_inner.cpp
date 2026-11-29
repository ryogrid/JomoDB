#include "db_inner.hpp"

#include <utility>

#include <fcntl.h>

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

Result<void> check_options(const Options& options) {
    if (options.frame_count == 0) {
        return Result<void>::error(Error::InvalidArgument);
    }
    return Result<void>::ok();
}

}  // namespace

DbInner::DbInner(DiskManager&& disk_manager, std::size_t frame_count,
                 MetaPage meta, std::string path)
    : disk(std::move(disk_manager)),
      pool(disk, frame_count,
           // Phase 1 WAL-flush hook: a no-op (09 Phase 1). Phase 3
           // replaces this with the log manager's flush_up_to.
           [](Lsn) { return Result<void>::ok(); }),
      path_(std::move(path)),
      meta_(meta),
      root_id_(meta.root_page_id) {}

DbInner::~DbInner() {
    if (!closed_.load()) {
        // Best-effort attempt at the close protocol; a destructor
        // cannot report errors, so the result is discarded (07
        // section 1).
        auto result = close();
        (void)result;
    }
}

Result<std::shared_ptr<DbInner>> DbInner::create(const std::string& path,
                                                 const Options& options) {
    auto valid = check_options(options);
    if (!valid) {
        return Result<std::shared_ptr<DbInner>>::error(valid.error(),
                                                       valid.error_code());
    }
    auto db_file = File::open(path, O_RDWR | O_CREAT);
    if (!db_file) {
        return Result<std::shared_ptr<DbInner>>::error(db_file.error(),
                                                       db_file.error_code());
    }
    auto wal_file = File::open(path + ".wal", O_RDWR | O_CREAT);
    if (!wal_file) {
        return Result<std::shared_ptr<DbInner>>::error(wal_file.error(),
                                                       wal_file.error_code());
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
        return Result<std::shared_ptr<DbInner>>::error(
            meta_written.error(), meta_written.error_code());
    }

    PageImage root_image;
    TreePage::init(root_image, PageType::kLeaf, /*level=*/0,
                   std::span<const std::byte>{});
    TreePage(root_image).seal_checksum();
    auto root_written =
        db_file.value().write_at(kInitialRootPageId * kPageSize, root_image);
    if (!root_written) {
        return Result<std::shared_ptr<DbInner>>::error(
            root_written.error(), root_written.error_code());
    }
    auto db_synced = db_file.value().sync();
    if (!db_synced) {
        return Result<std::shared_ptr<DbInner>>::error(db_synced.error(),
                                                       db_synced.error_code());
    }
    auto wal_synced = wal_file.value().sync();
    if (!wal_synced) {
        return Result<std::shared_ptr<DbInner>>::error(wal_synced.error(),
                                                       wal_synced.error_code());
    }

    DiskManager disk_manager(std::move(db_file).value(),
                             std::move(wal_file).value(), /*wal_end=*/0);
    auto inner = std::make_shared<DbInner>(std::move(disk_manager),
                                           options.frame_count, meta, path);
    return Result<std::shared_ptr<DbInner>>::ok(std::move(inner));
}

Result<std::shared_ptr<DbInner>> DbInner::open_existing(
    const std::string& path, const Options& options) {
    auto valid = check_options(options);
    if (!valid) {
        return Result<std::shared_ptr<DbInner>>::error(valid.error(),
                                                       valid.error_code());
    }
    auto db_file = File::open(path, O_RDWR);
    if (!db_file) {
        return Result<std::shared_ptr<DbInner>>::error(db_file.error(),
                                                       db_file.error_code());
    }
    auto wal_file = File::open(path + ".wal", O_RDWR);
    if (!wal_file) {
        return Result<std::shared_ptr<DbInner>>::error(wal_file.error(),
                                                       wal_file.error_code());
    }

    auto db_size = db_file.value().size();
    if (!db_size) {
        return Result<std::shared_ptr<DbInner>>::error(db_size.error(),
                                                       db_size.error_code());
    }
    if (db_size.value() < kPageSize || db_size.value() % kPageSize != 0) {
        return Result<std::shared_ptr<DbInner>>::error(Error::Corrupt);
    }

    PageImage meta_image;
    auto meta_read = db_file.value().read_at(0, meta_image);
    if (!meta_read) {
        return Result<std::shared_ptr<DbInner>>::error(meta_read.error(),
                                                       meta_read.error_code());
    }
    auto meta_decoded = decode_meta_page(meta_image);
    if (!meta_decoded) {
        return Result<std::shared_ptr<DbInner>>::error(
            meta_decoded.error(), meta_decoded.error_code());
    }
    MetaPage meta = meta_decoded.value();
    // A crash may have lost the last meta write: the effective page
    // count is the larger of the two (02 section 2).
    const std::uint64_t file_pages = db_size.value() / kPageSize;
    if (file_pages > meta.page_count) meta.page_count = file_pages;
    if (meta.root_page_id == kMetaPageId ||
        meta.root_page_id >= meta.page_count) {
        return Result<std::shared_ptr<DbInner>>::error(Error::Corrupt);
    }

    // Plain open path (no recovery until Phase 3): verify the root
    // page's checksum before trusting it.
    PageImage root_image;
    auto root_read = db_file.value().read_at(meta.root_page_id * kPageSize,
                                             root_image);
    if (!root_read) {
        return Result<std::shared_ptr<DbInner>>::error(root_read.error(),
                                                       root_read.error_code());
    }
    if (!TreePage::verify_checksum(root_image)) {
        return Result<std::shared_ptr<DbInner>>::error(Error::Corrupt);
    }

    auto wal_size = wal_file.value().size();
    if (!wal_size) {
        return Result<std::shared_ptr<DbInner>>::error(wal_size.error(),
                                                       wal_size.error_code());
    }

    DiskManager disk_manager(std::move(db_file).value(),
                             std::move(wal_file).value(), wal_size.value());
    auto inner = std::make_shared<DbInner>(std::move(disk_manager),
                                           options.frame_count, meta, path);
    return Result<std::shared_ptr<DbInner>>::ok(std::move(inner));
}

Result<void> DbInner::write_meta_locked() {
    PageImage image;
    encode_meta_page(meta_, image);
    return disk.write_page(kMetaPageId, image);
}

Result<PageId> DbInner::allocate_page() {
    if (closed_.load()) return Result<PageId>::error(Error::DbClosed);
    std::lock_guard<std::mutex> lock(allocator_mutex_);
    // Re-check under the mutex: close() may have run between the
    // fast-path check above and taking the allocator lock, and
    // allocating into a closing database must not slip through.
    if (closed_.load()) return Result<PageId>::error(Error::DbClosed);
    const PageId id = meta_.page_count;
    meta_.page_count += 1;
    auto written = write_meta_locked();
    if (!written) {
        meta_.page_count -= 1;  // the allocation did not happen
        return Result<PageId>::error(written.error(), written.error_code());
    }
    return Result<PageId>::ok(id);
}

PageId DbInner::root_page_id() const {
    std::shared_lock<std::shared_mutex> lock(root_latch_);
    return root_id_;
}

Result<bool> DbInner::swap_root_page_id(PageId expected, PageId new_root) {
    std::unique_lock<std::shared_mutex> lock(root_latch_);
    if (root_id_ != expected) return Result<bool>::ok(false);
    {
        // Persist the new root in the meta page (a direct positioned
        // write, like the allocator's). Lock order is root latch ->
        // allocator mutex; no path takes them in the reverse order.
        std::lock_guard<std::mutex> alloc_lock(allocator_mutex_);
        meta_.root_page_id = new_root;
        auto written = write_meta_locked();
        if (!written) {
            meta_.root_page_id = expected;  // the swap did not happen
            return Result<bool>::error(written.error(),
                                       written.error_code());
        }
    }
    root_id_ = new_root;
    return Result<bool>::ok(true);
}

std::uint64_t DbInner::page_count() const {
    std::lock_guard<std::mutex> lock(allocator_mutex_);
    return meta_.page_count;
}

Result<void> DbInner::close() {
    std::lock_guard<std::mutex> lock(close_mutex_);
    if (close_attempted_) return Result<void>::ok();
    close_attempted_ = true;
    closed_.store(true);

    Result<void> first_error = Result<void>::ok();
    auto flushed = pool.flush_all();
    if (!flushed && first_error) first_error = flushed;
    auto synced = disk.sync_db();
    if (!synced && first_error) first_error = synced;
    auto wal_flushed = disk.wal_flush();
    if (!wal_flushed && first_error) first_error = wal_flushed;
    disk.close_files();
    return first_error;
}

}  // namespace jomodb

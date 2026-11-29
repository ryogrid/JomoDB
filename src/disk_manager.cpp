#include "disk_manager.hpp"

#include <utility>

namespace jomodb {

DiskManager::DiskManager(File db_file, File wal_file, std::uint64_t wal_end)
    : db_file_(std::move(db_file)),
      wal_file_(std::move(wal_file)),
      wal_end_(wal_end) {}

Result<void> DiskManager::read_page(PageId id,
                                    std::span<std::byte, kPageSize> out) const {
    return db_file_.read_at(id * kPageSize, out);
}

Result<void> DiskManager::write_page(
    PageId id, std::span<const std::byte, kPageSize> data) {
    return db_file_.write_at(id * kPageSize, data);
}

Result<void> DiskManager::sync_db() { return db_file_.sync(); }

Result<std::uint64_t> DiskManager::wal_append(
    std::span<const std::byte> data) {
    const std::uint64_t offset = wal_end_;
    auto written = wal_file_.write_at(offset, data);
    if (!written) return Result<std::uint64_t>::error(written.error(),
                                                      written.error_code());
    wal_end_ += data.size();
    return Result<std::uint64_t>::ok(offset);
}

Result<void> DiskManager::wal_write_at(std::uint64_t offset,
                                       std::span<const std::byte> data) {
    auto written = wal_file_.write_at(offset, data);
    if (!written) return written;
    if (offset + data.size() > wal_end_) wal_end_ = offset + data.size();
    return Result<void>::ok();
}

Result<void> DiskManager::wal_read_at(std::uint64_t offset,
                                      std::span<std::byte> out) const {
    return wal_file_.read_at(offset, out);
}

Result<void> DiskManager::wal_flush() { return wal_file_.sync(); }

void DiskManager::close_files() {
    db_file_.close();
    wal_file_.close();
}

}  // namespace jomodb

#include "disk_manager.hpp"

#include <utility>

namespace jomodb {

DiskManager::DiskManager(File db_file, File wal_file, std::uint64_t wal_end)
    : db_file_(std::move(db_file)),
      wal_file_(std::move(wal_file)),
      wal_end_(wal_end) {}

DiskManager::DiskManager(DiskManager&& other) noexcept
    : db_file_(std::move(other.db_file_)),
      wal_file_(std::move(other.wal_file_)),
      wal_end_(other.wal_end_.load()) {}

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
    const std::uint64_t offset = wal_end_.load();
    auto written = wal_file_.write_at(offset, data);
    if (!written) return Result<std::uint64_t>::error(written.error(),
                                                      written.error_code());
    wal_end_.store(offset + data.size());
    return Result<std::uint64_t>::ok(offset);
}

Result<void> DiskManager::wal_write_at(std::uint64_t offset,
                                       std::span<const std::byte> data) {
    auto written = wal_file_.write_at(offset, data);
    if (!written) return written;
    // Advance the tracked end to cover this write, atomically:
    // concurrent positioned writes (log manager claim vs flush)
    // must not lose each other's extension.
    const std::uint64_t end = offset + data.size();
    std::uint64_t current = wal_end_.load();
    while (current < end &&
           !wal_end_.compare_exchange_weak(current, end)) {
    }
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

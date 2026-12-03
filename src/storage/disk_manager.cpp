#include "storage/disk_manager.hpp"

#include <utility>

namespace jomodb {

DiskManager::DiskManager(File db_file) : db_file_(std::move(db_file)) {}

DiskManager::DiskManager(DiskManager&& other) noexcept
    : db_file_(std::move(other.db_file_)) {}

std::expected<void, ErrorState> DiskManager::read_page(
    PageId id, std::span<std::byte, kPageSize> out) const {
    return db_file_.read_at(id * kPageSize, out);
}

std::expected<void, ErrorState> DiskManager::write_page(
    PageId id, std::span<const std::byte, kPageSize> data) {
    return db_file_.write_at(id * kPageSize, data);
}

std::expected<void, ErrorState> DiskManager::sync_db() {
    return db_file_.sync();
}

void DiskManager::close_files() { db_file_.close(); }

}  // namespace jomodb

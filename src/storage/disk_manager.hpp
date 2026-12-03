#pragma once

// Disk manager (01-architecture.md section 1): owns the DB file,
// contains no caching and no policy. DB file access is whole pages
// at PageId * 4096. The WAL lives in its own segment files and is
// owned by the log manager (wal/log_manager.hpp); it has not been
// part of this class since the Phase 1 migration to the ARIES log
// layer (design-mvcc/03).

#include <cstddef>
#include <cstdint>
#include <span>

#include "storage/file.hpp"
#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"

namespace jomodb {

class DiskManager {
  public:
    // Takes ownership of the DB file.
    explicit DiskManager(File db_file);
    // Movable; not copyable.
    DiskManager(DiskManager&& other) noexcept;
    DiskManager(const DiskManager&) = delete;
    DiskManager& operator=(const DiskManager&) = delete;

    std::expected<void, ErrorState> read_page(PageId id,
                           std::span<std::byte, kPageSize> out) const;
    std::expected<void, ErrorState> write_page(PageId id,
                            std::span<const std::byte, kPageSize> data);
    std::expected<void, ErrorState> sync_db();

    void close_files();

  private:
    File db_file_;
};

}  // namespace jomodb

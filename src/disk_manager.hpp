#pragma once

// Disk manager (01-architecture.md section 1): owns the two files,
// contains no caching and no policy. DB file access is whole pages at
// PageId * 4096; WAL access is the raw append + flush primitive —
// record encode/decode, buffering and LSN assignment are the log
// manager's job and land in Phase 3 (05-wal-and-recovery.md
// section 4). Phase 1's append is an unbuffered positioned write at
// the tracked end offset, which is exactly append semantics once
// Phase 3 serializes callers.

#include <cstddef>
#include <cstdint>
#include <span>

#include "file.hpp"
#include "jomodb/jomodb.hpp"
#include "page.hpp"

namespace jomodb {

class DiskManager {
  public:
    // Takes ownership of both files. `wal_end` is the current WAL
    // size (0 for a fresh database, the file size when reopening).
    DiskManager(File db_file, File wal_file, std::uint64_t wal_end);

    Result<void> read_page(PageId id,
                           std::span<std::byte, kPageSize> out) const;
    Result<void> write_page(PageId id,
                            std::span<const std::byte, kPageSize> data);
    Result<void> sync_db();

    // Appends at the current end of the WAL and returns the offset
    // the bytes occupy — the LSN a Phase 3 record written here will
    // carry (LSN = byte offset, 02 section 1).
    Result<std::uint64_t> wal_append(std::span<const std::byte> data);
    Result<void> wal_flush();  // ::fsync of the WAL file
    std::uint64_t wal_size() const { return wal_end_; }

    void close_files();

  private:
    File db_file_;
    File wal_file_;
    std::uint64_t wal_end_;
};

}  // namespace jomodb

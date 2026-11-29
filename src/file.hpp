#pragma once

// The disk manager's RAII file class (01-architecture.md section 7,
// decision D2): owns one POSIX file descriptor — opens in the
// factory, closes in the destructor, move-only. ISO C++ has no fsync
// and no portable way to obtain a descriptor from std::fstream, so
// this one class wraps the platform C interface; everything above it
// is standard C++.

#include <cstddef>
#include <cstdint>
#include <span>
#include <string>

#include "jomodb/jomodb.hpp"

namespace jomodb {

class File {
  public:
    // `flags` are ::open flags (O_RDWR, O_CREAT, ...). Failures are
    // Error::Io with errno preserved in the Result's error_code.
    static Result<File> open(const std::string& path, int flags);

    File() = default;
    File(File&& other) noexcept;
    File& operator=(File&& other) noexcept;
    File(const File&) = delete;
    File& operator=(const File&) = delete;
    ~File();

    bool is_open() const { return fd_ >= 0; }
    // Idempotent; errors are discarded (a destructor cannot report).
    void close();

    // Positioned I/O: loops until the whole span is transferred.
    // A short read (EOF before the span is full) is Error::Io with an
    // empty error_code — NOTES (Phase 1 choice, design-silent): the
    // callers that read pages have already established the file is
    // large enough, so a short read means the file shrank under us,
    // a storage-level failure rather than corruption of a page that
    // was actually read.
    Result<void> read_at(std::uint64_t offset,
                         std::span<std::byte> out) const;
    Result<void> write_at(std::uint64_t offset,
                          std::span<const std::byte> data) const;
    Result<void> sync() const;       // ::fsync
    Result<void> sync_data() const;  // ::fdatasync
    Result<std::uint64_t> size() const;  // ::fstat

  private:
    explicit File(int fd) : fd_(fd) {}

    int fd_ = -1;
};

}  // namespace jomodb

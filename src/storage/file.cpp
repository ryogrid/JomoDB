#include "storage/file.hpp"

#include <cerrno>
#include <system_error>

#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

namespace jomodb {
namespace {

std::error_code errno_code() {
    return {errno, std::generic_category()};
}

// The durability barrier behind File::sync / File::sync_data: the
// point at which written bytes reach stable storage (the WAL rule
// of 05 and the shutdown certificate of 07 section 1 rest on it).
// On Linux ::fsync / ::fdatasync provide it directly. macOS has
// no ::fdatasync, and its ::fsync does not flush the drive's
// volatile write cache, so on Darwin both entry points use
// fcntl(F_FULLFSYNC) — the barrier Darwin's fsync(2) documents
// for data-integrity-critical applications. A filesystem that
// does not support F_FULLFSYNC (EINVAL / ENOTSUP) falls back to
// ::fsync, the strongest barrier it offers; any other failure is
// a real I/O error and is reported (decision D16).
std::expected<void, ErrorState> sync_fd(int fd, bool data_only) {
#if defined(__APPLE__)
    (void)data_only;  // F_FULLFSYNC has no data-only variant.
    if (::fcntl(fd, F_FULLFSYNC) == 0) return {};
    if (errno != EINVAL && errno != ENOTSUP) {
        return std::unexpected(ErrorState{Error::Io, errno_code()});
    }
    if (::fsync(fd) != 0) {
        return std::unexpected(ErrorState{Error::Io, errno_code()});
    }
    return {};
#else
    const int rc = data_only ? ::fdatasync(fd) : ::fsync(fd);
    if (rc != 0) {
        return std::unexpected(ErrorState{Error::Io, errno_code()});
    }
    return {};
#endif
}

}  // namespace

std::expected<File, ErrorState> File::open(const std::string& path, int flags) {
    const int fd = ::open(path.c_str(), flags, 0644);
    if (fd < 0) return std::unexpected(ErrorState{Error::Io, errno_code()});
    return File(fd);
}

File::File(File&& other) noexcept : fd_(other.fd_) { other.fd_ = -1; }

File& File::operator=(File&& other) noexcept {
    if (this != &other) {
        close();
        fd_ = other.fd_;
        other.fd_ = -1;
    }
    return *this;
}

File::~File() { close(); }

void File::close() {
    if (fd_ >= 0) {
        ::close(fd_);
        fd_ = -1;
    }
}

std::expected<void, ErrorState> File::read_at(std::uint64_t offset,
                           std::span<std::byte> out) const {
    std::size_t done = 0;
    while (done < out.size()) {
        const ssize_t n =
            ::pread(fd_, out.data() + done, out.size() - done,
                    static_cast<off_t>(offset + done));
        if (n < 0) {
            if (errno == EINTR) continue;
            return std::unexpected(ErrorState{Error::Io, errno_code()});
        }
        if (n == 0) {
            // EOF before the span was filled: short read (see header).
            return std::unexpected(ErrorState{Error::Io});
        }
        done += static_cast<std::size_t>(n);
    }
    return {};
}

std::expected<void, ErrorState> File::write_at(std::uint64_t offset,
                            std::span<const std::byte> data) const {
    std::size_t done = 0;
    while (done < data.size()) {
        const ssize_t n =
            ::pwrite(fd_, data.data() + done, data.size() - done,
                     static_cast<off_t>(offset + done));
        if (n < 0) {
            if (errno == EINTR) continue;
            return std::unexpected(ErrorState{Error::Io, errno_code()});
        }
        if (n == 0) {
            return std::unexpected(ErrorState{Error::Io});
        }
        done += static_cast<std::size_t>(n);
    }
    return {};
}

std::expected<void, ErrorState> File::sync() const {
    return sync_fd(fd_, /*data_only=*/false);
}

std::expected<void, ErrorState> File::sync_data() const {
    return sync_fd(fd_, /*data_only=*/true);
}

std::expected<std::uint64_t, ErrorState> File::size() const {
    struct stat st {};
    if (::fstat(fd_, &st) != 0)
        return std::unexpected(ErrorState{Error::Io, errno_code()});
    return static_cast<std::uint64_t>(st.st_size);
}

}  // namespace jomodb

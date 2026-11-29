#include "file.hpp"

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
    if (::fsync(fd_) != 0)
        return std::unexpected(ErrorState{Error::Io, errno_code()});
    return {};
}

std::expected<void, ErrorState> File::sync_data() const {
    if (::fdatasync(fd_) != 0)
        return std::unexpected(ErrorState{Error::Io, errno_code()});
    return {};
}

std::expected<std::uint64_t, ErrorState> File::size() const {
    struct stat st {};
    if (::fstat(fd_, &st) != 0)
        return std::unexpected(ErrorState{Error::Io, errno_code()});
    return static_cast<std::uint64_t>(st.st_size);
}

}  // namespace jomodb

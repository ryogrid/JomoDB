// Phase 1 unit tests: the RAII File class and the disk manager's
// page I/O and raw WAL append/flush primitives. Plain main() +
// checks, standard library only.

#include <cstdio>
#include <cstring>
#include <string>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

#include "storage/disk_manager.hpp"
#include "storage/file.hpp"

namespace {

int failures = 0;

#define CHECK(cond)                                                     \
    do {                                                                \
        if (!(cond)) {                                                  \
            std::fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__,          \
                         __LINE__, #cond);                              \
            ++failures;                                                 \
        }                                                               \
    } while (0)

using namespace jomodb;

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-disk-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    ::unlink(base.c_str());
    ::unlink((base + ".wal").c_str());
}

void file_basics() {
    const std::string path = scratch_path("file");
    ::unlink(path.c_str());
    auto file = File::open(path, O_RDWR | O_CREAT | O_TRUNC);
    CHECK(file.has_value());
    if (!file) return;
    File& f = file.value();

    const std::string payload = "hello, positioned world";
    std::vector<std::byte> out(payload.size());
    CHECK(f.write_at(100, std::as_bytes(std::span(payload))).has_value());
    auto size = f.size();
    CHECK(size.has_value() && size.value() == 100 + payload.size());
    CHECK(f.read_at(100, out).has_value());
    CHECK(std::memcmp(out.data(), payload.data(), payload.size()) == 0);
    CHECK(f.sync().has_value());
    CHECK(f.sync_data().has_value());

    // Reading past the end is a short read: an Io error.
    std::vector<std::byte> big(4096);
    auto short_read = f.read_at(0, big);
    CHECK(!short_read.has_value());
    CHECK(short_read.error().error == Error::Io);

    f.close();
    CHECK(!f.is_open());
    f.close();  // idempotent
    ::unlink(path.c_str());
}

void disk_manager_pages_and_wal() {
    const std::string base = scratch_path("dm");
    cleanup(base);
    auto db_file = File::open(base, O_RDWR | O_CREAT | O_TRUNC);
    auto wal_file = File::open(base + ".wal", O_RDWR | O_CREAT | O_TRUNC);
    CHECK(db_file.has_value() && wal_file.has_value());
    if (!db_file || !wal_file) return;
    DiskManager disk(std::move(db_file).value(),
                     std::move(wal_file).value(), /*wal_end=*/0);

    // Page write/read round-trip at page granularity.
    PageImage image{};
    for (std::size_t i = 0; i < image.size(); ++i) {
        image[i] = static_cast<std::byte>(i % 251);
    }
    CHECK(disk.write_page(3, image).has_value());
    PageImage back{};
    CHECK(disk.read_page(3, back).has_value());
    CHECK(back == image);
    CHECK(disk.sync_db().has_value());

    // Raw WAL appends land at successive offsets (the future LSNs)
    // and are readable back at those offsets.
    const std::string rec1 = "first-record";
    const std::string rec2 = "second";
    auto off1 = disk.wal_append(std::as_bytes(std::span(rec1)));
    CHECK(off1.has_value() && off1.value() == 0);
    auto off2 = disk.wal_append(std::as_bytes(std::span(rec2)));
    CHECK(off2.has_value() && off2.value() == rec1.size());
    CHECK(disk.wal_size() == rec1.size() + rec2.size());
    CHECK(disk.wal_flush().has_value());

    auto wal_check = File::open(base + ".wal", O_RDONLY);
    CHECK(wal_check.has_value());
    if (wal_check) {
        std::vector<std::byte> buf(rec1.size() + rec2.size());
        CHECK(wal_check.value().read_at(0, buf).has_value());
        CHECK(std::memcmp(buf.data(), rec1.data(), rec1.size()) == 0);
        CHECK(std::memcmp(buf.data() + rec1.size(), rec2.data(),
                           rec2.size()) == 0);
    }
    disk.close_files();
    cleanup(base);
}

}  // namespace

int main() {
    file_basics();
    disk_manager_pages_and_wal();

    if (failures != 0) {
        std::fprintf(stderr, "disk_test: %d check(s) failed\n", failures);
        return 1;
    }
    std::puts("disk_test: all checks passed");
    return 0;
}

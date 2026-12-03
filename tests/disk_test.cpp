// Phase 1 unit tests: the RAII File class and the disk manager's
// page I/O. (The disk manager's raw WAL primitives are gone: the
// WAL lives in its own segment files under the log manager,
// design-mvcc/03 section 5.) Plain main() + checks, standard
// library only.

#include <cstdio>
#include <cstring>
#include <string>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

#include "storage/disk_manager.hpp"
#include "storage/file.hpp"
#include "test_cleanup.hpp"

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
    jomodb_test::remove_db_files(base);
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

void disk_manager_pages() {
    const std::string base = scratch_path("dm");
    cleanup(base);
    auto db_file = File::open(base, O_RDWR | O_CREAT | O_TRUNC);
    CHECK(db_file.has_value());
    if (!db_file) return;
    DiskManager disk(std::move(db_file).value());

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
    disk.close_files();
    cleanup(base);
}

}  // namespace

int main() {
    file_basics();
    disk_manager_pages();

    if (failures != 0) {
        std::fprintf(stderr, "disk_test: %d check(s) failed\n", failures);
        return 1;
    }
    std::puts("disk_test: all checks passed");
    return 0;
}

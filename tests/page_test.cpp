// Phase 1 unit tests: page format encode/decode round-trips,
// compaction, and checksum behaviour (09 Phase 1 acceptance).
// Plain main() + checks, standard library only.

#include <cstdio>
#include <cstring>
#include <string>
#include <string_view>
#include <vector>

#include "common/crc32c.hpp"
#include "storage/page.hpp"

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

std::vector<std::byte> bytes_of(std::string_view s) {
    std::vector<std::byte> out;
    for (const char c : s) out.push_back(static_cast<std::byte>(c));
    return out;
}

std::string string_of(std::span<const std::byte> b) {
    std::string out;
    for (const std::byte c : b) out.push_back(static_cast<char>(c));
    return out;
}

void meta_round_trip() {
    MetaPage meta;
    meta.root_page_id = 7;
    meta.page_count = 42;
    meta.next_tx_id = 9;
    meta.created_with_version = 3;
    PageImage image;
    encode_meta_page(meta, image);
    auto decoded = decode_meta_page(image);
    CHECK(decoded.has_value());
    if (decoded) {
        CHECK(decoded.value().root_page_id == 7);
        CHECK(decoded.value().page_count == 42);
        CHECK(decoded.value().next_tx_id == 9);
        CHECK(decoded.value().created_with_version == 3);
    }
    // A flipped byte anywhere in the covered range breaks the checksum.
    PageImage flipped = image;
    flipped[100] = flipped[100] ^ std::byte{0xFF};
    CHECK(!decode_meta_page(flipped).has_value());
    CHECK(decode_meta_page(flipped).error().error == Error::Corrupt);
    // So does a corrupted magic (the checksum catches it first).
    PageImage bad_magic = image;
    bad_magic[0] = std::byte{'X'};
    CHECK(!decode_meta_page(bad_magic).has_value());
}

void leaf_round_trip() {
    PageImage image;
    const auto hk = bytes_of("m");
    TreePage::init(image, PageType::kLeaf, 0, hk);
    TreePage page(image);
    CHECK(page.type() == PageType::kLeaf);
    CHECK(page.level() == 0);
    CHECK(page.cell_count() == 0);
    CHECK(page.high_key_length() == 1);
    CHECK(string_of(page.high_key()) == "m");
    CHECK(page.content_start() == kPageSize);

    // Insert in sorted slot order (the page layer inserts at the
    // caller's position): b, then a before it, then c after.
    const auto kb = bytes_of("b"), vb = bytes_of("two");
    const auto ka = bytes_of("a"), va = bytes_of("one");
    const auto kc = bytes_of("c"), vc = bytes_of("three");
    CHECK(page.insert_leaf_cell(0, kb, vb));
    CHECK(page.insert_leaf_cell(0, ka, va));
    CHECK(page.insert_leaf_cell(2, kc, vc));
    CHECK(page.cell_count() == 3);
    CHECK(string_of(page.leaf_cell(0).key) == "a");
    CHECK(string_of(page.leaf_cell(0).value) == "one");
    CHECK(string_of(page.leaf_cell(1).key) == "b");
    CHECK(string_of(page.leaf_cell(1).value) == "two");
    CHECK(string_of(page.leaf_cell(2).key) == "c");
    CHECK(string_of(page.leaf_cell(2).value) == "three");
    // Free space: 4096 - header(64) - high key(1) - 3 slots(6)
    // - contents ((4+1+3) + (4+1+3) + (4+1+5) = 26).
    CHECK(page.free_space() == 4096 - 64 - 1 - 6 - 26);

    // An empty value is legal and distinct from absence.
    const auto kd = bytes_of("d");
    CHECK(page.insert_leaf_cell(3, kd, std::span<const std::byte>{}));
    CHECK(page.cell_count() == 4);
    CHECK(page.leaf_cell(3).value.empty());

    // Header fields round-trip.
    page.set_page_lsn(12345);
    page.set_right_link(77);
    CHECK(page.page_lsn() == 12345);
    CHECK(page.right_link() == 77);
}

void leaf_capacity_boundary() {
    // Worst legal case of 02 section 5: a 1,024-byte high key, a
    // 1,024-byte key and the guaranteed 1,978-byte value fill the
    // page exactly; one byte more does not fit.
    PageImage image;
    const std::vector<std::byte> hk(kMaxKeySize, std::byte{'h'});
    TreePage::init(image, PageType::kLeaf, 0, hk);
    TreePage page(image);
    const std::vector<std::byte> key(kMaxKeySize, std::byte{'k'});
    const std::vector<std::byte> value(kMaxValueSize, std::byte{'v'});
    CHECK(page.insert_leaf_cell(0, key, value));
    CHECK(page.free_space() == 0);
    const std::vector<std::byte> key2(kMaxKeySize, std::byte{'x'});
    CHECK(!page.insert_leaf_cell(1, key2, value));

    // The same insert with a 1,979-byte value fails on an empty page.
    PageImage image2;
    TreePage::init(image2, PageType::kLeaf, 0, hk);
    TreePage page2(image2);
    const std::vector<std::byte> value2(kMaxValueSize + 1, std::byte{'v'});
    CHECK(!page2.insert_leaf_cell(0, key, value2));
}

void erase_and_compact() {
    PageImage image;
    TreePage::init(image, PageType::kLeaf, 0, std::span<const std::byte>{});
    TreePage page(image);
    const std::string keys = "abcd";
    for (std::size_t i = 0; i < keys.size(); ++i) {
        const auto k = bytes_of(std::string_view(&keys[i], 1));
        const std::vector<std::byte> v(900, static_cast<std::byte>('0' + i));
        CHECK(page.insert_leaf_cell(i, k, v));
    }
    // Erase b and c: their content bytes become holes (905 bytes
    // each) inside the content region; the free gap does not grow.
    page.erase_cell(1);  // b
    page.erase_cell(1);  // c (shifted into slot 1)
    CHECK(page.cell_count() == 2);
    CHECK(string_of(page.leaf_cell(0).key) == "a");
    CHECK(string_of(page.leaf_cell(1).key) == "d");
    CHECK(page.live_content_bytes() == 2 * (4 + 1 + 900));
    const std::uint16_t gap_before = page.free_space();
    CHECK(gap_before == 4096 - 64 - 2 * 2 - 4 * (4 + 1 + 900));

    // A 500-byte value does not fit in the gap (holes do not count)
    // but fits after compaction reclaims the holes.
    const auto ke = bytes_of("e");
    const std::vector<std::byte> big(500, std::byte{'z'});
    CHECK(big.size() + 4 + 1 + kSlotSize > gap_before);
    CHECK(page.insert_leaf_cell(2, ke, big));
    CHECK(page.cell_count() == 3);
    CHECK(string_of(page.leaf_cell(0).key) == "a");
    CHECK(string_of(page.leaf_cell(1).key) == "d");
    CHECK(page.leaf_cell(1).value.size() == 900);
    CHECK(string_of(page.leaf_cell(2).key) == "e");
    CHECK(page.leaf_cell(2).value.size() == 500);
    // After compaction the contents are contiguous.
    CHECK(page.content_start() ==
          kPageSize - page.live_content_bytes());
}

void internal_round_trip() {
    PageImage image;
    TreePage::init(image, PageType::kInternal, 1,
                   std::span<const std::byte>{});
    TreePage page(image);
    CHECK(page.type() == PageType::kInternal);
    CHECK(page.level() == 1);
    CHECK(page.set_leftmost_child(5));
    CHECK(page.cell_count() == 1);
    CHECK(page.internal_cell(0).child == 5);
    CHECK(page.internal_cell(0).key.empty());

    const auto kk = bytes_of("k"), ka = bytes_of("a");
    CHECK(page.insert_internal_cell(1, kk, 9));
    CHECK(page.insert_internal_cell(1, ka, 7));  // shifts "k" to slot 2
    CHECK(page.cell_count() == 3);
    CHECK(page.internal_cell(0).child == 5);
    CHECK(string_of(page.internal_cell(1).key) == "a");
    CHECK(page.internal_cell(1).child == 7);
    CHECK(string_of(page.internal_cell(2).key) == "k");
    CHECK(page.internal_cell(2).child == 9);

    // The leftmost child can be re-pointed in place.
    CHECK(page.set_leftmost_child(6));
    CHECK(page.internal_cell(0).child == 6);
    CHECK(page.cell_count() == 3);
}

void checksum_behaviour() {
    PageImage image;
    TreePage::init(image, PageType::kLeaf, 0, std::span<const std::byte>{});
    TreePage page(image);
    const auto k = bytes_of("key"), v = bytes_of("value");
    CHECK(page.insert_leaf_cell(0, k, v));
    page.seal_checksum();
    CHECK(TreePage::verify_checksum(image));

    // A flipped byte in the cell area is caught.
    PageImage flipped = image;
    flipped[kPageSize - 1] = flipped[kPageSize - 1] ^ std::byte{1};
    CHECK(!TreePage::verify_checksum(flipped));
    // And one in the header.
    PageImage flipped_header = image;
    flipped_header[8] = flipped_header[8] ^ std::byte{1};
    CHECK(!TreePage::verify_checksum(flipped_header));
}

}  // namespace

int main() {
    CHECK(crc32c(std::as_bytes(std::span(std::string_view("123456789")))) ==
          0xE306'9283u);

    meta_round_trip();
    leaf_round_trip();
    leaf_capacity_boundary();
    erase_and_compact();
    internal_round_trip();
    checksum_behaviour();

    if (failures != 0) {
        std::fprintf(stderr, "page_test: %d check(s) failed\n", failures);
        return 1;
    }
    std::puts("page_test: all checks passed");
    return 0;
}

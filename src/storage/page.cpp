#include "storage/page.hpp"

#include <algorithm>
#include <cstring>
#include <vector>

#include "common/crc32c.hpp"

namespace jomodb {
namespace {

// All multi-byte integers in both files are little-endian (02
// section 1). The helpers assemble/disassemble byte by byte so the
// code does not depend on host layout beyond that rule.
std::uint16_t load_u16(std::span<const std::byte> img, std::size_t off) {
    return static_cast<std::uint16_t>(
        std::to_integer<unsigned>(img[off]) |
        (std::to_integer<unsigned>(img[off + 1]) << 8));
}

std::uint32_t load_u32(std::span<const std::byte> img, std::size_t off) {
    return static_cast<std::uint32_t>(load_u16(img, off)) |
           (static_cast<std::uint32_t>(load_u16(img, off + 2)) << 16);
}

std::uint64_t load_u64(std::span<const std::byte> img, std::size_t off) {
    return static_cast<std::uint64_t>(load_u32(img, off)) |
           (static_cast<std::uint64_t>(load_u32(img, off + 4)) << 32);
}

void store_u16(std::span<std::byte> img, std::size_t off, std::uint16_t v) {
    img[off] = static_cast<std::byte>(v & 0xFF);
    img[off + 1] = static_cast<std::byte>((v >> 8) & 0xFF);
}

void store_u32(std::span<std::byte> img, std::size_t off, std::uint32_t v) {
    store_u16(img, off, static_cast<std::uint16_t>(v & 0xFFFF));
    store_u16(img, off + 2, static_cast<std::uint16_t>((v >> 16) & 0xFFFF));
}

void store_u64(std::span<std::byte> img, std::size_t off, std::uint64_t v) {
    store_u32(img, off, static_cast<std::uint32_t>(v & 0xFFFF'FFFFu));
    store_u32(img, off + 4,
              static_cast<std::uint32_t>((v >> 32) & 0xFFFF'FFFFu));
}

// Header field offsets (02 section 3.1).
constexpr std::size_t kOffType = 0;
constexpr std::size_t kOffFlags = 1;
constexpr std::size_t kOffLevel = 2;
constexpr std::size_t kOffCellCount = 4;
constexpr std::size_t kOffContentStart = 6;
constexpr std::size_t kOffPageLsn = 8;
constexpr std::size_t kOffRightLink = 16;
constexpr std::size_t kOffHighKeyLen = 24;
constexpr std::size_t kOffChecksum = 28;

constexpr std::uint8_t kFlagInitialized = 1;

std::uint32_t page_checksum(std::span<const std::byte, kPageSize> img) {
    Crc32c crc;
    crc.update(img.subspan(0, kOffChecksum));
    constexpr std::array<std::byte, 4> zeros{};
    crc.update(zeros);
    crc.update(img.subspan(kOffChecksum + 4,
                            kPageSize - (kOffChecksum + 4)));
    return crc.value();
}

}  // namespace

// ------------------------------------------------------------------
// Meta page
// ------------------------------------------------------------------

void encode_meta_page(const MetaPage& meta, PageImage& out) {
    out.fill(std::byte{0});
    const std::span<std::byte> img(out);
    std::memcpy(img.data(), "JomoDB01", 8);
    store_u32(img, 8, 1);  // format version
    store_u32(img, 12, static_cast<std::uint32_t>(kPageSize));
    store_u64(img, 16, meta.root_page_id);
    store_u64(img, 24, meta.page_count);
    store_u64(img, 32, meta.next_tx_id);
    store_u64(img, 40, meta.created_with_version);
    constexpr std::size_t kMetaChecksumOff = 4084;
    const std::uint32_t crc =
        crc32c(std::span<const std::byte>(out).subspan(0, kMetaChecksumOff));
    store_u32(img, kMetaChecksumOff, crc);
}

std::expected<MetaPage, ErrorState> decode_meta_page(const PageImage& image) {
    const std::span<const std::byte> img(image);
    constexpr std::size_t kMetaChecksumOff = 4084;
    const std::uint32_t stored = load_u32(img, kMetaChecksumOff);
    const std::uint32_t actual =
        crc32c(img.subspan(0, kMetaChecksumOff));
    if (stored != actual) return std::unexpected(ErrorState{Error::Corrupt});
    if (std::memcmp(img.data(), "JomoDB01", 8) != 0)
        return std::unexpected(ErrorState{Error::Corrupt});
    if (load_u32(img, 8) != 1)  // format version
        return std::unexpected(ErrorState{Error::Corrupt});
    if (load_u32(img, 12) != kPageSize)
        return std::unexpected(ErrorState{Error::Corrupt});
    MetaPage meta;
    meta.root_page_id = load_u64(img, 16);
    meta.page_count = load_u64(img, 24);
    meta.next_tx_id = load_u64(img, 32);
    meta.created_with_version = load_u64(img, 40);
    return meta;
}

// ------------------------------------------------------------------
// Tree page
// ------------------------------------------------------------------

void TreePage::init(std::span<std::byte, kPageSize> image, PageType type,
                    std::uint16_t level,
                    std::span<const std::byte> high_key) {
    assert(high_key.size() <= kMaxKeySize);
    std::fill(image.begin(), image.end(), std::byte{0});
    image[kOffType] = static_cast<std::byte>(type);
    image[kOffFlags] = static_cast<std::byte>(kFlagInitialized);
    store_u16(image, kOffLevel, level);
    store_u16(image, kOffCellCount, 0);
    store_u16(image, kOffContentStart, static_cast<std::uint16_t>(kPageSize));
    store_u16(image, kOffHighKeyLen,
              static_cast<std::uint16_t>(high_key.size()));
    if (!high_key.empty()) {
        std::copy(high_key.begin(), high_key.end(),
                  image.begin() + static_cast<std::ptrdiff_t>(kHeaderSize));
    }
}

bool TreePage::verify_checksum(std::span<const std::byte, kPageSize> image) {
    return load_u32(image, kOffChecksum) == page_checksum(image);
}

void TreePage::seal_checksum() {
    store_u32(image_, kOffChecksum, page_checksum(image_));
}

PageType TreePage::type() const {
    return static_cast<PageType>(std::to_integer<unsigned>(image_[kOffType]));
}

std::uint16_t TreePage::level() const { return load_u16(image_, kOffLevel); }

std::uint16_t TreePage::cell_count() const {
    return load_u16(image_, kOffCellCount);
}

std::uint16_t TreePage::content_start() const {
    return load_u16(image_, kOffContentStart);
}

Lsn TreePage::page_lsn() const { return load_u64(image_, kOffPageLsn); }

void TreePage::set_page_lsn(Lsn lsn) { store_u64(image_, kOffPageLsn, lsn); }

PageId TreePage::right_link() const {
    return load_u64(image_, kOffRightLink);
}

void TreePage::set_right_link(PageId page) {
    store_u64(image_, kOffRightLink, page);
}

std::uint16_t TreePage::high_key_length() const {
    return load_u16(image_, kOffHighKeyLen);
}

std::span<const std::byte> TreePage::high_key() const {
    return std::span<const std::byte>(image_)
        .subspan(kHeaderSize, high_key_length());
}

std::uint16_t TreePage::free_space() const {
    const std::size_t slots_end = slots_begin() + kSlotSize * cell_count();
    return static_cast<std::uint16_t>(content_start() - slots_end);
}

std::size_t TreePage::live_content_bytes() const {
    std::size_t total = 0;
    for (std::size_t i = 0; i < cell_count(); ++i) {
        total += cell_size_at(slot_offset(i));
    }
    return total;
}

bool TreePage::fits(std::size_t cell_content_size) const {
    const std::size_t used = kHeaderSize + high_key_length() +
                             kSlotSize * (cell_count() + 1) +
                             live_content_bytes() + cell_content_size;
    return used <= kPageSize;
}

std::uint16_t TreePage::slot_offset(std::size_t slot) const {
    return load_u16(image_, slots_begin() + kSlotSize * slot);
}

void TreePage::write_slot(std::size_t slot, std::uint16_t offset) {
    store_u16(image_, slots_begin() + kSlotSize * slot, offset);
}

std::size_t TreePage::cell_size_at(std::uint16_t offset) const {
    const std::uint16_t k = load_u16(image_, offset);
    if (type() == PageType::kLeaf) {
        const std::uint16_t v = load_u16(image_, offset + 2);
        return kLeafCellOverhead + k + v;
    }
    return kInternalCellOverhead + k;
}

std::span<const std::byte> TreePage::cell_content(std::size_t slot) const {
    const std::uint16_t off = slot_offset(slot);
    return std::span<const std::byte>(image_).subspan(off, cell_size_at(off));
}

TreePage::LeafCell TreePage::leaf_cell(std::size_t slot) const {
    const std::span<const std::byte> content = cell_content(slot);
    const std::uint16_t k = load_u16(content, 0);
    const std::uint16_t v = load_u16(content, 2);
    LeafCell cell;
    cell.key = content.subspan(kLeafCellOverhead, k);
    cell.value = content.subspan(kLeafCellOverhead + k, v);
    return cell;
}

TreePage::InternalCell TreePage::internal_cell(std::size_t slot) const {
    const std::span<const std::byte> content = cell_content(slot);
    const std::uint16_t k = load_u16(content, 0);
    InternalCell cell;
    cell.child = load_u64(content, 2);
    cell.key = content.subspan(kInternalCellOverhead, k);
    return cell;
}

bool TreePage::insert_cell(std::size_t pos,
                           std::span<const std::byte> content) {
    assert(pos <= cell_count());
    if (content.size() + kSlotSize > free_space()) {
        if (!fits(content.size())) return false;
        compact();
    }
    const std::uint16_t new_start = static_cast<std::uint16_t>(
        content_start() - content.size());
    std::copy(content.begin(), content.end(),
              image_.begin() + static_cast<std::ptrdiff_t>(new_start));
    for (std::size_t i = cell_count(); i > pos; --i) {
        write_slot(i, slot_offset(i - 1));
    }
    write_slot(pos, new_start);
    store_u16(image_, kOffCellCount,
              static_cast<std::uint16_t>(cell_count() + 1));
    store_u16(image_, kOffContentStart, new_start);
    return true;
}

bool TreePage::insert_leaf_cell(std::size_t pos,
                                std::span<const std::byte> key,
                                std::span<const std::byte> value) {
    assert(key.size() <= kMaxKeySize);
    assert(value.size() <= kAbsoluteMaxValueSize);
    std::vector<std::byte> content(kLeafCellOverhead + key.size() +
                                   value.size());
    store_u16(content, 0, static_cast<std::uint16_t>(key.size()));
    store_u16(content, 2, static_cast<std::uint16_t>(value.size()));
    std::copy(key.begin(), key.end(), content.begin() + 4);
    std::copy(value.begin(), value.end(),
              content.begin() + static_cast<std::ptrdiff_t>(4 + key.size()));
    return insert_cell(pos, content);
}

bool TreePage::insert_internal_cell(std::size_t pos,
                                    std::span<const std::byte> key,
                                    PageId child) {
    assert(pos >= 1);
    assert(key.size() <= kMaxKeySize);
    std::vector<std::byte> content(kInternalCellOverhead + key.size());
    store_u16(content, 0, static_cast<std::uint16_t>(key.size()));
    store_u64(content, 2, child);
    std::copy(key.begin(), key.end(), content.begin() + 10);
    return insert_cell(pos, content);
}

bool TreePage::set_leftmost_child(PageId child) {
    if (cell_count() > 0) {
        // The pseudo-cell's content size is fixed; overwrite in place.
        store_u64(image_, slot_offset(0) + 2, child);
        return true;
    }
    std::array<std::byte, kInternalCellOverhead> content{};
    store_u16(content, 0, 0);
    store_u64(content, 2, child);
    return insert_cell(0, content);
}

void TreePage::erase_cell(std::size_t pos) {
    assert(pos < cell_count());
    for (std::size_t i = pos; i + 1 < cell_count(); ++i) {
        write_slot(i, slot_offset(i + 1));
    }
    store_u16(image_, kOffCellCount,
              static_cast<std::uint16_t>(cell_count() - 1));
}

void TreePage::compact() {
    const std::size_t count = cell_count();
    std::vector<std::uint16_t> new_offsets(count);
    PageImage scratch{};
    std::uint16_t write = static_cast<std::uint16_t>(kPageSize);
    for (std::size_t i = 0; i < count; ++i) {
        const std::uint16_t off = slot_offset(i);
        const std::size_t size = cell_size_at(off);
        write = static_cast<std::uint16_t>(write - size);
        std::copy(image_.begin() + off,
                  image_.begin() + static_cast<std::ptrdiff_t>(off + size),
                  scratch.begin() + write);
        new_offsets[i] = write;
    }
    std::copy(scratch.begin() + write, scratch.begin() + kPageSize,
              image_.begin() + write);
    for (std::size_t i = 0; i < count; ++i) {
        write_slot(i, new_offsets[i]);
    }
    store_u16(image_, kOffContentStart, write);
}

}  // namespace jomodb

#pragma once

// Page layer: constants, the meta page codec, and the slotted tree
// page layout of 02-files-and-pages.md. This layer knows byte formats
// only — no files, no buffer pool, no tree logic (the tree's descent /
// split logic is Phase 2 and builds on these primitives).

#include <array>
#include <cstddef>
#include <cstdint>
#include <span>

#include "jomodb/jomodb.hpp"

namespace jomodb {

using PageId = std::uint64_t;
using Lsn = std::uint64_t;
using TxId = std::uint64_t;

// Fixed constants (02-files-and-pages.md section 5). kMaxKeySize and
// kMaxValueSize are API-contract constants and live in the public
// header.
inline constexpr std::size_t kPageSize = 4096;
inline constexpr std::size_t kHeaderSize = 64;
inline constexpr std::size_t kSlotSize = 2;
inline constexpr std::size_t kLeafCellOverhead = 4;     // key len + value len
inline constexpr std::size_t kInternalCellOverhead = 10;  // key len + child
inline constexpr std::size_t kAbsoluteMaxValueSize = 4025;

inline constexpr PageId kMetaPageId = 0;
inline constexpr PageId kNoPage = 0;  // null PageId (right link "none")

using PageImage = std::array<std::byte, kPageSize>;

// ------------------------------------------------------------------
// Meta page (page 0), 02-files-and-pages.md section 2.
// ------------------------------------------------------------------

struct MetaPage {
    std::uint64_t root_page_id = 0;
    std::uint64_t page_count = 0;
    std::uint64_t next_tx_id = 0;
    std::uint64_t created_with_version = 0;
};

// Writes the fields into `out` (fully overwritten) and seals the
// checksum (CRC-32C of bytes [0, 4084), stored at offset 4084).
void encode_meta_page(const MetaPage& meta, PageImage& out);

// Verifies the checksum, magic, format version and page size; any
// mismatch is Error::Corrupt.
std::expected<MetaPage, ErrorState> decode_meta_page(const PageImage& image);

// ------------------------------------------------------------------
// Tree page (pages >= 1), 02-files-and-pages.md section 3.
// ------------------------------------------------------------------

enum class PageType : std::uint8_t { kLeaf = 1, kInternal = 2 };

// A view over one page image. Does not own the bytes; the caller (the
// buffer pool guard, or a local image) keeps them alive.
class TreePage {
  public:
    explicit TreePage(std::span<std::byte, kPageSize> image)
        : image_(image) {}

    // Formats `image` as an empty page of the given type and level
    // with the given high key (empty span = no high key, the
    // rightmost node on its level). The checksum field is left zero;
    // whoever writes the page to disk seals it first (the buffer
    // pool's write-back seals its copy; see 04 section 5).
    // Precondition: high_key.size() <= kMaxKeySize.
    static void init(std::span<std::byte, kPageSize> image, PageType type,
                     std::uint16_t level,
                     std::span<const std::byte> high_key);

    // The checksum covers the whole page with the checksum field
    // treated as zero (02 section 3.1).
    static bool verify_checksum(
        std::span<const std::byte, kPageSize> image);
    void seal_checksum();

    // Header fields.
    PageType type() const;
    std::uint16_t level() const;
    std::uint16_t cell_count() const;
    std::uint16_t content_start() const;
    Lsn page_lsn() const;
    void set_page_lsn(Lsn lsn);
    PageId right_link() const;
    void set_right_link(PageId page);
    std::uint16_t high_key_length() const;
    std::span<const std::byte> high_key() const;

    // The free gap between the end of the slot array and
    // content_start. Holes left by erased cells are not included.
    std::uint16_t free_space() const;
    // Sum of the live cell content sizes (holes excluded).
    std::size_t live_content_bytes() const;
    // Would a cell of this content size fit, compacting first if
    // needed? (02 section 5's fit rule, at page granularity.)
    bool fits(std::size_t cell_content_size) const;

    // Cells, in slot (= key) order.
    std::span<const std::byte> cell_content(std::size_t slot) const;

    struct LeafCell {
        std::span<const std::byte> key;
        std::span<const std::byte> value;
    };
    LeafCell leaf_cell(std::size_t slot) const;

    struct InternalCell {
        std::span<const std::byte> key;  // empty for slot 0 (pseudo-cell)
        PageId child = 0;
    };
    InternalCell internal_cell(std::size_t slot) const;

    // Inserts a cell at slot position `pos` (0..cell_count), shifting
    // later slots up. Compacts the page first if the free gap is too
    // small but the live bytes fit. Returns false if the cell does
    // not fit even after compaction — the tree treats that as the
    // split trigger (03 section 5), so it is not an error here.
    // NOTES (Phase 1 choice, design-silent): the bool result keeps
    // "page full" out of the error taxonomy at this layer.
    bool insert_leaf_cell(std::size_t pos,
                          std::span<const std::byte> key,
                          std::span<const std::byte> value);
    // Separator cells live in slots 1..n; slot 0 is the pseudo-cell
    // (see set_leftmost_child). Precondition: pos >= 1.
    bool insert_internal_cell(std::size_t pos,
                              std::span<const std::byte> key, PageId child);
    // Writes slot 0's pseudo-cell (key length 0, child only). Creates
    // it if the page is empty; afterwards overwrites the child in
    // place (the content size is fixed at 10 bytes).
    bool set_leftmost_child(PageId child);

    // Removes the slot; the content bytes become a hole until the
    // next compaction (02 section 3).
    void erase_cell(std::size_t pos);

    // Rewrites cell contents contiguously against the end of the
    // page, in slot order, reclaiming holes.
    void compact();

  private:
    std::size_t slots_begin() const { return kHeaderSize + high_key_length(); }
    std::uint16_t slot_offset(std::size_t slot) const;
    void write_slot(std::size_t slot, std::uint16_t offset);
    std::size_t cell_size_at(std::uint16_t offset) const;
    bool insert_cell(std::size_t pos, std::span<const std::byte> content);

    std::span<std::byte, kPageSize> image_;
};

}  // namespace jomodb

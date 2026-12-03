#include "storage/meta_page.hpp"

#include <cstring>

#include "common/crc32c.hpp"

namespace jomodb {
namespace {

// All multi-byte integers are little-endian, as everywhere in the
// two files (the helpers assemble/disassemble byte by byte so the
// code does not depend on host layout). They mirror the ones in
// page.cpp, which are local to that file.
std::uint32_t load_u32(std::span<const std::byte> img, std::size_t off) {
    return std::to_integer<std::uint32_t>(img[off]) |
           (std::to_integer<std::uint32_t>(img[off + 1]) << 8) |
           (std::to_integer<std::uint32_t>(img[off + 2]) << 16) |
           (std::to_integer<std::uint32_t>(img[off + 3]) << 24);
}

std::uint64_t load_u64(std::span<const std::byte> img, std::size_t off) {
    return static_cast<std::uint64_t>(load_u32(img, off)) |
           (static_cast<std::uint64_t>(load_u32(img, off + 4)) << 32);
}

void store_u32(std::span<std::byte> img, std::size_t off, std::uint32_t v) {
    img[off] = static_cast<std::byte>(v & 0xFF);
    img[off + 1] = static_cast<std::byte>((v >> 8) & 0xFF);
    img[off + 2] = static_cast<std::byte>((v >> 16) & 0xFF);
    img[off + 3] = static_cast<std::byte>((v >> 24) & 0xFF);
}

void store_u64(std::span<std::byte> img, std::size_t off, std::uint64_t v) {
    store_u32(img, off, static_cast<std::uint32_t>(v & 0xFFFF'FFFFu));
    store_u32(img, off + 4,
              static_cast<std::uint32_t>((v >> 32) & 0xFFFF'FFFFu));
}

// Field offsets (03 section 6.2's table).
constexpr std::size_t kOffMagic = 0;             // 8: "JomoDB02"
constexpr std::size_t kOffFormatVersion = 8;     // 4
constexpr std::size_t kOffPageSize = 12;         // 4
constexpr std::size_t kOffGeneration = 16;       // 8
constexpr std::size_t kOffRootPageId = 24;       // 8
constexpr std::size_t kOffPageCount = 32;        // 8
constexpr std::size_t kOffNextTxId = 40;         // 8
constexpr std::size_t kOffLastCheckpointLsn = 48;  // 8
constexpr std::size_t kOffRedoStartLsn = 56;     // 8
constexpr std::size_t kOffLogStartLsn = 64;      // 8
constexpr std::size_t kOffLogSegmentSize = 72;   // 8
constexpr std::size_t kOffFsmSnapshotLsn = 80;   // 8
constexpr std::size_t kOffCreatedWithVersion = 88;  // 8
constexpr std::size_t kOffFlags = 96;            // 1 (+ 7 reserved)
constexpr std::size_t kOffLogEndAtShutdown = 104;  // 8
constexpr std::size_t kOffChecksum = 4084;       // 4

constexpr std::uint8_t kFlagCleanShutdown = 1;

}  // namespace

void encode_meta_page(const MetaPage& meta, PageImage& out) {
    out.fill(std::byte{0});
    const std::span<std::byte> img(out);
    std::memcpy(img.data(), "JomoDB02", 8);
    store_u32(img, kOffFormatVersion, kFormatVersion);
    store_u32(img, kOffPageSize, static_cast<std::uint32_t>(kPageSize));
    store_u64(img, kOffGeneration, meta.generation);
    store_u64(img, kOffRootPageId, meta.root_page_id);
    store_u64(img, kOffPageCount, meta.page_count);
    store_u64(img, kOffNextTxId, meta.next_tx_id);
    store_u64(img, kOffLastCheckpointLsn, meta.last_checkpoint_lsn);
    store_u64(img, kOffRedoStartLsn, meta.redo_start_lsn);
    store_u64(img, kOffLogStartLsn, meta.log_start_lsn);
    store_u64(img, kOffLogSegmentSize, meta.log_segment_size);
    store_u64(img, kOffFsmSnapshotLsn, meta.fsm_snapshot_lsn);
    store_u64(img, kOffCreatedWithVersion, meta.created_with_version);
    img[kOffFlags] =
        static_cast<std::byte>(meta.clean_shutdown ? kFlagCleanShutdown : 0);
    store_u64(img, kOffLogEndAtShutdown, meta.log_end_at_shutdown);
    const std::uint32_t crc =
        crc32c(std::span<const std::byte>(out).subspan(0, kOffChecksum));
    store_u32(img, kOffChecksum, crc);
}

std::expected<MetaPage, ErrorState> decode_meta_page(const PageImage& image) {
    const std::span<const std::byte> img(image);
    const std::uint32_t stored = load_u32(img, kOffChecksum);
    const std::uint32_t actual = crc32c(img.subspan(0, kOffChecksum));
    if (stored != actual) return std::unexpected(ErrorState{Error::Corrupt});
    // A version-1 page (magic "JomoDB01", format version 1) fails
    // here and at the version check below: format 1 is rejected,
    // not migrated (03 section 6.1).
    if (std::memcmp(img.data(), "JomoDB02", 8) != 0)
        return std::unexpected(ErrorState{Error::Corrupt});
    if (load_u32(img, kOffFormatVersion) != kFormatVersion)
        return std::unexpected(ErrorState{Error::Corrupt});
    if (load_u32(img, kOffPageSize) != kPageSize)
        return std::unexpected(ErrorState{Error::Corrupt});
    MetaPage meta;
    meta.generation = load_u64(img, kOffGeneration);
    meta.root_page_id = load_u64(img, kOffRootPageId);
    meta.page_count = load_u64(img, kOffPageCount);
    meta.next_tx_id = load_u64(img, kOffNextTxId);
    meta.last_checkpoint_lsn = load_u64(img, kOffLastCheckpointLsn);
    meta.redo_start_lsn = load_u64(img, kOffRedoStartLsn);
    meta.log_start_lsn = load_u64(img, kOffLogStartLsn);
    meta.log_segment_size = load_u64(img, kOffLogSegmentSize);
    meta.fsm_snapshot_lsn = load_u64(img, kOffFsmSnapshotLsn);
    meta.created_with_version = load_u64(img, kOffCreatedWithVersion);
    meta.clean_shutdown =
        (std::to_integer<unsigned>(img[kOffFlags]) & kFlagCleanShutdown) != 0;
    meta.log_end_at_shutdown = load_u64(img, kOffLogEndAtShutdown);
    return meta;
}

MetaSelection select_meta_page(const PageImage& copy_a,
                               const PageImage& copy_b) {
    MetaSelection selection;
    const auto a = decode_meta_page(copy_a);
    const auto b = decode_meta_page(copy_b);
    selection.a_valid = a.has_value();
    selection.b_valid = b.has_value();
    if (a && b) {
        // Both valid: the higher generation is current. A tie
        // cannot arise from the publish protocol; copy B wins it
        // so the choice is deterministic (see the header).
        if (a.value().generation > b.value().generation) {
            selection.newest_copy = MetaCopy::kA;
            selection.meta = a.value();
        } else {
            selection.newest_copy = MetaCopy::kB;
            selection.meta = b.value();
        }
    } else if (a) {
        selection.newest_copy = MetaCopy::kA;
        selection.meta = a.value();
    } else if (b) {
        selection.newest_copy = MetaCopy::kB;
        selection.meta = b.value();
    }
    return selection;
}

}  // namespace jomodb

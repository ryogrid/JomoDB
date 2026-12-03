#pragma once

// Meta page codec and copy selection (design-mvcc/03-wal-and-
// checkpoint-meta.md section 6). The meta page holds the database's
// restart state: tree root, page-ID high-water mark, transaction ID
// seed, and the checkpoint-derived pointers (last completed
// checkpoint, redo start, log start, FSM snapshot) that let open
// avoid scanning the whole WAL.
//
// Format version 2 keeps TWO copies of the meta page — page 0
// (copy A) and page 1 (copy B) — written alternately with a
// generation counter, so a torn write costs at most the update
// itself: the other copy still holds the previous state. Tree
// pages start at page 2. A version-1 file (single meta page,
// magic "JomoDB01") is rejected: its pages fail the checks below
// like any other invalid copy, and no migration is provided
// (03 section 6.1).
//
// This layer is a pure codec over page images, like the tree page
// codec in page.hpp: it knows byte formats and copy selection,
// nothing about files. DbInner owns the copies' placement and the
// publish protocol (write the alternate copy, then fsync).

#include <cstdint>

#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"

namespace jomodb {

// The on-disk format version written by this build (03
// section 6.1: bumped from 1 to 2 for the A/B meta pages).
inline constexpr std::uint32_t kFormatVersion = 2;

// Page IDs of the two meta copies; tree pages start after them.
inline constexpr PageId kMetaCopyAPageId = 0;
inline constexpr PageId kMetaCopyBPageId = 1;
inline constexpr PageId kFirstTreePageId = 2;

// The WAL segment size a database is created with, in bytes (03
// sections 5.2 and 6.2). Mirrors the compiled-in default of the
// config key wal.segment_size_bytes (src/common/config.hpp): the
// value is recorded in every meta page at creation, and open
// verifies it, because changing it would renumber every LSN. The
// WAL itself is not segmented yet; until it is, this constant is
// the only value ever recorded or accepted.
inline constexpr std::uint64_t kLogSegmentSize = 16'777'216;  // 16 MiB

// Which physical page holds a meta copy.
enum class MetaCopy : std::uint8_t { kA = 0, kB = 1 };

inline constexpr PageId meta_copy_page_id(MetaCopy copy) {
    return copy == MetaCopy::kA ? kMetaCopyAPageId : kMetaCopyBPageId;
}

inline constexpr MetaCopy other_meta_copy(MetaCopy copy) {
    return copy == MetaCopy::kA ? MetaCopy::kB : MetaCopy::kA;
}

// The decoded content of one meta page (03 section 6.2). All
// fields are plain values; encode_meta_page lays them out and
// seals the checksum.
struct MetaPage {
    // Increases by 1 on every meta write; of two valid copies the
    // higher generation is current.
    std::uint64_t generation = 0;
    PageId root_page_id = 0;
    // Pages in the DB file = the page-ID high-water mark; the
    // next PageId to allocate.
    std::uint64_t page_count = 0;
    // Seed for the transaction ID counter at open.
    std::uint64_t next_tx_id = 0;
    // The EndCheckpoint LSN of the last completed checkpoint
    // (03 section 4.1); 0 = no checkpoint has completed.
    Lsn last_checkpoint_lsn = 0;
    // The redo point stored by that EndCheckpoint.
    Lsn redo_start_lsn = 0;
    // The oldest retained log byte; analysis never reads below it.
    Lsn log_start_lsn = 0;
    // Segment size the WAL was written with (kLogSegmentSize).
    std::uint64_t log_segment_size = 0;
    // LSN of the first chunk of the most recent FsmSnapshot chunk
    // set; 0 = no snapshot yet.
    Lsn fsm_snapshot_lsn = 0;
    std::uint64_t created_with_version = 0;
    // Advisory only (03 section 6.2): set by shutdown's final meta
    // write, cleared by the first meta write of the next open.
    // Recovery's correctness never depends on it.
    bool clean_shutdown = false;
    // The log end recorded by shutdown's final meta write;
    // meaningful only when clean_shutdown is set.
    Lsn log_end_at_shutdown = 0;
};

// Writes the fields into `out` (fully overwritten) and seals the
// checksum (CRC-32C of bytes [0, 4084), stored at offset 4084).
void encode_meta_page(const MetaPage& meta, PageImage& out);

// Validates one copy: checksum, magic, format version and page
// size must all match. Any mismatch is Error::Corrupt — which, for
// a single copy, simply means "this copy is not usable"; callers
// deciding the database's fate use select_meta_page over both
// copies.
std::expected<MetaPage, ErrorState> decode_meta_page(
    const PageImage& image);

// The outcome of examining both meta copies at open (03
// section 6.5's ladder starts here). Recovery's fallback for the
// both-invalid case is a later layer's job; this struct is the
// raw result it will consume: which copies validated, and — when
// at least one did — the winning (highest-generation) copy and
// its content.
struct MetaSelection {
    bool a_valid = false;
    bool b_valid = false;
    // The copy holding the newest valid content; meaningful only
    // when any_valid(). The next publish writes the OTHER copy.
    MetaCopy newest_copy = MetaCopy::kA;
    // The winning copy's decoded content; meaningful only when
    // any_valid().
    MetaPage meta;

    bool any_valid() const { return a_valid || b_valid; }
    bool both_invalid() const { return !any_valid(); }
};

// Decodes both copies and picks the valid one with the higher
// generation. A tie cannot arise from the publish protocol
// (creation writes generations 0 and 1, every publish adds 1 to
// the alternate copy); if one is ever observed, copy B wins, so
// the choice is at least deterministic.
MetaSelection select_meta_page(const PageImage& copy_a,
                               const PageImage& copy_b);

}  // namespace jomodb

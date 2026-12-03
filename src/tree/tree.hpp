#pragma once

// B-link tree layer (03-b-link-tree.md): point lookup, insert,
// erase and range scan over the buffer pool, following the latch
// protocol of 03 sections 3 and 6 (coupled descent, shared latches
// on ancestors, the exclusive latch only on the target leaf or the
// separator-posting node, root changes only through the DbInner
// root latch).
//
// This is the internal, transaction-less layer of Phase 2: the
// transaction layer of Phase 3 wraps it with key locks and WAL
// logging. Operations validate their arguments exactly as the
// public API will (07-public-api.md): keys are non-empty, valid
// UTF-8, at most kMaxKeySize bytes; values obey the size limits of
// 02 section 5 (the guaranteed limit always works; larger values
// are accepted up to the per-operation limit of the leaf they land
// in, decision D5).

#include <cstddef>
#include <cstdint>
#include <functional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

#include "storage/buffer_pool.hpp"
#include "core/db_inner.hpp"
#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"
#include "tree/page_change_sink.hpp"

namespace jomodb {

// A key parameter of the public API shape (07-public-api.md;
// 02 section 4): non-empty unless `allow_empty` (the open scan
// bounds of decision D6), at most kMaxKeySize bytes, valid UTF-8.
// Shared by the tree layer and the transaction layer, which must
// reject the same arguments before taking any lock.
std::expected<void, ErrorState> validate_key_arg(std::string_view key, bool allow_empty);

class Tree {
  public:
    explicit Tree(DbInner& inner) : inner_(inner) {}

    // The value stored for `key` (an owned copy), or
    // Error::NotFound.
    std::expected<std::vector<std::byte>, ErrorState> get(std::string_view key);

    // The transaction layer's before-image read (05 section 3,
    // step 2): the key's current value (nullopt = the key does not
    // exist) plus the length of the high key of the leaf the key
    // lands in, which the per-operation value limit of 02 section 5
    // is computed against.
    struct Lookup {
        std::optional<std::vector<std::byte>> value;
        std::size_t high_key_length = 0;
    };
    std::expected<Lookup, ErrorState> lookup(std::string_view key);

    // Inserts or overwrites (03 section 5). Every page the
    // operation modifies is reported to `sink` together with its
    // before-image, still under the page's write latch; the sink
    // appends the physiological WAL record and stamps the page
    // with the record's LSN (design-mvcc/03 section 2.3). The
    // per-operation value limit of 02 section 5 is checked against
    // the leaf the key lands in, as before.
    std::expected<void, ErrorState> put(std::string_view key,
                     std::span<const std::byte> value,
                     PageChangeSink& sink);
    // Removes `key`; Error::NotFound if it did not exist. No merge,
    // no redistribution (03 section 7). Reporting as in put().
    std::expected<void, ErrorState> erase(std::string_view key,
                                          PageChangeSink& sink);

    struct Entry {
        std::string key;
        std::vector<std::byte> value;
    };
    // All entries with start <= key < end, in ascending key order
    // (03 section 8). An empty `start` means "from the first key";
    // an empty `end` means "to the end of the tree" (decision D6).
    // If both bounds are non-empty and start >= end, the result is
    // an empty vector with success.
    std::expected<std::vector<Entry>, ErrorState> scan_range(std::string_view start,
                                          std::string_view end);

    // The visitor form of the range scan: each entry in the range
    // is handed to `visit` at the moment it is copied out of its
    // leaf, while that leaf is still read-latched — the point at
    // which the transaction layer takes the entry's key lock
    // (06 sections 2.1 and 6). `visit` returns false to stop the
    // scan early. The result is ok(true) if the scan reached the
    // end of the range, ok(false) if the visitor stopped it; the
    // bounds and error behaviour are scan_range's.
    using ScanVisitor =
        std::function<bool(std::string_view key,
                           std::span<const std::byte> value)>;
    std::expected<bool, ErrorState> scan_range_visit(std::string_view start,
                                  std::string_view end,
                                  const ScanVisitor& visit);

    // Cell sequences as owned data, used by the split machinery
    // (public only so the implementation's file-local helpers can
    // name them; not part of the tree's operation surface).
    struct LeafData {
        std::vector<std::byte> key;
        std::vector<std::byte> value;
    };
    struct SepData {
        std::vector<std::byte> key;
        PageId child = 0;
    };

  private:

    // The common descent of 03 section 3, generalized: it stops at
    // the first page whose level is `stop_level` (0 = leaf) after
    // the move-right rule has settled, coupled throughout, with the
    // final page latched in `leaf_mode` (reached shared, then
    // re-fetched exclusively if leaf_mode asks for it, re-checking
    // the high key). Ancestors are always latched shared.
    std::expected<PageGuard, ErrorState> locate(std::span<const std::byte> key, bool has_key,
                             std::uint16_t stop_level, LatchMode leaf_mode);

    // Splits the write-latched leaf `leaf` so that it holds the
    // merged cell sequence `merged` (its current cells plus the
    // triggering cell, in key order), then posts the separator.
    // `leaf` is consumed (both split pages are unlatched before the
    // posting re-descent begins). `leaf_before` is the leaf's
    // before-image, snapshotted by put() before any modification.
    std::expected<void, ErrorState> split_leaf(PageGuard leaf,
                            const std::vector<LeafData>& merged,
                            const PageImage& leaf_before,
                            PageChangeSink& sink);
    // The multi-page form of split_leaf, used when no two-way
    // split position fits: `merged` is partitioned into the groups
    // delimited by `starts` (group g = merged[starts[g],
    // starts[g + 1])), one page per group, chained by right links,
    // with one separator posted per new page.
    std::expected<void, ErrorState> split_leaf_chain(PageGuard leaf,
                                  const std::vector<LeafData>& merged,
                                  const std::vector<std::size_t>& starts,
                                  const std::vector<std::byte>& old_high,
                                  PageId old_right, const PageImage& leaf_before,
                                  PageChangeSink& sink);
    // Splits the write-latched internal node `node` at `level` so
    // that it holds the merged separator sequence `merged`, then
    // posts the separator that moves up. `node_before` is the
    // node's before-image from post_separator().
    std::expected<void, ErrorState> split_internal(PageGuard node,
                                const std::vector<SepData>& merged,
                                PageId leftmost_child, std::uint16_t level,
                                const PageImage& node_before,
                                PageChangeSink& sink);
    // The multi-page form of split_internal: `starts` delimits
    // separator groups as in the partition function (group g =
    // merged[starts[g], starts[g + 1] - 1); the separator at
    // starts[g + 1] - 1 moves up between groups g and g + 1).
    std::expected<void, ErrorState> split_internal_chain(PageGuard node,
                                      const std::vector<SepData>& merged,
                                      PageId leftmost_child,
                                      std::uint16_t level,
                                      const std::vector<std::size_t>& starts,
                                      const std::vector<std::byte>& old_high,
                                      PageId old_right,
                                      const PageImage& node_before,
                                      PageChangeSink& sink);
    // Posts the separator (split_key -> new_page) for the node
    // `split_page` that split at `split_level` (03 section 5,
    // step 4): by root installation if that node is still the root,
    // otherwise by a coupled re-descent to its parent.
    std::expected<void, ErrorState> post_separator(std::vector<std::byte> split_key,
                                PageId new_page, PageId split_page,
                                std::uint16_t split_level,
                                PageChangeSink& sink);
    // Prepares a new root above `split_page` and installs it via
    // the root latch. Returns ok(true) if installed, ok(false) if
    // the root changed meanwhile (the prepared page is then
    // unreachable, exactly as 03 section 5 prescribes).
    std::expected<bool, ErrorState> install_root(const std::vector<std::byte>& split_key,
                              PageId new_page, PageId split_page,
                              std::uint16_t split_level,
                              PageChangeSink& sink);

    DbInner& inner_;
};

}  // namespace jomodb

#include "tree/tree.hpp"

#include <algorithm>
#include <cstring>
#include <optional>
#include <utility>

namespace jomodb {
namespace {

// ------------------------------------------------------------------
// Byte-string helpers. Keys are compared as raw byte strings
// (02 section 4): lexicographic over unsigned bytes.
// ------------------------------------------------------------------

std::span<const std::byte> as_bytes(std::string_view s) {
    return {reinterpret_cast<const std::byte*>(s.data()), s.size()};
}

std::span<const std::byte> as_bytes(const std::vector<std::byte>& v) {
    return {v.data(), v.size()};
}

std::vector<std::byte> to_bytes(std::span<const std::byte> s) {
    return {s.begin(), s.end()};
}

int compare_bytes(std::span<const std::byte> a,
                  std::span<const std::byte> b) {
    const std::size_t n = std::min(a.size(), b.size());
    if (n > 0) {
        const int r = std::memcmp(a.data(), b.data(), n);
        if (r != 0) return r;
    }
    if (a.size() < b.size()) return -1;
    if (a.size() > b.size()) return 1;
    return 0;
}

// ------------------------------------------------------------------
// Argument validation (07-public-api.md; 02 section 4).
// ------------------------------------------------------------------

bool valid_utf8(std::string_view s) {
    const auto* p = reinterpret_cast<const unsigned char*>(s.data());
    const std::size_t n = s.size();
    std::size_t i = 0;
    while (i < n) {
        const unsigned char c = p[i];
        if (c < 0x80) {
            ++i;
            continue;
        }
        std::uint32_t cp;
        std::size_t len;
        if ((c & 0xE0) == 0xC0) {
            cp = c & 0x1F;
            len = 2;
            if (cp < 2) return false;  // overlong lead C0/C1
        } else if ((c & 0xF0) == 0xE0) {
            cp = c & 0x0F;
            len = 3;
        } else if ((c & 0xF8) == 0xF0) {
            cp = c & 0x07;
            len = 4;
            if (cp > 4) return false;  // would exceed U+10FFFF
        } else {
            return false;
        }
        if (i + len > n) return false;
        for (std::size_t j = 1; j < len; ++j) {
            const unsigned char cc = p[i + j];
            if ((cc & 0xC0) != 0x80) return false;
            cp = (cp << 6) | (cc & 0x3F);
        }
        if (len == 3) {
            if (cp < 0x800) return false;  // overlong
            if (cp >= 0xD800 && cp <= 0xDFFF) return false;  // surrogate
        }
        if (len == 4 && (cp < 0x10000 || cp > 0x10FFFF)) return false;
        i += len;
    }
    return true;
}

// A key parameter: non-empty, at most kMaxKeySize bytes, valid
// UTF-8. (Scan bounds pass allow_empty for the open-bound
// convention of decision D6.)
std::expected<void, ErrorState> validate_key(std::string_view key, bool allow_empty) {
    if (key.empty()) {
        if (allow_empty) return {};
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    if (key.size() > kMaxKeySize) {
        return std::unexpected(ErrorState{Error::KeyTooLarge});
    }
    if (!valid_utf8(key)) {
        return std::unexpected(ErrorState{Error::InvalidArgument});
    }
    return {};
}

// ------------------------------------------------------------------
// Page reading helpers (call with the page's guard held).
// ------------------------------------------------------------------

// First slot whose cell key is >= `key` (binary search over slots).
std::size_t leaf_lower_bound(const TreePage& page,
                             std::span<const std::byte> key) {
    std::size_t lo = 0, hi = page.cell_count();
    while (lo < hi) {
        const std::size_t mid = lo + (hi - lo) / 2;
        if (compare_bytes(page.leaf_cell(mid).key, key) < 0) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

// The child to descend to for `key` (03 section 3): the first
// separator strictly greater than `key` selects the child stored in
// the slot just before it; slot 0's pseudo-cell covers "before the
// first separator". With no key (scan from the beginning) it is
// always the leftmost child.
PageId child_for_key(const TreePage& page, std::span<const std::byte> key,
                     bool has_key) {
    const std::size_t count = page.cell_count();
    if (!has_key) return page.internal_cell(0).child;
    std::size_t lo = 1, hi = count;
    while (lo < hi) {
        const std::size_t mid = lo + (hi - lo) / 2;
        if (compare_bytes(page.internal_cell(mid).key, key) <= 0) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    // lo = first separator slot with separator > key, or count.
    return page.internal_cell(lo - 1).child;
}

std::vector<Tree::LeafData> read_leaf_cells(const TreePage& page) {
    std::vector<Tree::LeafData> cells;
    cells.reserve(page.cell_count());
    for (std::size_t i = 0; i < page.cell_count(); ++i) {
        const auto cell = page.leaf_cell(i);
        cells.push_back(Tree::LeafData{to_bytes(cell.key),
                                       to_bytes(cell.value)});
    }
    return cells;
}

std::vector<Tree::SepData> read_separators(const TreePage& page) {
    std::vector<Tree::SepData> seps;
    for (std::size_t i = 1; i < page.cell_count(); ++i) {
        const auto cell = page.internal_cell(i);
        seps.push_back(Tree::SepData{to_bytes(cell.key), cell.child});
    }
    return seps;
}

// ------------------------------------------------------------------
// Split-point choice.
//
// 03 section 5 splits the merged sequence at the midpoint by count.
// A page, however, has a byte budget that also depends on the high
// key the page will carry, and cell sizes vary, so the count
// midpoint is adjusted to the nearest position (by count) at which
// both halves actually fit their pages. With values inside the
// guaranteed limit of 02 section 5 a fitting position always
// exists; the search only matters for values admitted under the
// per-operation limit. NOTES (design-silent): if no two-way
// position fits (a configuration the per-operation limit admits
// but no two-page split can hold), the split falls back to
// partitioning the sequence into a chain of three or more pages
// (see partition_leaf / partition_internal below); only a
// sequence no partition can hold reports ValueTooLarge.
// ------------------------------------------------------------------

std::size_t leaf_cell_total(const Tree::LeafData& cell) {
    return kSlotSize + kLeafCellOverhead + cell.key.size() +
           cell.value.size();
}

bool leaf_half_fits(const std::vector<Tree::LeafData>& cells,
                    std::size_t begin, std::size_t end,
                    std::size_t high_key_len) {
    std::size_t used = kHeaderSize + high_key_len;
    for (std::size_t i = begin; i < end; ++i) used += leaf_cell_total(cells[i]);
    return used <= kPageSize;
}

// Split position p: left = cells[0, p), right = cells[p, size).
// The left page's high key becomes cells[p].key; the right page
// keeps the old high key.
std::optional<std::size_t> choose_leaf_split(
    const std::vector<Tree::LeafData>& cells, std::size_t old_high_key_len) {
    const std::size_t m = cells.size();
    std::optional<std::size_t> best;
    std::size_t best_dist = 0;
    for (std::size_t p = 1; p < m; ++p) {
        if (!leaf_half_fits(cells, 0, p, cells[p].key.size())) continue;
        if (!leaf_half_fits(cells, p, m, old_high_key_len)) continue;
        const std::size_t dist = (2 * p >= m) ? (2 * p - m) : (m - 2 * p);
        if (!best || dist < best_dist) {
            best = p;
            best_dist = dist;
        }
    }
    return best;
}

std::size_t sep_cell_total(const Tree::SepData& sep) {
    return kSlotSize + kInternalCellOverhead + sep.key.size();
}

bool internal_half_fits(const std::vector<Tree::SepData>& seps,
                        std::size_t begin, std::size_t end,
                        std::size_t high_key_len) {
    // kSlotSize + kInternalCellOverhead is the slot-0 pseudo-cell
    // (its slot and its content), matching TreePage's accounting.
    std::size_t used = kHeaderSize + high_key_len + kSlotSize +
                       kInternalCellOverhead;
    for (std::size_t i = begin; i < end; ++i) used += sep_cell_total(seps[i]);
    return used <= kPageSize;
}

// Midpoint index `mid`: seps[mid] moves up (it is dropped from both
// halves); left = seps[0, mid) under high key seps[mid].key, right =
// seps(mid, size) under the old high key, with seps[mid].child as
// the right page's leftmost child.
std::optional<std::size_t> choose_internal_split(
    const std::vector<Tree::SepData>& seps, std::size_t old_high_key_len) {
    const std::size_t m = seps.size();
    std::optional<std::size_t> best;
    std::size_t best_dist = 0;
    for (std::size_t mid = 0; mid < m; ++mid) {
        if (!internal_half_fits(seps, 0, mid, seps[mid].key.size())) {
            continue;
        }
        if (!internal_half_fits(seps, mid + 1, m, old_high_key_len)) {
            continue;
        }
        const std::size_t dist = (2 * mid >= m) ? (2 * mid - m) : (m - 2 * mid);
        if (!best || dist < best_dist) {
            best = mid;
            best_dist = dist;
        }
    }
    return best;
}

// ------------------------------------------------------------------
// Multi-page split fallback. Rarely, no two-way split position
// fits (a page can hold two cells that cannot be separated into
// two pages once the high keys they would carry are accounted
// for). The merged sequence is then partitioned into a chain of
// pages by a right-to-left feasibility DP whose reconstruction
// greedily takes the longest feasible group at each step; that
// greedy choice is not guaranteed to use the fewest pages.
// Group [begin, end) carries high key cells[end].key (or the old
// high key for the last group). Returns the group start indices,
// beginning with 0 and ending with the sequence length, or
// nullopt if no partition exists at all (only possible for cells
// admitted under the per-operation limit that cannot fit under
// any successor's key).
// ------------------------------------------------------------------

std::optional<std::vector<std::size_t>> partition_leaf(
    const std::vector<Tree::LeafData>& cells, std::size_t old_high_key_len) {
    const std::size_t m = cells.size();
    std::vector<std::size_t> prefix(m + 1, 0);
    for (std::size_t i = 0; i < m; ++i) {
        prefix[i + 1] = prefix[i] + leaf_cell_total(cells[i]);
    }
    auto group_fits = [&](std::size_t begin, std::size_t end) {
        const std::size_t hk =
            (end < m) ? cells[end].key.size() : old_high_key_len;
        return kHeaderSize + hk + (prefix[end] - prefix[begin]) <= kPageSize;
    };
    std::vector<char> feasible(m + 1, 0);
    feasible[m] = 1;
    for (std::size_t i = m; i-- > 0;) {
        for (std::size_t end = i + 1; end <= m; ++end) {
            if (group_fits(i, end) && feasible[end]) {
                feasible[i] = 1;
                break;
            }
        }
    }
    if (!feasible[0]) return std::nullopt;
    std::vector<std::size_t> starts{0};
    std::size_t i = 0;
    while (i < m) {
        std::size_t chosen = m;
        for (std::size_t end = m; end > i; --end) {
            if (group_fits(i, end) && feasible[end]) {
                chosen = end;
                break;
            }
        }
        starts.push_back(chosen);
        i = chosen;
    }
    return starts;
}

// The same partition for internal nodes, in separator space: a
// group is a run of separators kept together; the separator after
// a group (its cut) moves up instead of being kept. Returns group
// start indices with a final sentinel of seps.size() + 1: group g
// holds seps[starts[g], starts[g + 1] - 1), the cut separator
// between groups g and g + 1 is seps[starts[g + 1] - 1], and group
// g + 1's leftmost child is that separator's child.
std::optional<std::vector<std::size_t>> partition_internal(
    const std::vector<Tree::SepData>& seps, std::size_t old_high_key_len) {
    const std::size_t m = seps.size();
    std::vector<std::size_t> prefix(m + 1, 0);
    for (std::size_t i = 0; i < m; ++i) {
        prefix[i + 1] = prefix[i] + sep_cell_total(seps[i]);
    }
    auto group_fits = [&](std::size_t begin, std::size_t end) {
        // Group holds seps[begin, end); `end` is the cut index (or m).
        const std::size_t hk =
            (end < m) ? seps[end].key.size() : old_high_key_len;
        return kHeaderSize + hk + kSlotSize + kInternalCellOverhead +
                   (prefix[end] - prefix[begin]) <=
               kPageSize;
    };
    // feasible[s]: seps[s, m) can be partitioned; the group starting
    // at s ends at a cut e (seps[e] moves up) and continues at e + 1.
    std::vector<char> feasible(m + 1, 0);
    feasible[m] = 1;
    for (std::size_t s = m; s-- > 0;) {
        for (std::size_t e = s; e <= m; ++e) {
            if (group_fits(s, e) && (e == m || feasible[e + 1])) {
                feasible[s] = 1;
                break;
            }
        }
    }
    if (!feasible[0]) return std::nullopt;
    std::vector<std::size_t> starts{0};
    std::size_t s = 0;
    while (s < m) {
        std::size_t chosen = m;
        for (std::size_t e = m; e >= s; --e) {
            if (group_fits(s, e) && (e == m || feasible[e + 1])) {
                chosen = e;
                break;
            }
            if (e == 0) break;
        }
        if (chosen == m) {
            starts.push_back(m + 1);  // sentinel
            s = m;
        } else {
            starts.push_back(chosen + 1);
            s = chosen + 1;
        }
    }
    if (starts.back() != m + 1) starts.push_back(m + 1);
    return starts;
}

template <typename T, typename U>
std::expected<T, ErrorState> fail_like(const std::expected<U, ErrorState>& r) {
    return std::unexpected(r.error());
}

// The before-image of a page the caller is about to modify,
// copied out under its write latch (design-mvcc/03 section 2.3's
// capture mechanism): after the modification the tree hands the
// snapshot and the live guard to the PageChangeSink, which diffs
// the two images into the WAL record's spans.
PageImage snapshot_of(const PageGuard& guard) {
    PageImage image;
    const auto bytes = guard.bytes();
    std::copy(bytes.begin(), bytes.end(), image.begin());
    return image;
}

}  // namespace

std::expected<void, ErrorState> validate_key_arg(std::string_view key, bool allow_empty) {
    return validate_key(key, allow_empty);
}

// ------------------------------------------------------------------
// Descent (03 section 3)
// ------------------------------------------------------------------

std::expected<PageGuard, ErrorState> Tree::locate(std::span<const std::byte> key, bool has_key,
                               std::uint16_t stop_level,
                               LatchMode leaf_mode) {
    PageId page_id = inner_.root_page_id();  // root latch: copy + release
    PageGuard parent;  // coupling: the page we came from, held while
                       // the next page is being fetched
    LatchMode mode = LatchMode::kRead;  // ancestors are always shared
    for (;;) {
        auto fetched = inner_.pool.fetch(page_id, mode);
        if (!fetched) return fail_like<PageGuard>(fetched);
        PageGuard page = std::move(fetched).value();
        parent = PageGuard{};  // child is latched: release the parent
        TreePage view(page.bytes());
        if (view.level() < stop_level) {
            // The tree is shorter than the level the caller asked
            // for: structural corruption (cannot occur through the
            // tree's own operations).
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        if (has_key) {
            const auto high = view.high_key();
            if (!high.empty() && compare_bytes(key, high) >= 0) {
                page_id = view.right_link();  // move right (B-link step)
                parent = std::move(page);     // sibling latched first
                continue;
            }
        }
        if (view.level() == stop_level) {
            if (mode == leaf_mode) {
                return page;
            }
            // The target page was reached shared but the caller
            // needs it exclusively: release and re-fetch the same
            // page in write mode, then loop to re-check the high
            // key — a split may have moved the key's range right
            // while the page was unlatched.
            mode = leaf_mode;
            continue;  // `page` is destroyed: unlatch + unpin
        }
        page_id = child_for_key(view, key, has_key);
        parent = std::move(page);
    }
}

// ------------------------------------------------------------------
// Search (03 section 4)
// ------------------------------------------------------------------

std::expected<std::vector<std::byte>, ErrorState> Tree::get(std::string_view key) {
    auto valid = validate_key(key, /*allow_empty=*/false);
    if (!valid) return fail_like<std::vector<std::byte>>(valid);
    if (inner_.is_closed()) {
        return std::unexpected(ErrorState{Error::DbClosed});
    }
    const auto key_bytes = as_bytes(key);
    auto leaf = locate(key_bytes, /*has_key=*/true, /*stop_level=*/0,
                       LatchMode::kRead);
    if (!leaf) return fail_like<std::vector<std::byte>>(leaf);
    PageGuard guard = std::move(leaf).value();
    TreePage view(guard.bytes());
    const std::size_t pos = leaf_lower_bound(view, key_bytes);
    if (pos < view.cell_count() &&
        compare_bytes(view.leaf_cell(pos).key, key_bytes) == 0) {
        const auto cell = view.leaf_cell(pos);
        // Copy the value out under the read latch, then unlatch.
        return to_bytes(cell.value);
    }
    return std::unexpected(ErrorState{Error::NotFound});
}

std::expected<Tree::Lookup, ErrorState> Tree::lookup(std::string_view key) {
    auto valid = validate_key(key, /*allow_empty=*/false);
    if (!valid) return fail_like<Lookup>(valid);
    if (inner_.is_closed()) {
        return std::unexpected(ErrorState{Error::DbClosed});
    }
    const auto key_bytes = as_bytes(key);
    auto leaf = locate(key_bytes, /*has_key=*/true, /*stop_level=*/0,
                       LatchMode::kRead);
    if (!leaf) return fail_like<Lookup>(leaf);
    PageGuard guard = std::move(leaf).value();
    TreePage view(guard.bytes());
    Lookup out;
    out.high_key_length = view.high_key_length();
    const std::size_t pos = leaf_lower_bound(view, key_bytes);
    if (pos < view.cell_count() &&
        compare_bytes(view.leaf_cell(pos).key, key_bytes) == 0) {
        out.value = to_bytes(view.leaf_cell(pos).value);
    }
    return out;
}

// ------------------------------------------------------------------
// Insert (03 section 5)
// ------------------------------------------------------------------

std::expected<void, ErrorState> Tree::put(std::string_view key,
                       std::span<const std::byte> value,
                       PageChangeSink& sink) {
    auto valid = validate_key(key, /*allow_empty=*/false);
    if (!valid) return valid;
    if (value.size() > kAbsoluteMaxValueSize) {
        return std::unexpected(ErrorState{Error::ValueTooLarge});
    }
    if (inner_.is_closed()) return std::unexpected(ErrorState{Error::DbClosed});
    const auto key_bytes = as_bytes(key);

    auto leaf = locate(key_bytes, /*has_key=*/true, /*stop_level=*/0,
                       LatchMode::kWrite);
    if (!leaf) return fail_like<void>(leaf);
    PageGuard guard = std::move(leaf).value();
    // The capture snapshot: taken before any modification of the
    // leaf, under its write latch. If the operation splits, the
    // snapshot travels into split_leaf with the guard.
    const PageImage before = snapshot_of(guard);
    TreePage view(guard.bytes());

    // The per-operation value limit of 02 section 5, against the
    // high key of the leaf the key lands in (decision D5).
    const std::size_t limit =
        kPageSize - kHeaderSize - kSlotSize - kLeafCellOverhead - key.size() -
        view.high_key_length();
    if (value.size() > limit) {
        return std::unexpected(ErrorState{Error::ValueTooLarge});
    }

    const std::size_t pos = leaf_lower_bound(view, key_bytes);
    const bool found = pos < view.cell_count() &&
                       compare_bytes(view.leaf_cell(pos).key, key_bytes) == 0;
    if (found) {
        // Overwrite: in place if the new cell fits once the old one
        // is removed (03 section 5, step 2); otherwise split with
        // the merged sequence.
        const auto old = view.leaf_cell(pos);
        const std::size_t old_total =
            kLeafCellOverhead + old.key.size() + old.value.size();
        const std::size_t new_total =
            kLeafCellOverhead + key.size() + value.size();
        const std::size_t used_after = kHeaderSize + view.high_key_length() +
                                       kSlotSize * view.cell_count() +
                                       view.live_content_bytes() - old_total +
                                       new_total;
        if (used_after <= kPageSize) {
            view.erase_cell(pos);
            const bool inserted =
                view.insert_leaf_cell(pos, key_bytes, value);
            if (!inserted) return std::unexpected(ErrorState{Error::Corrupt});
            return sink.data_page_changed(guard, before);
        }
        auto merged = read_leaf_cells(view);
        merged[pos].value = to_bytes(value);
        return split_leaf(std::move(guard), merged, before, sink);
    }

    if (view.insert_leaf_cell(pos, key_bytes, value)) {
        return sink.data_page_changed(guard, before);
    }
    // Does not fit even after compaction: split with the merged
    // sequence (the new cell inserted in key order).
    auto merged = read_leaf_cells(view);
    merged.insert(merged.begin() + static_cast<std::ptrdiff_t>(pos),
                  LeafData{to_bytes(key_bytes), to_bytes(value)});
    return split_leaf(std::move(guard), merged, before, sink);
}

std::expected<void, ErrorState> Tree::split_leaf(PageGuard leaf,
                              const std::vector<LeafData>& merged,
                              const PageImage& leaf_before,
                              PageChangeSink& sink) {
    TreePage view(leaf.bytes());
    const std::vector<std::byte> old_high = to_bytes(view.high_key());
    const PageId old_right = view.right_link();
    const PageId leaf_id = leaf.page_id();

    const auto pos = choose_leaf_split(merged, old_high.size());
    if (!pos) {
        // No two-way split position fits: partition the merged
        // sequence into a chain of pages instead.
        const auto starts = partition_leaf(merged, old_high.size());
        if (!starts) return std::unexpected(ErrorState{Error::ValueTooLarge});
        return split_leaf_chain(std::move(leaf), merged, *starts, old_high,
                                old_right, leaf_before, sink);
    }
    const std::size_t p = *pos;

    auto allocated = inner_.allocate_page();
    if (!allocated) return fail_like<void>(allocated);
    const PageId sibling_id = allocated.value();
    auto fetched = inner_.pool.new_page(sibling_id, LatchMode::kWrite);
    if (!fetched) return fail_like<void>(fetched);
    PageGuard sibling = std::move(fetched).value();

    // The right sibling: upper half, the old high key and right
    // link. (Two pages latched: leaf + sibling, left to right.)
    {
        TreePage::init(sibling.bytes(), PageType::kLeaf, /*level=*/0,
                       as_bytes(old_high));
        TreePage sv(sibling.bytes());
        sv.set_right_link(old_right);
        for (std::size_t i = p; i < merged.size(); ++i) {
            if (!sv.insert_leaf_cell(i - p, as_bytes(merged[i].key),
                                     as_bytes(merged[i].value))) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.page_created(sibling);
        if (!reported) return reported;
    }
    // The leaf keeps the lower half; its high key becomes the split
    // key (the first key of the sibling).
    const std::vector<std::byte> split_key = merged[p].key;
    {
        TreePage::init(leaf.bytes(), PageType::kLeaf, /*level=*/0,
                       as_bytes(split_key));
        TreePage lv(leaf.bytes());
        lv.set_right_link(sibling_id);
        for (std::size_t i = 0; i < p; ++i) {
            if (!lv.insert_leaf_cell(i, as_bytes(merged[i].key),
                                     as_bytes(merged[i].value))) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.structural_page_changed(leaf, leaf_before);
        if (!reported) return reported;
    }
    // Both pages are published through the right link before the
    // separator exists (I7-style reasoning); unlatch both, then post
    // the separator by re-descent.
    sibling = PageGuard{};
    leaf = PageGuard{};
    return post_separator(split_key, sibling_id, leaf_id, /*split_level=*/0,
                          sink);
}

// ------------------------------------------------------------------
// Separator posting and root installation (03 section 5, step 4)
// ------------------------------------------------------------------

std::expected<void, ErrorState> Tree::post_separator(std::vector<std::byte> split_key,
                                  PageId new_page, PageId split_page,
                                  std::uint16_t split_level,
                                  PageChangeSink& sink) {
    if (inner_.root_page_id() == split_page) {
        auto installed =
            install_root(split_key, new_page, split_page, split_level, sink);
        if (!installed) return fail_like<void>(installed);
        if (installed.value()) return {};
        // The root changed meanwhile: fall through and post by the
        // normal re-descent.
    }
    const auto target_level =
        static_cast<std::uint16_t>(split_level + 1);
    auto node = locate(as_bytes(split_key), /*has_key=*/true, target_level,
                       LatchMode::kWrite);
    if (!node) return fail_like<void>(node);
    PageGuard guard = std::move(node).value();
    const PageImage before = snapshot_of(guard);
    TreePage view(guard.bytes());

    auto seps = read_separators(view);
    const PageId leftmost = view.internal_cell(0).child;
    std::size_t idx = 0;
    while (idx < seps.size() &&
           compare_bytes(as_bytes(seps[idx].key), as_bytes(split_key)) <= 0) {
        ++idx;
    }
    // Separator slots start at 1 (slot 0 is the pseudo-cell).
    if (view.insert_internal_cell(idx + 1, as_bytes(split_key), new_page)) {
        return sink.structural_page_changed(guard, before);
    }
    seps.insert(seps.begin() + static_cast<std::ptrdiff_t>(idx),
                SepData{split_key, new_page});
    return split_internal(std::move(guard), seps, leftmost, target_level,
                          before, sink);
}

std::expected<void, ErrorState> Tree::split_internal(PageGuard node,
                                  const std::vector<SepData>& merged,
                                  PageId leftmost_child,
                                  std::uint16_t level,
                                  const PageImage& node_before,
                                  PageChangeSink& sink) {
    TreePage view(node.bytes());
    const std::vector<std::byte> old_high = to_bytes(view.high_key());
    const PageId old_right = view.right_link();
    const PageId node_id = node.page_id();

    const auto mid = choose_internal_split(merged, old_high.size());
    if (!mid) {
        const auto starts = partition_internal(merged, old_high.size());
        if (!starts) return std::unexpected(ErrorState{Error::Corrupt});
        return split_internal_chain(std::move(node), merged, leftmost_child,
                                    level, *starts, old_high, old_right,
                                    node_before, sink);
    }
    const std::size_t m = *mid;
    const std::vector<std::byte> up_key = merged[m].key;

    auto allocated = inner_.allocate_page();
    if (!allocated) return fail_like<void>(allocated);
    const PageId sibling_id = allocated.value();
    auto fetched = inner_.pool.new_page(sibling_id, LatchMode::kWrite);
    if (!fetched) return fail_like<void>(fetched);
    PageGuard sibling = std::move(fetched).value();

    // The right sibling: separators after the one that moves up;
    // its leftmost child is the moved-up separator's child.
    {
        TreePage::init(sibling.bytes(), PageType::kInternal, level,
                       as_bytes(old_high));
        TreePage sv(sibling.bytes());
        sv.set_right_link(old_right);
        if (!sv.set_leftmost_child(merged[m].child)) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        for (std::size_t i = m + 1; i < merged.size(); ++i) {
            if (!sv.insert_internal_cell(i - m, as_bytes(merged[i].key),
                                         merged[i].child)) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.page_created(sibling);
        if (!reported) return reported;
    }
    // The node keeps the separators before the moved-up one; its
    // high key becomes the moved-up separator's key.
    {
        TreePage::init(node.bytes(), PageType::kInternal, level,
                       as_bytes(up_key));
        TreePage nv(node.bytes());
        nv.set_right_link(sibling_id);
        if (!nv.set_leftmost_child(leftmost_child)) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        for (std::size_t i = 0; i < m; ++i) {
            if (!nv.insert_internal_cell(i + 1, as_bytes(merged[i].key),
                                         merged[i].child)) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.structural_page_changed(node, node_before);
        if (!reported) return reported;
    }
    sibling = PageGuard{};
    node = PageGuard{};
    return post_separator(up_key, sibling_id, node_id, level, sink);
}

std::expected<void, ErrorState> Tree::split_leaf_chain(PageGuard leaf,
                                    const std::vector<LeafData>& merged,
                                    const std::vector<std::size_t>& starts,
                                    const std::vector<std::byte>& old_high,
                                    PageId old_right,
                                    const PageImage& leaf_before,
                                    PageChangeSink& sink) {
    const PageId leaf_id = leaf.page_id();
    const std::size_t groups = starts.size() - 1;
    // A chain partition has at least two groups by construction;
    // anything less would read past the merged sequence below.
    if (groups < 2) return std::unexpected(ErrorState{Error::Corrupt});
    // Allocate every sibling first (the allocator takes no pool
    // pins), so each page can be built with its right link known.
    std::vector<PageId> ids{leaf_id};
    for (std::size_t g = 1; g < groups; ++g) {
        auto allocated = inner_.allocate_page();
        if (!allocated) return fail_like<void>(allocated);
        ids.push_back(allocated.value());
    }
    // Build the siblings one guard at a time (pins: the leaf plus
    // one sibling). A failure here leaves the leaf untouched and
    // the built siblings unreachable.
    for (std::size_t g = 1; g < groups; ++g) {
        auto fetched = inner_.pool.new_page(ids[g], LatchMode::kWrite);
        if (!fetched) return fail_like<void>(fetched);
        PageGuard guard = std::move(fetched).value();
        const bool last = (g + 1 == groups);
        TreePage::init(guard.bytes(), PageType::kLeaf, /*level=*/0,
                       last ? as_bytes(old_high)
                            : as_bytes(merged[starts[g + 1]].key));
        TreePage sv(guard.bytes());
        sv.set_right_link(last ? old_right : ids[g + 1]);
        for (std::size_t i = starts[g]; i < starts[g + 1]; ++i) {
            if (!sv.insert_leaf_cell(i - starts[g], as_bytes(merged[i].key),
                                     as_bytes(merged[i].value))) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.page_created(guard);
        if (!reported) return reported;
    }
    // The leaf keeps group 0.
    {
        TreePage::init(leaf.bytes(), PageType::kLeaf, /*level=*/0,
                       as_bytes(merged[starts[1]].key));
        TreePage lv(leaf.bytes());
        lv.set_right_link(ids[1]);
        for (std::size_t i = 0; i < starts[1]; ++i) {
            if (!lv.insert_leaf_cell(i, as_bytes(merged[i].key),
                                     as_bytes(merged[i].value))) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.structural_page_changed(leaf, leaf_before);
        if (!reported) return reported;
    }
    leaf = PageGuard{};
    // Post one separator per new sibling, in key order.
    for (std::size_t g = 1; g < groups; ++g) {
        auto posted = post_separator(merged[starts[g]].key, ids[g], leaf_id,
                                     /*split_level=*/0, sink);
        if (!posted) return posted;
    }
    return {};
}

std::expected<void, ErrorState> Tree::split_internal_chain(
    PageGuard node, const std::vector<SepData>& merged,
    PageId leftmost_child, std::uint16_t level,
    const std::vector<std::size_t>& starts,
    const std::vector<std::byte>& old_high, PageId old_right,
    const PageImage& node_before, PageChangeSink& sink) {
    const PageId node_id = node.page_id();
    const std::size_t groups = starts.size() - 1;
    // A chain partition has at least two groups by construction;
    // anything less would read past the merged sequence below.
    if (groups < 2) return std::unexpected(ErrorState{Error::Corrupt});
    std::vector<PageId> ids{node_id};
    for (std::size_t g = 1; g < groups; ++g) {
        auto allocated = inner_.allocate_page();
        if (!allocated) return fail_like<void>(allocated);
        ids.push_back(allocated.value());
    }
    // Sibling group g: leftmost child is the child of the cut
    // separator before it (merged[starts[g] - 1]); its separators
    // are merged[starts[g], starts[g + 1] - 1); its high key is the
    // next cut separator's key, or the old high key for the last
    // group.
    for (std::size_t g = 1; g < groups; ++g) {
        auto fetched = inner_.pool.new_page(ids[g], LatchMode::kWrite);
        if (!fetched) return fail_like<void>(fetched);
        PageGuard guard = std::move(fetched).value();
        const bool last = (g + 1 == groups);
        TreePage::init(guard.bytes(), PageType::kInternal, level,
                       last ? as_bytes(old_high)
                            : as_bytes(merged[starts[g + 1] - 1].key));
        TreePage sv(guard.bytes());
        sv.set_right_link(last ? old_right : ids[g + 1]);
        if (!sv.set_leftmost_child(merged[starts[g] - 1].child)) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        const std::size_t end = starts[g + 1] - 1;
        for (std::size_t i = starts[g]; i < end; ++i) {
            if (!sv.insert_internal_cell(i - starts[g] + 1,
                                         as_bytes(merged[i].key),
                                         merged[i].child)) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.page_created(guard);
        if (!reported) return reported;
    }
    // The node keeps group 0 under the first cut separator's key.
    {
        TreePage::init(node.bytes(), PageType::kInternal, level,
                       as_bytes(merged[starts[1] - 1].key));
        TreePage nv(node.bytes());
        nv.set_right_link(ids[1]);
        if (!nv.set_leftmost_child(leftmost_child)) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        const std::size_t end = starts[1] - 1;
        for (std::size_t i = 0; i < end; ++i) {
            if (!nv.insert_internal_cell(i + 1, as_bytes(merged[i].key),
                                         merged[i].child)) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
        }
        auto reported = sink.structural_page_changed(node, node_before);
        if (!reported) return reported;
    }
    node = PageGuard{};
    // Post each cut separator, in key order; each points at the
    // page of the group that follows it.
    for (std::size_t g = 0; g + 1 < groups; ++g) {
        auto posted = post_separator(merged[starts[g + 1] - 1].key, ids[g + 1],
                                     node_id, level, sink);
        if (!posted) return posted;
    }
    return {};
}

std::expected<bool, ErrorState> Tree::install_root(const std::vector<std::byte>& split_key,
                                PageId new_page, PageId split_page,
                                std::uint16_t split_level,
                                PageChangeSink& sink) {
    auto allocated = inner_.allocate_page();
    if (!allocated) return fail_like<bool>(allocated);
    const PageId root_id = allocated.value();
    auto fetched = inner_.pool.new_page(root_id, LatchMode::kWrite);
    if (!fetched) return fail_like<bool>(fetched);
    PageGuard guard = std::move(fetched).value();
    {
        TreePage::init(guard.bytes(), PageType::kInternal,
                       static_cast<std::uint16_t>(split_level + 1),
                       std::span<const std::byte>{});
        TreePage view(guard.bytes());
        if (!view.set_leftmost_child(split_page) ||
            !view.insert_internal_cell(1, as_bytes(split_key), new_page)) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        auto reported = sink.page_created(guard);
        if (!reported) return fail_like<bool>(reported);
    }
    guard = PageGuard{};  // the root latch is held only for the swap
    auto swapped = inner_.swap_root_page_id(split_page, root_id);
    if (!swapped) return fail_like<bool>(swapped);
    return swapped.value();
}

// ------------------------------------------------------------------
// Delete (03 section 7)
// ------------------------------------------------------------------

std::expected<void, ErrorState> Tree::erase(std::string_view key,
                                            PageChangeSink& sink) {
    auto valid = validate_key(key, /*allow_empty=*/false);
    if (!valid) return valid;
    if (inner_.is_closed()) return std::unexpected(ErrorState{Error::DbClosed});
    const auto key_bytes = as_bytes(key);
    auto leaf = locate(key_bytes, /*has_key=*/true, /*stop_level=*/0,
                       LatchMode::kWrite);
    if (!leaf) return fail_like<void>(leaf);
    PageGuard guard = std::move(leaf).value();
    const PageImage before = snapshot_of(guard);
    TreePage view(guard.bytes());
    const std::size_t pos = leaf_lower_bound(view, key_bytes);
    if (pos >= view.cell_count() ||
        compare_bytes(view.leaf_cell(pos).key, key_bytes) != 0) {
        return std::unexpected(ErrorState{Error::NotFound});
    }
    view.erase_cell(pos);  // the content becomes a hole; no merge
    return sink.data_page_changed(guard, before);
}

// ------------------------------------------------------------------
// Range scan (03 section 8)
// ------------------------------------------------------------------

std::expected<bool, ErrorState> Tree::scan_range_visit(std::string_view start,
                                    std::string_view end,
                                    const ScanVisitor& visit) {
    auto valid_start = validate_key(start, /*allow_empty=*/true);
    if (!valid_start) return fail_like<bool>(valid_start);
    auto valid_end = validate_key(end, /*allow_empty=*/true);
    if (!valid_end) return fail_like<bool>(valid_end);
    if (inner_.is_closed()) {
        return std::unexpected(ErrorState{Error::DbClosed});
    }
    if (!start.empty() && !end.empty() && start >= end) {
        return true;
    }
    const bool has_start = !start.empty();
    const bool has_end = !end.empty();
    const auto start_bytes = as_bytes(start);
    const auto end_bytes = as_bytes(end);

    auto leaf = locate(start_bytes, has_start, /*stop_level=*/0,
                       LatchMode::kRead);
    if (!leaf) return fail_like<bool>(leaf);
    PageGuard guard = std::move(leaf).value();

    std::vector<std::byte> last_key;
    bool have_last = false;
    for (;;) {
        TreePage view(guard.bytes());
        const auto high = view.high_key();
        // Skip a leaf the scan has already passed (possible only
        // if a concurrent split moved its range right; 03 section
        // 8's high-key re-check against the last returned key).
        const bool passed =
            have_last && !high.empty() &&
            compare_bytes(as_bytes(last_key), high) >= 0;
        bool hit_end = false;
        if (!passed) {
            for (std::size_t i = 0; i < view.cell_count(); ++i) {
                const auto cell = view.leaf_cell(i);
                if (has_start && compare_bytes(cell.key, start_bytes) < 0) {
                    continue;
                }
                if (has_end && compare_bytes(cell.key, end_bytes) >= 0) {
                    hit_end = true;
                    break;
                }
                // Copy the entry out and hand it to the visitor
                // while this leaf is still latched (06 section 6:
                // the copy-out moment is when the transaction
                // layer takes the entry's key lock).
                const std::string key(
                    reinterpret_cast<const char*>(cell.key.data()),
                    cell.key.size());
                const std::vector<std::byte> value = to_bytes(cell.value);
                if (!visit(key, value)) {
                    return false;  // stopped early
                }
                last_key = to_bytes(cell.key);
                have_last = true;
            }
        }
        if (hit_end) break;
        const PageId right = view.right_link();
        if (right == kNoPage) break;
        if (has_end && (high.empty() ||
                        compare_bytes(high, end_bytes) >= 0)) {
            break;  // everything further is >= end
        }
        // Move right by coupling: the next leaf is latched before
        // the current one is released (the fetch happens while
        // `guard` is still held; the move-assignment then releases
        // the old leaf).
        auto next = inner_.pool.fetch(right, LatchMode::kRead);
        if (!next) return fail_like<bool>(next);
        guard = std::move(next).value();
    }
    return true;
}

std::expected<std::vector<Tree::Entry>, ErrorState> Tree::scan_range(std::string_view start,
                                                  std::string_view end) {
    std::vector<Entry> out;
    auto done = scan_range_visit(
        start, end,
        [&out](std::string_view key, std::span<const std::byte> value) {
            out.push_back(Entry{std::string(key), to_bytes(value)});
            return true;
        });
    if (!done) return fail_like<std::vector<Entry>>(done);
    return out;
}

}  // namespace jomodb

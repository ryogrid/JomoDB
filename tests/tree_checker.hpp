#pragma once

// Tree invariant checker (09 Phase 2), shared between the Phase 2
// tree tests and the Phase 4 concurrency suite: I1-I4, uniform
// leaf depth, and the right-link chain of each level visiting
// exactly the nodes the DFS found, in order, with high keys
// matching successor low bounds. Extracted verbatim from
// tests/tree_test.cpp in Phase 4 so both suites run the same
// checks. The checker fetches pages through the buffer pool
// directly, so it may only run when no transaction is active.

#include <algorithm>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "core/db_inner.hpp"
#include "storage/page.hpp"

namespace jomodb_test {

using namespace jomodb;

bool fetch_copy(DbInner& inner, PageId id, PageImage& out) {
    auto g = inner.pool.fetch(id, LatchMode::kRead);
    if (!g) return false;
    auto b = g.value().bytes();
    std::copy(b.begin(), b.end(), out.begin());
    return true;
}

// ------------------------------------------------------------------
// Invariant checker (09 Phase 2): I1-I4, uniform leaf depth, and
// the right-link chain of each level visiting exactly the nodes the
// DFS found, in order, with high keys matching successor low bounds.
// ------------------------------------------------------------------

struct InvariantChecker {
    explicit InvariantChecker(DbInner& db) : inner(db) {}

    DbInner& inner;
    bool ok = true;
    std::string why;
    std::map<std::uint16_t, std::vector<PageId>> level_pages;
    std::map<PageId, std::optional<std::string>> low_of;
    int leaf_depth = -1;

    void fail(const std::string& m) {
        if (ok) {
            ok = false;
            why = m;
        }
    }

    static std::string str_of(std::span<const std::byte> s) {
        return {reinterpret_cast<const char*>(s.data()), s.size()};
    }

    static bool in_range(const std::string& k,
                         const std::optional<std::string>& low,
                         const std::optional<std::string>& high) {
        if (low && k < *low) return false;
        if (high && k >= *high) return false;
        return true;
    }

    void dfs(PageId id, std::optional<std::string> low,
             std::optional<std::string> high, std::uint16_t expect_level,
             int depth) {
        if (!ok) return;
        PageImage img;
        if (!fetch_copy(inner, id, img)) {
            fail("fetch failed during check");
            return;
        }
        TreePage page(img);
        if (page.level() != expect_level) {
            fail("level mismatch");
            return;
        }
        const auto hk = page.high_key();
        if (high) {
            if (str_of(hk) != *high) {
                fail("page high key != routed high bound");
                return;
            }
        } else if (!hk.empty()) {
            fail("rightmost page carries a high key");
            return;
        }
        level_pages[page.level()].push_back(id);
        low_of[id] = low;

        if (page.type() == PageType::kLeaf) {
            if (leaf_depth < 0) {
                leaf_depth = depth;
            } else if (leaf_depth != depth) {
                fail("non-uniform leaf depth");
                return;
            }
            std::string prev;
            for (std::size_t i = 0; i < page.cell_count(); ++i) {
                const std::string k = str_of(page.leaf_cell(i).key);
                if (i > 0 && !(prev < k)) {
                    fail("leaf keys not strictly increasing");
                    return;
                }
                if (!in_range(k, low, high)) {
                    fail("leaf key outside [low, high)");
                    return;
                }
                prev = k;
            }
            return;
        }
        if (expect_level == 0 || page.cell_count() == 0) {
            fail("internal page with level 0 or no cells");
            return;
        }
        std::string prev_sep;
        for (std::size_t i = 1; i < page.cell_count(); ++i) {
            const std::string k = str_of(page.internal_cell(i).key);
            if (i > 1 && !(prev_sep < k)) {
                fail("separators not strictly increasing");
                return;
            }
            prev_sep = k;
        }
        for (std::size_t i = 0; i < page.cell_count(); ++i) {
            const auto cell = page.internal_cell(i);
            const std::optional<std::string> clow =
                (i == 0) ? low
                         : std::optional<std::string>(
                               str_of(page.internal_cell(i).key));
            const std::optional<std::string> chigh =
                (i + 1 < page.cell_count())
                    ? std::optional<std::string>(
                          str_of(page.internal_cell(i + 1).key))
                    : high;
            dfs(cell.child, clow, chigh,
                static_cast<std::uint16_t>(expect_level - 1), depth + 1);
            if (!ok) return;
        }
    }

    bool run() {
        PageImage img;
        const PageId root = inner.root_page_id();
        if (!fetch_copy(inner, root, img)) {
            fail("cannot fetch root");
            return false;
        }
        dfs(root, std::nullopt, std::nullopt, TreePage(img).level(), 0);
        if (!ok) return false;
        for (const auto& [level, pages] : level_pages) {
            std::vector<PageId> chain;
            PageId cur = pages.front();
            while (cur != kNoPage) {
                chain.push_back(cur);
                PageImage cimg;
                if (!fetch_copy(inner, cur, cimg)) {
                    fail("chain fetch failed");
                    return false;
                }
                TreePage cp(cimg);
                if (cp.level() != level) {
                    fail("right-link chain crosses levels");
                    return false;
                }
                cur = cp.right_link();
                if (chain.size() > pages.size()) {
                    fail("right-link cycle");
                    return false;
                }
            }
            if (chain != pages) {
                fail("right-link chain != DFS order");
                return false;
            }
            for (std::size_t i = 0; i + 1 < chain.size(); ++i) {
                PageImage cimg;
                if (!fetch_copy(inner, chain[i], cimg)) return false;
                const auto succ_low = low_of[chain[i + 1]];
                if (!succ_low ||
                    str_of(TreePage(cimg).high_key()) != *succ_low) {
                    fail("high key != successor low bound");
                    return false;
                }
            }
        }
        return ok;
    }
};

}  // namespace jomodb_test

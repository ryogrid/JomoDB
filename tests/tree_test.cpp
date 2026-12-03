// Phase 2 tests: B-link tree operations (03-b-link-tree.md).
// Scripted cases (CRUD, splits, root installation, multi-level
// growth, scans, boundary sizes), a tree invariant checker
// (I1-I4 + uniform leaf depth + right-link chains), and a
// randomized model test against std::map with a tiny buffer pool.
// Plain main() + checks, std only.

#include <algorithm>
#include <cstdio>
#include <map>
#include <optional>
#include <random>
#include <string>
#include <utility>
#include <vector>

#include <unistd.h>

#include "core/db_inner.hpp"
#include "tree/tree.hpp"
#include "tree_checker.hpp"
#include "test_cleanup.hpp"
#include "tree/page_change_sink.hpp"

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
using jomodb_test::InvariantChecker;
using jomodb_test::fetch_copy;

using Model = std::map<std::string, std::vector<std::byte>>;

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-tree-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
}

std::vector<std::byte> bytes_of(const std::string& s) {
    std::vector<std::byte> v(s.size());
    for (std::size_t i = 0; i < s.size(); ++i) {
        v[i] = static_cast<std::byte>(s[i]);
    }
    return v;
}

std::vector<std::byte> pattern_value(std::size_t n, unsigned seed) {
    std::vector<std::byte> v(n);
    for (std::size_t i = 0; i < n; ++i) {
        v[i] = static_cast<std::byte>((i * 31 + seed * 17) & 0xFF);
    }
    return v;
}

struct Fixture {
    std::string path;
    std::shared_ptr<DbInner> inner;

    static Fixture create(const char* name, std::size_t frames) {
        Fixture f;
        f.path = scratch_path(name);
        cleanup(f.path);
        auto r = DbInner::create(f.path, Options{.frame_count = frames});
        CHECK(r.has_value());
        if (r) f.inner = std::move(r).value();
        return f;
    }
    void reopen(std::size_t frames) {
        CHECK(inner->shutdown().has_value());
        inner.reset();
        auto r = DbInner::open_existing(path, Options{.frame_count = frames});
        CHECK(r.has_value());
        if (r) inner = std::move(r).value();
    }
    void dispose() {
        if (inner) {
            CHECK(inner->shutdown().has_value());
            inner.reset();
        }
        cleanup(path);
    }
};


// A no-WAL PageChangeSink for this suite: the tree's structural
// behaviour is what is under test, not logging, so the sink just
// stamps each modified page with the next value of a counter and
// marks it dirty — the shape of the transaction layer's sink
// minus the log appends.
class StampSink final : public PageChangeSink {
  public:
    std::expected<void, ErrorState> data_page_changed(
        PageGuard& guard, const PageImage&) override {
        return stamp(guard);
    }
    std::expected<void, ErrorState> structural_page_changed(
        PageGuard& guard, const PageImage&) override {
        return stamp(guard);
    }
    std::expected<void, ErrorState> page_created(PageGuard& guard) override {
        return stamp(guard);
    }

  private:
    std::expected<void, ErrorState> stamp(PageGuard& guard) {
        TreePage(guard.bytes()).set_page_lsn(++counter_);
        guard.mark_dirty();
        return {};
    }
    Lsn counter_ = 0;
};

void check_tree(DbInner& inner, const char* where) {
    InvariantChecker checker(inner);
    if (!checker.run()) {
        std::fprintf(stderr, "FAIL invariant checker at %s: %s\n", where,
                     checker.why.c_str());
        ++failures;
    }
}

// ------------------------------------------------------------------
// Model comparison helpers
// ------------------------------------------------------------------

void check_get(Tree& tree, const Model& model, const std::string& key) {
    auto it = model.find(key);
    auto got = tree.get(key);
    if (it == model.end()) {
        CHECK(!got.has_value());
        if (got) return;
        CHECK(got.error().error == Error::NotFound);
    } else {
        CHECK(got.has_value());
        if (got) CHECK(got.value() == it->second);
    }
}

void check_scan(Tree& tree, const Model& model, const std::string& start,
                const std::string& end) {
    auto got = tree.scan_range(start, end);
    CHECK(got.has_value());
    if (!got) return;
    std::vector<Tree::Entry> expected;
    auto it = start.empty() ? model.begin() : model.lower_bound(start);
    for (; it != model.end(); ++it) {
        if (!end.empty() && it->first >= end) break;
        expected.push_back(Tree::Entry{it->first, it->second});
    }
    CHECK(got.value().size() == expected.size());
    if (got.value().size() != expected.size()) return;
    for (std::size_t i = 0; i < expected.size(); ++i) {
        CHECK(got.value()[i].key == expected[i].key);
        CHECK(got.value()[i].value == expected[i].value);
    }
}

void check_full(Tree& tree, const Model& model) {
    check_scan(tree, model, "", "");
}

// ------------------------------------------------------------------
// Scripted tests
// ------------------------------------------------------------------

void single_leaf_crud_and_validation() {
    Fixture f = Fixture::create("crud", 16);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;

    check_get(tree, model, "a");
    auto missing_erase = tree.erase("a", sink);
    CHECK(!missing_erase.has_value());
    CHECK(missing_erase.error().error == Error::NotFound);

    CHECK(tree.put("a", bytes_of("1"), sink).has_value());
    model["a"] = bytes_of("1");
    CHECK(tree.put("b", bytes_of(""), sink).has_value());  // empty value
    model["b"] = {};
    check_get(tree, model, "a");
    check_get(tree, model, "b");

    CHECK(tree.put("a", bytes_of("22"), sink).has_value());  // overwrite
    model["a"] = bytes_of("22");
    check_get(tree, model, "a");

    CHECK(tree.erase("a", sink).has_value());
    model.erase("a");
    check_get(tree, model, "a");
    auto again = tree.erase("a", sink);
    CHECK(!again.has_value());
    CHECK(again.error().error == Error::NotFound);

    // Validation (07): empty key, oversized key, malformed UTF-8,
    // oversized value.
    auto empty_key = tree.put("", bytes_of("v"), sink);
    CHECK(!empty_key.has_value());
    CHECK(empty_key.error().error == Error::InvalidArgument);
    auto empty_get = tree.get("");
    CHECK(!empty_get.has_value());
    CHECK(empty_get.error().error == Error::InvalidArgument);
    const std::string big_key(1025, 'k');
    auto too_big = tree.put(big_key, bytes_of("v"), sink);
    CHECK(!too_big.has_value());
    CHECK(too_big.error().error == Error::KeyTooLarge);
    const std::string bad_utf8("\xff\xfe", 2);
    auto bad = tree.put(bad_utf8, bytes_of("v"), sink);
    CHECK(!bad.has_value());
    CHECK(bad.error().error == Error::InvalidArgument);
    auto too_large_value = tree.put("ok", pattern_value(4026, 1), sink);
    CHECK(!too_large_value.has_value());
    CHECK(too_large_value.error().error == Error::ValueTooLarge);
    auto bad_scan = tree.scan_range("", bad_utf8);
    CHECK(!bad_scan.has_value());
    CHECK(bad_scan.error().error == Error::InvalidArgument);

    check_full(tree, model);
    check_tree(*f.inner, "crud");
    f.dispose();
}

void leaf_split_and_root_install() {
    Fixture f = Fixture::create("split", 8);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    char buf[16];
    for (int i = 0; i < 200; ++i) {
        std::snprintf(buf, sizeof(buf), "k%03d", i);
        auto v = pattern_value(64, static_cast<unsigned>(i));
        CHECK(tree.put(buf, v, sink).has_value());
        model[buf] = v;
    }
    // The root must have been replaced by an internal node.
    CHECK(f.inner->root_page_id() != 2);
    PageImage img;
    CHECK(fetch_copy(*f.inner, f.inner->root_page_id(), img));
    CHECK(TreePage(img).type() == PageType::kInternal);
    CHECK(TreePage(img).level() == 1);

    check_tree(*f.inner, "split");
    check_full(tree, model);
    for (int i = 0; i < 200; i += 7) {
        std::snprintf(buf, sizeof(buf), "k%03d", i);
        check_get(tree, model, buf);
    }
    // Range scans across leaf boundaries.
    check_scan(tree, model, "k050", "k060");
    check_scan(tree, model, "k199", "");
    check_scan(tree, model, "", "k003");
    check_scan(tree, model, "k060", "k060");  // empty range
    check_scan(tree, model, "k070", "k060");  // start > end
    f.dispose();
}

void three_level_growth() {
    Fixture f = Fixture::create("height", 8);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    char buf[16];
    for (int i = 0; i < 5000; ++i) {
        std::snprintf(buf, sizeof(buf), "n%05d", i);
        auto v = pattern_value(200, static_cast<unsigned>(i));
        CHECK(tree.put(buf, v, sink).has_value());
        model[buf] = v;
    }
    PageImage img;
    CHECK(fetch_copy(*f.inner, f.inner->root_page_id(), img));
    CHECK(TreePage(img).level() == 2);  // height 3
    check_tree(*f.inner, "height");
    check_full(tree, model);
    for (int i = 0; i < 5000; i += 97) {
        std::snprintf(buf, sizeof(buf), "n%05d", i);
        check_get(tree, model, buf);
    }
    f.dispose();

    // Random insertion order into a fresh tree.
    Fixture g = Fixture::create("height-rand", 8);
    Tree tree2(*g.inner);
    Model model2;
    std::vector<int> order(4000);
    for (int i = 0; i < 4000; ++i) order[i] = i;
    std::mt19937 rng(42);
    std::shuffle(order.begin(), order.end(), rng);
    for (int idx : order) {
        std::snprintf(buf, sizeof(buf), "s%05d", idx);
        auto v = pattern_value(300, static_cast<unsigned>(idx));
        CHECK(tree2.put(buf, v, sink).has_value());
        model2[buf] = v;
    }
    CHECK(fetch_copy(*g.inner, g.inner->root_page_id(), img));
    CHECK(TreePage(img).level() == 2);
    check_tree(*g.inner, "height-rand");
    check_full(tree2, model2);
    g.dispose();
}

void erase_empties_leaf_no_merge() {
    Fixture f = Fixture::create("erase", 8);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    char buf[16];
    for (int i = 0; i < 60; ++i) {
        std::snprintf(buf, sizeof(buf), "a%02d", i);
        auto v = pattern_value(300, static_cast<unsigned>(i));
        CHECK(tree.put(buf, v, sink).has_value());
        model[buf] = v;
    }
    // Erase a contiguous run long enough to empty at least one
    // whole leaf (a leaf here holds ~13 entries).
    for (int i = 10; i < 50; ++i) {
        std::snprintf(buf, sizeof(buf), "a%02d", i);
        CHECK(tree.erase(buf, sink).has_value());
        model.erase(buf);
    }
    check_tree(*f.inner, "erase");
    check_full(tree, model);
    check_get(tree, model, "a25");  // inside the erased run
    check_get(tree, model, "a05");  // neighbours survive
    check_get(tree, model, "a55");

    // Walk the leaf level and confirm an empty leaf is still linked.
    PageId id = f.inner->root_page_id();
    for (;;) {
        PageImage img;
        CHECK(fetch_copy(*f.inner, id, img));
        TreePage page(img);
        if (page.type() == PageType::kLeaf) break;
        id = page.internal_cell(0).child;
    }
    int empty_leaves = 0;
    while (id != kNoPage) {
        PageImage img;
        CHECK(fetch_copy(*f.inner, id, img));
        TreePage page(img);
        if (page.cell_count() == 0) ++empty_leaves;
        id = page.right_link();
    }
    CHECK(empty_leaves >= 1);
    f.dispose();
}

void boundary_sizes() {
    Fixture f = Fixture::create("bounds", 8);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;

    const std::string key1024(1024, 'K');
    const auto v1978 = pattern_value(1978, 3);
    CHECK(tree.put(key1024, v1978, sink).has_value());  // guaranteed limit
    model[key1024] = v1978;

    const auto v4025 = pattern_value(4025, 4);
    CHECK(tree.put("x", v4025, sink).has_value());  // per-op limit, HK = 0
    model["x"] = v4025;

    const std::string key1024b(1024, 'L');
    const auto v1979 = pattern_value(1979, 5);
    CHECK(tree.put(key1024b, v1979, sink).has_value());  // fits per-op here
    model[key1024b] = v1979;

    auto too_big = tree.put("y", pattern_value(4026, 6), sink);
    CHECK(!too_big.has_value());
    CHECK(too_big.error().error == Error::ValueTooLarge);

    // Force many splits around the boundary entries.
    char buf[16];
    for (int i = 0; i < 300; ++i) {
        std::snprintf(buf, sizeof(buf), "m%03d", i);
        auto v = pattern_value(100, static_cast<unsigned>(i));
        CHECK(tree.put(buf, v, sink).has_value());
        model[buf] = v;
    }
    check_tree(*f.inner, "bounds");
    check_full(tree, model);
    check_get(tree, model, "x");
    check_get(tree, model, key1024);
    f.dispose();

    // Overwrite that only fits by splitting the (root) leaf.
    Fixture g = Fixture::create("bounds2", 8);
    Tree tree2(*g.inner);
    Model model2;
    for (int i = 0; i < 19; ++i) {
        std::snprintf(buf, sizeof(buf), "o%02d", i);
        auto v = pattern_value(200, static_cast<unsigned>(i));
        CHECK(tree2.put(buf, v, sink).has_value());
        model2[buf] = v;
    }
    CHECK(g.inner->root_page_id() == 2);  // still a single leaf
    const auto big = pattern_value(1978, 9);
    CHECK(tree2.put("o00", big, sink).has_value());
    model2["o00"] = big;
    CHECK(g.inner->root_page_id() != 2);  // the overwrite split it
    check_tree(*g.inner, "bounds2");
    check_full(tree2, model2);
    g.dispose();
}

// ------------------------------------------------------------------
// Internal split at the byte boundary (regression): the split
// formulas must charge the slot-0 pseudo-cell's slot to each half.
// The construction fills a level-1 root by direct separator inserts
// until one more post splits it, with separator key lengths
// [1024, 1024, 1024, 914, 88, 88] in the merged sequence: at the
// count midpoint (mid = 3) the left half's usage is exactly 4,096
// under the old arithmetic that omitted the pseudo-cell slot, but
// 4,098 in truth, so the old code chose mid = 3 and the rebuild
// failed with Corrupt. The fixed chooser must reject that midpoint
// and complete the split.
// ------------------------------------------------------------------

std::string padded_key(char first, std::size_t len) {
    return std::string(1, first) + std::string(len - 1, 'x');
}

void internal_split_byte_boundary() {
    Fixture f = Fixture::create("ibound", 64);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    const auto put_big = [&](const std::string& k, unsigned seed) {
        const auto v = pattern_value(1978, seed);
        CHECK(tree.put(k, v, sink).has_value());
        model[k] = v;
    };
    // Each 1,024-byte key with a 1,978-byte value fills its leaf
    // exactly, so every insert after the first splits a leaf and
    // posts one separator to the root.
    put_big(padded_key('a', 1024), 1);
    put_big(padded_key('b', 1024), 2);   // root separator: 1024
    put_big(padded_key('c', 1024), 3);   // root separator: 1024
    put_big(padded_key('e', 914), 4);    // root separator: 914
    put_big(padded_key('f', 88), 5);     // root separator: 88
    put_big(padded_key('g', 88), 6);     // root separator: 88
    check_tree(*f.inner, "ibound setup");
    // The trigger: splits the leaf holding 'c...' and posts a
    // sixth separator (1,024) between the 1024s and the 914, which
    // splits the root itself.
    put_big(padded_key('d', 1024), 7);
    PageImage img;
    CHECK(fetch_copy(*f.inner, f.inner->root_page_id(), img));
    CHECK(TreePage(img).type() == PageType::kInternal);
    CHECK(TreePage(img).level() == 2);  // the split raised the tree
    check_tree(*f.inner, "ibound");
    check_full(tree, model);
    f.dispose();
}

// ------------------------------------------------------------------
// Chain fallback: a merged leaf sequence no two-way split can
// separate. [C(1,0), A(1024,1978), B(1024,1978)] under high key
// length 0: splitting after C leaves [A, B] too large for one page
// (64 + 0 + 3008 + 3008), and splitting after A leaves [C, A] too
// large under B's key (64 + 1024 + 7 + 3008); only the three-page
// partition [C] / [A] / [B] fits (each group exactly within its
// budget: B's page is 64 + 0 + 3008, A's page is 64 + 1024 + 3008
// under B's key). B's insert must engage the chain: page count
// goes from 2 (meta + root leaf) to 5 (meta + root + 3 leaves).
// ------------------------------------------------------------------

void leaf_split_chain_fallback() {
    Fixture f = Fixture::create("chain", 16);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    const auto vc = bytes_of("");
    CHECK(tree.put("a", vc, sink).has_value());
    model["a"] = vc;
    const std::string ka = padded_key('b', 1024);
    const auto va = pattern_value(1978, 11);
    CHECK(tree.put(ka, va, sink).has_value());
    model[ka] = va;
    CHECK(f.inner->page_count() == 3);  // both cells in the root leaf
    const std::string kb = padded_key('c', 1024);
    const auto vb = pattern_value(1978, 12);
    CHECK(tree.put(kb, vb, sink).has_value());
    model[kb] = vb;
    CHECK(f.inner->page_count() == 6);  // the chain made 3 leaves
    check_tree(*f.inner, "chain");
    check_full(tree, model);
    f.dispose();
}

// ------------------------------------------------------------------
// Forced ValueTooLarge: a value that satisfies the per-operation
// limit (4,025 in a rightmost leaf) but cannot be placed by any
// split. The leaf holds 30 cells (K=32, V=30) and one cell with
// key "n" (K=1, V=0); inserting "m" with V=4025 gives a merged
// sequence whose big cell (4,032 bytes with overhead) fits in a
// group only as the last group under high key length 0 — but "n"
// sorts after it, so its group would carry "n" as high key and
// total 64 + 1 + 4032 = 4,097. No two-way split and no partition
// fits: the put must report ValueTooLarge and change nothing.
// ------------------------------------------------------------------

void split_value_too_large() {
    Fixture f = Fixture::create("toolarge", 16);
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    for (int i = 0; i < 30; ++i) {
        const std::string k =
            "a" + std::to_string(1000 + i) + std::string(27, 'x');
        const auto v = pattern_value(30, static_cast<unsigned>(i));
        CHECK(tree.put(k, v, sink).has_value());
        model[k] = v;
    }
    const auto vn = bytes_of("");
    CHECK(tree.put("n", vn, sink).has_value());
    model["n"] = vn;
    auto r = tree.put("m", pattern_value(4025, 7), sink);
    CHECK(!r.has_value());
    CHECK(r.error().error == Error::ValueTooLarge);
    check_tree(*f.inner, "toolarge");
    check_full(tree, model);  // tree and model unchanged
    f.dispose();
}

// ------------------------------------------------------------------
// Randomized model test
// ------------------------------------------------------------------

std::string random_key(std::mt19937_64& rng) {
    static const char* fragments[] = {"a",  "b",  "c",  "d",  "e",  "k",
                                      "x",  "0",  "1",  "aa", "ab", "zz",
                                      "key", "-", "_",  "é",  "あ", "𝄞"};
    if (rng() % 100 < 3) {
        // Long key near the 1,024-byte cap.
        return std::string(900 + rng() % 125, 'q');
    }
    std::string key;
    const int parts = 1 + static_cast<int>(rng() % 5);
    for (int i = 0; i < parts; ++i) {
        key += fragments[rng() % 18];
    }
    return key;
}

std::vector<std::byte> random_value(std::mt19937_64& rng) {
    const unsigned roll = static_cast<unsigned>(rng() % 100);
    std::size_t n;
    if (roll < 70) {
        n = rng() % 65;
    } else if (roll < 90) {
        n = 65 + rng() % 536;
    } else if (roll < 97) {
        n = 601 + rng() % 1378;
    } else {
        n = kMaxValueSize;  // exactly the guaranteed limit
    }
    return pattern_value(n, static_cast<unsigned>(rng() % 251));
}

void random_model_test(std::uint64_t seed) {
    Fixture f = Fixture::create("random", 4);  // tiny pool: evictions
    Tree tree(*f.inner);
    StampSink sink;
    Model model;
    std::mt19937_64 rng(seed);

    constexpr int kOps = 4000;
    for (int op = 0; op < kOps; ++op) {
        const unsigned roll = static_cast<unsigned>(rng() % 100);
        if (roll < 45) {
            const std::string key = random_key(rng);
            const auto value = random_value(rng);
            auto r = tree.put(key, value, sink);
            CHECK(r.has_value());
            if (r) model[key] = value;
        } else if (roll < 65) {
            check_get(tree, model, random_key(rng));
        } else if (roll < 80) {
            const std::string key = random_key(rng);
            auto r = tree.erase(key, sink);
            const bool existed = model.erase(key) > 0;
            CHECK(r.has_value() == existed);
            if (!r) CHECK(r.error().error == Error::NotFound);
        } else {
            std::string start = (rng() % 4 == 0) ? "" : random_key(rng);
            std::string end = (rng() % 4 == 0) ? "" : random_key(rng);
            check_scan(tree, model, start, end);
        }
        if (op % 200 == 199) {
            check_full(tree, model);
            check_tree(*f.inner, "random batch");
        }
    }
    check_full(tree, model);
    check_tree(*f.inner, "random final");

    // Close, reopen with the same tiny pool, and compare again.
    f.reopen(4);
    Tree tree2(*f.inner);
    check_full(tree2, model);
    check_tree(*f.inner, "random reopened");
    f.dispose();
}

}  // namespace

int main() {
    single_leaf_crud_and_validation();
    leaf_split_and_root_install();
    three_level_growth();
    erase_empties_leaf_no_merge();
    boundary_sizes();
    internal_split_byte_boundary();
    leaf_split_chain_fallback();
    split_value_too_large();
    for (std::uint64_t seed : {1, 7, 12345}) {
        random_model_test(seed);
    }

    if (failures != 0) {
        std::fprintf(stderr, "tree_test: %d check(s) failed\n", failures);
        return 1;
    }
    std::puts("tree_test: all checks passed");
    return 0;
}

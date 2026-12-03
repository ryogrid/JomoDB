// Phase 3 unit tests: the striped lock manager's grant rule
// (06 section 2.3), upgrades, and release-all. Plain main() +
// checks, in the style of the other suites.

#include <cstdio>
#include <string>

#include "jomodb/jomodb.hpp"
#include "tx/lock_manager.hpp"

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

constexpr LockMode kS = LockMode::kShared;
constexpr LockMode kX = LockMode::kExclusive;

void grant_matrix() {
    LockManager locks;
    // S/S coexist.
    CHECK(locks.try_acquire(1, "a", kS));
    CHECK(locks.try_acquire(2, "a", kS));
    // A third party's X conflicts with both S holders.
    CHECK(!locks.try_acquire(3, "a", kX));
    // An S holder's own X upgrade is denied while another S holder
    // exists (not the only holder).
    CHECK(!locks.try_acquire(1, "a", kX));
    locks.release_all(2, {"a"});
    // Now tx 1 is the only holder: the upgrade succeeds.
    CHECK(locks.try_acquire(1, "a", kX));
    // X blocks S and X of others.
    CHECK(!locks.try_acquire(2, "a", kS));
    CHECK(!locks.try_acquire(2, "a", kX));
    // Re-requesting what you hold succeeds trivially, either mode.
    CHECK(locks.try_acquire(1, "a", kS));
    CHECK(locks.try_acquire(1, "a", kX));
    locks.release_all(1, {"a"});
    // After release, the key is free again.
    CHECK(locks.try_acquire(2, "a", kX));
    locks.release_all(2, {"a"});
}

void disjoint_keys_do_not_interfere() {
    LockManager locks;
    CHECK(locks.try_acquire(1, "alpha", kX));
    CHECK(locks.try_acquire(2, "beta", kX));
    CHECK(locks.try_acquire(3, "gamma", kS));
    // The same key in another case is a different key (byte-exact).
    CHECK(locks.try_acquire(2, "Alpha", kX));
    locks.release_all(1, {"alpha"});
    locks.release_all(2, {"beta", "Alpha"});
    locks.release_all(3, {"gamma"});
}

void release_only_own_locks() {
    LockManager locks;
    CHECK(locks.try_acquire(1, "k", kS));
    CHECK(locks.try_acquire(2, "k", kS));
    // Releasing tx 1's hold leaves tx 2's intact: an X request is
    // still denied, and tx 2 can still upgrade once tx 1 is gone.
    locks.release_all(1, {"k"});
    CHECK(!locks.try_acquire(3, "k", kX));
    CHECK(locks.try_acquire(2, "k", kX));
    locks.release_all(2, {"k"});
    // Releasing a lock the transaction does not hold is a no-op.
    locks.release_all(9, {"k", "never-held"});
    CHECK(locks.try_acquire(9, "k", kX));
    locks.release_all(9, {"k"});
}

void many_keys_release_all() {
    LockManager locks;
    std::vector<std::string> keys;
    for (int i = 0; i < 200; ++i) {
        keys.push_back("key-" + std::to_string(i));
    }
    for (const auto& key : keys) {
        CHECK(locks.try_acquire(5, key, kX));
    }
    // All of them block another transaction.
    for (const auto& key : keys) {
        CHECK(!locks.try_acquire(6, key, kS));
    }
    locks.release_all(5, keys);
    for (const auto& key : keys) {
        CHECK(locks.try_acquire(6, key, kX));
        locks.release_all(6, {key});
    }
}

}  // namespace

int main() {
    grant_matrix();
    disjoint_keys_do_not_interfere();
    release_only_own_locks();
    many_keys_release_all();
    if (failures == 0) {
        std::printf("lock_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "lock_test: %d failure(s)\n", failures);
    return 1;
}

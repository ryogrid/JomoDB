#pragma once

// Lock manager (06-transactions-and-locking.md section 2): strict
// two-phase locking over per-key entries, no-wait — a request that
// cannot be granted is denied immediately, and the requesting
// transaction aborts (there is no wait queue and no deadlock
// detection, because a system in which no one waits cannot
// deadlock).
//
// The table is striped (decision D15): LOCK_STRIPES independent
// stripes, each a hash map from key bytes to a lock entry guarded
// by its own mutex, so transactions locking disjoint keys do not
// serialize on lock-manager internals. The granularity is the
// entry — one key — and there are no coarser modes (no page, range,
// or table locks) at all.

#include <array>
#include <cstddef>
#include <mutex>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "storage/page.hpp"

namespace jomodb {

enum class LockMode { kShared, kExclusive };

inline constexpr std::size_t kLockStripes = 64;  // tunable (LOCK_STRIPES)

class LockManager {
  public:
    LockManager() = default;
    LockManager(const LockManager&) = delete;
    LockManager& operator=(const LockManager&) = delete;

    // The grant rule of 06 section 2.3: granted iff no other
    // transaction holds a conflicting lock (a request conflicts if
    // it is exclusive or any other holder's lock is exclusive).
    // Re-requesting a held lock succeeds; upgrading shared to
    // exclusive succeeds iff this transaction is the only holder.
    // Returns true iff granted (and now held).
    bool try_acquire(TxId tx, std::string_view key, LockMode mode);

    // Releases every lock in `keys` held by `tx` (the transaction's
    // lock list, 06 section 2.4). One stripe mutex is taken at a
    // time; entries left with no holders are removed.
    void release_all(TxId tx, const std::vector<std::string>& keys);

  private:
    struct LockEntry {
        std::vector<std::pair<TxId, LockMode>> holders;
    };
    struct Stripe {
        std::mutex mutex;
        std::unordered_map<std::string, LockEntry> entries;
    };

    static std::size_t stripe_index(std::string_view key);

    std::array<Stripe, kLockStripes> stripes_;
};

}  // namespace jomodb

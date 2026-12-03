#include "tx/lock_manager.hpp"

#include <algorithm>

namespace jomodb {

std::size_t LockManager::stripe_index(std::string_view key) {
    // FNV-1a over the key bytes (06 section 2.2): offset basis
    // 0xcbf29ce484222325, prime 0x100000001b3.
    std::uint64_t hash = 14695981039346656037ull;
    for (const char c : key) {
        hash ^= static_cast<unsigned char>(c);
        hash *= 1099511628211ull;
    }
    return static_cast<std::size_t>(hash % kLockStripes);
}

bool LockManager::try_acquire(TxId tx, std::string_view key,
                              LockMode mode) {
    Stripe& stripe = stripes_[stripe_index(key)];
    std::lock_guard<std::mutex> lock(stripe.mutex);
    auto it = stripe.entries.find(std::string(key));
    if (it == stripe.entries.end()) {
        LockEntry entry;
        entry.holders.emplace_back(tx, mode);
        stripe.entries.emplace(std::string(key), std::move(entry));
        return true;
    }
    LockEntry& entry = it->second;
    bool held_by_self = false;
    for (auto& [holder, holder_mode] : entry.holders) {
        if (holder == tx) {
            held_by_self = true;
            continue;
        }
        if (mode == LockMode::kExclusive ||
            holder_mode == LockMode::kExclusive) {
            return false;  // no-wait: denied immediately
        }
    }
    if (held_by_self) {
        // Re-request: only an upgrade changes the recorded mode
        // (reaching here with mode == kExclusive means this
        // transaction is the only holder, so the upgrade is safe).
        if (mode == LockMode::kExclusive) {
            for (auto& [holder, holder_mode] : entry.holders) {
                if (holder == tx) holder_mode = LockMode::kExclusive;
            }
        }
        return true;
    }
    entry.holders.emplace_back(tx, mode);
    return true;
}

void LockManager::release_all(TxId tx,
                              const std::vector<std::string>& keys) {
    for (const std::string& key : keys) {
        Stripe& stripe = stripes_[stripe_index(key)];
        std::lock_guard<std::mutex> lock(stripe.mutex);
        auto it = stripe.entries.find(key);
        if (it == stripe.entries.end()) continue;
        auto& holders = it->second.holders;
        holders.erase(std::remove_if(holders.begin(), holders.end(),
                                     [tx](const auto& holder) {
                                         return holder.first == tx;
                                     }),
                      holders.end());
        if (holders.empty()) stripe.entries.erase(it);
    }
}

}  // namespace jomodb

#include "recovery.hpp"

#include <algorithm>
#include <cstring>
#include <functional>
#include <utility>

#include "db_inner.hpp"
#include "tree.hpp"

namespace jomodb {
namespace {

// Positioned WAL read: (offset, out) -> Result<void>.
using WalReadFn =
    std::function<Result<void>(std::uint64_t, std::span<std::byte>)>;

// Reads and decodes the record starting at `offset`.
//   ok(record) — a valid record.
//   ok(nullopt) — the torn tail starts here: fewer than a minimum
//     record's bytes remain, the length field runs past the end
//     of the file, or the record fails validation/CRC.
//   error — an I/O failure while reading.
Result<std::optional<DecodedRecord>> read_record_at(
    const WalReadFn& read, std::uint64_t wal_size, std::uint64_t offset) {
    using Out = Result<std::optional<DecodedRecord>>;
    if (offset + kLogRecordMinSize > wal_size) return Out::ok(std::nullopt);
    std::array<std::byte, 4> length_bytes{};
    auto read_len = read(offset, length_bytes);
    if (!read_len) return Out::error(read_len.error(), read_len.error_code());
    const std::uint32_t total =
        std::to_integer<std::uint32_t>(length_bytes[0]) |
        (std::to_integer<std::uint32_t>(length_bytes[1]) << 8) |
        (std::to_integer<std::uint32_t>(length_bytes[2]) << 16) |
        (std::to_integer<std::uint32_t>(length_bytes[3]) << 24);
    if (total < kLogRecordMinSize || offset + total > wal_size) {
        return Out::ok(std::nullopt);
    }
    std::vector<std::byte> bytes(total);
    auto read_body = read(offset, bytes);
    if (!read_body) {
        return Out::error(read_body.error(), read_body.error_code());
    }
    auto decoded = decode_log_record(bytes);
    if (!decoded) return Out::ok(std::nullopt);  // CRC / structure
    return Out::ok(std::move(decoded).value());
}

std::string_view key_view(const std::vector<std::byte>& key) {
    return {reinterpret_cast<const char*>(key.data()), key.size()};
}

// Applies one logical image through the tree (a raw internal
// operation: no locks, no new WAL records). A nullopt image means
// "key deleted / did not exist", i.e. erase. Erasing an absent key
// is a no-op in effect — the desired end state already holds — so
// Error::NotFound is tolerated; every other error propagates.
Result<void> apply_image(Tree& tree, const LogRecord& record,
                         const std::optional<std::vector<std::byte>>& image,
                         Lsn stamp) {
    if (image) {
        return tree.put(key_view(record.key), *image, stamp);
    }
    auto erased = tree.erase(key_view(record.key), stamp);
    if (!erased && erased.error() == Error::NotFound) {
        return Result<void>::ok();
    }
    return erased;
}

}  // namespace

Result<WalAnalysis> analyze_wal(const File& wal, std::uint64_t wal_size) {
    WalReadFn read = [&wal](std::uint64_t offset, std::span<std::byte> out) {
        return wal.read_at(offset, out);
    };
    WalAnalysis analysis;
    std::unordered_set<TxId> has_update;
    std::uint64_t offset = 0;
    for (;;) {
        auto record = read_record_at(read, wal_size, offset);
        if (!record) {
            return Result<WalAnalysis>::error(record.error(),
                                              record.error_code());
        }
        if (!record.value()) break;  // torn tail: stop here
        const DecodedRecord& decoded = *record.value();
        const LogRecord& rec = decoded.record;
        analysis.max_tx_id = std::max(analysis.max_tx_id, rec.tx_id);
        if (rec.type == LogRecordType::kCommit) {
            analysis.committed.insert(rec.tx_id);
        } else if (rec.type == LogRecordType::kUpdate) {
            has_update.insert(rec.tx_id);
        }
        offset += decoded.total_length;
    }
    analysis.valid_log_end = offset;
    for (const TxId tx : has_update) {
        if (!analysis.committed.count(tx)) {
            analysis.losers.insert(tx);
        }
    }
    return Result<WalAnalysis>::ok(std::move(analysis));
}

Result<void> run_recovery(DbInner& inner, const WalAnalysis& analysis) {
    const std::uint64_t wal_size = analysis.valid_log_end;
    WalReadFn read = [&inner](std::uint64_t offset,
                              std::span<std::byte> out) {
        return inner.disk.wal_read_at(offset, out);
    };
    Tree tree(inner);

    // Phase 2 — redo (forward): replay committed transactions'
    // after-images in log order. After-images are absolute, so
    // redo is idempotent over whatever page state the crash left,
    // and when it finishes, every key any committed transaction
    // wrote holds that key's final committed value (for same-key
    // writes, SS2PL makes log order agree with commit order).
    // The pass also collects the undo facts: the set of keys a
    // committed transaction wrote, and — for keys a loser wrote —
    // the before-image of the first update to the key.
    std::unordered_set<std::string> committed_keys;
    std::unordered_map<std::string,
                       std::optional<std::vector<std::byte>>>
        loser_first_before;
    std::uint64_t offset = 0;
    while (offset < wal_size) {
        auto record = read_record_at(read, wal_size, offset);
        if (!record) {
            return Result<void>::error(record.error(),
                                       record.error_code());
        }
        if (!record.value()) {
            // Analysis validated this prefix; a record that no
            // longer decodes means the file changed under us.
            return Result<void>::error(Error::Corrupt);
        }
        const DecodedRecord& decoded = *record.value();
        const LogRecord& rec = decoded.record;
        if (rec.type == LogRecordType::kUpdate) {
            const std::string key(key_view(rec.key));
            if (analysis.committed.count(rec.tx_id)) {
                committed_keys.insert(key);
                // Pages are stamped with the record's end offset,
                // the same convention as runtime application
                // (Tree::put).
                auto applied = apply_image(tree, rec, rec.after,
                                           offset + decoded.total_length);
                if (!applied) return applied;
            } else if (analysis.losers.count(rec.tx_id) &&
                       !loser_first_before.count(key)) {
                loser_first_before[key] = rec.before;
            }
        }
        offset += decoded.total_length;
    }

    // Phase 3 — undo, per key: for each key no committed
    // transaction ever wrote, restore the before-image of the
    // first update to it (the key's pre-history state). Keys with
    // a committed writer are already final after redo and must
    // not be touched: a loser's before-image for such a key is
    // stale whenever a committed transaction wrote the key after
    // the loser did (possible once the loser ended by runtime
    // abort), so the naive chain-walking undo would clobber the
    // committed value. The applied images are absolute, so this
    // phase is idempotent like redo. Pages are stamped with
    // valid_log_end: every record they reflect is already durable
    // (Db::open synced the valid prefix before recovery ran).
    LogRecord apply;
    for (const auto& [key, before] : loser_first_before) {
        if (committed_keys.count(key)) continue;
        apply.key.resize(key.size());
        if (!key.empty()) {
            std::memcpy(apply.key.data(), key.data(), key.size());
        }
        auto applied = apply_image(tree, apply, before, wal_size);
        if (!applied) return applied;
    }
    return Result<void>::ok();
}

}  // namespace jomodb

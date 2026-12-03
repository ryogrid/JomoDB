#include "recovery/recovery.hpp"

#include <algorithm>
#include <cstring>
#include <functional>
#include <utility>

#include "core/db_inner.hpp"
#include "tree/tree.hpp"

namespace jomodb {
namespace {

// Positioned WAL read: (offset, out) -> std::expected<void, ErrorState>.
using WalReadFn =
    std::function<std::expected<void, ErrorState>(std::uint64_t, std::span<std::byte>)>;

// Reads and decodes the record starting at `offset`.
//   ok(record) — a valid record.
//   ok(nullopt) — the torn tail starts here: fewer than a minimum
//     record's bytes remain, the length field runs past the end
//     of the file, or the record fails validation/CRC.
//   error — an I/O failure while reading.
std::expected<std::optional<DecodedRecord>, ErrorState> read_record_at(
    const WalReadFn& read, std::uint64_t wal_size, std::uint64_t offset) {
    if (offset + kLogRecordMinSize > wal_size) return std::nullopt;
    std::array<std::byte, 4> length_bytes{};
    auto read_len = read(offset, length_bytes);
    if (!read_len) return std::unexpected(read_len.error());
    const std::uint32_t total =
        std::to_integer<std::uint32_t>(length_bytes[0]) |
        (std::to_integer<std::uint32_t>(length_bytes[1]) << 8) |
        (std::to_integer<std::uint32_t>(length_bytes[2]) << 16) |
        (std::to_integer<std::uint32_t>(length_bytes[3]) << 24);
    if (total < kLogRecordMinSize || offset + total > wal_size) {
        return std::nullopt;
    }
    std::vector<std::byte> bytes(total);
    auto read_body = read(offset, bytes);
    if (!read_body) {
        return std::unexpected(read_body.error());
    }
    auto decoded = decode_log_record(bytes);
    if (!decoded) return std::nullopt;  // CRC / structure
    return std::move(decoded).value();
}

std::string_view key_view(const std::vector<std::byte>& key) {
    return {reinterpret_cast<const char*>(key.data()), key.size()};
}

// Applies one logical image through the tree (a raw internal
// operation: no locks, no new WAL records). A nullopt image means
// "key deleted / did not exist", i.e. erase. Erasing an absent key
// is a no-op in effect — the desired end state already holds — so
// Error::NotFound is tolerated; every other error propagates.
std::expected<void, ErrorState> apply_image(Tree& tree, const LogRecord& record,
                         const std::optional<std::vector<std::byte>>& image,
                         Lsn stamp) {
    if (image) {
        return tree.put(key_view(record.key), *image, stamp);
    }
    auto erased = tree.erase(key_view(record.key), stamp);
    if (!erased && erased.error().error == Error::NotFound) {
        return {};
    }
    return erased;
}

}  // namespace

std::expected<WalAnalysis, ErrorState> analyze_wal(const File& wal, std::uint64_t wal_size) {
    WalReadFn read = [&wal](std::uint64_t offset, std::span<std::byte> out) {
        return wal.read_at(offset, out);
    };
    WalAnalysis analysis;
    std::unordered_set<TxId> has_update;
    std::uint64_t offset = 0;
    for (;;) {
        auto record = read_record_at(read, wal_size, offset);
        if (!record) {
            return std::unexpected(record.error());
        }
        if (!record.value()) break;  // torn tail: stop here
        const DecodedRecord& decoded = *record.value();
        const LogRecord& rec = decoded.record;
        analysis.max_tx_id = std::max(analysis.max_tx_id, rec.tx_id);
        if (rec.type == LogRecordType::kCheckpoint) {
            // The scan offset is the record's own LSN (its
            // payload field carries the same value by
            // construction, 05 section 2).
            analysis.last_checkpoint_lsn = offset;
        }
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
    return analysis;
}

namespace {

// The undo facts the redo pass collects for run_recovery's
// phase 3: the set of keys a committed transaction wrote, and —
// for keys a loser wrote — the before-image of the first update
// to the key.
struct RedoFacts {
    std::unordered_set<std::string> committed_keys;
    std::unordered_map<std::string,
                       std::optional<std::vector<std::byte>>>
        loser_first_before;
};

// Phase 2 — redo (forward): replay committed transactions'
// after-images in log order, starting at `replay_start`;
// records before it are not read at all. After-images are
// absolute, so redo is idempotent over whatever page state the
// DB file holds, and when it finishes, every key any committed
// transaction wrote at or after `replay_start` holds that key's
// final committed value (for same-key writes, SS2PL makes log
// order agree with commit order). When `facts` is non-null the
// pass also collects the undo facts above; the D8(b) rebuild
// (replay_committed) passes null — it applies the redo to a
// fresh tree losers never touched, so it needs no undo facts.
std::expected<void, ErrorState> redo_pass(DbInner& inner, const WalAnalysis& analysis,
                       RedoFacts* facts, std::uint64_t replay_start) {
    const std::uint64_t wal_size = analysis.valid_log_end;
    WalReadFn read = [&inner](std::uint64_t offset,
                              std::span<std::byte> out) {
        return inner.disk.wal_read_at(offset, out);
    };
    Tree tree(inner);
    std::uint64_t offset = replay_start;
    while (offset < wal_size) {
        auto record = read_record_at(read, wal_size, offset);
        if (!record) {
            return std::unexpected(record.error());
        }
        if (!record.value()) {
            // Analysis validated this prefix; a record that no
            // longer decodes means the file changed under us.
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        const DecodedRecord& decoded = *record.value();
        const LogRecord& rec = decoded.record;
        if (rec.type == LogRecordType::kUpdate) {
            if (analysis.committed.count(rec.tx_id)) {
                if (facts) {
                    facts->committed_keys.insert(
                        std::string(key_view(rec.key)));
                }
                // Pages are stamped with the record's end offset,
                // the same convention as runtime application
                // (Tree::put).
                auto applied = apply_image(tree, rec, rec.after,
                                           offset + decoded.total_length);
                if (!applied) return applied;
            } else if (facts && analysis.losers.count(rec.tx_id)) {
                const std::string key(key_view(rec.key));
                if (!facts->loser_first_before.count(key)) {
                    facts->loser_first_before[key] = rec.before;
                }
            }
        }
        offset += decoded.total_length;
    }
    return {};
}

}  // namespace

std::expected<void, ErrorState> replay_committed(DbInner& inner,
                              const WalAnalysis& analysis) {
    // The rebuild always replays the full prefix (D18): the
    // fresh DB file holds none of the pre-checkpoint state, so
    // no part of the log may be skipped here.
    return redo_pass(inner, analysis, nullptr, 0);
}

std::expected<void, ErrorState> run_recovery(DbInner& inner, const WalAnalysis& analysis) {
    const std::uint64_t wal_size = analysis.valid_log_end;
    Tree tree(inner);

    // Replay starts at the last Checkpoint record (D18). The
    // start is sound because of what a Checkpoint certifies
    // (05 sections 2 and 5): it is appended only by shutdown,
    // after every active transaction was aborted — their Abort
    // records precede it — and the DB file was synced through
    // the record's own LSN. No transaction therefore spans a
    // checkpoint, the transaction table is empty at that point,
    // and every pre-checkpoint effect (committed values, and
    // the runtime undo of aborted transactions) is already
    // durable in the DB file. Undo facts are collected over the
    // same post-checkpoint segment: a post-checkpoint loser's
    // first before-image for a key reflects exactly the
    // checkpointed state or a post-checkpoint writer, so the
    // per-key argument of 05 section 5 applies unchanged within
    // the segment. The Checkpoint record itself is a no-op when
    // the pass steps over it.
    RedoFacts facts;
    auto redone = redo_pass(inner, analysis, &facts,
                            analysis.last_checkpoint_lsn);
    if (!redone) return redone;
    const auto& committed_keys = facts.committed_keys;
    const auto& loser_first_before = facts.loser_first_before;

    // Phase 3 — undo, per key: for each key no committed
    // transaction ever wrote (within the replayed segment),
    // restore the before-image of the first update to it (the
    // key's state at the segment's start). Keys with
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
    return {};
}

}  // namespace jomodb

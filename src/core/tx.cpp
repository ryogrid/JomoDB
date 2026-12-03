// Transaction layer (06-transactions-and-locking.md,
// 05-wal-and-recovery.md section 3, 07-public-api.md section 2):
// Db::begin, the Tx operations, and the abort procedure.
//
// Operation protocol for a write (05 section 3, in order):
//   1. Acquire the key lock (exclusive). On conflict the
//      transaction aborts before anything is logged.
//   2. Read the before-image through the tree (under the lock).
//   3. Append the Update record to the WAL; append the operation
//      to the in-memory write set.
//   4. Apply the change through the tree, stamping the dirtied
//      pages with the record's LSN.
// Any error the tree returns in step 4 — including a separator
// posting that fails after the key was already inserted, and the
// residual split ValueTooLarge of 03 section 5 — aborts the
// transaction (the M3 rule, noted in 06 section 3): the write set
// already holds this operation's before-image, so rollback undoes
// the partial application, and no silent partial success survives.
#include "jomodb/jomodb.hpp"

#include <algorithm>
#include <chrono>
#include <thread>
#include <utility>

#include "core/db_inner.hpp"
#include "wal/log_record.hpp"
#include "tree/tree.hpp"
#include "core/tx_state.hpp"

namespace jomodb {
namespace {

template <typename T, typename U>
std::expected<T, ErrorState> fail_like(const std::expected<U, ErrorState>& r) {
    return std::unexpected(r.error());
}

std::span<const std::byte> as_bytes(std::string_view s) {
    return {reinterpret_cast<const std::byte*>(s.data()), s.size()};
}

std::vector<std::byte> to_bytes(std::span<const std::byte> s) {
    return {s.begin(), s.end()};
}

// Acquires the key lock under the no-wait rule; on success records
// the key in the transaction's lock list (first acquisition only).
bool acquire_lock(TxState& state, std::string_view key, LockMode mode) {
    if (!state.db->locks.try_acquire(state.id, key, mode)) return false;
    const std::string owned(key);
    if (std::find(state.lock_keys.begin(), state.lock_keys.end(),
                  owned) == state.lock_keys.end()) {
        state.lock_keys.push_back(owned);
    }
    return true;
}

void release_locks(TxState& state) {
    state.db->locks.release_all(state.id, state.lock_keys);
    state.lock_keys.clear();
}

// Appends one record for this transaction, chaining prev_lsn, and
// advances the chain head. Returns the record's LSN.
std::expected<Lsn, ErrorState> append_record(TxState& state, LogRecord& record) {
    record.tx_id = state.id;
    record.prev_lsn = state.last_lsn;
    const std::vector<std::byte> encoded = encode_log_record(record);
    auto appended = state.db->log.append(encoded);
    if (appended) {
        state.last_lsn = appended.value();
        state.last_record_end = appended.value() + encoded.size();
    }
    return appended;
}

// The checks every Tx method starts with (07 sections 1–2): a
// closed Db answers DbClosed (close force-rolled-back every live
// transaction, so this is also what a Tx of a closed Db sees),
// and so does a closing one — shutdown() sets the closing state
// before its abort pass, so an operation that arrives while its
// transaction is being aborted fails here instead of starting
// work the abort is about to undo; a finished transaction
// answers TxNotActive; and once the log manager's sticky I/O
// error has latched, the Db is poisoned and every operation
// answers Error::Io — a transaction whose commit flush failed
// was aborted without runtime rollback (its outcome is decided
// by the WAL at the next recovery, 07 section 2), so its applied
// values must never be observed in-process, and no new work may
// build on a state recovery would not reproduce.
std::expected<void, ErrorState> check_usable(const TxState& state) {
    if (state.db->is_closed() || state.db->is_closing()) {
        return std::unexpected(ErrorState{Error::DbClosed});
    }
    if (state.phase != TxState::Phase::kActive) {
        return std::unexpected(ErrorState{Error::TxNotActive});
    }
    if (const auto sticky = state.db->log.sticky_error()) {
        return std::unexpected(*sticky);
    }
    return {};
}

}  // namespace

std::expected<void, ErrorState> abort_transaction(TxState& state) {
    DbInner& inner = *state.db;
    std::expected<void, ErrorState> first_error = {};

    // Step 2 of 06 section 3: the Abort record comes before the
    // undo — the undo stamps the pages it dirties with the Abort
    // record's end offset, so the WAL rule forces the record out
    // before any undo-dirtied page (05 section 3). A read-only
    // transaction wrote no records and needs no Abort record. The
    // record is appended but not synced synchronously (05
    // section 3).
    // Fallback if the append fails: the end offset of the last
    // record that did get appended, so the stamp is a record end
    // offset like every other stamp (05 section 3).
    Lsn abort_stamp = state.last_record_end;
    if (!state.write_set.empty()) {
        LogRecord record;
        record.type = LogRecordType::kAbort;
        auto appended = append_record(state, record);
        if (appended) {
            // Abort records have empty bodies: exactly the minimum
            // record size.
            abort_stamp = appended.value() + kLogRecordMinSize;
        } else if (first_error) {
            first_error = fail_like<void>(appended);
        }
    }

    // Step 3: undo the write set in reverse order through raw tree
    // operations (no lock acquisition — this transaction still
    // holds all its locks). No new Update records are written; the
    // Abort record covers recovery.
    Tree tree(inner);
    for (auto it = state.write_set.rbegin(); it != state.write_set.rend();
         ++it) {
        std::expected<void, ErrorState> applied = {};
        // Error::BufferFull is transient — other transactions hold
        // the frames the undo needs, and they release them as they
        // finish — so it is retried: an undo that gave up on it
        // would leave this transaction's writes visible to later
        // transactions in this process, which no recovery pass
        // would ever clean up (recovery only runs at open). Other
        // errors are final: rollback is best-effort past them and
        // recovery finishes the job (06 section 4). The retry is
        // bounded by a generous wall-clock budget per undo step
        // (10 s, sleeping with backoff from 100 µs up to 2 ms —
        // a spin count would make the bound depend on machine
        // speed); exhausting it degrades to the best-effort
        // behaviour, reported through first_error.
        const auto deadline =
            std::chrono::steady_clock::now() + std::chrono::seconds(10);
        auto backoff = std::chrono::microseconds(100);
        for (;;) {
            if (it->before) {
                applied = tree.put(it->key, *it->before, abort_stamp);
            } else {
                applied = tree.erase(it->key, abort_stamp);
                // Erasing a key whose insert never landed (a
                // partially applied operation) is the desired end
                // state already.
                if (!applied && applied.error().error == Error::NotFound) {
                    applied = {};
                }
            }
            if (applied || applied.error().error != Error::BufferFull) {
                break;
            }
            if (std::chrono::steady_clock::now() >= deadline) {
                break;
            }
            std::this_thread::sleep_for(backoff);
            backoff =
                std::min(backoff * 2, std::chrono::microseconds(2000));
        }
        if (!applied && first_error) first_error = applied;
    }

    // Step 4: locks are released last (06 section 5).
    release_locks(state);
    state.phase = TxState::Phase::kAborted;
    return first_error;
}

// ------------------------------------------------------------------
// Tx handle
// ------------------------------------------------------------------

Tx::Tx(std::shared_ptr<DbInner> inner, std::unique_ptr<TxState> state)
    : inner_(std::move(inner)), state_(std::move(state)) {}

Tx::Tx(Tx&& other) noexcept = default;
Tx& Tx::operator=(Tx&& other) noexcept = default;

Tx::~Tx() {
    if (!state_) return;
    if (state_->phase == TxState::Phase::kActive) {
        // A destructor cannot report errors; a rollback failure
        // here is left for recovery to finish, which is safe by
        // 06 section 4.
        auto aborted = abort_transaction(*state_);
        (void)aborted;
    }
    inner_->unregister_tx(state_.get());
}

std::expected<void, ErrorState> Tx::put(std::string_view key,
                     std::span<const std::byte> val) {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) return usable;
    // Argument validation leaves the transaction active and
    // untouched (07 section 3).
    if (auto valid = validate_key_arg(key, /*allow_empty=*/false);
        !valid) {
        return valid;
    }
    if (val.size() > kAbsoluteMaxValueSize) {
        return std::unexpected(ErrorState{Error::ValueTooLarge});
    }
    DbInner& inner = *state.db;
    Tree tree(inner);

    // Step 1: the exclusive key lock, before anything is logged.
    if (!acquire_lock(state, key, LockMode::kExclusive)) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return std::unexpected(ErrorState{Error::TxAborted});
    }
    // Step 2: the before-image, read under the lock.
    auto lookup = tree.lookup(key);
    if (!lookup) {
        auto error = fail_like<void>(lookup);
        auto aborted = abort_transaction(state);
        (void)aborted;
        return error;
    }
    // The per-operation value limit of 02 section 5, against the
    // high key of the leaf the key lands in. (It is checked here —
    // after the lock, before any append or change — because the
    // limit depends on the target leaf; the transaction stays
    // active, as for the other validation errors.)
    const std::size_t limit = kPageSize - kHeaderSize - kSlotSize -
                              kLeafCellOverhead - key.size() -
                              lookup.value().high_key_length;
    if (val.size() > limit) {
        return std::unexpected(ErrorState{Error::ValueTooLarge});
    }
    // Step 3: append the Update record and the write-set entry.
    LogRecord record;
    record.type = LogRecordType::kUpdate;
    record.key = to_bytes(as_bytes(key));
    record.before = lookup.value().value;
    record.after = to_bytes(val);
    const std::size_t record_size = encode_log_record(record).size();
    auto appended = append_record(state, record);
    if (!appended) {
        auto error = fail_like<void>(appended);
        auto aborted = abort_transaction(state);
        (void)aborted;
        return error;
    }
    state.write_set.push_back(
        TxState::WriteEntry{std::string(key), lookup.value().value});
    // Step 4: apply, stamping the pages with the record's end
    // offset (see Tree::put). Any tree error aborts (the M3 rule
    // in the file header).
    auto applied = tree.put(key, val, appended.value() + record_size);
    if (!applied) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return applied;
    }
    return {};
}

std::expected<std::vector<std::byte>, ErrorState> Tx::get(std::string_view key) {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) {
        return fail_like<std::vector<std::byte>>(usable);
    }
    if (auto valid = validate_key_arg(key, /*allow_empty=*/false);
        !valid) {
        return fail_like<std::vector<std::byte>>(valid);
    }
    if (!acquire_lock(state, key, LockMode::kShared)) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return std::unexpected(ErrorState{Error::TxAborted});
    }
    Tree tree(*state.db);
    auto value = tree.get(key);
    if (!value && value.error().error != Error::NotFound) {
        auto aborted = abort_transaction(state);
        (void)aborted;
    }
    return value;
}

std::expected<void, ErrorState> Tx::delete_(std::string_view key) {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) return usable;
    if (auto valid = validate_key_arg(key, /*allow_empty=*/false);
        !valid) {
        return valid;
    }
    DbInner& inner = *state.db;
    Tree tree(inner);

    if (!acquire_lock(state, key, LockMode::kExclusive)) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return std::unexpected(ErrorState{Error::TxAborted});
    }
    auto lookup = tree.lookup(key);
    if (!lookup) {
        auto error = fail_like<void>(lookup);
        auto aborted = abort_transaction(state);
        (void)aborted;
        return error;
    }
    if (!lookup.value().value) {
        // Deleting an absent key is not an error that aborts: the
        // transaction continues, and nothing is logged (07
        // section 2).
        return std::unexpected(ErrorState{Error::NotFound});
    }
    LogRecord record;
    record.type = LogRecordType::kUpdate;
    record.key = to_bytes(as_bytes(key));
    record.before = lookup.value().value;
    record.after = std::nullopt;  // deleted
    const std::size_t record_size = encode_log_record(record).size();
    auto appended = append_record(state, record);
    if (!appended) {
        auto error = fail_like<void>(appended);
        auto aborted = abort_transaction(state);
        (void)aborted;
        return error;
    }
    state.write_set.push_back(
        TxState::WriteEntry{std::string(key), lookup.value().value});
    auto applied = tree.erase(key, appended.value() + record_size);
    if (!applied) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return applied;
    }
    return {};
}

std::expected<std::vector<Entry>, ErrorState> Tx::scan_range(std::string_view start,
                                          std::string_view end) {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) {
        return fail_like<std::vector<Entry>>(usable);
    }
    if (auto valid = validate_key_arg(start, /*allow_empty=*/true);
        !valid) {
        return fail_like<std::vector<Entry>>(valid);
    }
    if (auto valid = validate_key_arg(end, /*allow_empty=*/true);
        !valid) {
        return fail_like<std::vector<Entry>>(valid);
    }
    if (!start.empty() && !end.empty() && start >= end) {
        return {};
    }
    Tree tree(*state.db);
    // A shared lock on each key at the moment the scan copies it
    // out of its leaf, in ascending order as the scan visits them
    // (06 sections 2.1 and 6). The request is made while the scan
    // holds only the current leaf's read latch, which is safe
    // because the no-wait request is decided on the spot, never
    // queued behind the latch (06 section 5). A denial stops the
    // scan; the latch guards unwind first, then the abort path
    // runs and the partial result is discarded.
    std::vector<Entry> out;
    bool denied = false;
    auto scanned = tree.scan_range_visit(
        start, end,
        [&](std::string_view key, std::span<const std::byte> value) {
            if (!acquire_lock(state, key, LockMode::kShared)) {
                denied = true;
                return false;
            }
            out.push_back(Entry{std::string(key), to_bytes(value)});
            return true;
        });
    if (!scanned) {
        auto error = fail_like<std::vector<Entry>>(scanned);
        auto aborted = abort_transaction(state);
        (void)aborted;
        return error;
    }
    if (denied) {
        auto aborted = abort_transaction(state);
        (void)aborted;
        return std::unexpected(ErrorState{Error::TxAborted});
    }
    return out;
}

std::expected<void, ErrorState> Tx::commit() {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) return usable;
    if (!state.write_set.empty()) {
        // Append the Commit record, then flush the WAL up to and
        // including its end: the durability point (05 section 3).
        LogRecord record;
        record.type = LogRecordType::kCommit;
        const std::size_t record_size = encode_log_record(record).size();
        auto appended = append_record(state, record);
        if (!appended) {
            // The transaction is aborted; its outcome is decided
            // by the WAL content at the next recovery (07
            // section 2). No runtime rollback is attempted — the
            // record may already be in the file.
            release_locks(state);
            state.phase = TxState::Phase::kAborted;
            return fail_like<void>(appended);
        }
        auto flushed =
            state.db->log.flush_up_to(appended.value() + record_size);
        if (!flushed) {
            release_locks(state);
            state.phase = TxState::Phase::kAborted;
            return flushed;
        }
    }
    // A read-only commit is a no-op apart from lock release
    // (06 section 7).
    release_locks(state);
    state.phase = TxState::Phase::kCommitted;
    return {};
}

std::expected<void, ErrorState> Tx::rollback() {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) return usable;
    return abort_transaction(state);
}

// ------------------------------------------------------------------
// Db::begin
// ------------------------------------------------------------------

std::expected<Tx, ErrorState> Db::begin() const {
    if (!inner_ || inner_->is_closed() || inner_->is_closing()) {
        return std::unexpected(ErrorState{Error::DbClosed});
    }
    // A poisoned Db starts no new transactions (see check_usable).
    if (const auto sticky = inner_->log.sticky_error()) {
        return std::unexpected(*sticky);
    }
    auto state = std::make_unique<TxState>();
    state->db = inner_.get();
    state->id = inner_->allocate_tx_id();
    // Registration re-checks the closing state under the registry
    // mutex: a shutdown() that began after the is_closed() check
    // above has either snapshotted this state for its abort pass
    // (impossible — it is not registered yet) or refuses the
    // registration here, so no transaction can slip in behind the
    // abort pass and survive it.
    if (!inner_->try_register_tx(state.get())) {
        return std::unexpected(ErrorState{Error::DbClosed});
    }
    Tx tx(inner_, std::move(state));
    return tx;
}

}  // namespace jomodb

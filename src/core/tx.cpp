// Transaction layer (06-transactions-and-locking.md,
// design-mvcc/01 section 7, design-mvcc/03): Db::begin, the Tx
// operations, and the abort procedure.
//
// Operation protocol for a write, in order:
//   1. Acquire the key lock (exclusive). On conflict the
//      transaction aborts before anything is logged.
//   2. Read the before-image through the tree (under the lock).
//   3. Push the write-set entry (key, before-image, and the
//      current chain head as the entry's undo target).
//   4. Apply the change through the tree with a CaptureSink: the
//      tree snapshots every page before modifying it and the sink
//      diffs snapshot vs current image into ONE physiological
//      Update record per page (design-mvcc/03 section 2.3),
//      preceded by a PageImage record when the FPI trigger fires
//      (03 section 3.1), and stamps the page with the record's
//      LSN. Splits the operation triggers are logged as their own
//      page Updates under this transaction (03 section 2.6's
//      redo-only system treatment applies to splits during
//      rollback/recovery instead — see abort_transaction).
// Any error the tree returns in step 4 aborts the transaction
// (the M3 rule, noted in 06 section 3): the write set already
// holds this operation's before-image, so rollback undoes the
// partial application, and no silent partial success survives.
//
// Commit appends the Commit record and flushes the log through
// its end (the durability point), then appends the End record
// off the critical path (03 section 2.4). Rollback appends the
// Abort record, undoes the write set newest-entry-first — each
// entry's before-image re-applied through the tree, logged as
// CLRs whose undoNextLSN closes the entry's chain at its first
// forward record, with dummy CLRs closing any split the forward
// operation or the undo itself performed (03 section 2.6) — then
// appends the End record and releases the locks.
#include "jomodb/jomodb.hpp"

#include <algorithm>
#include <chrono>
#include <cstring>
#include <thread>
#include <utility>

#include "core/db_inner.hpp"
#include "wal/log_record.hpp"
#include "storage/page.hpp"
#include "tree/page_change_sink.hpp"
#include "tree/page_diff.hpp"
#include "tree/tree.hpp"
#include "core/tx_state.hpp"

namespace jomodb {
namespace {

template <typename T, typename U>
std::expected<T, ErrorState> fail_like(const std::expected<U, ErrorState>& r) {
    return std::unexpected(r.error());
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
    auto appended = state.db->append_log_record(record);
    if (appended) {
        state.last_lsn = appended.value();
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
// answers it — a transaction whose commit flush failed was
// aborted without runtime rollback (its outcome is decided by
// the WAL at the next recovery, 07 section 2), so its applied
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

// ------------------------------------------------------------------
// Physiological capture (design-mvcc/03 section 2.3)
// ------------------------------------------------------------------


// The PageChangeSink the transaction layer hands to the tree:
// turns each page modification into its WAL record(s) and stamps
// the page. Two modes:
//
//   kUpdate (a forward operation): every modification is an
//     Update record of the transaction, chained; created pages
//     are published as PageImage records of the transaction.
//     FPI: a page whose before-image stamp predates the last
//     completed checkpoint earns a chained PageImage (pre-image)
//     before its first Update (03 section 3.1).
//
//   kClr (one write-set entry's undo inside abort_transaction):
//     the data page's modification is a CLR carrying the entry's
//     undo target; structural modifications (a split the undo
//     itself triggered) are logged as transaction-0 records —
//     redo-only system changes, exactly as 03 section 2.6
//     prescribes for splits during rollback — and created pages
//     are published as transaction-0 PageImages. An FPI the undo
//     needs is a chained record of the transaction (it is part
//     of the undo's own history, and the chain walk skips it).
class CaptureSink final : public PageChangeSink {
  public:
    enum class Mode { kUpdate, kClr };

    CaptureSink(TxState& state, TxState::WriteEntry& entry, Mode mode,
                Lsn undo_target)
        : state_(state), entry_(entry), mode_(mode),
          undo_target_(undo_target) {}

    // True once a data CLR has been appended (kClr mode): the
    // caller then owes no fallback CLR for the entry.
    bool wrote_clr() const { return wrote_clr_; }
    // True when the undo itself split a page (kClr mode): the
    // caller owes a dummy CLR closing that nested top action.
    bool split_happened() const { return split_happened_; }

    std::expected<void, ErrorState> data_page_changed(
        PageGuard& guard, const PageImage& before) override {
        return log_change(guard, before, /*structural=*/false);
    }

    std::expected<void, ErrorState> structural_page_changed(
        PageGuard& guard, const PageImage& before) override {
        if (mode_ == Mode::kClr) {
            split_happened_ = true;
        } else {
            // The tree sink knows a split happened; record the
            // fact in the write-set entry at write time (the
            // abort procedure closes the nested top action with
            // a dummy CLR and trusts this flag — it does not
            // re-derive the fact from the log).
            entry_.split = true;
        }
        return log_change(guard, before, /*structural=*/true);
    }

    std::expected<void, ErrorState> page_created(PageGuard& guard) override {
        if (mode_ == Mode::kClr) {
            split_happened_ = true;
        } else {
            // A page created by a forward operation is split
            // machinery's product (a split sibling, a chain
            // split's new pages, a grown root): same recording
            // as structural_page_changed.
            entry_.split = true;
        }
        // A created page is published whole, as it stands (03
        // section 3.1, trigger 2): the PageImage IS its first
        // record, so it needs no FPI and does not stamp (the
        // image's own page_lsn field travels with it — the tree
        // leaves it 0 for a fresh page).
        LogRecord record;
        record.type = LogRecordType::kPageImage;
        record.page_id = guard.page_id();
        const auto bytes = guard.bytes();
        std::copy(bytes.begin(), bytes.end(), record.page_image.begin());
        if (mode_ == Mode::kClr) {
            record.tx_id = 0;
            record.prev_lsn = 0;
            auto published = state_.db->append_log_record(record);
            if (!published) return fail_like<void>(published);
            state_.db->pool.note_page_record(guard.page_id(),
                                             published.value());
            guard.mark_dirty();
            return {};
        }
        auto appended = append_record(state_, record);
        if (!appended) return fail_like<void>(appended);
        entry_.last_lsn = state_.last_lsn;
        // The publication is the page's first record: it is what
        // puts the page in the dirty page table (03 section 4.1).
        state_.db->pool.note_page_record(guard.page_id(),
                                         appended.value());
        guard.mark_dirty();
        return {};
    }

  private:
    // Appends the FPI PageImage for `before` when the trigger of
    // 03 section 3.1 fires: the page's stamp predates the last
    // completed checkpoint, so redo cannot trust the on-disk
    // image past that checkpoint and needs the pre-image in the
    // log. Chained, in both modes (see the class comment).
    std::expected<void, ErrorState> append_fpi_if_needed(
        const PageGuard& guard, const PageImage& before) {
        if (TreePage::page_lsn_of(before) >=
            state_.db->last_checkpoint_end_lsn()) {
            return {};
        }
        LogRecord record;
        record.type = LogRecordType::kPageImage;
        record.page_id = guard.page_id();
        record.page_image = before;
        auto appended = append_record(state_, record);
        if (!appended) return fail_like<void>(appended);
        // The FPI is the page's first record since the last
        // checkpoint-era clean state in the common case: report
        // it to the dirty page table (03 section 4.1).
        state_.db->pool.note_page_record(guard.page_id(),
                                         appended.value());
        if (mode_ == Mode::kUpdate) entry_.last_lsn = state_.last_lsn;
        return {};
    }

    std::expected<void, ErrorState> log_change(PageGuard& guard,
                                               const PageImage& before,
                                               bool structural) {
        const bool system_record = structural && mode_ == Mode::kClr;
        auto fpi = append_fpi_if_needed(guard, before);
        if (!fpi) return fpi;

        PageImage after;
        const auto bytes = guard.bytes();
        std::copy(bytes.begin(), bytes.end(), after.begin());
        std::vector<LogSpan> spans = diff_page_spans(before, after);
        if (spans.empty()) {
            // The modification rewrote identical bytes (e.g. an
            // undo putting back the value already present): no
            // record — the codec forbids an empty Update, and an
            // empty CLR would say nothing the chain does not
            // already say via the FPI above or the caller's
            // fallback CLR.
            return {};
        }
        LogRecord record;
        record.page_id = guard.page_id();
        record.spans = std::move(spans);
        if (system_record) {
            record.type = LogRecordType::kUpdate;
            record.tx_id = 0;
            record.prev_lsn = 0;
            auto appended = state_.db->append_log_record(record);
            if (!appended) return fail_like<void>(appended);
            state_.db->pool.note_page_record(guard.page_id(),
                                             appended.value());
            // The record is redo-only; the page's stamp is its
            // LSN like any modifying record's.
            TreePage(guard.bytes()).set_page_lsn(appended.value());
            guard.mark_dirty();
            return {};
        }
        record.type =
            mode_ == Mode::kClr ? LogRecordType::kCLR : LogRecordType::kUpdate;
        if (mode_ == Mode::kClr) record.undo_next_lsn = undo_target_;
        auto appended = append_record(state_, record);
        if (!appended) return fail_like<void>(appended);
        state_.db->pool.note_page_record(guard.page_id(),
                                         appended.value());
        if (mode_ == Mode::kUpdate) {
            entry_.last_lsn = state_.last_lsn;
        } else {
            wrote_clr_ = true;
        }
        TreePage(guard.bytes()).set_page_lsn(appended.value());
        guard.mark_dirty();
        return {};
    }

    TxState& state_;
    TxState::WriteEntry& entry_;
    Mode mode_;
    Lsn undo_target_;
    bool wrote_clr_ = false;
    bool split_happened_ = false;
};

// A dummy CLR (03 section 2.6): transaction 0, no spans, no page —
// the marker that a nested top action (a split) is complete and
// never needs undoing. Appended unchained: it belongs to no
// transaction's chain.
std::expected<void, ErrorState> append_dummy_clr(DbInner& inner) {
    LogRecord dummy;
    dummy.type = LogRecordType::kCLR;
    dummy.tx_id = 0;
    dummy.prev_lsn = 0;
    dummy.page_id = 0;
    return fail_like<void>(inner.append_log_record(dummy));
}

// Undoes one write-set entry (abort_transaction, step 3):
// re-applies the entry's before-image through the tree with a
// CLR-mode CaptureSink, and closes the entry's chain: the data
// CLR (or, when the undo changed no bytes, a fallback empty
// CLR) carries undoNextLSN = entry.first_lsn, and a dummy CLR
// closes each split — the forward operation's (recorded in the
// entry at write time by the sink, which the tree tells about
// structural changes directly) and the undo's own.
std::expected<void, ErrorState> finish_entry(TxState& state,
                                             std::size_t index) {
    TxState::WriteEntry& entry = state.write_set[index];
    if (entry.first_lsn == entry.last_lsn) {
        return {};  // the operation appended nothing; nothing to undo
    }
    const bool forward_split = entry.split;

    // Re-apply the before-image through the tree (no lock
    // acquisition — this transaction still holds all its locks).
    CaptureSink sink(state, entry, CaptureSink::Mode::kClr, entry.first_lsn);
    Tree tree(*state.db);
    std::expected<void, ErrorState> applied = {};
    // Error::BufferFull is transient — other transactions hold
    // the frames the undo needs, and they release them as they
    // finish — so it is retried: an undo that gave up on it
    // would leave this transaction's writes visible to later
    // transactions in this process, which no recovery pass would
    // ever clean up (recovery only runs at open). Other errors
    // are final: rollback is best-effort past them and recovery
    // finishes the job (06 section 4). The retry is bounded by a
    // generous wall-clock budget per undo step (10 s, sleeping
    // with backoff from 100 µs up to 2 ms — a spin count would
    // make the bound depend on machine speed); exhausting it
    // degrades to the best-effort behaviour, reported through
    // the caller's first_error.
    const auto deadline =
        std::chrono::steady_clock::now() + std::chrono::seconds(10);
    auto backoff = std::chrono::microseconds(100);
    for (;;) {
        if (entry.before) {
            applied = tree.put(entry.key,
                               std::span<const std::byte>(*entry.before),
                               sink);
        } else {
            applied = tree.erase(entry.key, sink);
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
        backoff = std::min(backoff * 2, std::chrono::microseconds(2000));
    }
    if (!applied) return applied;

    if (!sink.wrote_clr()) {
        // The undo changed no bytes (the before-image was already
        // in place, or the forward operation's data update never
        // landed): the chain still has to close at the entry's
        // first forward record, so write the fallback CLR —
        // empty spans, undoNextLSN = the undo target.
        LogRecord clr;
        clr.type = LogRecordType::kCLR;
        clr.page_id = 0;
        clr.undo_next_lsn = entry.first_lsn;
        auto appended = append_record(state, clr);
        if (!appended) return fail_like<void>(appended);
    }
    // One dummy CLR per nested top action this entry performed:
    // the forward operation's split, and a split the undo itself
    // performed (03 section 2.6).
    if (forward_split) {
        auto dummy = append_dummy_clr(*state.db);
        if (!dummy) return dummy;
    }
    if (sink.split_happened()) {
        auto dummy = append_dummy_clr(*state.db);
        if (!dummy) return dummy;
    }
    return {};
}

}  // namespace

std::expected<void, ErrorState> abort_transaction(TxState& state) {
    std::expected<void, ErrorState> first_error = {};

    // Step 2 of 06 section 3, in ARIES form: the Abort record
    // comes before the undo, so a crash during the undo leaves a
    // transaction analysis already knows is aborting (04 section
    // 6.2). A read-only transaction wrote no records and needs
    // no Abort record.
    if (!state.write_set.empty()) {
        LogRecord record;
        record.type = LogRecordType::kAbort;
        auto appended = append_record(state, record);
        if (!appended && first_error) {
            first_error = fail_like<void>(appended);
        }
    }

    // Step 3: undo the write set in reverse order. Everything
    // the undo needs is in memory — the entries' before-images
    // and split flags were recorded at write time — so no
    // read-back of the log is needed here.
    if (!state.write_set.empty()) {
        for (std::size_t i = state.write_set.size(); i-- > 0;) {
            auto undone = finish_entry(state, i);
            if (!undone && first_error) first_error = undone;
        }
        // The End record closes the transaction's chain (04
        // section 6.2): with it durable or not, recovery can tell
        // a finished abort from an interrupted one.
        LogRecord end;
        end.type = LogRecordType::kEnd;
        auto appended = append_record(state, end);
        if (!appended && first_error) {
            first_error = fail_like<void>(appended);
        }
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
    // Step 3: the write-set entry, holding the before-image and
    // the chain head the operation starts from (its undo
    // target). Pushed BEFORE the tree applies anything, so a
    // partially applied operation is undone by the abort below
    // (the M3 rule in the file header).
    state.write_set.push_back(TxState::WriteEntry{
        std::string(key), lookup.value().value, state.last_lsn,
        state.last_lsn});
    // Step 4: apply through the tree; the sink appends one
    // physiological Update per modified page (plus FPIs and
    // split records) and stamps each page with its record's LSN.
    CaptureSink sink(state, state.write_set.back(),
                     CaptureSink::Mode::kUpdate, /*undo_target=*/0);
    auto applied = tree.put(key, val, sink);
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
    state.write_set.push_back(TxState::WriteEntry{
        std::string(key), lookup.value().value, state.last_lsn,
        state.last_lsn});
    CaptureSink sink(state, state.write_set.back(),
                     CaptureSink::Mode::kUpdate, /*undo_target=*/0);
    auto applied = tree.erase(key, sink);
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
        // including its end: the durability point (03 section
        // 2.4).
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
        // The End record, off the critical path (03 section 2.4):
        // the commit is already durable, so an append failure
        // here does not uncommit it — the transaction is marked
        // committed and its locks released, the error is reported
        // to the caller, and recovery writes the missing End (04
        // section 3's Committing state exists for exactly this).
        LogRecord end;
        end.type = LogRecordType::kEnd;
        auto end_appended = append_record(state, end);
        release_locks(state);
        state.phase = TxState::Phase::kCommitted;
        if (!end_appended) return fail_like<void>(end_appended);
        // The commit is complete and this transaction holds
        // nothing any more: the opportunistic checkpoint trigger
        // (00 section 4.4) gets its chance to run a due
        // checkpoint on this thread.
        state.db->maybe_checkpoint();
        return {};
    }
    // A read-only commit is a no-op apart from lock release
    // (06 section 7).
    release_locks(state);
    state.phase = TxState::Phase::kCommitted;
    state.db->maybe_checkpoint();
    return {};
}

std::expected<void, ErrorState> Tx::rollback() {
    TxState& state = *state_;
    if (auto usable = check_usable(state); !usable) return usable;
    auto aborted = abort_transaction(state);
    // A rollback appends as much WAL as a commit does; it gets
    // the same opportunistic checkpoint trigger.
    if (aborted) state.db->maybe_checkpoint();
    return aborted;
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

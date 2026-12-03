#pragma once

// TxState: the internal per-transaction state behind the public
// Tx handle (06-transactions-and-locking.md section 1). Owned by
// the Tx object via std::unique_ptr (its address is stable across
// Tx moves, which is what the DbInner registry of live
// transactions points at). All of the transaction machinery —
// operation protocol, abort procedure, commit — lives in tx.cpp
// and operates on this struct.

#include <cstddef>
#include <optional>
#include <string>
#include <vector>

#include "jomodb/jomodb.hpp"
#include "storage/page.hpp"

namespace jomodb {

struct DbInner;

struct TxState {
    enum class Phase { kActive, kCommitted, kAborted };

    DbInner* db = nullptr;  // non-owning; the Tx handle's
                            // shared_ptr<DbInner> keeps it alive
    TxId id = 0;
    Phase phase = Phase::kActive;

    // One entry per Put/Delete that modified a page, in operation
    // order. The before-image is the key's state before that
    // operation (nullopt = the key did not exist); runtime
    // rollback processes the list in reverse, re-applying the
    // before-images through the tree, so the earliest
    // before-image — the true pre-transaction state — is the
    // last one applied (06 section 4). The LSN range records the
    // forward records the operation appended to the ARIES log:
    // the CLR that compensates the operation's data update
    // carries undoNextLSN = first_lsn (design-mvcc/03 section
    // 2.6, 04 section 6.2). `split` records whether the forward
    // operation performed a split (a nested top action the abort
    // procedure closes with a dummy CLR): the tree's sink knows
    // at write time — it is told structural changes and page
    // creations separately — so the fact is recorded here
    // rather than re-derived later by walking the chain back.
    struct WriteEntry {
        std::string key;
        std::optional<std::vector<std::byte>> before;
        Lsn first_lsn = 0;  // chain head before the operation
        Lsn last_lsn = 0;   // the operation's last forward record
        bool split = false;  // the operation split a page
    };
    std::vector<WriteEntry> write_set;

    // Keys this transaction holds locks on, in acquisition order,
    // each at most once (re-requests do not duplicate the entry).
    // Release-all iterates this list (06 section 2.4).
    std::vector<std::string> lock_keys;

    // LSN of this transaction's most recent WAL record (0 = none
    // yet): the prev-LSN chain head for the next record the
    // transaction appends (Update, CLR, Commit, Abort, End).
    Lsn last_lsn = 0;
};

// The abort procedure (06 section 3, in ARIES form): append the
// Abort record, undo the write set in reverse order — each
// entry's before-image re-applied through the tree with CLR
// logging, split closures written as dummy CLRs — append the End
// record, release all locks, and mark the state aborted. Used by
// explicit rollback, by every forced abort, by ~Tx, and by
// DbInner's force-roll-back / shutdown abort pass. Returns the
// first error encountered (rollback itself is best-effort: the
// transaction is released regardless, and recovery finishes any
// incomplete undo from the WAL — 06 section 4).
std::expected<void, ErrorState> abort_transaction(TxState& state);

}  // namespace jomodb

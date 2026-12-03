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

    // One entry per Put/Delete that appended an Update record, in
    // operation order (05 section 3, step 3). The before-image is
    // the key's state before that operation (nullopt = the key did
    // not exist). Runtime rollback processes the list in reverse,
    // so the earliest before-image — the true pre-transaction
    // state — is the last one applied (06 section 4).
    struct WriteEntry {
        std::string key;
        std::optional<std::vector<std::byte>> before;
    };
    std::vector<WriteEntry> write_set;

    // Keys this transaction holds locks on, in acquisition order,
    // each at most once (re-requests do not duplicate the entry).
    // Release-all iterates this list (06 section 2.4).
    std::vector<std::string> lock_keys;

    // LSN of this transaction's most recent WAL record (0 = none
    // yet): the prev-LSN chain head for the next record.
    Lsn last_lsn = 0;

    // End offset of that record (last_lsn + its encoded length).
    // The abort procedure stamps its undo with this when the
    // Abort record itself cannot be appended, so that every page
    // stamp in the tree is a record end offset (05 section 3).
    Lsn last_record_end = 0;
};

// The abort procedure of 06 section 3, steps 2–4: append the Abort
// record (if the transaction wrote anything), undo the write set
// in reverse order stamping the Abort record's LSN, release all
// locks, and mark the state aborted. Used by explicit rollback,
// by every forced abort, by ~Tx, and by Db::close's
// force-rollback. Returns the first error encountered (rollback
// itself is best-effort: the transaction is released regardless,
// and recovery finishes any incomplete undo from the WAL —
// 06 section 4).
std::expected<void, ErrorState> abort_transaction(TxState& state);

}  // namespace jomodb

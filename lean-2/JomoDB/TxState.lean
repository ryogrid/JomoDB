/-
TxState — port of `src/tx_state.hpp`: the internal per-transaction
state behind the public `Tx` handle (06-transactions-and-locking.md
section 1).

The C++ `TxState` carries a `DbInner*` back-pointer; here it does
not — the `Tx` handle pairs the `DbInner` with an `IO.Ref TxState`,
and every operation in `JomoDB.Tx` takes the inner explicitly.
Observable semantics are unchanged.
-/
import JomoDB.Api
import JomoDB.Page

namespace JomoDB

/-- Transaction lifecycle phase (C++ `TxState::Phase`). -/
inductive TxPhase where
  | Active
  | Committed
  | Aborted
  deriving DecidableEq, Repr, Inhabited

namespace TxState

/-- One entry per Put/Delete that appended an Update record, in
operation order (05 section 3, step 3). The before-image is the
key's state before that operation (`none` = the key did not exist).
Runtime rollback processes the list in reverse, so the earliest
before-image — the true pre-transaction state — is the last one
applied (06 section 4). -/
structure WriteEntry where
  key : ByteArray
  before : Option ByteArray
  deriving Inhabited

end TxState

/-- The internal per-transaction state (C++ `TxState`, minus the
`db` back-pointer — see the file header). -/
structure TxState where
  id : TxId := 0
  phase : TxPhase := .Active
  writeSet : Array TxState.WriteEntry := #[]
  /-- Keys this transaction holds locks on, in acquisition order,
  each at most once (re-requests do not duplicate the entry).
  Release-all iterates this list (06 section 2.4). -/
  lockKeys : Array ByteArray := #[]
  /-- LSN of this transaction's most recent WAL record (0 = none
  yet): the prev-LSN chain head for the next record. -/
  lastLsn : Lsn := 0
  /-- End offset of that record (`lastLsn` + its encoded length).
  The abort procedure stamps its undo with this when the Abort
  record itself cannot be appended, so that every page stamp in
  the tree is a record end offset (05 section 3). -/
  lastRecordEnd : Lsn := 0
  deriving Inhabited

end JomoDB

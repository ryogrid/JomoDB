/-
Transaction layer — port of `src/tx.cpp` (06-transactions-and-
locking.md, 05-wal-and-recovery.md section 3, 07-public-api.md
section 2): the abort procedure, the `Tx` operations, `Db.begin`,
and the `DbInner.close` / `DbInner.shutdown` protocols plus the
`Db` handle's shutdown (which need the abort procedure, so
they live here rather than in `JomoDB.Db` — Lean imports are
acyclic; see PORTING.md).

Operation protocol for a write (05 section 3, in order):
  1. Acquire the key lock (exclusive). On conflict the
     transaction aborts before anything is logged.
  2. Read the before-image through the tree (under the lock).
  3. Append the Update record to the WAL; append the operation
     to the in-memory write set.
  4. Apply the change through the tree, stamping the dirtied
     pages with the record's LSN.
Any error the tree returns in step 4 — including a separator
posting that fails after the key was already inserted, and the
residual split ValueTooLarge of 03 section 5 — aborts the
transaction (the M3 rule, noted in 06 section 3): the write set
already holds this operation's before-image, so rollback undoes
the partial application, and no silent partial success survives.

Record sizes: the C++ computes a record's encoded size from a
locally encoded copy (with txId / prevLsn still unset — both are
fixed-width fields, so the size is the same) and uses
`appended_lsn + record_size` as the tree stamp. Here
`appendRecord` returns the size of the exact bytes it appended,
which is that same size; the observable sequence is identical.
-/
import Std.Sync
import JomoDB.Api
import JomoDB.Page
import JomoDB.Tree
import JomoDB.LogRecord
import JomoDB.LogManager
import JomoDB.LockManager
import JomoDB.TxState
import JomoDB.Db

namespace JomoDB

/-- The transaction handle: pairs the shared `DbInner` with the
per-transaction state reference (the C++ `Tx`'s `shared_ptr` +
`unique_ptr<TxState>` pair). Lean has no destructor: a dropped
active `Tx` is NOT rolled back until `Db.shutdown` (or the
internal close protocol) force-rolls it back — see PORTING.md
(P3). -/
structure Tx where
  inner : DbInner
  state : IO.Ref TxState

namespace Tx

-- ------------------------------------------------------------------
-- Shared helpers (the anonymous namespace of tx.cpp).
-- ------------------------------------------------------------------

/-- The checks every Tx method starts with (07 sections 1–2), in
the C++ order: a closed or closing Db answers DbClosed (close
force-rolled-back every live transaction, so this is also what a
Tx of a closed Db sees; shutdown sets the closing state before
its abort pass, so an operation that arrives while its
transaction is being aborted fails here instead of starting work
the abort is about to undo); a finished transaction answers
TxNotActive; and once the log manager's sticky I/O error has
latched, the Db is poisoned and every operation answers that
error — a transaction whose commit flush failed was aborted
without runtime rollback (its outcome is decided by the WAL at
the next recovery, 07 section 2), so its applied values must
never be observed in-process, and no new work may build on a
state recovery would not reproduce. -/
def checkUsable (inner : DbInner) (st : TxState) :
    IO (Result Unit) := do
  if (← inner.isClosed) || (← inner.isClosing) then
    return .error (ErrorState.of .DbClosed)
  if st.phase != .Active then
    return .error (ErrorState.of .TxNotActive)
  match ← inner.log.stickyError with
  | some e => return .error e
  | none => return .ok ()

/-- Acquires the key lock under the no-wait rule; on success
records the key in the transaction's lock list (first
acquisition only). -/
def acquireLock (inner : DbInner) (sref : IO.Ref TxState)
    (key : ByteArray) (mode : LockMode) : IO Bool := do
  let st ← sref.get
  if !(← inner.locks.tryAcquire st.id key mode) then
    return false
  let st ← sref.get
  if !st.lockKeys.contains key then
    sref.set { st with lockKeys := st.lockKeys.push key }
  return true

def releaseLocks (inner : DbInner) (sref : IO.Ref TxState) :
    IO Unit := do
  let st ← sref.get
  inner.locks.releaseAll st.id st.lockKeys
  let st ← sref.get
  sref.set { st with lockKeys := #[] }

/-- Appends one record for this transaction, chaining prevLsn,
and advances the chain head. Returns the record's LSN and the
size of the exact encoded bytes appended (see the file header
on record sizes). -/
def appendRecord (inner : DbInner) (sref : IO.Ref TxState)
    (rec : LogRecord) : IO (Result (Lsn × Nat)) := do
  let st ← sref.get
  let rec' := { rec with txId := st.id, prevLsn := st.lastLsn }
  let encoded := encodeLogRecord rec'
  match ← inner.log.append encoded with
  | .error e => return .error e
  | .ok lsn =>
    let st ← sref.get
    sref.set { st with
      lastLsn := lsn
      lastRecordEnd := lsn + encoded.size.toUInt64 }
    return .ok (lsn, encoded.size)

def setPhase (sref : IO.Ref TxState) (phase : TxPhase) :
    IO Unit := do
  let st ← sref.get
  sref.set { st with phase := phase }

-- ------------------------------------------------------------------
-- The abort procedure (06 section 3, steps 2–4).
-- ------------------------------------------------------------------

/-- One undo step with the BufferFull retry of tx.cpp: retried
until a 10-second wall-clock deadline (IO.monoMsNow), sleeping
with backoff. The C++ backs off from 100 µs doubling to 2 ms;
`IO.sleep` is millisecond-granular, so the Lean backoff starts
at 1 ms and doubles to the same 2 ms cap — the deadline and the
cap, the observable bounds, are unchanged. -/
private partial def undoStep (tree : Tree)
    (entry : TxState.WriteEntry) (stamp : Lsn) (deadline : Nat)
    (backoffMs : UInt32) : IO (Result Unit) := do
  let applied ← match entry.before with
    | some v => tree.put entry.key v stamp
    | none =>
      match ← tree.erase entry.key stamp with
      | .error e =>
        -- Erasing a key whose insert never landed (a partially
        -- applied operation) is the desired end state already.
        if e.error == .NotFound then pure (.ok ()) else pure (.error e)
      | ok => pure ok
  match applied with
  | .ok () => return .ok ()
  | .error e =>
    if e.error != .BufferFull then return .error e
    if (← IO.monoMsNow) >= deadline then return .error e
    IO.sleep backoffMs
    undoStep tree entry stamp deadline (min (backoffMs * 2) 2)

/-- The abort procedure of 06 section 3, steps 2–4: append the
Abort record (if the transaction wrote anything), undo the write
set in reverse order stamping the Abort record's LSN, release
all locks, and mark the state aborted. Used by explicit
rollback, by every forced abort, and by the close protocol's
force-rollback. Returns the first error encountered (rollback
itself is best-effort: the transaction is released regardless,
and recovery finishes any incomplete undo from the WAL —
06 section 4). -/
def abortTransaction (inner : DbInner) (sref : IO.Ref TxState) :
    IO (Result Unit) := do
  let mut firstError : Option ErrorState := none
  let st ← sref.get
  -- Step 2: the Abort record comes before the undo — the undo
  -- stamps the pages it dirties with the Abort record's end
  -- offset, so the WAL rule forces the record out before any
  -- undo-dirtied page (05 section 3). A read-only transaction
  -- wrote no records and needs no Abort record. The record is
  -- appended but not synced synchronously (05 section 3).
  -- Fallback if the append fails: the end offset of the last
  -- record that did get appended, so the stamp is a record end
  -- offset like every other stamp (05 section 3).
  let mut abortStamp := st.lastRecordEnd
  if !st.writeSet.isEmpty then
    match ← appendRecord inner sref { type := .Abort } with
    | .ok (lsn, _) =>
      -- Abort records have empty bodies: exactly the minimum
      -- record size.
      abortStamp := lsn + logRecordMinSize.toUInt64
    | .error e =>
      if firstError.isNone then firstError := some e
  -- Step 3: undo the write set in reverse order through raw tree
  -- operations (no lock acquisition — this transaction still
  -- holds all its locks). No new Update records are written; the
  -- Abort record covers recovery.
  let tree : Tree := ⟨inner.treeEnv⟩
  let st ← sref.get
  for entry in st.writeSet.reverse do
    let deadline := (← IO.monoMsNow) + 10000
    match ← undoStep tree entry abortStamp deadline 1 with
    | .error e =>
      if firstError.isNone then firstError := some e
    | .ok () => pure ()
  -- Step 4: locks are released last (06 section 5).
  releaseLocks inner sref
  setPhase sref .Aborted
  return match firstError with
    | some e => .error e
    | none => .ok ()

-- ------------------------------------------------------------------
-- Tx operations.
-- ------------------------------------------------------------------

/-- Inserts or overwrites. On a no-wait lock conflict the
transaction is rolled back and `Error.TxAborted` is returned. -/
def put (tx : Tx) (key value : ByteArray) : IO (Result Unit) := do
  let inner := tx.inner
  let sref := tx.state
  match ← checkUsable inner (← sref.get) with
  | .error e => return .error e
  | .ok () => pure ()
  -- Argument validation leaves the transaction active and
  -- untouched (07 section 3).
  match validateKeyArg key false with
  | .error e => return .error e
  | .ok () => pure ()
  if value.size > absoluteMaxValueSize then
    return .error (ErrorState.of .ValueTooLarge)
  let tree : Tree := ⟨inner.treeEnv⟩
  -- Step 1: the exclusive key lock, before anything is logged.
  if !(← acquireLock inner sref key .Exclusive) then
    let _ ← abortTransaction inner sref
    return .error (ErrorState.of .TxAborted)
  -- Step 2: the before-image, read under the lock.
  match ← tree.lookup key with
  | .error e =>
    let _ ← abortTransaction inner sref
    return .error e
  | .ok lookup =>
    -- The per-operation value limit of 02 section 5, against the
    -- high key of the leaf the key lands in. (It is checked here —
    -- after the lock, before any append or change — because the
    -- limit depends on the target leaf; the transaction stays
    -- active, as for the other validation errors.)
    let limit := pageSize - headerSize - slotSize - leafCellOverhead -
      key.size - lookup.highKeyLength
    if value.size > limit then
      return .error (ErrorState.of .ValueTooLarge)
    -- Step 3: append the Update record and the write-set entry.
    let record : LogRecord :=
      { type := .Update, key := key, before := lookup.value,
        after := some value }
    match ← appendRecord inner sref record with
    | .error e =>
      let _ ← abortTransaction inner sref
      return .error e
    | .ok (lsn, recordSize) =>
      let st ← sref.get
      sref.set { st with
        writeSet := st.writeSet.push
          { key := key, before := lookup.value } }
      -- Step 4: apply, stamping the pages with the record's end
      -- offset. Any tree error aborts (the M3 rule in the header).
      match ← tree.put key value (lsn + recordSize.toUInt64) with
      | .error e =>
        let _ ← abortTransaction inner sref
        return .error e
      | .ok () => return .ok ()

/-- The value stored for `key` (an owned copy), or
`Error.NotFound`; the transaction continues either way unless
the key lock conflicts (`Error.TxAborted`). -/
def get (tx : Tx) (key : ByteArray) : IO (Result ByteArray) := do
  let inner := tx.inner
  let sref := tx.state
  match ← checkUsable inner (← sref.get) with
  | .error e => return .error e
  | .ok () => pure ()
  match validateKeyArg key false with
  | .error e => return .error e
  | .ok () => pure ()
  if !(← acquireLock inner sref key .Shared) then
    let _ ← abortTransaction inner sref
    return .error (ErrorState.of .TxAborted)
  let tree : Tree := ⟨inner.treeEnv⟩
  let value ← tree.get key
  match value with
  | .error e =>
    if e.error != .NotFound then
      let _ ← abortTransaction inner sref
    return .error e
  | .ok v => return .ok v

/-- Removes `key`. `Error.NotFound` if it did not exist (the
transaction continues). Named with a trailing underscore, as in
the C++ (decision D14). -/
def delete_ (tx : Tx) (key : ByteArray) : IO (Result Unit) := do
  let inner := tx.inner
  let sref := tx.state
  match ← checkUsable inner (← sref.get) with
  | .error e => return .error e
  | .ok () => pure ()
  match validateKeyArg key false with
  | .error e => return .error e
  | .ok () => pure ()
  let tree : Tree := ⟨inner.treeEnv⟩
  if !(← acquireLock inner sref key .Exclusive) then
    let _ ← abortTransaction inner sref
    return .error (ErrorState.of .TxAborted)
  match ← tree.lookup key with
  | .error e =>
    let _ ← abortTransaction inner sref
    return .error e
  | .ok lookup =>
    match lookup.value with
    | none =>
      -- Deleting an absent key is not an error that aborts: the
      -- transaction continues, and nothing is logged (07
      -- section 2).
      return .error (ErrorState.of .NotFound)
    | some _ => pure ()
    let record : LogRecord :=
      { type := .Update, key := key, before := lookup.value,
        after := none }
    match ← appendRecord inner sref record with
    | .error e =>
      let _ ← abortTransaction inner sref
      return .error e
    | .ok (lsn, recordSize) =>
      let st ← sref.get
      sref.set { st with
        writeSet := st.writeSet.push
          { key := key, before := lookup.value } }
      match ← tree.erase key (lsn + recordSize.toUInt64) with
      | .error e =>
        let _ ← abortTransaction inner sref
        return .error e
      | .ok () => return .ok ()

/-- All entries with start <= key < end, ascending. An empty
`end` means no upper bound; an empty `start` scans from the
first key (decision D6). A shared lock is taken on each key at
the moment the scan copies it out of its leaf (06 sections 2.1
and 6); a denial stops the scan, aborts the transaction, and
discards the partial result. -/
def scanRange (tx : Tx) (start end_ : ByteArray) :
    IO (Result (Array Entry)) := do
  let inner := tx.inner
  let sref := tx.state
  match ← checkUsable inner (← sref.get) with
  | .error e => return .error e
  | .ok () => pure ()
  match validateKeyArg start true with
  | .error e => return .error e
  | .ok () => pure ()
  match validateKeyArg end_ true with
  | .error e => return .error e
  | .ok () => pure ()
  if !start.isEmpty && !end_.isEmpty && compareBytes start end_ >= 0 then
    return .ok #[]
  let tree : Tree := ⟨inner.treeEnv⟩
  let out ← IO.mkRef (#[] : Array Entry)
  let denied ← IO.mkRef false
  let scanned ← tree.scanRangeVisit start end_ (fun k v => do
    if ← acquireLock inner sref k .Shared then
      out.modify (·.push { key := k, value := v })
      return true
    else
      denied.set true
      return false)
  match scanned with
  | .error e =>
    let _ ← abortTransaction inner sref
    return .error e
  | .ok _ => pure ()
  if ← denied.get then
    let _ ← abortTransaction inner sref
    return .error (ErrorState.of .TxAborted)
  return .ok (← out.get)

/-- Appends the Commit record and flushes the WAL past it — the
durability point — then releases all locks. On an append or
flush error the transaction is aborted WITHOUT runtime rollback
— the record may already be in the file, so its outcome is
decided by the WAL content at the next recovery (07 section 2). -/
def commit (tx : Tx) : IO (Result Unit) := do
  let inner := tx.inner
  let sref := tx.state
  match ← checkUsable inner (← sref.get) with
  | .error e => return .error e
  | .ok () => pure ()
  let st ← sref.get
  if !st.writeSet.isEmpty then
    -- Append the Commit record, then flush the WAL up to and
    -- including its end: the durability point (05 section 3).
    match ← appendRecord inner sref { type := .Commit } with
    | .error e =>
      releaseLocks inner sref
      setPhase sref .Aborted
      return .error e
    | .ok (lsn, recordSize) =>
      match ← inner.log.flushUpTo (lsn + recordSize.toUInt64) with
      | .error e =>
        releaseLocks inner sref
        setPhase sref .Aborted
        return .error e
      | .ok () => pure ()
  -- A read-only commit is a no-op apart from lock release
  -- (06 section 7).
  releaseLocks inner sref
  setPhase sref .Committed
  return .ok ()

/-- Appends an Abort record, undoes the write set, releases all
locks (the abort procedure). -/
def rollback (tx : Tx) : IO (Result Unit) := do
  match ← checkUsable tx.inner (← tx.state.get) with
  | .error e => return .error e
  | .ok () => pure ()
  abortTransaction tx.inner tx.state

end Tx

-- ------------------------------------------------------------------
-- Force-rollback, close and shutdown (db_inner.cpp, via tx.cpp's
-- abort procedure).
-- ------------------------------------------------------------------

/-- Snapshots the registry and aborts every still-active
transaction in it (best-effort, like the C++: close proceeds
regardless, and recovery finishes any incomplete undo). -/
def forceRollbackAll (inner : DbInner) : IO Unit := do
  let snapshot ← inner.registrySnapshot
  for (_, sref) in snapshot do
    if (← sref.get).phase == .Active then
      let _ ← Tx.abortTransaction inner sref

/-- The internal close protocol of 07 section 1 (D3, as
amended by D17): force-roll-back every still-active
transaction, write back all dirty pages, sync the DB file,
flush and sync the WAL, close both files. Idempotent. Not part
of the public API: it is the open paths' cleanup (and the
tests' stand-in for the C++ destructor's fallback); programs
terminate a Db with Db.shutdown. -/
def DbInner.close (inner : DbInner) : IO (Result Unit) := do
  inner.closeMutex.lock
  let r ← try
    (do
      if ← inner.closeAttempted.get then
        return .ok ()
      inner.closeAttempted.set true
      -- Enter the closing state first, so no new transaction can
      -- begin while the roll-back below runs (the tree stays
      -- usable for the undo until `closed` is set).
      inner.closing.set true
      -- Force-roll-back first, while the tree and the WAL are
      -- still usable (07 section 1); only then is the Db marked
      -- closed.
      forceRollbackAll inner
      inner.closed.set true
      let mut firstError : Option ErrorState := none
      match ← inner.pool.flushAll with
      | .error e => if firstError.isNone then firstError := some e
      | .ok () => pure ()
      match ← inner.disk.syncDb with
      | .error e => if firstError.isNone then firstError := some e
      | .ok () => pure ()
      -- Flush and sync the WAL through the log manager:
      -- everything appended up to next_lsn becomes durable.
      match ← inner.log.flushUpTo (← inner.log.nextLsn) with
      | .error e => if firstError.isNone then firstError := some e
      | .ok () => pure ()
      inner.disk.closeFiles
      return match firstError with
        | some e => .error e
        | none => .ok ())
    finally inner.closeMutex.unlock
  return r

/-- The graceful shutdown protocol of 07 section 1 — since D17
the ONLY public termination operation: enter the closing state
FIRST (so no new transaction can begin), abort every
still-active transaction, verify that none remains active,
write back all dirty pages and sync the DB file, and only then
append a Checkpoint record to the WAL and flush the WAL — the
record certifies a recovery point that is already true when it
lands (05 section 2). On success the files are then closed and
the instance is fully terminated (the internal close becomes
a no-op). A successful shutdown is idempotent; a failed one
returns the first error encountered, leaves the Db closing
WITH THE FILES STILL OPEN, and may be retried. -/
def DbInner.shutdown (inner : DbInner) : IO (Result Unit) := do
  inner.closeMutex.lock
  let r ← try
    (do
      if ← inner.shutdownDone.get then
        return .ok ()
      if ← inner.closeAttempted.get then
        -- The internal close already ran its protocol and
        -- closed the files (reachable only from an open-path
        -- cleanup racing this call — the public API has no
        -- close since D17): the verified protocol below — and
        -- in particular its Checkpoint record — can no longer
        -- be performed.
        return .error (ErrorState.of .DbClosed)
      -- Step 1a: enter the closing state FIRST, before any
      -- abort. From here on Db.begin fails with DbClosed (and
      -- tryRegisterTx closes the registration race) and every Tx
      -- operation answers DbClosed through checkUsable. The tree
      -- layer is deliberately NOT sealed yet — it refuses raw
      -- operations only once `closed` is set, and the aborts
      -- below still need it for their undo (the same reason
      -- close rolls back before marking closed). `closed` is set
      -- right after the verification in step 1c.
      inner.closing.set true
      let mut firstError : Option ErrorState := none
      -- Step 1b: abort every still-active transaction, with the
      -- same procedure close's force-roll-back uses. Unlike
      -- forceRollbackAll, errors are collected: a transaction is
      -- finished regardless of them (recovery completes any
      -- partial undo), but shutdown reports the first one rather
      -- than claiming a clean stop.
      let snapshot ← inner.registrySnapshot
      for (_, sref) in snapshot do
        if (← sref.get).phase == .Active then
          match ← Tx.abortTransaction inner sref with
          | .error e =>
            if firstError.isNone then firstError := some e
          | .ok () => pure ()
      -- Step 1c: confirm the active count is zero — verified,
      -- not inferred from step 1b. Unreachable by construction
      -- (registrations are refused once the closing state is
      -- set, and abortTransaction marks every state it touches
      -- Aborted); if it ever fired, flushing on a false premise
      -- would be worse than refusing. Exactly as in the C++,
      -- `closed` is NOT set on this path.
      let remaining ← inner.activeTxCount
      if remaining != 0 then
        return .error (ErrorState.of .Corrupt)
      -- The abort pass is done and verified: seal the tree layer
      -- before flushing, as close does after its roll-back.
      inner.closed.set true
      -- Step 2: write back all dirty pages (the buffer pool
      -- applies the WAL rule per page, through the log manager)
      -- and sync the DB file. After this the DB file is durable
      -- and holds the full committed state up to the current log
      -- end.
      let flushed ← inner.pool.flushAll
      match flushed with
      | .error e => if firstError.isNone then firstError := some e
      | .ok () => pure ()
      let synced ← inner.disk.syncDb
      match synced with
      | .error e => if firstError.isNone then firstError := some e
      | .ok () => pure ()
      -- Step 3: only now — with the claim already true — append
      -- the Checkpoint record and flush the WAL so the
      -- certificate is durable. Its payload is the recovery
      -- point: the log end the DB file was just made durable
      -- through, which is also the record's own LSN (nothing can
      -- append after the closing state was set and the last
      -- active transaction aborted). Written only when step 2
      -- succeeded: a certificate for a flush that failed would
      -- be a durable falsehood, while a missing certificate is
      -- always safe — recovery then simply starts its replay
      -- at the previous Checkpoint record, or at offset 0 when
      -- there is none, and reaches the same state (05
      -- section 5).
      if flushed.isOk && synced.isOk then
        let record : LogRecord :=
          { type := .Checkpoint, txId := 0, prevLsn := 0,
            checkpointLsn := ← inner.log.nextLsn }
        let encoded := encodeLogRecord record
        match ← inner.log.append encoded with
        | .error e =>
          if firstError.isNone then firstError := some e
        | .ok lsn =>
          match ← inner.log.flushUpTo (lsn + encoded.size.toUInt64) with
          | .error e =>
            if firstError.isNone then firstError := some e
          | .ok () => pure ()
      match firstError with
      | some e => return .error e
      | none =>
        -- Step 4: the protocol is complete and its certificate
        -- is durable — release the files, exactly as the
        -- internal close would. This is what makes shutdown
        -- the only public termination operation (D17): a
        -- successful shutdown leaves nothing open.
        -- closeAttempted is set so the internal close (the
        -- open paths' cleanup) becomes a no-op — it must never
        -- flush to already-closed files. A FAILED shutdown does
        -- not reach this step: it returns above with the files
        -- still open, so it may be retried, exactly as before.
        inner.disk.closeFiles
        inner.closeAttempted.set true
        inner.shutdownDone.set true
        return .ok ())
    finally inner.closeMutex.unlock
  return r

-- ------------------------------------------------------------------
-- Db::begin and the Db handle's shutdown (jomodb.cpp /
-- tx.cpp).
-- ------------------------------------------------------------------

/-- Starts a transaction (07 section 2). Always succeeds on an
open, healthy Db; DbClosed on a closed (or closing) one, the
sticky I/O error once a WAL failure has poisoned the Db. -/
def Db.begin (db : Db) : IO (Result Tx) := do
  let inner := db.inner
  if (← inner.isClosed) || (← inner.isClosing) then
    return .error (ErrorState.of .DbClosed)
  -- A poisoned Db starts no new transactions (see checkUsable).
  match ← inner.log.stickyError with
  | some e => return .error e
  | none => pure ()
  let id ← inner.allocateTxId
  let sref ← IO.mkRef
    ({ id := id } : TxState)
  -- Registration re-checks the closing state under the registry
  -- mutex: a shutdown that began after the isClosed check above
  -- has either snapshotted this state for its abort pass
  -- (impossible — it is not registered yet) or refuses the
  -- registration here, so no transaction can slip in behind the
  -- abort pass and survive it.
  if !(← inner.tryRegisterTx sref) then
    return .error (ErrorState.of .DbClosed)
  return .ok { inner := inner, state := sref }

/-- Graceful shutdown (07-public-api.md section 1) — the only
public termination operation (decision D17): see
`DbInner.shutdown`. -/
def Db.shutdown (db : Db) : IO (Result Unit) := db.inner.shutdown

end JomoDB

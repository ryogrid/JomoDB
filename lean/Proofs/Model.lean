/-
Stage 0 — statement formalization for the JomoDB Lean proof
project (TODO-PROOF.md, Stage 0; headline goals in Stages 5–6).

PURPOSE. This module contains DEFINITIONS ONLY: an operational
model of the Lean implementation's concurrent execution and of
its crash/recovery behaviour, the single platform assumption,
and the precise statements of Theorem A (isolation) and
Theorem B (crash recovery) as `Prop`s over the model. It proves
nothing about the headline theorems; Stages 5 and 6 do that.
There is no `sorry` and no axiom in this module.

SCOPE. The model is a model OF THE LEAN IMPLEMENTATION in
`JomoDB/` (the executable semantics of JomoDB; see the scope
note in TODO-PROOF.md). Keys and values are the implementation's
own `ByteArray`s, transaction ids its `TxId`, and the WAL in the
model state is a list of the implementation's own
`JomoDB.LogRecord` values, encoded with its own
`encodeLogRecord` whenever bytes are needed.

THE PHANTOM DECISION (adopted on executable evidence in
round 2; CONFIRMED BY RYO on 2026-11-30 — Ryo explicitly
accepted the ANSI REPEATABLE READ reading of Theorem A,
phantoms permitted). The phantom is REAL for this
implementation: with T1 scanning [a,d) and obtaining [a,c], a
concurrent T2 inserting the new key b and committing makes T1's
rescan return [a,b,c] (executable evidence: the phantom scenario
in `Test/TxTest.lean` of the main project, Round 2). A write to
a key T1 has read is, by contrast, denied and aborts the writer
(`Error.TxAborted`). The cause is visible in the code:
`Tx.scanRange` takes shared locks only on the keys it RETURNS
(Tx.lean, F4), so a key that does not exist yet is locked by
nobody and a later insert of it conflicts with nothing.
Theorem A therefore takes the ANSI REPEATABLE READ reading:
no dirty reads, no non-repeatable reads, PHANTOMS PERMITTED.
No statement in this module restricts the membership of a
re-read range beyond per-key stability of the keys actually
read.

PLATFORM ASSUMPTION INVENTORY. Exactly one fact about the
platform is assumed, stated once below as
`PlatformMutexAtomicity`: at the granularity of the
implementation's critical sections, executions interleave
atomically — every real concurrent execution projects to an
interleaving of the model's atomic steps. The mutexes whose
critical sections define that granularity, verified against the
code, are:

  * BufferPool: the pool `Std.BaseMutex`
    (JomoDB/BufferPool.lean, `BufferPool.mutex`) and the
    per-frame `Std.BaseSharedMutex` latches (`Frame.latch`);
  * LockManager: the 64 per-stripe `Std.BaseMutex`es
    (JomoDB/LockManager.lean, `LockStripe.mutex`,
    `lockStripes = 64`);
  * LogManager: `appendMutex` and `flushMutex`
    (JomoDB/LogManager.lean);
  * DbInner (JomoDB/Db.lean): `allocatorMutex`, `closeMutex`,
    `registryMutex` (all `Std.BaseMutex`), `rootLatch`
    (`Std.BaseSharedMutex`), and `nextTxId`
    (`Std.Mutex UInt64`);
  * DiskManager: `walEnd` (`Std.Mutex UInt64`)
    (JomoDB/DiskManager.lean).

The assumption appears ONLY as an explicit antecedent of the
theorem statements below. It is not an axiom, and no step
definition in this module uses it. Everything else — the lock
table's conflict discipline, the Tx lock/undo discipline, the
recovery algorithm — is modelled from the code and must be
derived in Stages 3–6.
-/
import JomoDB
import Proofs.LogRecordCodec

namespace JomoDB.Proofs.Model

open JomoDB

-- ------------------------------------------------------------------
-- Basic types: content, locks, per-transaction state.
-- ------------------------------------------------------------------

/-- A key (the implementation's own key type). -/
abbrev Key := ByteArray

/-- A value (the implementation's own value type). -/
abbrev Value := ByteArray

/-- Logical tree content: the entries currently in the tree,
INCLUDING uncommitted in-place writes — the implementation
updates the tree under lock and undoes on abort (Tx.lean), so
the model's content does the same. Represented as an entry list
with first-match lookup; `contentSet`/`contentErase` keep at
most one entry per key in the states the step relation builds.
(The B-tree's page layout is abstracted away entirely; Stage 2
owes the tree-level correspondence.) -/
abbrev Content := List (Key × Value)

/-- Lookup in model content (`none` = key absent). -/
def contentLookup (c : Content) (k : Key) : Option Value :=
  (c.find? (fun e => e.1 == k)).map (·.2)

/-- Insert or overwrite one key. -/
def contentSet (c : Content) (k : Key) (v : Value) : Content :=
  (k, v) :: c.filter (fun e => !(e.1 == k))

/-- Remove one key (a no-op when absent). -/
def contentErase (c : Content) (k : Key) : Content :=
  c.filter (fun e => !(e.1 == k))

/-- Apply one logical image, as recovery does
(`Recovery.applyImage`): `some v` writes, `none` erases. -/
def contentApplyImage (c : Content) (k : Key)
    (img : Option Value) : Content :=
  match img with
  | some v => contentSet c k v
  | none => contentErase c k

/-- The lock table: for each key, the list of (transaction,
mode) holders. Mirrors `LockManager`'s per-stripe maps, with the
striping abstracted away (striping decides WHERE an entry
lives, never WHETHER a conflict exists; Stage 3 owes that
correspondence). -/
abbrev LockTable := Key → List (TxId × LockMode)

/-- The holders of key `k`. -/
def holders (locks : LockTable) (k : Key) : List (TxId × LockMode) :=
  locks k

/-- No-wait conflict check, exactly `LockManager.tryAcquire`'s:
a request conflicts iff some OTHER transaction holds the key
and either the request or the held mode is Exclusive. A
transaction's own locks never conflict with itself; in
particular a Shared holder re-requesting Exclusive is upgraded
in place by the code, and `lockAcquire` below models that. -/
def canAcquire (locks : LockTable) (tx : TxId) (k : Key)
    (mode : LockMode) : Bool :=
  (holders locks k).all fun p =>
    p.1 == tx || (mode == .Shared && p.2 == .Shared)

/-- Acquire (or upgrade) `tx`'s lock on `k`, as `tryAcquire`
does on success: an existing self-entry is upgraded to
Exclusive when the request is Exclusive and never duplicated;
otherwise the (tx, mode) pair is appended. -/
def lockAcquire (locks : LockTable) (tx : TxId) (k : Key)
    (mode : LockMode) : LockTable :=
  fun k' =>
    if k' == k then
      let hs := holders locks k
      if hs.any (fun p => p.1 == tx) then
        hs.map fun p => if p.1 == tx then
          (p.1, if mode == .Exclusive then .Exclusive else p.2)
        else p
      else
        hs ++ [(tx, mode)]
    else
      holders locks k'

/-- Release every lock `tx` holds (`LockManager.releaseAll`). -/
def lockReleaseAll (locks : LockTable) (tx : TxId) : LockTable :=
  fun k => (holders locks k).filter (fun p => !(p.1 == tx))

/-- Per-transaction model state: the model's `TxState`
(JomoDB/TxState.lean). The write set carries before-images for
undo, in operation order, exactly as the code's `writeSet`. -/
structure TxInfo where
  phase : TxPhase := .Active
  writeSet : List TxState.WriteEntry := []
  /-- Keys locked by this transaction, first-acquisition order
  (the code's `lockKeys`; release is release-all either way). -/
  lockKeys : List Key := []
  /-- LSN of this transaction's most recent WAL record
  (the code's `lastLsn`): the prev-LSN chain head. -/
  lastLsn : Lsn := 0
  deriving Inhabited

-- ------------------------------------------------------------------
-- Model state.
-- ------------------------------------------------------------------

/-- One model state. `content` is the in-memory tree content
(uncommitted writes included); `wal` is the WAL as a list of
the implementation's own records, in append order;
`durableContent` / `durableWal` are what the model's flush
steps have made durable — the crash-recovery inputs. Page
LSNs, buffer-pool frames and file bytes below the logical
content are abstracted away (see the honesty note at
`DurableStateOk`). -/
structure State where
  content : Content
  locks : LockTable
  txs : TxId → Option TxInfo
  wal : List LogRecord
  nextTxId : TxId
  durableContent : Content
  durableWal : List LogRecord
  deriving Inhabited

/-- The initial state over initial content `init`: no locks, no
transactions, empty WAL, nothing durable beyond `init` itself
(a freshly created database is synced at creation,
`DbInner.create`). -/
def initialState (init : Content) : State where
  content := init
  locks := fun _ => []
  txs := fun _ => none
  wal := []
  nextTxId := 1
  durableContent := init
  durableWal := []

/-- Byte length of a model WAL (sum of the implementation's own
encoded record sizes): the LSN the next appended record gets. -/
def walByteLength (wal : List LogRecord) : Nat :=
  (wal.map (fun r => (encodeLogRecord r).size)).sum

/-- The WAL bytes of a model WAL: the concatenation of the
implementation's own encodings, in order. -/
def walBytesOf (wal : List LogRecord) : ByteArray :=
  wal.foldl (fun bs r => bs ++ encodeLogRecord r) ByteArray.empty

/-- Replace one transaction's info. -/
def setTx (s : State) (tx : TxId) (info : TxInfo) : State :=
  { s with txs := fun id => if id == tx then some info else s.txs id }

/-- Append one record to the model WAL, chaining `prevLsn` from
the appending transaction's chain head, as `Tx.appendRecord`
does. Returns the new state and the record as appended. -/
def appendFor (s : State) (tx : TxId) (info : TxInfo)
    (rec : LogRecord) : State × LogRecord :=
  let rec' := { rec with txId := tx, prevLsn := info.lastLsn }
  ({ s with wal := s.wal ++ [rec'] }, rec')

/-- An Update record as `Tx.put`/`Tx.delete_` append it
(fields the format does not carry for Update records are left
at their defaults, as `Tx.appendRecord` leaves them). -/
def updRecord (tx : TxId) (info : TxInfo) (k : Key)
    (before after : Option Value) : LogRecord :=
  { type := .Update, txId := tx, prevLsn := info.lastLsn,
    key := k, before := before, after := after }

/-- The abort procedure as a state function (`Tx.abortTransaction`):
append an Abort record iff the transaction wrote anything, undo
the write set in REVERSE order through the before-images,
release all locks, mark the transaction aborted. Used by the
explicit-rollback step, by every no-wait denial step, and by
the forced-abort step (M3 errors, close/shutdown force
rollback). -/
def abortState (s : State) (tx : TxId) (info : TxInfo) : State :=
  let s₁ := if info.writeSet.isEmpty then s
    else (appendFor s tx info { type := .Abort }).1
  let content' := info.writeSet.reverse.foldl
    (fun c e => contentApplyImage c e.key e.before) s₁.content
  let s₂ := { s₁ with content := content', locks := lockReleaseAll s₁.locks tx }
  setTx s₂ tx { info with phase := .Aborted, lockKeys := [] }

/-- The commit state change (`Tx.commit`): append a Commit
record iff the transaction wrote anything, flush the durable
WAL past it (commit is the durability point in the code),
release all locks, mark committed. Over-approximation note:
the model sets `durableWal := s₁.wal` unconditionally, while
the code calls `flushUpTo` only in the write-set-nonempty
branch; harmless, because `Step.flushWal` is already an
unconstrained step, so no durable state becomes reachable
here that was not already reachable. -/
def commitState (s : State) (tx : TxId) (info : TxInfo) : State :=
  let s₁ := if info.writeSet.isEmpty then s
    else (appendFor s tx info { type := .Commit }).1
  let s₂ := { s₁ with
      durableWal := s₁.wal
      locks := lockReleaseAll s₁.locks tx }
  setTx s₂ tx { info with phase := .Committed, lockKeys := [] }

/-- Record a successful lock acquisition in the transaction's
info (first acquisition of a key only, as `Tx.acquireLock`). -/
def noteLock (info : TxInfo) (k : Key) : TxInfo :=
  if info.lockKeys.contains k then info
  else { info with lockKeys := info.lockKeys ++ [k] }

-- ------------------------------------------------------------------
-- Step labels (observations are part of the label).
-- ------------------------------------------------------------------

/-- One atomic step's label. Read observations are carried here
so histories (lists of labels) define what transactions saw:
`get` carries the result (`none` = NotFound), `scan` carries
the full returned entry list. A no-wait denial is its own label
(`denied`): the requesting step produced NO observation and
aborted the requester instead. -/
inductive Label where
  | begin (tx : TxId)
  | get (tx : TxId) (key : Key) (result : Option Value)
  | put (tx : TxId) (key : Key) (value : Value)
  | delete (tx : TxId) (key : Key)
  /-- Delete of an absent key: `Error.NotFound`, the
  transaction continues (and keeps the exclusive lock it took,
  as in the code). -/
  | deleteNotFound (tx : TxId) (key : Key)
  | scan (tx : TxId) (start end_ : Key)
      (result : List (Key × Value))
  | commit (tx : TxId)
  | rollback (tx : TxId)
  /-- A Get/Put/Delete/Scan step whose lock request conflicted
  with another transaction's held lock: no-wait denial. The
  step aborted the requester (see `abortState`) and returned
  `Error.TxAborted`; it observed and changed nothing else. -/
  | denied (tx : TxId)
  /-- A forced abort not caused by a lock request: an M3 tree
  error, or close/shutdown force-rollback. Same state change
  as `rollback`, different provenance. -/
  | forceAbort (tx : TxId)
  /-- The model's flush steps: making the current content /
  WAL durable. These are the ONLY steps that change the
  durable state, apart from `commit` (which flushes the WAL
  past its Commit record, as the code does) and `checkpoint`. -/
  | flushDb
  | flushWal
  /-- A Checkpoint record appended under the code's shutdown
  conditions: no active transaction, and the DB content
  already durable (the record certifies the content through
  its own LSN). Appending also flushes the WAL, as in
  `DbInner.shutdown`. -/
  | checkpoint
  deriving Inhabited

/-- The entries a scan of `[start, end_)` returns from content
`c`: every entry in range, at the granularity the code has —
the scan sees the CURRENT content (uncommitted writes of
others included at the tree level; the lock discipline is what
keeps a scanner from actually reaching another transaction's
uncommitted entry, because that entry's key is exclusively
locked — see the `scanOk`/`scanDenied` steps). An empty `end_`
is unbounded, an empty `start` scans from the first key (D6).
The model list's order abstracts the code's ascending order;
no statement below depends on result order. -/
def scanEntries (c : Content) (start end_ : Key) :
    List (Key × Value) :=
  c.filter fun e =>
    (start.isEmpty || compareBytes start e.1 <= 0) &&
    (end_.isEmpty || compareBytes e.1 end_ < 0)

/-- Whether label `l` is a read, by `tx`, of key `k` yielding
value `v` — via a `get`, or via a `scan` whose result contains
`(k, v)`. This is the observation relation Theorem A's
non-repeatable-read clause is stated over. -/
def Label.reads (l : Label) (tx : TxId) (k : Key) (v : Value) :
    Prop :=
  match l with
  | .get t k' (some v') => t = tx ∧ k' = k ∧ v' = v
  | .scan t _ _ result => t = tx ∧ (k, v) ∈ result
  | _ => False

/-- Whether label `l` is `tx`'s own write (Put/Delete) of key
`k` — the intervening-write exception in non-repeatable reads. -/
def Label.writesOwn (l : Label) (tx : TxId) (k : Key) : Prop :=
  match l with
  | .put t k' _ => t = tx ∧ k' = k
  | .delete t k' => t = tx ∧ k' = k
  | .deleteNotFound t k' => t = tx ∧ k' = k
  | _ => False

/-- The Checkpoint record `DbInner.shutdown` appends: its
`checkpointLsn` is the current log end (see `Step.checkpoint`). -/
def checkpointRecord (s : State) : LogRecord :=
  { type := .Checkpoint, txId := 0, prevLsn := 0,
    checkpointLsn := (walByteLength s.wal).toUInt64 }

-- ------------------------------------------------------------------
-- The step relation.
--
-- DESIGN CHOICE: an inductive relation `Step s l s'`, not a
-- step function. Stage 6 proves Theorem A by induction over
-- executions, maintaining a lock-discipline invariant; an
-- inductive relation keeps each case's hypotheses (active
-- transaction, lock grant or conflict) in the constructor
-- where the invariant proof needs them, and lets denied steps
-- share the single `abortState` function instead of encoding
-- control flow in a function returning sums. Executions are
-- finite lists of labels (`Execution` below).
-- ------------------------------------------------------------------

/-- One atomic step of the model. Each constructor mirrors one
path of `JomoDB/Tx.lean` (see the closing correspondence
section). Steps by a non-active transaction do not exist:
`checkUsable` rejects them in the code, so the model simply
has no such step. Most argument-validation failures (empty
key, oversized key, …) likewise change nothing and observe
nothing the theorems quantify over, so they are not steps.
One exception is recorded for the Stage 4 audit: `Tx.put`'s
per-operation leaf-limit check runs AFTER the exclusive lock
is taken and the before-image read, so a `ValueTooLarge`
rejection leaves the transaction active and HOLDING the
exclusive lock with nothing logged. No observation results,
and every lock state that path can produce is reachable
through the model's granted/denied steps, so the theorems
are unaffected — but the path has no dedicated model step. -/
inductive Step : State → Label → State → Prop where
  /-- `Db.begin`: a fresh id from the counter, phase Active. -/
  | begin {s : State} :
      Step s (.begin s.nextTxId)
        (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {})
  /-- `Tx.get`, lock granted: shared lock first, then the tree
  read. The result is whatever the current content holds —
  which may be the reader's own uncommitted write (already in
  the content), never another transaction's: another writer
  would hold the key exclusively and the lock request would
  have been denied instead. -/
  | getOk {s : State} {tx : TxId} {info : TxInfo} {k : Key}
      (hTx : s.txs tx = some info) (hPhase : info.phase = .Active)
      (hLock : canAcquire s.locks tx k .Shared = true) :
      Step s (.get tx k (contentLookup s.content k))
        (setTx { s with locks := lockAcquire s.locks tx k .Shared }
          tx (noteLock info k))
  /-- `Tx.get`, lock denied: the transaction aborts. -/
  | getDenied {s : State} {tx : TxId} {info : TxInfo} {k : Key}
      (hTx : s.txs tx = some info) (hPhase : info.phase = .Active)
      (hLock : canAcquire s.locks tx k .Shared = false) :
      Step s (.denied tx) (abortState s tx info)
  /-- `Tx.put`: exclusive lock; before-image read under the
  lock; Update record appended BEFORE the tree update
  (write-ahead); write-set entry pushed; content updated in
  place. -/
  | putOk {s : State} {tx : TxId} {info : TxInfo} {k : Key}
      {v : Value}
      (hTx : s.txs tx = some info) (hPhase : info.phase = .Active)
      (hLock : canAcquire s.locks tx k .Exclusive = true) :
      Step s (.put tx k v)
        (setTx
          { s with
            locks := lockAcquire s.locks tx k .Exclusive
            wal := s.wal ++ [updRecord tx info k
              (contentLookup s.content k) (some v)]
            content := contentSet s.content k v }
          tx
          { noteLock info k with
            writeSet := info.writeSet ++
              [{ key := k, before := contentLookup s.content k }]
            lastLsn := (walByteLength s.wal).toUInt64 })
  /-- `Tx.put`, lock denied: abort before anything is logged. -/
  | putDenied {s : State} {tx : TxId} {info : TxInfo} {k : Key}
      (hTx : s.txs tx = some info) (hPhase : info.phase = .Active)
      (hLock : canAcquire s.locks tx k .Exclusive = false) :
      Step s (.denied tx) (abortState s tx info)
  /-- `Tx.delete_` on a present key: as `put`, with
  `after := none`. -/
  | deleteOk {s : State} {tx : TxId} {info : TxInfo} {k : Key}
      (hTx : s.txs tx = some info) (hPhase : info.phase = .Active)
      (hLock : canAcquire s.locks tx k .Exclusive = true)
      (hPresent : (contentLookup s.content k).isSome = true) :
      Step s (.delete tx k)
        (setTx
          { s with
            locks := lockAcquire s.locks tx k .Exclusive
            wal := s.wal ++ [updRecord tx info k
              (contentLookup s.content k) none]
            content := contentErase s.content k }
          tx
          { noteLock info k with
            writeSet := info.writeSet ++
              [{ key := k, before := contentLookup s.content k }]
            lastLsn := (walByteLength s.wal).toUInt64 })
  /-- `Tx.delete_` on an absent key: the exclusive lock is
  still taken, nothing is logged, `Error.NotFound`, the
  transaction continues. -/
  | deleteMissing {s : State} {tx : TxId} {info : TxInfo}
      {k : Key}
      (hTx : s.txs tx = some info) (hPhase : info.phase = .Active)
      (hLock : canAcquire s.locks tx k .Exclusive = true)
      (hAbsent : contentLookup s.content k = none) :
      Step s (.deleteNotFound tx k)
        (setTx { s with locks := lockAcquire s.locks tx k .Exclusive }
          tx (noteLock info k))
  /-- `Tx.delete_`, lock denied. -/
  | deleteDenied {s : State} {tx : TxId} {info : TxInfo} {k : Key}
      (hTx : s.txs tx = some info) (hPhase : info.phase = .Active)
      (hLock : canAcquire s.locks tx k .Exclusive = false) :
      Step s (.denied tx) (abortState s tx info)
  /-- `Tx.scanRange`, no denial: shared locks are taken on the
  RETURNED keys only (F4) — keys not yet in the content are
  locked by nobody, which is exactly where phantoms enter —
  and the result is the current content over the range. In the
  code the locks are taken one key at a time as the scan
  copies entries out; the model takes them in one atomic step,
  which the platform assumption licenses (the scan holds the
  leaf latches while copying; a conflicting writer cannot
  interleave into the copy-out of a key it holds exclusively —
  such a key makes the scan deny instead, next constructor).
  The atomic step also abstracts a writer that COMMITS
  mid-scan, releasing its locks so later copy-outs see its
  values; the licensing argument is a completion-point
  ordering — for every returned key, any other writer of that
  key must have committed before the scanner locked the key
  (while the writer held X the S request denies, and after
  the scanner holds S a new writer denies), so the whole scan
  can be ordered at its completion point with every returned
  entry equal to the committed state there. Writing that
  argument down is a Stage 6 refinement obligation. -/
  | scanOk {s : State} {tx : TxId} {info : TxInfo}
      {start end_ : Key}
      (hTx : s.txs tx = some info) (hPhase : info.phase = .Active)
      (hLock : ∀ e ∈ scanEntries s.content start end_,
        canAcquire s.locks tx e.1 .Shared = true) :
      Step s (.scan tx start end_ (scanEntries s.content start end_))
        (setTx
          { s with
            locks := (scanEntries s.content start end_).foldl
              (fun ls e => lockAcquire ls tx e.1 .Shared) s.locks }
          tx
          ((scanEntries s.content start end_).foldl
            (fun inf e => noteLock inf e.1) info))
  /-- `Tx.scanRange`, denied (F4): some returned key is
  exclusively held by another transaction; the partial result
  is discarded and the scanner aborts. -/
  | scanDenied {s : State} {tx : TxId} {info : TxInfo}
      {start end_ : Key}
      (hTx : s.txs tx = some info) (hPhase : info.phase = .Active)
      (hLock : ∃ e ∈ scanEntries s.content start end_,
        canAcquire s.locks tx e.1 .Shared = false) :
      Step s (.denied tx) (abortState s tx info)
  /-- `Tx.commit` (see `commitState`). -/
  | commit {s : State} {tx : TxId} {info : TxInfo}
      (hTx : s.txs tx = some info) (hPhase : info.phase = .Active) :
      Step s (.commit tx) (commitState s tx info)
  /-- `Tx.rollback`: the abort procedure. -/
  | rollback {s : State} {tx : TxId} {info : TxInfo}
      (hTx : s.txs tx = some info) (hPhase : info.phase = .Active) :
      Step s (.rollback tx) (abortState s tx info)
  /-- Forced abort (M3 / close / shutdown): the abort
  procedure, initiated by the Db rather than the transaction. -/
  | forceAbort {s : State} {tx : TxId} {info : TxInfo}
      (hTx : s.txs tx = some info) (hPhase : info.phase = .Active) :
      Step s (.forceAbort tx) (abortState s tx info)
  /-- Buffer-pool write-back + DB-file sync, abstracted: the
  current content becomes durable. (The WAL rule — a page is
  written only after the WAL is flushed through its page LSN —
  is what makes a content snapshot like this reachable only
  over logged writes; Stage 5 owes that argument. See
  `DurableStateOk`.) Round 7: that argument does NOT go
  through for this step as defined — the step has no
  WAL-durability side condition, so in the model the snapshot
  is reachable over unlogged writes too
  (`Proofs/TheoremBCounterexamples.lean`'s
  `durableStateOk_not_derivable`: begin / put / flushDb with
  no flushWal). The WAL rule is an implementation discipline;
  within the model its content is carried by `DurableStateOk`
  as a hypothesis, not derived. -/
  | flushDb {s : State} :
      Step s .flushDb { s with durableContent := s.content }
  /-- WAL flush/sync: the whole appended WAL becomes durable. -/
  | flushWal {s : State} :
      Step s .flushWal { s with durableWal := s.wal }
  /-- Checkpoint, under the shutdown conditions (see the label
  comment): appends the Checkpoint record — its
  `checkpointLsn` is, as in the code, the log end the DB file
  was just made durable through, which is the record's own
  LSN — and flushes the WAL. -/
  | checkpoint {s : State}
      (hNoActive : ∀ tx info, s.txs tx = some info →
        info.phase ≠ .Active)
      (hDurable : s.durableContent = s.content) :
      Step s .checkpoint
        { s with
          wal := s.wal ++ [checkpointRecord s]
          durableWal := s.wal ++ [checkpointRecord s] }

/-- A finite execution: a list of labels and the state it
reaches from `s₀`, step by step. Histories in Theorem A are
exactly these label lists. -/
inductive Execution : State → List Label → State → Prop where
  | nil {s : State} : Execution s [] s
  | cons {s s' s'' : State} {l : Label} {tr : List Label}
      (hStep : Step s l s') (hRest : Execution s' tr s'') :
      Execution s (l :: tr) s''

/-- The single platform assumption, stated once. `Realizable`
is the (uninterpreted) predicate "this label list is the
observable trace of a real concurrent execution of the
implementation". The assumption says every realizable trace is
a model execution: real executions interleave at the model's
atomic-step granularity (the critical sections inventoried in
the module header). It is a hypothesis of Theorem A, never an
axiom and never used by any definition above. -/
def PlatformMutexAtomicity (init : Content)
    (Realizable : List Label → Prop) : Prop :=
  ∀ tr, Realizable tr → ∃ s, Execution (initialState init) tr s

-- ------------------------------------------------------------------
-- Theorem A: the ANSI REPEATABLE READ statement.
--
-- The committed-prefix content a trace produces is defined
-- SPECULATIVELY here (a fold over labels, independent of the
-- model's tree content): each transaction's writes accumulate
-- as pending; a commit applies them, in order, to the
-- committed content; an abort (explicit, denied, or forced)
-- discards them. A read is then judged against the fold of
-- the trace PREFIX before it.
-- ------------------------------------------------------------------

/-- Speculative trace state for Theorem A: committed content
plus every live transaction's pending writes, in order. -/
structure SpecState where
  committed : Content
  pending : List (TxId × Key × Option Value)
  deriving Inhabited

/-- `tx`'s latest pending write of `k`, if any: `some ov`
means `tx` wrote `k` with after-image `ov`; `none` (the outer
option) means it has not written `k`. -/
def pendingLookup (ss : SpecState) (tx : TxId) (k : Key) :
    Option (Option Value) :=
  match (ss.pending.filter (fun e => e.1 == tx && e.2.1 == k)).getLast? with
  | some e => some e.2.2
  | none => none

/-- The value a read by `tx` of `k` must yield after trace
prefix-fold `ss`: the transaction's own latest write if it has
one, else the committed content. This is the "value produced
by the committed-prefix of the execution, or by the reader
itself" of the no-dirty-reads clause. -/
def readExpected (ss : SpecState) (tx : TxId) (k : Key) :
    Option Value :=
  match pendingLookup ss tx k with
  | some ov => ov
  | none => contentLookup ss.committed k

/-- One label's effect on the speculative state. Reads, denied
steps by OTHER causes, flushes and checkpoints do not move it;
`denied`/`forceAbort` end their transaction exactly like
`rollback` (the abort procedure discards its writes). -/
def specStep (ss : SpecState) (l : Label) : SpecState :=
  match l with
  | .put tx k v =>
      { ss with pending := ss.pending ++ [(tx, k, some v)] }
  | .delete tx k =>
      { ss with pending := ss.pending ++ [(tx, k, none)] }
  | .commit tx =>
      let mine := ss.pending.filter (fun e => e.1 == tx)
      { committed := mine.foldl
          (fun c e => contentApplyImage c e.2.1 e.2.2) ss.committed,
        pending := ss.pending.filter (fun e => !(e.1 == tx)) }
  | .rollback tx | .denied tx | .forceAbort tx =>
      { ss with pending := ss.pending.filter (fun e => !(e.1 == tx)) }
  | _ => ss

/-- The speculative state after a whole trace prefix. -/
def specEval (init : Content) (tr : List Label) : SpecState :=
  tr.foldl specStep { committed := init, pending := [] }

/-- No dirty reads (and no reads of aborted or never-committed
data): every `get` observation, and every entry of every
`scan` observation, equals what the committed-prefix fold
prescribes at that point — the reader's own latest write if it
has one, else the value produced by transactions that
committed earlier in the trace, or the initial content. -/
def NoDirtyReads (init : Content) (tr : List Label) : Prop :=
  (∀ pre tx k res post,
    tr = pre ++ .get tx k res :: post →
    res = readExpected (specEval init pre) tx k) ∧
  (∀ pre tx start end_ result post k v,
    tr = pre ++ .scan tx start end_ result :: post →
    (k, v) ∈ result →
    readExpected (specEval init pre) tx k = some v)

/-- No non-repeatable reads: if a transaction reads key `k`
twice — by `get` or by `scan`, in any combination — with no
intervening write of `k` BY ITSELF, both reads agree.
PHANTOMS ARE NOT EXCLUDED: a key that was not read before may
appear in a later scan (it was inserted and committed by
another transaction in between); this predicate says nothing
about such keys, only about keys actually read. -/
def NoNonRepeatableReads (tr : List Label) : Prop :=
  ∀ pre l₁ mid l₂ post tx k v₁ v₂,
    tr = pre ++ l₁ :: (mid ++ l₂ :: post) →
    l₁.reads tx k v₁ → l₂.reads tx k v₂ →
    (∀ l ∈ mid, ¬ l.writesOwn tx k) →
    v₁ = v₂

/-- Theorem A (statement only; Stage 6 proves it): under the
single platform assumption, every realizable trace of
arbitrary transactions (Begin always issued; Commit/Rollback
optional — a trace may simply stop with transactions active)
satisfies the ANSI REPEATABLE READ reading: no dirty reads and
no non-repeatable reads, with phantoms permitted (see the
module header for the executable phantom evidence and the
decision, pending Ryo's confirmation). -/
def TheoremA : Prop :=
  ∀ (init : Content) (Realizable : List Label → Prop),
    PlatformMutexAtomicity init Realizable →
    ∀ tr, Realizable tr →
      NoDirtyReads init tr ∧ NoNonRepeatableReads tr

-- ------------------------------------------------------------------
-- Theorem B: crash / recovery.
--
-- A crash is the trace simply stopping: the durable state at
-- that point is whatever the model's flush steps (plus
-- commit's WAL flush and the checkpoint step) have made
-- durable. Recovery is modelled after JomoDB/Recovery.lean
-- and JomoDB/Open.lean, over BYTES: the decodable valid prefix
-- of the durable WAL bytes is obtained by iterating the
-- implementation's own `decodeLogRecord`.
-- ------------------------------------------------------------------

/-- Decode the valid prefix of `bs`, with fuel: repeatedly
`decodeLogRecord` at the current offset, stopping at the first
record that does not decode (the torn/corrupt tail — risk (3)
in TODO-PROOF.md: theorems are relative to this prefix, and no
claim about CRC detection power is made). Fuel `bs.size + 1`
always suffices (each record is at least `logRecordMinSize`
bytes); Stage 5 owes that bound.
Round 7: DISCHARGED — `Proofs/DecodePrefix.lean`'s
`decodePrefixFuel_irrel` proves any two fuels above `bs.size`
yield the same prefix, so `bs.size + 1` suffices. -/
def decodePrefixFuel : Nat → ByteArray → List LogRecord
  | 0, _ => []
  | fuel + 1, bs =>
      match decodeLogRecord bs with
      | .error _ => []
      | .ok d =>
          d.record ::
            decodePrefixFuel fuel (bs.extract d.totalLength bs.size)

/-- The decodable valid prefix of a WAL byte string. -/
def decodeValidPrefix (bs : ByteArray) : List LogRecord :=
  decodePrefixFuel (bs.size + 1) bs

/-- A durable state at a crash: the DB file's logical content
and the WAL file's bytes. -/
structure DurableState where
  dbContent : Content
  walBytes : ByteArray
  deriving Inhabited

/-- The durable state a model state exposes to a crash. -/
def durableOf (s : State) : DurableState where
  dbContent := s.durableContent
  walBytes := walBytesOf s.durableWal

/-- Whether `tx` committed within record list `recs`. -/
def committedIn (recs : List LogRecord) (tx : TxId) : Bool :=
  recs.any (fun r => r.type == .Commit && r.txId == tx)

/-- Apply one record's after-image iff it is a committed
transaction's Update (recovery redo's rule). -/
def applyCommitted (recs : List LogRecord) (c : Content)
    (r : LogRecord) : Content :=
  if r.type == .Update && committedIn recs r.txId then
    contentApplyImage c r.key r.after
  else c

/-- The committed state of a record list over base content
`base`: apply, in log order, the after-images of exactly the
transactions that committed within the list. This is the
target of Theorem B. -/
def committedStateFrom (base : Content) (recs : List LogRecord) :
    Content :=
  recs.foldl (applyCommitted recs) base

/-- Record-index just past the last Checkpoint record in
`recs` — the D18 replay start (the Checkpoint record itself is
a no-op when stepped over, so starting AT it or just past it
is the same replay; `Recovery.analyzeWal` records the
checkpoint's own LSN and `redoPass` steps over the record).
0 when there is no Checkpoint. -/
def replayStart (recs : List LogRecord) : Nat :=
  (recs.zipIdx.foldl
    (fun acc p => if p.1.type == .Checkpoint then p.2 + 1 else acc) 0)

/-- Recovery, modelled on `Recovery.runRecovery`: take the
decodable valid prefix; redo committed after-images from the
D18 replay start (the last Checkpoint in the prefix, else 0)
over the durable DB content; then per-key undo of losers on
that segment — for each key written by a loser (a transaction
with Updates and no Commit in the WHOLE prefix, as
`analyzeWal` computes it) and by no committed transaction
within the segment, restore the before-image of the FIRST
update to that key within the segment. -/
def recover (d : DurableState) : Content :=
  let recs := decodeValidPrefix d.walBytes
  let seg := recs.drop (replayStart recs)
  let redone := seg.foldl (applyCommitted recs) d.dbContent
  let segCommittedKeys := seg.foldl
    (fun ks r =>
      if r.type == .Update && committedIn recs r.txId then
        r.key :: ks
      else ks) ([] : List Key)
  let loserFirstBefore := seg.foldl
    (fun acc r =>
      if r.type == .Update && !committedIn recs r.txId &&
          !(acc.any (fun e => e.1 == r.key)) then
        acc ++ [(r.key, r.before)]
      else acc) ([] : List (Key × Option Value))
  loserFirstBefore.foldl
    (fun c e =>
      if segCommittedKeys.contains e.1 then c
      else contentApplyImage c e.1 e.2)
    redone

/-- The D8(b) rebuild (`Recovery.replayCommitted` via
`DbInner.openExisting`'s fallback): replay committed records
from offset 0 into EMPTY content. No undo phase — losers are
never applied to the fresh content. -/
def recoverRebuild (d : DurableState) : Content :=
  committedStateFrom [] (decodeValidPrefix d.walBytes)

/-- Which durable contents Theorem B quantifies over.
HONESTY NOTE: this is the one place the model abstracts the
flush mechanics instead of deriving them. In the code, the DB
file at a crash holds, per key, either the initial value or a
before/after image of some logged update (pages are only ever
written with logged content, under the WAL rule), AND — the
checkpoint certificate — its content on keys the post-checkpoint
segment never wrote already equals the committed state of the
whole prefix (shutdown synced the DB file before appending
the Checkpoint, and later page writes only move keys towards
logged images). `DurableStateOk` takes exactly those two
facts as the definition of a reachable durable content.
Deriving them from the per-page flush/WAL-rule mechanics is
explicitly a Stage 5 obligation (see the closing section);
nothing in Stages 1–4 has proved them.
Round 7: the derivation was attempted and is FALSE for the
model as defined — `Step.flushDb` copies the volatile content
to the durable content with no WAL-durability side condition,
so `begin / put / flushDb` (no `flushWal`) reaches a durable
content that no durable record explains
(`Proofs/TheoremBCounterexamples.lean`'s
`durableStateOk_not_derivable`). `DurableStateOk` therefore
remains a hypothesis of the strongest true form of Theorem B
(`Proofs/RecoveryTheorem.lean`'s `theoremB_strongest_true`).
The gap is in the model's flush steps, not in the
implementation, whose flush discipline is the WAL rule
audited in Stages 2 and 4. -/
def DurableStateOk (init : Content) (recs : List LogRecord)
    (c : Content) : Prop :=
  (∀ k, (∀ r ∈ recs.drop (replayStart recs),
      ¬ (r.type = .Update ∧ r.key = k)) →
    contentLookup c k =
      contentLookup (committedStateFrom init recs) k) ∧
  (∀ k, contentLookup c k = contentLookup init k ∨
    ∃ r ∈ recs, r.type = .Update ∧ r.key = k ∧
      (contentLookup c k = r.after ∨
       contentLookup c k = r.before))

/-- Theorem B (statement only; proved in Stage 5 / Round 7 as
`Proofs/RecoveryTheorem.lean`'s `theoremB_strongest_true`,
which establishes exactly this proposition): for every model
execution and every crash point (the trace stops; the durable
state is the one the execution's flush discipline had
reached), recovery from the durable state — by the normal
path AND by the D8(b) rebuild — yields the committed state of
the decodable valid prefix of the durable WAL: the state
produced by applying, in order, the transactions that
committed within the prefix, from the initial content. The
normal path is identified with that state per key (lookup
level), and the rebuild replays from empty content, exactly
as the implementation's D8(b) path does. That is, recovery
reaches exactly the point up to which the log remained
intact — replaying from the last Checkpoint when one is
present (D18) reaches the same state as replaying from 0,
because the durable content is checkpoint-certified on the
keys the segment does not write (`DurableStateOk`).

Round 7 falsification and the 2026-12-01 adoption: the
original Round 2 form of this statement is FALSE, refuted in
`Proofs/TheoremBCounterexamples.lean` — the rebuild conjunct
quantified over arbitrary `init` although the rebuild
replays from empty content (`theoremB_false`), and the
recover conjunct's list equality failed even for
`init = []`, because `Content` order is not canonical
(`recover_order_counterexample` there and
`recover_order_counterexample_init_nil` in
`Proofs/TheoremBCounterexamplesPure.lean`). On 2026-12-01
Ryo adopted the corrected form (option 3): lookup-level
recover equality and `committedStateFrom []` as the rebuild
target, which match the implementation's semantics exactly,
while `DurableStateOk` and `WellFormed` remain hypotheses
whose implementation-side derivations are Stage 6
obligations — deriving `DurableStateOk` for the
implementation's real crash states via the WAL rule (the
model's `Step.flushDb` is unchanged and still
over-approximates that discipline; see the note at
`DurableStateOk`), and deriving `WellFormed` for real
executions' durable WALs from `Tx.appendRecord`'s
validation. The no-wrap trace bound is the UInt64-wrap side
condition first recorded in Round 3. -/
def TheoremB : Prop :=
  ∀ (init : Content) (tr : List Label) (s : State),
    Execution (initialState init) tr s →
    tr.length + 1 < 18446744073709551616 →
    (∀ r ∈ s.durableWal, WellFormed r) →
    let d := durableOf s
    let recs := decodeValidPrefix d.walBytes
    DurableStateOk init recs d.dbContent →
    (∀ k, contentLookup (recover d) k =
      contentLookup (committedStateFrom init recs) k) ∧
    recoverRebuild d = committedStateFrom [] recs

/-!
## Relation to the code / what Stages 5–6 still owe

Per-operation correspondence (model step ↔ implementation
path), for the Stage 4 audit to check line by line:

* `Step.begin` ↔ `Db.begin` (Tx.lean): id from
  `DbInner.allocateTxId`, fresh `TxState` with phase Active.
* `Step.getOk` / `getDenied` ↔ `Tx.get`: `checkUsable`, then
  `Tx.acquireLock … .Shared` (`LockManager.tryAcquire` under
  the stripe mutex); denial runs `Tx.abortTransaction` and
  returns `Error.TxAborted`; success reads via `Tree.get`.
  `NotFound` is the `get … none` label, transaction continues.
* `Step.putOk` / `putDenied` ↔ `Tx.put`: exclusive lock,
  before-image via `Tree.lookup`, `Tx.appendRecord` (the
  Update record, prev-LSN chained) BEFORE `Tree.put`
  (write-ahead), write-set push between append and apply.
  M3 tree errors after the append are the `forceAbort` step.
* `Step.deleteOk` / `deleteMissing` / `deleteDenied` ↔
  `Tx.delete_`: as `put`, with `after := none`;
  `deleteMissing` is the `Error.NotFound` path (lock taken,
  nothing logged, transaction continues).
* `Step.scanOk` / `scanDenied` ↔ `Tx.scanRange` with
  `Tree.scanRangeVisit`: a shared lock is attempted per
  returned key at copy-out (F4); the first denial discards the
  partial result and aborts the scanner. Keys not returned —
  including keys that do not exist yet — are never locked:
  the phantom boundary.
* `Step.commit` ↔ `Tx.commit`: Commit record appended and
  `LogManager.flushUpTo` past its end (the durability point)
  before `releaseLocks`; a read-only commit appends nothing.
  Commit append/flush FAILURE in the code aborts WITHOUT
  runtime rollback (the outcome is decided by the WAL at the
  next recovery); the model has no I/O-failure steps — that
  path is represented only through Theorem B's quantification
  over whatever prefix actually became durable, and the gap
  is recorded here rather than modelled.
* `Step.rollback` / `forceAbort` ↔ `Tx.rollback` /
  `Tx.abortTransaction` as used by close and shutdown
  (`forceRollbackAll`, `DbInner.shutdown` step 1b).
* `Step.flushDb` / `flushWal` ↔ `BufferPool.flushAll` +
  `DiskManager.syncDb` / `LogManager.flushUpTo` + WAL sync,
  abstracted to whole-content / whole-WAL granularity.
* `Step.checkpoint` ↔ `DbInner.shutdown` step 3: Checkpoint
  appended only after every active transaction was aborted
  and the DB file synced; `checkpointLsn` = the record's own
  LSN = the log end the file was made durable through.
* `recover` ↔ `Recovery.runRecovery` (analysis by
  `Recovery.analyzeWal` = `decodeValidPrefix` here; redo by
  `Recovery.redoPass` from `analysis.lastCheckpointLsn`;
  per-key undo from the collected `RedoFacts`).
  `recoverRebuild` ↔ `Recovery.replayCommitted` in the D8(b)
  fallback of `DbInner.openExisting`.

REMAINING OBLIGATION (not discharged here, not claimed):
Stages 5–6 owe the refinement/abstraction argument that real
`Db`/`Tx` executions of the Lean implementation follow this
model — that every interleaving of the implementation's
critical sections (under `PlatformMutexAtomicity`) is an
`Execution` here with the same observations, and that the
implementation's file contents at a crash form a
`DurableState` satisfying `DurableStateOk` for the prefix
`decodeValidPrefix` extracts (including: the model's
whole-content flush steps over-approximate the code's per-page
write-back soundly, via the WAL rule and page LSNs).
Round 7 sharpened the model side of this: within the model,
`DurableStateOk` is NOT derivable from executions (the
`flushDb` step over-approximates; see the note at
`DurableStateOk`), so the refinement must show the
implementation's crash states satisfy it — it cannot be
obtained from the model alone. Until
that argument exists, Theorems A and B are theorems ABOUT
THIS MODEL, and their transfer to the implementation is the
open Stage 5/6 work — exactly as TODO-PROOF.md Stage 0's last
checkbox records.
-/

end JomoDB.Proofs.Model

import JomoDB
import Proofs.LockFacts

namespace JomoDB.Proofs

/-!
Stage 4 — Tx discipline audit (TODO-PROOF.md, Stage 4).

WHAT IS PROVED HERE, AND AT WHAT LEVEL. The transaction-layer
enforcement in the code is procedural `IO` (`JomoDB/Tx.lean`: lock
acquisition under `LockManager.tryAcquire`, `Tree.get/put/erase`,
`LogManager.append/flushUpTo` over `IO.Ref`s). Lean core gives no
way to reason about the execution of that `IO` code directly. What
is proved here is the pure per-transaction lifecycle content of
those paths, extracted at exactly the level the code supports: an
in-file abstraction (`TxLocal`: phase, held locks, write set, WAL
records appended by this transaction, read observations;
`TStep`: one step per public code path with the code's
preconditions and exact event order) with a line-by-line
correspondence argument in the CODE MAP below. The transfer to
real executions — that every `IO` interleaving realizes a `TStep`
trace — is the Stage 5/6 refinement obligation (same status as
`Proofs/Model.lean`'s `PlatformMutexAtomicity` antecedent and the
`Proofs/LockFacts.lean` / `Proofs/LsnWal.lean` Sections 4–5
abstractions); nothing here discharges it.

Items proved (TODO-PROOF.md Stage 4's six boxes):
1. `read_lock_precedes`: every tree READ (`Ev.TreeRead`) is
   preceded by a granted lock request for the same key, and the
   lock is held at tx end unless released at end. CLARIFICATION
   recorded per the falsification protocol (not a violation): the
   before-image reads of `put`/`delete_` (Tx.lean lines 232, 307)
   run under the EXCLUSIVE lock, while `get` (line 283) and the
   `scanRange` copy-out (line 362) run under SHARED. The proved
   form is therefore existential over the mode (the strongest
   true restatement); the per-path mode is pinned by each
   constructor's `Ev.LockReq`.
2. `writeahead_ordered`: every tree WRITE (`Ev.TreeWrite`) is
   preceded by the granted EXCLUSIVE lock request, the WAL
   `Update` append precedes the tree apply, and the write-set
   push sits between append and apply.
3. `discard_means_abort`: a step carrying `Ev.DiscardPartial`
   (the scan-denial / scan-error paths) ends `Aborted` with
   reads unchanged (the partial result is discarded), locks
   empty, and `Ev.ReleaseAll` present.
4. `commitRW_orders` (+ `commitRO_effect`, `abort_undo_then_release`,
   `rollback_effect`): the read-write commit appends COMMIT,
   flushes past its end, and only then releases (`Precedes`
   facts); the read-only commit appends nothing; every abort
   path (explicit, M3 forced, NoWait-denial, close/shutdown
   force-rollback) undoes per key from the write set (coverage
   `abort_undo_covers`, reverse order `undo_first_is_last`)
   and releases last.
5. `locks_held_to_end` (+ `no_release_no_loss`): a lock held by
   the transaction survives every step unless the step releases
   (`Ev.ReleaseAll`), i.e. no step removes a lock except the
   commit/abort release. Bridge `release_is_txend` ties our
   release to `LStep.txEnd`, so `step_removal_txend`
   (every holder-removing step is `.TxEnd`) applies to the same
   releases.
6. `leafReject_audit` (+ `leafReject_effect`): the `put`
   leaf-limit rejection path leaves the transaction Active,
   holding X, with WAL and write set unchanged.

CODE MAP for the correspondence arguments (`JomoDB/Tx.lean`).

* `checkUsable` (lines 74–82): closed/closing `DbClosed`, `TxNotActive`,
  sticky-error poisoning. Modelled as the `dbUsable` gate (every
  constructor but `forceAbort` needs `dbUsable = true`; `blocked`
  needs `false` and changes nothing) plus the `phase = .Active`
  premise (`usable_gates`, `check_first`). The three Db-level
  conditions are folded into the one flag (gap (b)).
* `acquireLock` (lines 87–95): `LockManager.tryAcquire` under the
  stripe mutex; on denial `false` with no state change; on grant
  the key is pushed to `lockKeys` on first acquisition only.
  Modelled as `Ev.LockReq key mode granted` + `acquireLocks`
  (push-on-first-absence; denial constructors leave locks
  untouched). Grant/deny/conflict semantics are LockFacts'
  (`tryAcquire_*`); this file models the per-tx footprint only.
* `releaseLocks` (lines 97–102): `releaseAll` over `lockKeys`,
  then clear. Modelled as `Ev.ReleaseAll` + `locks := []`
  (per-tx footprint; the global per-key erasure is
  `releaseKeys`, see the bridge theorem).
* `appendRecord` (lines 108–120): chaining `prevLsn`, LSN/size
  bookkeeping. Modelled as `Ev.WalAppend` + `wal ++ [rec]`
  (gap (c): no LSN/prevLsn/size/stamp values).
* `undoStep` (lines 137–155) + `abortTransaction` (lines
  166–205): Abort record iff the write set is non-empty
  (`abortWal`), undo of the write set in reverse order
  (`undoEvs`, newest first), locks released last, phase Aborted
  (`abortOf`/`abortEvs`). Gaps (d): the BufferFull retry with
  deadline/backoff, the abort-stamp fallback, the Abort
  minimum size, and first-error collection — the model always
  succeeds.
* `put` (lines 213–265): `putOk` (lock 228, lookup 232, record
  247–249, append 250, push 255–258, apply 261), `putDenied`
  (228–230), `putInvalid` (validate 221, absolute max 224–225),
  `putLookupAbort` (232–235), `putAppendAbort` (250–253),
  `putM3` (261–264, tree error after append), `putLeafReject`
  (242–245, limit check after lock + before-image read, tx stays
  Active holding X with nothing logged).
* `get` (lines 270–289): `getOk` (Shared lock 279, tree read
  283; `NotFound` continues with the lock held), `getDenied`
  (279–281), `getInvalid` (276), `getReadAbort` (non-NotFound
  error aborts, 285–288).
* `delete_` (lines 294–335): `deleteOk`, `deleteMissing`
  (312–317: lock taken, lookup done, nothing logged, continues),
  `deleteDenied`, `deleteInvalid`, `deleteLookupAbort`,
  `deleteAppendAbort`, `deleteM3` — mirroring `put` with
  `after := none`.
* `scanRange` (lines 343–376): `scanOk` (per returned key at
  copy-out: Shared lock + read, F4 — `scanOkEvs`/`scanAcq`
  mention ONLY the returned keys `ks`; `scan_reads_locked`),
  `scanDenied` (362–367 denial, 373–375 abort + partial discard),
  `scanTreeAbort` (369–371 visit error), `scanInvalid`
  (validation 350–354), `scanEmpty` (356–357 empty range,
  same discipline footprint: nothing locked, nothing logged).
* `commit` (lines 383–409): `commitRW` (write set non-empty
  gate 390; append 393, flush past end 399, release 407,
  Committed 408), `commitRO` (405–407: nothing appended).
  Gap (e), NOT MODELLED: append/flush FAILURE (394–397,
  400–403) aborts WITHOUT runtime rollback — the outcome is
  decided by the WAL at the next recovery (cf. Model.lean
  lines 873–878). There is deliberately no constructor for it.
* `rollback` (lines 413–417): `checkUsable` then the abort
  procedure (`rollback`).
* `forceRollbackAll` (lines 429–433, used by close/shutdown):
  `forceAbort` (no `checkUsable` — the close path aborts Active
  transactions directly; gap (f) for the surrounding
  flush/sync/checkpoint protocol).

CORRESPONDENCE AND KNOWN GAPS (all in the abstraction, none hidden).

* (a) Mutexes and `IO`: the model has no mutexes, no `IO.Ref`,
  and no scheduler. Atomicity of each critical section is the
  Stage 0 platform assumption, not proved here.
* (b) `checkUsable`'s three Db conditions (closed/closing/sticky
  error) are folded into the single `dbUsable` flag; the
  validation bounds (`validateKeyArg`, `absoluteMaxValueSize`,
  the page/slot/overhead arithmetic of the leaf limit and
  `highKeyLength`) are abstracted as the `ValidationReject`
  premise/limit hypothesis — the exact arithmetic is not
  re-proved.
* (c) No LSN/prevLsn/record-size/stamp values: `appendRecord`'s
  chaining, the abort-stamp fallback, and the Abort minimum
  size are ordering-only here (`Ev.WalAppend` positions).
* (d) The abort always succeeds: `undoStep`'s BufferFull retry
  (deadline/backoff), first-error collection, and best-effort
  semantics are not modelled.
* (e) Commit append/flush FAILURE is not modelled (see above):
  the code aborts without runtime rollback and the outcome is
  decided by the WAL at recovery. No `TStep` constructor takes
  this path; the gap is recorded here and in Model.lean.
* (f) `DbInner.close`/`shutdown` beyond force-rollback
  (flushAll/syncDb/WAL flush/checkpoint/active-count check) and
  the dropped-`Tx` destructor timing (P3) are not modelled;
  the abort itself is `forceAbort`.
* (g) Tree/WAL `IO` effects, `scanRangeVisit` callback order,
  and cross-transaction interleaving are abstracted as ordered
  events; `ks` is visit order. The IO transfer is the Stage 5/6
  refinement obligation.
* (h) `lockKeys` first-acquisition-only push (line 93–94) IS
  modelled (`acquireLocks` pushes only on absence); the per-tx
  MODE additionally tracks the manager's holder mode
  (`acqMode`: re-request in `Exclusive` upgrades, in `Shared`
  keeps — exactly `grantHolders`' held-by-self branch), since
  `lockKeys` itself records keys only. The per-tx `locks := []`
  IS the footprint of the `releaseAll` loop over exactly those
  keys (global side: `releaseKeys`).

FALSIFICATION/CLARIFICATION NOTE (per TODO-PROOF.md protocol).
Item (1) as stated ("shared lock before the tree read") needs
the mode qualification for writes: `put`/`delete_` read their
before-image under the EXCLUSIVE lock (lines 228, 304), not a
shared lock — an exclusive holder trivially excludes other
writers, so the intent holds, but the proved statement is the
existential-over-mode form `read_lock_precedes` (the strongest
true restatement), with each path's exact mode pinned by its
constructor. No headline claim was falsified.

TOOLING NOTE: this file uses only `omega` and `decide` beyond
core tactics (`rw`, `simp only`, `by_cases`, `induction`,
`exact`), per the environment notes — no `norm_num`, no
`nth_rewrite`, no `conv_lhs`; `ite_eq_left`/`ite_eq_right`
(not the deprecated `if_pos`/`if_neg`); no `by_contra`.
-/

-- ------------------------------------------------------------------
-- Section 0: the per-transaction abstraction.
-- ------------------------------------------------------------------

/-- WAL records appended BY this transaction, in order. Only the
record kind and the key images the discipline reasons about are
kept (gap (c): no LSN/prevLsn/size/stamp values). -/
inductive WalRec where
  | Update (key : ByteArray) (before after : Option ByteArray)
  | Commit
  | Abort

/-- Per-transaction local state: the phase (Tx.lean's `TxState.phase`),
the locks held (key → mode, mirroring `TxState.lockKeys` with the
mode each key was granted), the write set (key → before-image, in
operation order, mirroring `TxState.writeSet`), the WAL records
appended by this transaction (ordered), the read observations, and
the `dbUsable` gate for `checkUsable` (Tx.lean lines 74–82:
closed/closing/poisoned Db answers before anything is touched). -/
structure TxLocal where
  dbUsable : Bool
  phase : TxPhase
  locks : List (ByteArray × LockMode)
  writeSet : List (ByteArray × Option ByteArray)
  wal : List WalRec
  reads : List (ByteArray × Option ByteArray)

/-- Ordered step labels: `checkUsable` first (Tx.lean lines 74–82),
then the lock outcome gating everything after it, then the
path's WAL/tree/write-set effects. `ForceAbort` heads the
close/shutdown force-rollback path, which does not go through
`checkUsable` (Tx.lean lines 429–433). -/
inductive Ev where
  | CheckUsable
  | ForceAbort
  | LockReq (key : ByteArray) (mode : LockMode) (granted : Bool)
  | TreeRead (key : ByteArray)
  | TreeWrite (key : ByteArray)
  | TreeFail (key : ByteArray)
  | WalAppend (r : WalRec)
  | WalFail
  | WriteSetPush (key : ByteArray) (before : Option ByteArray)
  | UndoOne (key : ByteArray)
  | FlushPastEnd
  | ReleaseAll
  | ToCommitted
  | ToAborted
  | DiscardPartial
  | ValidationReject

-- ------------------------------------------------------------------
-- Section 1: lock-set helpers (`acquireLock`, Tx.lean lines 87–95).
-- ------------------------------------------------------------------

/-- The transaction already holds a lock on `k` (any mode). -/
def hasKey (ls : List (ByteArray × LockMode)) (k : ByteArray) : Bool :=
  ls.any fun p => decide (p.1 = k)

theorem hasKey_mem {ls : List (ByteArray × LockMode)} {k : ByteArray}
    (h : hasKey ls k = true) : ∃ m, (k, m) ∈ ls := by
  unfold hasKey at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hmem, hd⟩ := h
  have heq : p.1 = k := of_decide_eq_true hd
  obtain ⟨a, b⟩ := p
  have heq2 : a = k := heq
  subst heq2
  exact ⟨b, hmem⟩

/-- Lock-mode combine on re-acquisition: a re-request in `Exclusive`
upgrades the held mode to `Exclusive`; a re-request in `Shared` keeps
the held mode. This is exactly `LockManager.tryAcquire`'s grant
(`LockFacts.grantHolders`' held-by-self branch: upgrade to `Exclusive`
on an `Exclusive` re-request, unchanged otherwise). Note the per-tx
`lockKeys` (Tx.lean line 47) records keys only, not modes; the mode
tracked here is the manager's holder mode for this transaction
(gap (h)). -/
def acqMode (old new : LockMode) : LockMode :=
  if new = .Exclusive then .Exclusive else old

theorem acqMode_exclusive (old : LockMode) :
    acqMode old .Exclusive = .Exclusive := by
  unfold acqMode
  simp

/-- `acquireLock`'s grant footprint (lines 92–95): push the key on
first acquisition only; on re-acquisition combine modes as above. -/
def acquireLocks (ls : List (ByteArray × LockMode)) (k : ByteArray)
    (m : LockMode) : List (ByteArray × LockMode) :=
  if hasKey ls k then
    ls.map (fun p => if p.1 = k then (p.1, acqMode p.2 m) else p)
  else ls ++ [(k, m)]

theorem acquired_mem {ls : List (ByteArray × LockMode)} {k : ByteArray}
    {m : LockMode} : ∃ m', (k, m') ∈ acquireLocks ls k m := by
  unfold acquireLocks
  by_cases h : hasKey ls k = true
  · rw [ite_eq_left h]
    obtain ⟨m₀, hm₀⟩ := hasKey_mem h
    exact ⟨acqMode m₀ m, List.mem_map.mpr ⟨(k, m₀), hm₀, by simp⟩⟩
  · rw [ite_eq_right h]
    exact ⟨m, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))⟩

/-- A fresh-or-upgraded `Exclusive` acquisition always holds
`Exclusive` afterwards (the `put`/`delete_` lock footprint). -/
theorem acquired_mem_exclusive {ls : List (ByteArray × LockMode)}
    {k : ByteArray} : (k, .Exclusive) ∈ acquireLocks ls k .Exclusive := by
  unfold acquireLocks
  by_cases h : hasKey ls k = true
  · rw [ite_eq_left h]
    obtain ⟨m₀, hm₀⟩ := hasKey_mem h
    have happ : (fun p : ByteArray × LockMode =>
          if p.1 = k then (p.1, acqMode p.2 .Exclusive) else p) (k, m₀)
        = (k, .Exclusive) := by simp [acqMode]
    exact List.mem_map.mpr ⟨(k, m₀), hm₀, happ⟩
  · rw [ite_eq_right h]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))

/-- Acquire never drops anyone (LockFacts' `acquire_preserves_presence`
at the per-tx level; re-acquisition only upgrades the mode). -/
theorem mem_acquireLocks_all {ls : List (ByteArray × LockMode)}
    {k : ByteArray} {m : LockMode} {k' : ByteArray} {m' : LockMode}
    (h : (k, m) ∈ ls) : ∃ m₂, (k, m₂) ∈ acquireLocks ls k' m' := by
  unfold acquireLocks
  by_cases hkk : hasKey ls k' = true
  · rw [ite_eq_left hkk]
    by_cases heq : k = k'
    · subst heq
      exact ⟨acqMode m m',
        List.mem_map.mpr ⟨(k, m), h, by simp⟩⟩
    · exact ⟨m, List.mem_map.mpr ⟨(k, m), h, by simp [heq]⟩⟩
  · rw [ite_eq_right hkk]
    exact ⟨m, List.mem_append.mpr (Or.inl h)⟩

/-- The state after a granted acquisition. -/
def afterAcq (s : TxLocal) (k : ByteArray) (m : LockMode) : TxLocal :=
  { s with locks := acquireLocks s.locks k m }

/-- The state after pushing the write-set entry (Tx.lean lines
255–258, 327–330: between append and apply). -/
def afterPush (s : TxLocal) (k : ByteArray) (b : Option ByteArray) : TxLocal :=
  { s with writeSet := s.writeSet ++ [(k, b)] }

/-- The state after appending a WAL record. -/
def afterAppend (s : TxLocal) (r : WalRec) : TxLocal :=
  { s with wal := s.wal ++ [r] }

/-- `put`'s mid-operation state: lock acquired, Update appended,
write-set pushed (the M3 point: the tree apply has not run yet). -/
def putMid (s : TxLocal) (k val : ByteArray) (before : Option ByteArray) : TxLocal :=
  afterPush (afterAppend (afterAcq s k .Exclusive)
    (.Update k before (some val))) k before

/-- `delete_`'s mid-operation state (`after := none`). -/
def delMid (s : TxLocal) (k : ByteArray) (before : Option ByteArray) : TxLocal :=
  afterPush (afterAppend (afterAcq s k .Exclusive) (.Update k before none)) k before

theorem mem_putMid (s : TxLocal) (k val : ByteArray) (before : Option ByteArray) :
    (k, before) ∈ (putMid s k val before).writeSet :=
  show (k, before) ∈ s.writeSet ++ [(k, before)] from
    List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))

theorem mem_delMid (s : TxLocal) (k : ByteArray) (before : Option ByteArray) :
    (k, before) ∈ (delMid s k before).writeSet :=
  show (k, before) ∈ s.writeSet ++ [(k, before)] from
    List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))

/-- Membership in a mid-operation write set from the pre-state
write set (the M3 point pushes one entry). -/
theorem mem_putMid_writeSet {s : TxLocal} {k val : ByteArray}
    {before : Option ByteArray} {e : ByteArray × Option ByteArray}
    (h : e ∈ s.writeSet) : e ∈ (putMid s k val before).writeSet :=
  show e ∈ s.writeSet ++ [(k, before)] from List.mem_append.mpr (Or.inl h)

theorem mem_delMid_writeSet {s : TxLocal} {k : ByteArray}
    {before : Option ByteArray} {e : ByteArray × Option ByteArray}
    (h : e ∈ s.writeSet) : e ∈ (delMid s k before).writeSet :=
  show e ∈ s.writeSet ++ [(k, before)] from List.mem_append.mpr (Or.inl h)

-- ------------------------------------------------------------------
-- Section 2: the abort procedure (Tx.lean lines 166–205).
-- ------------------------------------------------------------------

/-- Undo events for a write set, newest entry first (the reverse
undo of lines 193–199: recursion on the tail emits the head's
undo last). -/
def undoEvs : List (ByteArray × Option ByteArray) → List Ev
  | [] => []
  | e :: es => undoEvs es ++ [Ev.UndoOne e.1]

/-- The Abort record: appended iff the transaction wrote anything
(lines 179–187). -/
def abortWal (ws : List (ByteArray × Option ByteArray)) : List Ev :=
  match ws with
  | [] => []
  | _ :: _ => [Ev.WalAppend .Abort]

/-- Abort event order (lines 179–202): the Abort record (if any),
then per-key undo newest-first, then release, then the phase. -/
def abortEvs (s : TxLocal) : List Ev :=
  abortWal s.writeSet ++ undoEvs s.writeSet ++ [Ev.ReleaseAll, Ev.ToAborted]

/-- The Abort record appended to the transaction's WAL by the abort. -/
def abortWalRecs (ws : List (ByteArray × Option ByteArray)) : List WalRec :=
  match ws with
  | [] => []
  | _ :: _ => [.Abort]

/-- The abort's state effect: locks released, phase Aborted, Abort
record (if any) appended; the write set is kept (recovery reads
the WAL, 06 section 4). -/
def abortOf (s : TxLocal) : TxLocal :=
  { s with phase := .Aborted, locks := [], wal := s.wal ++ abortWalRecs s.writeSet }

theorem release_mem_abortEvs (s : TxLocal) : Ev.ReleaseAll ∈ abortEvs s := by
  unfold abortEvs
  exact List.mem_append.mpr (Or.inr (by simp))

theorem undo_mem_undoEvs {ws : List (ByteArray × Option ByteArray)}
    {e : ByteArray × Option ByteArray} (h : e ∈ ws) :
    Ev.UndoOne e.1 ∈ undoEvs ws := by
  induction ws with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [undoEvs, List.mem_append]
    rw [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact Or.inr (List.mem_singleton.mpr rfl)
    · exact Or.inl (ih hmem)

/-- Every write-set entry is undone by the abort. -/
theorem abort_undo_covers {s : TxLocal} {e : ByteArray × Option ByteArray}
    (h : e ∈ s.writeSet) : Ev.UndoOne e.1 ∈ abortEvs s := by
  unfold abortEvs
  exact List.mem_append.mpr
    (Or.inl (List.mem_append.mpr (Or.inr (undo_mem_undoEvs h))))

/-- The undo is newest-first: unfolding one more tail entry puts
its undo event at the head. -/
theorem undoEvs_append_single (ws : List (ByteArray × Option ByteArray))
    (e : ByteArray × Option ByteArray) :
    undoEvs (ws ++ [e]) = Ev.UndoOne e.1 :: undoEvs ws := by
  induction ws with
  | nil => rfl
  | cons hd tl ih =>
    calc undoEvs ((hd :: tl) ++ [e])
        = undoEvs (tl ++ [e]) ++ [Ev.UndoOne hd.1] := rfl
      _ = (Ev.UndoOne e.1 :: undoEvs tl) ++ [Ev.UndoOne hd.1] := by rw [ih]
      _ = Ev.UndoOne e.1 :: undoEvs (hd :: tl) := rfl

/-- Headline: the first undo event is the last-pushed entry's —
the write set is undone in reverse (lines 193–199). -/
theorem undo_first_is_last (ws : List (ByteArray × Option ByteArray))
    (e : ByteArray × Option ByteArray) :
    ∃ rest, undoEvs (ws ++ [e]) = Ev.UndoOne e.1 :: rest :=
  ⟨_, undoEvs_append_single ws e⟩

-- Absence lemmas: abort events are never tree reads/writes, never
-- a COMMIT, never a validation rejection, never a partial discard.
theorem treeRead_notin_abortWal (ws : List (ByteArray × Option ByteArray))
    (k : ByteArray) : Ev.TreeRead k ∉ abortWal ws := by
  unfold abortWal
  cases ws with
  | nil => simp
  | cons hd tl => simp

theorem treeRead_notin_undoEvs (ws : List (ByteArray × Option ByteArray))
    (k : ByteArray) : Ev.TreeRead k ∉ undoEvs ws := by
  induction ws with
  | nil =>
    simp only [undoEvs]
    simp
  | cons hd tl ih =>
    simp only [undoEvs]
    intro hcon
    rw [List.mem_append] at hcon
    rcases hcon with hleft | hright
    · exact ih hleft
    · simp at hright

theorem treeRead_notin_abortEvs (s : TxLocal) (k : ByteArray) :
    Ev.TreeRead k ∉ abortEvs s := by
  unfold abortEvs
  intro hcon
  rw [List.mem_append] at hcon
  rcases hcon with hleft | htail
  · rw [List.mem_append] at hleft
    rcases hleft with hA | hB
    · exact treeRead_notin_abortWal _ _ hA
    · exact treeRead_notin_undoEvs _ _ hB
  · simp at htail

theorem treeWrite_notin_abortWal (ws : List (ByteArray × Option ByteArray))
    (k : ByteArray) : Ev.TreeWrite k ∉ abortWal ws := by
  unfold abortWal
  cases ws with
  | nil => simp
  | cons hd tl => simp

theorem treeWrite_notin_undoEvs (ws : List (ByteArray × Option ByteArray))
    (k : ByteArray) : Ev.TreeWrite k ∉ undoEvs ws := by
  induction ws with
  | nil =>
    simp only [undoEvs]
    simp
  | cons hd tl ih =>
    simp only [undoEvs]
    intro hcon
    rw [List.mem_append] at hcon
    rcases hcon with hleft | hright
    · exact ih hleft
    · simp at hright

theorem treeWrite_notin_abortEvs (s : TxLocal) (k : ByteArray) :
    Ev.TreeWrite k ∉ abortEvs s := by
  unfold abortEvs
  intro hcon
  rw [List.mem_append] at hcon
  rcases hcon with hleft | htail
  · rw [List.mem_append] at hleft
    rcases hleft with hA | hB
    · exact treeWrite_notin_abortWal _ _ hA
    · exact treeWrite_notin_undoEvs _ _ hB
  · simp at htail

theorem discard_notin_abortWal (ws : List (ByteArray × Option ByteArray)) :
    Ev.DiscardPartial ∉ abortWal ws := by
  unfold abortWal
  cases ws with
  | nil => simp
  | cons hd tl => simp

theorem discard_notin_undoEvs (ws : List (ByteArray × Option ByteArray)) :
    Ev.DiscardPartial ∉ undoEvs ws := by
  induction ws with
  | nil =>
    simp only [undoEvs]
    simp
  | cons hd tl ih =>
    simp only [undoEvs]
    intro hcon
    rw [List.mem_append] at hcon
    rcases hcon with hleft | hright
    · exact ih hleft
    · simp at hright

theorem discard_notin_abortEvs (s : TxLocal) :
    Ev.DiscardPartial ∉ abortEvs s := by
  unfold abortEvs
  intro hcon
  rw [List.mem_append] at hcon
  rcases hcon with hleft | htail
  · rw [List.mem_append] at hleft
    rcases hleft with hA | hB
    · exact discard_notin_abortWal _ hA
    · exact discard_notin_undoEvs _ hB
  · simp at htail

theorem validation_notin_abortWal (ws : List (ByteArray × Option ByteArray)) :
    Ev.ValidationReject ∉ abortWal ws := by
  unfold abortWal
  cases ws with
  | nil => simp
  | cons hd tl => simp

theorem validation_notin_undoEvs (ws : List (ByteArray × Option ByteArray)) :
    Ev.ValidationReject ∉ undoEvs ws := by
  induction ws with
  | nil =>
    simp only [undoEvs]
    simp
  | cons hd tl ih =>
    simp only [undoEvs]
    intro hcon
    rw [List.mem_append] at hcon
    rcases hcon with hleft | hright
    · exact ih hleft
    · simp at hright

theorem validation_notin_abortEvs (s : TxLocal) :
    Ev.ValidationReject ∉ abortEvs s := by
  unfold abortEvs
  intro hcon
  rw [List.mem_append] at hcon
  rcases hcon with hleft | htail
  · rw [List.mem_append] at hleft
    rcases hleft with hA | hB
    · exact validation_notin_abortWal _ hA
    · exact validation_notin_undoEvs _ hB
  · simp at htail

theorem walCommit_notin_abortWal (ws : List (ByteArray × Option ByteArray)) :
    Ev.WalAppend .Commit ∉ abortWal ws := by
  unfold abortWal
  cases ws with
  | nil => simp
  | cons hd tl => simp

theorem walCommit_notin_undoEvs (ws : List (ByteArray × Option ByteArray)) :
    Ev.WalAppend .Commit ∉ undoEvs ws := by
  induction ws with
  | nil =>
    simp only [undoEvs]
    simp
  | cons hd tl ih =>
    simp only [undoEvs]
    intro hcon
    rw [List.mem_append] at hcon
    rcases hcon with hleft | hright
    · exact ih hleft
    · simp at hright

theorem walCommit_notin_abortEvs (s : TxLocal) :
    Ev.WalAppend .Commit ∉ abortEvs s := by
  unfold abortEvs
  intro hcon
  rw [List.mem_append] at hcon
  rcases hcon with hleft | htail
  · rw [List.mem_append] at hleft
    rcases hleft with hA | hB
    · exact walCommit_notin_abortWal _ hA
    · exact walCommit_notin_undoEvs _ hB
  · simp at htail

-- ------------------------------------------------------------------
-- Section 3: scan copy-out (Tx.lean lines 361–367, F4).
-- ------------------------------------------------------------------

/-- Per returned key at copy-out (lines 361–367): the Shared lock
request (granted) and the tree read. Keys NOT returned — including
keys that do not exist yet (the phantom boundary, TODO-PROOF.md
risk (1)) — appear nowhere here. -/
def scanOkEvs : List ByteArray → List Ev
  | [] => []
  | k :: ks => Ev.LockReq k .Shared true :: Ev.TreeRead k :: scanOkEvs ks

/-- The lock footprint of a successful scan prefix. -/
def scanAcq : List (ByteArray × LockMode) → List ByteArray →
    List (ByteArray × LockMode)
  | ls, [] => ls
  | ls, k :: ks => scanAcq (acquireLocks ls k .Shared) ks

/-- The state after a successful scan prefix (locks only; the
partial result is discarded on denial, so reads are updated only
by the full-scan constructor). -/
def scanMid (s : TxLocal) (ks : List ByteArray) : TxLocal :=
  { s with locks := scanAcq s.locks ks }

theorem scanAcq_mem {ls : List (ByteArray × LockMode)} {ks : List ByteArray}
    {k : ByteArray} {m : LockMode} (h : (k, m) ∈ ls) :
    ∃ m', (k, m') ∈ scanAcq ls ks := by
  induction ks generalizing ls m with
  | nil => exact ⟨m, h⟩
  | cons hd tl ih =>
    obtain ⟨m₂, hm₂⟩ := mem_acquireLocks_all (k' := hd) (m' := .Shared) h
    exact ih (ls := acquireLocks ls hd .Shared) (m := m₂) hm₂

theorem scanAcq_acquired {ls : List (ByteArray × LockMode)} {ks : List ByteArray}
    {k : ByteArray} (h : k ∈ ks) : ∃ m, (k, m) ∈ scanAcq ls ks := by
  induction ks generalizing ls with
  | nil => simp at h
  | cons hd tl ih =>
    show ∃ m, (k, m) ∈ scanAcq (acquireLocks ls hd .Shared) tl
    rw [List.mem_cons] at h
    rcases h with rfl | hmem
    · obtain ⟨m', hm'⟩ := acquired_mem (m := .Shared)
      exact scanAcq_mem hm'
    · exact ih (ls := acquireLocks ls hd .Shared) hmem

/-- Every event of a successful scan prefix is a granted Shared
lock request or a tree read for a listed (returned) key — the
F4 "only returned keys" half. -/
theorem scanOkEvs_shape (ks : List ByteArray) (e : Ev) (h : e ∈ scanOkEvs ks) :
    (∃ k, k ∈ ks ∧ e = Ev.LockReq k .Shared true) ∨
    (∃ k, k ∈ ks ∧ e = Ev.TreeRead k) := by
  induction ks with
  | nil =>
    simp only [scanOkEvs] at h
    simp at h
  | cons hd tl ih =>
    simp only [scanOkEvs] at h
    rw [List.mem_cons] at h
    rcases h with h1 | hrest
    · exact Or.inl ⟨hd, List.mem_cons.mpr (Or.inl rfl), h1⟩
    · rw [List.mem_cons] at hrest
      rcases hrest with h2 | h3
      · exact Or.inr ⟨hd, List.mem_cons.mpr (Or.inl rfl), h2⟩
      · rcases ih h3 with ⟨k', hk', he⟩ | ⟨k', hk', he⟩
        · exact Or.inl ⟨k', List.mem_cons.mpr (Or.inr hk'), he⟩
        · exact Or.inr ⟨k', List.mem_cons.mpr (Or.inr hk'), he⟩

theorem treeRead_mem_scanOkEvs {ks : List ByteArray} {k : ByteArray}
    (h : Ev.TreeRead k ∈ scanOkEvs ks) : k ∈ ks := by
  rcases scanOkEvs_shape ks _ h with ⟨k', hk', he⟩ | ⟨k', hk', he⟩
  · simp at he
  · simp at he
    subst he
    exact hk'

theorem lockReq_mem_scanOkEvs {ks : List ByteArray} {k : ByteArray}
    {m : LockMode} {g : Bool} (h : Ev.LockReq k m g ∈ scanOkEvs ks) :
    k ∈ ks ∧ m = .Shared ∧ g = true := by
  rcases scanOkEvs_shape ks _ h with ⟨k', hk', he⟩ | ⟨k', hk', he⟩
  · simp at he
    obtain ⟨e1, e2, e3⟩ := he
    subst e1
    subst e2
    subst e3
    exact ⟨hk', rfl, rfl⟩
  · simp at he

theorem scanOkEvs_has_read {ks : List ByteArray} {k : ByteArray}
    (h : k ∈ ks) : Ev.TreeRead k ∈ scanOkEvs ks := by
  induction ks with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [scanOkEvs]
    rw [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    · exact List.mem_cons.mpr
        (Or.inr (List.mem_cons.mpr (Or.inr (ih hmem))))

theorem lockReq_mem_scanOkEvs' {ks : List ByteArray} {k : ByteArray}
    (h : k ∈ ks) : Ev.LockReq k .Shared true ∈ scanOkEvs ks := by
  induction ks with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [scanOkEvs]
    rw [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (ih hmem))))

-- Absence from scan prefixes (for the universal theorems).
theorem treeWrite_notin_scanOkEvs (ks : List ByteArray) (k : ByteArray) :
    Ev.TreeWrite k ∉ scanOkEvs ks := by
  intro hcon
  rcases scanOkEvs_shape ks _ hcon with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> simp at he

theorem release_notin_scanOkEvs (ks : List ByteArray) :
    Ev.ReleaseAll ∉ scanOkEvs ks := by
  intro hcon
  rcases scanOkEvs_shape ks _ hcon with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> simp at he

theorem discard_notin_scanOkEvs (ks : List ByteArray) :
    Ev.DiscardPartial ∉ scanOkEvs ks := by
  intro hcon
  rcases scanOkEvs_shape ks _ hcon with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> simp at he

theorem validation_notin_scanOkEvs (ks : List ByteArray) :
    Ev.ValidationReject ∉ scanOkEvs ks := by
  intro hcon
  rcases scanOkEvs_shape ks _ hcon with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> simp at he

theorem walCommit_notin_scanOkEvs (ks : List ByteArray) :
    Ev.WalAppend .Commit ∉ scanOkEvs ks := by
  intro hcon
  rcases scanOkEvs_shape ks _ hcon with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> simp at he

-- ------------------------------------------------------------------
-- Section 4: event precedence.
-- ------------------------------------------------------------------

/-- `a` precedes `b` in `evs` (witnessed split). -/
def Precedes (a b : Ev) (evs : List Ev) : Prop :=
  ∃ pre mid post, evs = pre ++ [a] ++ mid ++ [b] ++ post

theorem precedes_prefix {a b : Ev} {l : List Ev} (pre : List Ev)
    (h : Precedes a b l) : Precedes a b (pre ++ l) := by
  obtain ⟨p, m, q, heq⟩ := h
  exact ⟨pre ++ p, m, q, by rw [heq]; simp only [List.append_assoc]⟩

theorem precedes_suffix {a b : Ev} {l : List Ev} (suf : List Ev)
    (h : Precedes a b l) : Precedes a b (l ++ suf) := by
  obtain ⟨p, m, q, heq⟩ := h
  exact ⟨p, m, q ++ suf, by rw [heq]; simp only [List.append_assoc]⟩

/-- Every listed key's granted lock request precedes its copy-out
read in a successful scan prefix. -/
theorem scanOk_precedes {ks : List ByteArray} {k : ByteArray}
    (h : k ∈ ks) :
    Precedes (Ev.LockReq k .Shared true) (Ev.TreeRead k) (scanOkEvs ks) := by
  induction ks with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [scanOkEvs]
    rw [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact ⟨[], [], scanOkEvs tl, rfl⟩
    · obtain ⟨pre, mid, post, heq⟩ := ih hmem
      exact ⟨Ev.LockReq hd .Shared true :: Ev.TreeRead hd :: pre, mid, post,
        by rw [heq]; rfl⟩

/-- F4 combined: every returned key is lock-requested (granted),
read out, and the request precedes the read. -/
theorem scan_reads_locked (ks : List ByteArray) (k : ByteArray) (h : k ∈ ks) :
    (Ev.LockReq k .Shared true) ∈ scanOkEvs ks ∧
    Precedes (Ev.LockReq k .Shared true) (Ev.TreeRead k) (scanOkEvs ks) ∧
    Ev.TreeRead k ∈ scanOkEvs ks :=
  ⟨lockReq_mem_scanOkEvs' h, scanOk_precedes h, scanOkEvs_has_read h⟩

-- ------------------------------------------------------------------
-- Section 5: the per-path step relation.
--
-- One constructor per code path of `JomoDB/Tx.lean`, each with the
-- code's preconditions (`dbUsable` = `checkUsable` passed,
-- `phase = .Active`, the lock-acquisition outcome) and effects.
-- ------------------------------------------------------------------

inductive TStep : TxLocal → TxLocal → List Ev → Prop where
  | blocked (s : TxLocal) (hdb : s.dbUsable = false) :
      TStep s s [Ev.CheckUsable]
  | getOk (s : TxLocal) (k : ByteArray) (v : Option ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s ({ afterAcq s k .Shared with reads := s.reads ++ [(k, v)] })
        [Ev.CheckUsable, Ev.LockReq k .Shared true, Ev.TreeRead k]
  | getDenied (s : TxLocal) (k : ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (abortOf s)
        ([Ev.CheckUsable, Ev.LockReq k .Shared false] ++ abortEvs s)
  | getInvalid (s : TxLocal) (k : ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s s [Ev.CheckUsable, Ev.ValidationReject]
  | getReadAbort (s : TxLocal) (k : ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (abortOf (afterAcq s k .Shared))
        ([Ev.CheckUsable, Ev.LockReq k .Shared true, Ev.TreeRead k,
          Ev.TreeFail k] ++ abortEvs (afterAcq s k .Shared))
  | putOk (s : TxLocal) (k val : ByteArray) (before : Option ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (putMid s k val before)
        [Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k,
         Ev.WalAppend (.Update k before (some val)),
         Ev.WriteSetPush k before, Ev.TreeWrite k]
  | putDenied (s : TxLocal) (k : ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (abortOf s)
        ([Ev.CheckUsable, Ev.LockReq k .Exclusive false] ++ abortEvs s)
  | putInvalid (s : TxLocal) (k : ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s s [Ev.CheckUsable, Ev.ValidationReject]
  | putLeafReject (s : TxLocal) (k : ByteArray) (before : Option ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (afterAcq s k .Exclusive)
        [Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k,
         Ev.ValidationReject]
  | putLookupAbort (s : TxLocal) (k : ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (abortOf (afterAcq s k .Exclusive))
        ([Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k,
          Ev.TreeFail k] ++ abortEvs (afterAcq s k .Exclusive))
  | putAppendAbort (s : TxLocal) (k : ByteArray) (before : Option ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (abortOf (afterAcq s k .Exclusive))
        ([Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k,
          Ev.WalFail] ++ abortEvs (afterAcq s k .Exclusive))
  | putM3 (s : TxLocal) (k val : ByteArray) (before : Option ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (abortOf (putMid s k val before))
        ([Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k,
          Ev.WalAppend (.Update k before (some val)),
          Ev.WriteSetPush k before, Ev.TreeFail k] ++
          abortEvs (putMid s k val before))
  | deleteOk (s : TxLocal) (k : ByteArray) (before : Option ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (delMid s k before)
        [Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k,
         Ev.WalAppend (.Update k before none),
         Ev.WriteSetPush k before, Ev.TreeWrite k]
  | deleteMissing (s : TxLocal) (k : ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (afterAcq s k .Exclusive)
        [Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k]
  | deleteDenied (s : TxLocal) (k : ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (abortOf s)
        ([Ev.CheckUsable, Ev.LockReq k .Exclusive false] ++ abortEvs s)
  | deleteInvalid (s : TxLocal) (k : ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s s [Ev.CheckUsable, Ev.ValidationReject]
  | deleteLookupAbort (s : TxLocal) (k : ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (abortOf (afterAcq s k .Exclusive))
        ([Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k,
          Ev.TreeFail k] ++ abortEvs (afterAcq s k .Exclusive))
  | deleteAppendAbort (s : TxLocal) (k : ByteArray) (before : Option ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (abortOf (afterAcq s k .Exclusive))
        ([Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k,
          Ev.WalFail] ++ abortEvs (afterAcq s k .Exclusive))
  | deleteM3 (s : TxLocal) (k : ByteArray) (before : Option ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (abortOf (delMid s k before))
        ([Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k,
          Ev.WalAppend (.Update k before none),
          Ev.WriteSetPush k before, Ev.TreeFail k] ++
          abortEvs (delMid s k before))
  | scanOk (s : TxLocal) (ks : List ByteArray) (vals : List (Option ByteArray))
      (hdb : s.dbUsable = true) (hph : s.phase = .Active)
      (hlen : vals.length = ks.length) :
      TStep s ({ s with locks := scanAcq s.locks ks, reads := s.reads ++ List.zip ks vals })
        ([Ev.CheckUsable] ++ scanOkEvs ks)
  | scanDenied (s : TxLocal) (ks : List ByteArray) (kd : ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (abortOf (scanMid s ks))
        ([Ev.CheckUsable] ++ scanOkEvs ks ++
          [Ev.LockReq kd .Shared false, Ev.DiscardPartial] ++
          abortEvs (scanMid s ks))
  | scanInvalid (s : TxLocal)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s s [Ev.CheckUsable, Ev.ValidationReject]
  | scanEmpty (s : TxLocal)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s s [Ev.CheckUsable]
  | scanTreeAbort (s : TxLocal) (ks : List ByteArray) (kf : ByteArray)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (abortOf (scanMid s ks))
        ([Ev.CheckUsable] ++ scanOkEvs ks ++
          [Ev.TreeFail kf, Ev.DiscardPartial] ++
          abortEvs (scanMid s ks))
  | commitRW (s : TxLocal)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active)
      (hne : s.writeSet ≠ []) :
      TStep s ({ s with phase := .Committed, locks := [], wal := s.wal ++ [.Commit] })
        [Ev.CheckUsable, Ev.WalAppend .Commit, Ev.FlushPastEnd,
         Ev.ReleaseAll, Ev.ToCommitted]
  | commitRO (s : TxLocal)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active)
      (hempty : s.writeSet = []) :
      TStep s ({ s with phase := .Committed, locks := [] })
        [Ev.CheckUsable, Ev.ReleaseAll, Ev.ToCommitted]
  | rollback (s : TxLocal)
      (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
      TStep s (abortOf s) ([Ev.CheckUsable] ++ abortEvs s)
  | forceAbort (s : TxLocal) (hph : s.phase = .Active) :
      TStep s (abortOf s) ([Ev.ForceAbort] ++ abortEvs s)

-- ------------------------------------------------------------------
-- Section 6: the discipline, universally.
-- ------------------------------------------------------------------

/-- Every step starts with the usable check (or the force-abort
marker on the close/shutdown path, which bypasses `checkUsable`). -/
theorem check_first {s s' : TxLocal} {evs : List Ev} (h : TStep s s' evs) :
    evs.head? = some Ev.CheckUsable ∨ evs.head? = some Ev.ForceAbort := by
  cases h with
  | blocked hdb => exact Or.inl rfl
  | getOk k v hdb hph => exact Or.inl rfl
  | getDenied k hdb hph => exact Or.inl rfl
  | getInvalid k hdb hph => exact Or.inl rfl
  | getReadAbort k hdb hph => exact Or.inl rfl
  | putOk k val before hdb hph => exact Or.inl rfl
  | putDenied k hdb hph => exact Or.inl rfl
  | putInvalid k hdb hph => exact Or.inl rfl
  | putLeafReject k before hdb hph => exact Or.inl rfl
  | putLookupAbort k hdb hph => exact Or.inl rfl
  | putAppendAbort k before hdb hph => exact Or.inl rfl
  | putM3 k val before hdb hph => exact Or.inl rfl
  | deleteOk k before hdb hph => exact Or.inl rfl
  | deleteMissing k hdb hph => exact Or.inl rfl
  | deleteDenied k hdb hph => exact Or.inl rfl
  | deleteInvalid k hdb hph => exact Or.inl rfl
  | deleteLookupAbort k hdb hph => exact Or.inl rfl
  | deleteAppendAbort k before hdb hph => exact Or.inl rfl
  | deleteM3 k before hdb hph => exact Or.inl rfl
  | scanOk ks vals hdb hph hlen => exact Or.inl rfl
  | scanDenied ks kd hdb hph => exact Or.inl rfl
  | scanInvalid hdb hph => exact Or.inl rfl
  | scanEmpty hdb hph => exact Or.inl rfl
  | scanTreeAbort ks kf hdb hph => exact Or.inl rfl
  | commitRW hdb hph hne => exact Or.inl rfl
  | commitRO hdb hph hempty => exact Or.inl rfl
  | rollback hdb hph => exact Or.inl rfl
  | forceAbort hph => exact Or.inr rfl

/-- A usable Db gates every non-blocked step on an Active source. -/
theorem usable_gates {s s' : TxLocal} {evs : List Ev} (h : TStep s s' evs)
    (hd : s.dbUsable = true) : s.phase = .Active := by
  cases h with
  | blocked hdb =>
    simp only [hdb] at hd
    simp at hd
  | getOk k v hdb hph => exact hph
  | getDenied k hdb hph => exact hph
  | getInvalid k hdb hph => exact hph
  | getReadAbort k hdb hph => exact hph
  | putOk k val before hdb hph => exact hph
  | putDenied k hdb hph => exact hph
  | putInvalid k hdb hph => exact hph
  | putLeafReject k before hdb hph => exact hph
  | putLookupAbort k hdb hph => exact hph
  | putAppendAbort k before hdb hph => exact hph
  | putM3 k val before hdb hph => exact hph
  | deleteOk k before hdb hph => exact hph
  | deleteMissing k hdb hph => exact hph
  | deleteDenied k hdb hph => exact hph
  | deleteInvalid k hdb hph => exact hph
  | deleteLookupAbort k hdb hph => exact hph
  | deleteAppendAbort k before hdb hph => exact hph
  | deleteM3 k before hdb hph => exact hph
  | scanOk ks vals hdb hph hlen => exact hph
  | scanDenied ks kd hdb hph => exact hph
  | scanInvalid hdb hph => exact hph
  | scanEmpty hdb hph => exact hph
  | scanTreeAbort ks kf hdb hph => exact hph
  | commitRW hdb hph hne => exact hph
  | commitRO hdb hph hempty => exact hph
  | rollback hdb hph => exact hph
  | forceAbort hph => exact hph

/-- ITEM (1) HEADLINE — every tree READ is preceded by a granted
lock request for the same key (mode existential: Shared for
`get`/scan copy-out, Exclusive for the `put`/`delete_`
before-image reads — see the header clarification). -/
theorem read_lock_precedes {s s' : TxLocal} {evs : List Ev} {k : ByteArray}
    (h : TStep s s' evs) (hmem : Ev.TreeRead k ∈ evs) :
    ∃ m, (Ev.LockReq k m true) ∈ evs ∧
      Precedes (Ev.LockReq k m true) (Ev.TreeRead k) evs := by
  cases h with
  | blocked hdb =>
    simp at hmem
  | getOk k₀ v hdb hph =>
    simp at hmem
    subst hmem
    exact ⟨.Shared, List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))),
      ⟨[Ev.CheckUsable], [], [], rfl⟩⟩
  | getDenied k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeRead_notin_abortEvs s k)
  | getInvalid k₀ hdb hph =>
    simp at hmem
  | getReadAbort k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
      subst hpre
      exact ⟨.Shared,
        List.mem_append.mpr (Or.inl
          (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))),
        precedes_suffix (abortEvs (afterAcq s k .Shared))
          ⟨[Ev.CheckUsable], [], [Ev.TreeFail k], rfl⟩⟩
    · exact absurd htail (treeRead_notin_abortEvs _ _)
  | putOk k₀ val₀ before₀ hdb hph =>
    simp at hmem
    subst hmem
    exact ⟨.Exclusive,
      List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))),
      ⟨[Ev.CheckUsable], [],
        [Ev.WalAppend (.Update k before₀ (some val₀)),
         Ev.WriteSetPush k before₀, Ev.TreeWrite k], rfl⟩⟩
  | putDenied k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeRead_notin_abortEvs s k)
  | putInvalid k₀ hdb hph =>
    simp at hmem
  | putLeafReject k₀ before₀ hdb hph =>
    simp at hmem
    subst hmem
    exact ⟨.Exclusive,
      List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))),
      ⟨[Ev.CheckUsable], [], [Ev.ValidationReject], rfl⟩⟩
  | putLookupAbort k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
      subst hpre
      exact ⟨.Exclusive,
        List.mem_append.mpr (Or.inl
          (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))),
        precedes_suffix (abortEvs (afterAcq s k .Exclusive))
          ⟨[Ev.CheckUsable], [], [Ev.TreeFail k], rfl⟩⟩
    · exact absurd htail (treeRead_notin_abortEvs _ _)
  | putAppendAbort k₀ before₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
      subst hpre
      exact ⟨.Exclusive,
        List.mem_append.mpr (Or.inl
          (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))),
        precedes_suffix (abortEvs (afterAcq s k .Exclusive))
          ⟨[Ev.CheckUsable], [], [Ev.WalFail], rfl⟩⟩
    · exact absurd htail (treeRead_notin_abortEvs _ _)
  | putM3 k₀ val₀ before₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
      subst hpre
      exact ⟨.Exclusive,
        List.mem_append.mpr (Or.inl
          (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))),
        precedes_suffix (abortEvs (putMid s k val₀ before₀))
          ⟨[Ev.CheckUsable], [],
            [Ev.WalAppend (.Update k before₀ (some val₀)),
             Ev.WriteSetPush k before₀, Ev.TreeFail k], rfl⟩⟩
    · exact absurd htail (treeRead_notin_abortEvs _ _)
  | deleteOk k₀ before₀ hdb hph =>
    simp at hmem
    subst hmem
    exact ⟨.Exclusive,
      List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))),
      ⟨[Ev.CheckUsable], [],
        [Ev.WalAppend (.Update k before₀ none),
         Ev.WriteSetPush k before₀, Ev.TreeWrite k], rfl⟩⟩
  | deleteMissing k₀ hdb hph =>
    simp at hmem
    subst hmem
    exact ⟨.Exclusive,
      List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))),
      ⟨[Ev.CheckUsable], [], [], rfl⟩⟩
  | deleteDenied k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeRead_notin_abortEvs s k)
  | deleteInvalid k₀ hdb hph =>
    simp at hmem
  | deleteLookupAbort k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
      subst hpre
      exact ⟨.Exclusive,
        List.mem_append.mpr (Or.inl
          (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))),
        precedes_suffix (abortEvs (afterAcq s k .Exclusive))
          ⟨[Ev.CheckUsable], [], [Ev.TreeFail k], rfl⟩⟩
    · exact absurd htail (treeRead_notin_abortEvs _ _)
  | deleteAppendAbort k₀ before₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
      subst hpre
      exact ⟨.Exclusive,
        List.mem_append.mpr (Or.inl
          (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))),
        precedes_suffix (abortEvs (afterAcq s k .Exclusive))
          ⟨[Ev.CheckUsable], [], [Ev.WalFail], rfl⟩⟩
    · exact absurd htail (treeRead_notin_abortEvs _ _)
  | deleteM3 k₀ before₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
      subst hpre
      exact ⟨.Exclusive,
        List.mem_append.mpr (Or.inl
          (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))),
        precedes_suffix (abortEvs (delMid s k before₀))
          ⟨[Ev.CheckUsable], [],
            [Ev.WalAppend (.Update k before₀ none),
             Ev.WriteSetPush k before₀, Ev.TreeFail k], rfl⟩⟩
    · exact absurd htail (treeRead_notin_abortEvs _ _)
  | scanOk ks vals hdb hph hlen =>
    rw [List.mem_append] at hmem
    rcases hmem with hc | hks
    · simp at hc
    · have hkk : k ∈ ks := treeRead_mem_scanOkEvs hks
      exact ⟨.Shared,
        List.mem_append.mpr (Or.inr (lockReq_mem_scanOkEvs' hkk)),
        precedes_prefix [Ev.CheckUsable] (scanOk_precedes hkk)⟩
  | scanDenied ks kd hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | habort
    · rw [List.mem_append] at hpre
      rcases hpre with hscan | htail
      · rw [List.mem_append] at hscan
        rcases hscan with hc | hks
        · simp at hc
        · have hkk : k ∈ ks := treeRead_mem_scanOkEvs hks
          obtain ⟨pre, mid, post, heq⟩ := scanOk_precedes hkk
          exact ⟨.Shared,
            List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
              (List.mem_append.mpr (Or.inr (lockReq_mem_scanOkEvs' hkk)))))),
            ⟨[Ev.CheckUsable] ++ pre, mid,
              post ++ ([Ev.LockReq kd .Shared false, Ev.DiscardPartial] ++
                abortEvs (scanMid s ks)),
              by rw [heq]; simp only [List.append_assoc]⟩⟩
      · simp at htail
    · exact absurd habort (treeRead_notin_abortEvs _ _)
  | scanInvalid hdb hph =>
    simp at hmem
  | scanEmpty hdb hph =>
    simp at hmem
  | scanTreeAbort ks kf hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | habort
    · rw [List.mem_append] at hpre
      rcases hpre with hscan | htail
      · rw [List.mem_append] at hscan
        rcases hscan with hc | hks
        · simp at hc
        · have hkk : k ∈ ks := treeRead_mem_scanOkEvs hks
          obtain ⟨pre, mid, post, heq⟩ := scanOk_precedes hkk
          exact ⟨.Shared,
            List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
              (List.mem_append.mpr (Or.inr (lockReq_mem_scanOkEvs' hkk)))))),
            ⟨[Ev.CheckUsable] ++ pre, mid,
              post ++ ([Ev.TreeFail kf, Ev.DiscardPartial] ++
                abortEvs (scanMid s ks)),
              by rw [heq]; simp only [List.append_assoc]⟩⟩
      · simp at htail
    · exact absurd habort (treeRead_notin_abortEvs _ _)
  | commitRW hdb hph hne =>
    simp at hmem
  | commitRO hdb hph hempty =>
    simp at hmem
  | rollback hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeRead_notin_abortEvs s k)
  | forceAbort hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeRead_notin_abortEvs s k)

/-- ITEM (2) HEADLINE — every tree WRITE is preceded by the granted
EXCLUSIVE lock, the WAL Update append precedes the tree apply, and
the write-set push sits between append and apply (write-ahead at
Tx level, Tx.lean lines 246–261). -/
theorem writeahead_ordered {s s' : TxLocal} {evs : List Ev} {k : ByteArray}
    (h : TStep s s' evs) (hmem : Ev.TreeWrite k ∈ evs) :
    ∃ before after, (Ev.WalAppend (.Update k before after)) ∈ evs ∧
      Precedes (Ev.LockReq k .Exclusive true) (Ev.TreeWrite k) evs ∧
      Precedes (Ev.WalAppend (.Update k before after)) (Ev.TreeWrite k) evs ∧
      Precedes (Ev.WalAppend (.Update k before after))
        (Ev.WriteSetPush k before) evs ∧
      (k, before) ∈ s'.writeSet := by
  cases h with
  | blocked hdb =>
    simp at hmem
  | getOk k₀ v hdb hph =>
    simp at hmem
  | getDenied k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeWrite_notin_abortEvs s k)
  | getInvalid k₀ hdb hph =>
    simp at hmem
  | getReadAbort k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeWrite_notin_abortEvs _ _)
  | putOk k₀ val₀ before₀ hdb hph =>
    simp at hmem
    subst hmem
    exact ⟨before₀, some val₀,
      List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
        (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))),
      ⟨[Ev.CheckUsable],
        [Ev.TreeRead k, Ev.WalAppend (.Update k before₀ (some val₀)),
         Ev.WriteSetPush k before₀], [], rfl⟩,
      ⟨[Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k],
        [Ev.WriteSetPush k before₀], [], rfl⟩,
      ⟨[Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k],
        [], [Ev.TreeWrite k], rfl⟩,
      mem_putMid s k val₀ before₀⟩
  | putDenied k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeWrite_notin_abortEvs s k)
  | putInvalid k₀ hdb hph =>
    simp at hmem
  | putLeafReject k₀ before₀ hdb hph =>
    simp at hmem
  | putLookupAbort k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeWrite_notin_abortEvs _ _)
  | putAppendAbort k₀ before₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeWrite_notin_abortEvs _ _)
  | putM3 k₀ val₀ before₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeWrite_notin_abortEvs _ _)
  | deleteOk k₀ before₀ hdb hph =>
    simp at hmem
    subst hmem
    exact ⟨before₀, none,
      List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
        (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))),
      ⟨[Ev.CheckUsable],
        [Ev.TreeRead k, Ev.WalAppend (.Update k before₀ none),
         Ev.WriteSetPush k before₀], [], rfl⟩,
      ⟨[Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k],
        [Ev.WriteSetPush k before₀], [], rfl⟩,
      ⟨[Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k],
        [], [Ev.TreeWrite k], rfl⟩,
      mem_delMid s k before₀⟩
  | deleteMissing k₀ hdb hph =>
    simp at hmem
  | deleteDenied k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeWrite_notin_abortEvs s k)
  | deleteInvalid k₀ hdb hph =>
    simp at hmem
  | deleteLookupAbort k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeWrite_notin_abortEvs _ _)
  | deleteAppendAbort k₀ before₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeWrite_notin_abortEvs _ _)
  | deleteM3 k₀ before₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeWrite_notin_abortEvs _ _)
  | scanOk ks vals hdb hph hlen =>
    rw [List.mem_append] at hmem
    rcases hmem with hc | hks
    · simp at hc
    · exact absurd hks (treeWrite_notin_scanOkEvs ks k)
  | scanDenied ks kd hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | habort
    · rw [List.mem_append] at hpre
      rcases hpre with hscan | htail
      · rw [List.mem_append] at hscan
        rcases hscan with hc | hks
        · simp at hc
        · exact absurd hks (treeWrite_notin_scanOkEvs ks k)
      · simp at htail
    · exact absurd habort (treeWrite_notin_abortEvs _ _)
  | scanInvalid hdb hph =>
    simp at hmem
  | scanEmpty hdb hph =>
    simp at hmem
  | scanTreeAbort ks kf hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | habort
    · rw [List.mem_append] at hpre
      rcases hpre with hscan | htail
      · rw [List.mem_append] at hscan
        rcases hscan with hc | hks
        · simp at hc
        · exact absurd hks (treeWrite_notin_scanOkEvs ks k)
      · simp at htail
    · exact absurd habort (treeWrite_notin_abortEvs _ _)
  | commitRW hdb hph hne =>
    simp at hmem
  | commitRO hdb hph hempty =>
    simp at hmem
  | rollback hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeWrite_notin_abortEvs s k)
  | forceAbort hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (treeWrite_notin_abortEvs s k)

/-- ITEM (3) HEADLINE — a step that discards the partial scan
result aborts with reads unchanged, locks empty, and releases
(Tx.lean lines 369–375). Only the two scan-abort paths carry
`Ev.DiscardPartial`. -/
theorem discard_means_abort {s s' : TxLocal} {evs : List Ev}
    (h : TStep s s' evs) (hd : Ev.DiscardPartial ∈ evs) :
    s'.phase = .Aborted ∧ s'.reads = s.reads ∧ s'.locks = [] ∧
      Ev.ReleaseAll ∈ evs := by
  cases h with
  | blocked hdb =>
    simp at hd
  | getOk k₀ v hdb hph =>
    simp at hd
  | getDenied k₀ hdb hph =>
    rw [List.mem_append] at hd
    rcases hd with hpre | htail
    · simp at hpre
    · exact absurd htail (discard_notin_abortEvs s)
  | getInvalid k₀ hdb hph =>
    simp at hd
  | getReadAbort k₀ hdb hph =>
    rw [List.mem_append] at hd
    rcases hd with hpre | htail
    · simp at hpre
    · exact absurd htail (discard_notin_abortEvs _)
  | putOk k₀ val₀ before₀ hdb hph =>
    simp at hd
  | putDenied k₀ hdb hph =>
    rw [List.mem_append] at hd
    rcases hd with hpre | htail
    · simp at hpre
    · exact absurd htail (discard_notin_abortEvs s)
  | putInvalid k₀ hdb hph =>
    simp at hd
  | putLeafReject k₀ before₀ hdb hph =>
    simp at hd
  | putLookupAbort k₀ hdb hph =>
    rw [List.mem_append] at hd
    rcases hd with hpre | htail
    · simp at hpre
    · exact absurd htail (discard_notin_abortEvs _)
  | putAppendAbort k₀ before₀ hdb hph =>
    rw [List.mem_append] at hd
    rcases hd with hpre | htail
    · simp at hpre
    · exact absurd htail (discard_notin_abortEvs _)
  | putM3 k₀ val₀ before₀ hdb hph =>
    rw [List.mem_append] at hd
    rcases hd with hpre | htail
    · simp at hpre
    · exact absurd htail (discard_notin_abortEvs _)
  | deleteOk k₀ before₀ hdb hph =>
    simp at hd
  | deleteMissing k₀ hdb hph =>
    simp at hd
  | deleteDenied k₀ hdb hph =>
    rw [List.mem_append] at hd
    rcases hd with hpre | htail
    · simp at hpre
    · exact absurd htail (discard_notin_abortEvs s)
  | deleteInvalid k₀ hdb hph =>
    simp at hd
  | deleteLookupAbort k₀ hdb hph =>
    rw [List.mem_append] at hd
    rcases hd with hpre | htail
    · simp at hpre
    · exact absurd htail (discard_notin_abortEvs _)
  | deleteAppendAbort k₀ before₀ hdb hph =>
    rw [List.mem_append] at hd
    rcases hd with hpre | htail
    · simp at hpre
    · exact absurd htail (discard_notin_abortEvs _)
  | deleteM3 k₀ before₀ hdb hph =>
    rw [List.mem_append] at hd
    rcases hd with hpre | htail
    · simp at hpre
    · exact absurd htail (discard_notin_abortEvs _)
  | scanOk ks vals hdb hph hlen =>
    rw [List.mem_append] at hd
    rcases hd with hc | hks
    · simp at hc
    · exact absurd hks (discard_notin_scanOkEvs ks)
  | scanDenied ks kd hdb hph =>
    exact ⟨rfl, rfl, rfl,
      List.mem_append.mpr (Or.inr (release_mem_abortEvs _))⟩
  | scanInvalid hdb hph =>
    simp at hd
  | scanEmpty hdb hph =>
    simp at hd
  | scanTreeAbort ks kf hdb hph =>
    exact ⟨rfl, rfl, rfl,
      List.mem_append.mpr (Or.inr (release_mem_abortEvs _))⟩
  | commitRW hdb hph hne =>
    simp at hd
  | commitRO hdb hph hempty =>
    simp at hd
  | rollback hdb hph =>
    rw [List.mem_append] at hd
    rcases hd with hpre | htail
    · simp at hpre
    · exact absurd htail (discard_notin_abortEvs s)
  | forceAbort hph =>
    rw [List.mem_append] at hd
    rcases hd with hpre | htail
    · simp at hpre
    · exact absurd htail (discard_notin_abortEvs s)

/-- ITEM (4) HEADLINE (commit half) — a step that appends COMMIT
is the read-write commit: the COMMIT record precedes the flush
past its end, the flush precedes the release, and the phase is
Committed (Tx.lean lines 390–408). -/
theorem commitRW_orders {s s' : TxLocal} {evs : List Ev}
    (h : TStep s s' evs) (hmem : Ev.WalAppend .Commit ∈ evs) :
    Precedes (Ev.WalAppend .Commit) Ev.FlushPastEnd evs ∧
      Precedes Ev.FlushPastEnd Ev.ReleaseAll evs ∧
      s'.phase = .Committed := by
  cases h with
  | blocked hdb =>
    simp at hmem
  | getOk k₀ v hdb hph =>
    simp at hmem
  | getDenied k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (walCommit_notin_abortEvs s)
  | getInvalid k₀ hdb hph =>
    simp at hmem
  | getReadAbort k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (walCommit_notin_abortEvs _)
  | putOk k₀ val₀ before₀ hdb hph =>
    simp at hmem
  | putDenied k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (walCommit_notin_abortEvs s)
  | putInvalid k₀ hdb hph =>
    simp at hmem
  | putLeafReject k₀ before₀ hdb hph =>
    simp at hmem
  | putLookupAbort k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (walCommit_notin_abortEvs _)
  | putAppendAbort k₀ before₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (walCommit_notin_abortEvs _)
  | putM3 k₀ val₀ before₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (walCommit_notin_abortEvs _)
  | deleteOk k₀ before₀ hdb hph =>
    simp at hmem
  | deleteMissing k₀ hdb hph =>
    simp at hmem
  | deleteDenied k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (walCommit_notin_abortEvs s)
  | deleteInvalid k₀ hdb hph =>
    simp at hmem
  | deleteLookupAbort k₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (walCommit_notin_abortEvs _)
  | deleteAppendAbort k₀ before₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (walCommit_notin_abortEvs _)
  | deleteM3 k₀ before₀ hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (walCommit_notin_abortEvs _)
  | scanOk ks vals hdb hph hlen =>
    rw [List.mem_append] at hmem
    rcases hmem with hc | hks
    · simp at hc
    · exact absurd hks (walCommit_notin_scanOkEvs ks)
  | scanDenied ks kd hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | habort
    · rw [List.mem_append] at hpre
      rcases hpre with hscan | htail
      · rw [List.mem_append] at hscan
        rcases hscan with hc | hks
        · simp at hc
        · exact absurd hks (walCommit_notin_scanOkEvs ks)
      · simp at htail
    · exact absurd habort (walCommit_notin_abortEvs _)
  | scanInvalid hdb hph =>
    simp at hmem
  | scanEmpty hdb hph =>
    simp at hmem
  | scanTreeAbort ks kf hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | habort
    · rw [List.mem_append] at hpre
      rcases hpre with hscan | htail
      · rw [List.mem_append] at hscan
        rcases hscan with hc | hks
        · simp at hc
        · exact absurd hks (walCommit_notin_scanOkEvs ks)
      · simp at htail
    · exact absurd habort (walCommit_notin_abortEvs _)
  | commitRW hdb hph hne =>
    exact ⟨⟨[Ev.CheckUsable], [], [Ev.ReleaseAll, Ev.ToCommitted], rfl⟩,
      ⟨[Ev.CheckUsable, Ev.WalAppend .Commit], [], [Ev.ToCommitted], rfl⟩,
      rfl⟩
  | commitRO hdb hph hempty =>
    simp at hmem
  | rollback hdb hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (walCommit_notin_abortEvs s)
  | forceAbort hph =>
    rw [List.mem_append] at hmem
    rcases hmem with hpre | htail
    · simp at hpre
    · exact absurd htail (walCommit_notin_abortEvs s)

/-- ITEM (5) HEADLINE — locks are held to tx end: a lock held
before the step is still held after, unless the step releases
(`Ev.ReleaseAll`), i.e. no step removes a lock except the
commit/abort release. -/
theorem locks_held_to_end {s s' : TxLocal} {evs : List Ev}
    {k : ByteArray} {m : LockMode} (h : TStep s s' evs)
    (hm : (k, m) ∈ s.locks) :
    (∃ m', (k, m') ∈ s'.locks) ∨ Ev.ReleaseAll ∈ evs := by
  cases h with
  | blocked hdb =>
    exact Or.inl ⟨m, hm⟩
  | getOk k₀ v hdb hph =>
    obtain ⟨m₂, hm₂⟩ := mem_acquireLocks_all (k' := k₀) (m' := .Shared) hm
    exact Or.inl ⟨m₂, hm₂⟩
  | getDenied k₀ hdb hph =>
    exact Or.inr (List.mem_append.mpr (Or.inr (release_mem_abortEvs s)))
  | getInvalid k₀ hdb hph =>
    exact Or.inl ⟨m, hm⟩
  | getReadAbort k₀ hdb hph =>
    exact Or.inr (List.mem_append.mpr (Or.inr (release_mem_abortEvs _)))
  | putOk k₀ val₀ before₀ hdb hph =>
    obtain ⟨m₂, hm₂⟩ := mem_acquireLocks_all (k' := k₀) (m' := .Exclusive) hm
    exact Or.inl ⟨m₂, hm₂⟩
  | putDenied k₀ hdb hph =>
    exact Or.inr (List.mem_append.mpr (Or.inr (release_mem_abortEvs s)))
  | putInvalid k₀ hdb hph =>
    exact Or.inl ⟨m, hm⟩
  | putLeafReject k₀ before₀ hdb hph =>
    obtain ⟨m₂, hm₂⟩ := mem_acquireLocks_all (k' := k₀) (m' := .Exclusive) hm
    exact Or.inl ⟨m₂, hm₂⟩
  | putLookupAbort k₀ hdb hph =>
    exact Or.inr (List.mem_append.mpr (Or.inr (release_mem_abortEvs _)))
  | putAppendAbort k₀ before₀ hdb hph =>
    exact Or.inr (List.mem_append.mpr (Or.inr (release_mem_abortEvs _)))
  | putM3 k₀ val₀ before₀ hdb hph =>
    exact Or.inr (List.mem_append.mpr (Or.inr (release_mem_abortEvs _)))
  | deleteOk k₀ before₀ hdb hph =>
    obtain ⟨m₂, hm₂⟩ := mem_acquireLocks_all (k' := k₀) (m' := .Exclusive) hm
    exact Or.inl ⟨m₂, hm₂⟩
  | deleteMissing k₀ hdb hph =>
    obtain ⟨m₂, hm₂⟩ := mem_acquireLocks_all (k' := k₀) (m' := .Exclusive) hm
    exact Or.inl ⟨m₂, hm₂⟩
  | deleteDenied k₀ hdb hph =>
    exact Or.inr (List.mem_append.mpr (Or.inr (release_mem_abortEvs s)))
  | deleteInvalid k₀ hdb hph =>
    exact Or.inl ⟨m, hm⟩
  | deleteLookupAbort k₀ hdb hph =>
    exact Or.inr (List.mem_append.mpr (Or.inr (release_mem_abortEvs _)))
  | deleteAppendAbort k₀ before₀ hdb hph =>
    exact Or.inr (List.mem_append.mpr (Or.inr (release_mem_abortEvs _)))
  | deleteM3 k₀ before₀ hdb hph =>
    exact Or.inr (List.mem_append.mpr (Or.inr (release_mem_abortEvs _)))
  | scanOk ks vals hdb hph hlen =>
    exact Or.inl (scanAcq_mem hm)
  | scanDenied ks kd hdb hph =>
    exact Or.inr (List.mem_append.mpr (Or.inr (release_mem_abortEvs _)))
  | scanInvalid hdb hph =>
    exact Or.inl ⟨m, hm⟩
  | scanEmpty hdb hph =>
    exact Or.inl ⟨m, hm⟩
  | scanTreeAbort ks kf hdb hph =>
    exact Or.inr (List.mem_append.mpr (Or.inr (release_mem_abortEvs _)))
  | commitRW hdb hph hne =>
    exact Or.inr (by simp)
  | commitRO hdb hph hempty =>
    exact Or.inr (by simp)
  | rollback hdb hph =>
    exact Or.inr (List.mem_append.mpr (Or.inr (release_mem_abortEvs s)))
  | forceAbort hph =>
    exact Or.inr (List.mem_append.mpr (Or.inr (release_mem_abortEvs s)))

/-- Corollary: a step without a release loses no lock. -/
theorem no_release_no_loss {s s' : TxLocal} {evs : List Ev}
    {k : ByteArray} {m : LockMode} (h : TStep s s' evs)
    (hrel : Ev.ReleaseAll ∉ evs) (hm : (k, m) ∈ s.locks) :
    ∃ m', (k, m') ∈ s'.locks := by
  rcases locks_held_to_end h hm with hleft | hright
  · exact hleft
  · exact absurd hright hrel

/-- ITEM (6) HEADLINE — the `put` leaf-limit rejection path
(Tx.lean lines 242–245): the check runs after the exclusive lock
is taken and the before-image read, leaving the transaction
Active and holding X with WAL and write set unchanged. It is the
only path combining a validation rejection with a tree read. -/
theorem leafReject_audit {s s' : TxLocal} {evs : List Ev}
    (h : TStep s s' evs) (hval : Ev.ValidationReject ∈ evs)
    (hread : ∃ k, Ev.TreeRead k ∈ evs) :
    s'.phase = .Active ∧
      ∃ k, s'.locks = acquireLocks s.locks k .Exclusive ∧
        s'.wal = s.wal ∧ s'.writeSet = s.writeSet ∧
        (k, .Exclusive) ∈ s'.locks := by
  cases h with
  | blocked hdb =>
    obtain ⟨k₀, hk₀⟩ := hread
    simp at hk₀
  | getOk k₀ v hdb hph =>
    simp at hval
  | getDenied k₀ hdb hph =>
    obtain ⟨k₁, hk₁⟩ := hread
    rw [List.mem_append] at hk₁
    rcases hk₁ with hpre | htail
    · simp at hpre
    · exact absurd htail (treeRead_notin_abortEvs s k₁)
  | getInvalid k₀ hdb hph =>
    obtain ⟨k₁, hk₁⟩ := hread
    simp at hk₁
  | getReadAbort k₀ hdb hph =>
    rw [List.mem_append] at hval
    rcases hval with hpre | htail
    · simp at hpre
    · exact absurd htail (validation_notin_abortEvs _)
  | putOk k₀ val₀ before₀ hdb hph =>
    simp at hval
  | putDenied k₀ hdb hph =>
    obtain ⟨k₁, hk₁⟩ := hread
    rw [List.mem_append] at hk₁
    rcases hk₁ with hpre | htail
    · simp at hpre
    · exact absurd htail (treeRead_notin_abortEvs s k₁)
  | putInvalid k₀ hdb hph =>
    obtain ⟨k₁, hk₁⟩ := hread
    simp at hk₁
  | putLeafReject k₀ before₀ hdb hph =>
    obtain ⟨k₁, hk₁⟩ := hread
    simp at hk₁
    subst hk₁
    exact ⟨hph, k₁, rfl, rfl, rfl, acquired_mem_exclusive⟩
  | putLookupAbort k₀ hdb hph =>
    rw [List.mem_append] at hval
    rcases hval with hpre | htail
    · simp at hpre
    · exact absurd htail (validation_notin_abortEvs _)
  | putAppendAbort k₀ before₀ hdb hph =>
    rw [List.mem_append] at hval
    rcases hval with hpre | htail
    · simp at hpre
    · exact absurd htail (validation_notin_abortEvs _)
  | putM3 k₀ val₀ before₀ hdb hph =>
    rw [List.mem_append] at hval
    rcases hval with hpre | htail
    · simp at hpre
    · exact absurd htail (validation_notin_abortEvs _)
  | deleteOk k₀ before₀ hdb hph =>
    simp at hval
  | deleteMissing k₀ hdb hph =>
    simp at hval
  | deleteDenied k₀ hdb hph =>
    obtain ⟨k₁, hk₁⟩ := hread
    rw [List.mem_append] at hk₁
    rcases hk₁ with hpre | htail
    · simp at hpre
    · exact absurd htail (treeRead_notin_abortEvs s k₁)
  | deleteInvalid k₀ hdb hph =>
    obtain ⟨k₁, hk₁⟩ := hread
    simp at hk₁
  | deleteLookupAbort k₀ hdb hph =>
    rw [List.mem_append] at hval
    rcases hval with hpre | htail
    · simp at hpre
    · exact absurd htail (validation_notin_abortEvs _)
  | deleteAppendAbort k₀ before₀ hdb hph =>
    rw [List.mem_append] at hval
    rcases hval with hpre | htail
    · simp at hpre
    · exact absurd htail (validation_notin_abortEvs _)
  | deleteM3 k₀ before₀ hdb hph =>
    rw [List.mem_append] at hval
    rcases hval with hpre | htail
    · simp at hpre
    · exact absurd htail (validation_notin_abortEvs _)
  | scanOk ks vals hdb hph hlen =>
    rw [List.mem_append] at hval
    rcases hval with hc | hks
    · simp at hc
    · exact absurd hks (validation_notin_scanOkEvs ks)
  | scanDenied ks kd hdb hph =>
    rw [List.mem_append] at hval
    rcases hval with hpre | habort
    · rw [List.mem_append] at hpre
      rcases hpre with hscan | htail
      · rw [List.mem_append] at hscan
        rcases hscan with hc | hks
        · simp at hc
        · exact absurd hks (validation_notin_scanOkEvs ks)
      · simp at htail
    · exact absurd habort (validation_notin_abortEvs _)
  | scanInvalid hdb hph =>
    obtain ⟨k₁, hk₁⟩ := hread
    simp at hk₁
  | scanEmpty hdb hph =>
    obtain ⟨k₁, hk₁⟩ := hread
    simp at hk₁
  | scanTreeAbort ks kf hdb hph =>
    rw [List.mem_append] at hval
    rcases hval with hpre | habort
    · rw [List.mem_append] at hpre
      rcases hpre with hscan | htail
      · rw [List.mem_append] at hscan
        rcases hscan with hc | hks
        · simp at hc
        · exact absurd hks (validation_notin_scanOkEvs ks)
      · simp at htail
    · exact absurd habort (validation_notin_abortEvs _)
  | commitRW hdb hph hne =>
    simp at hval
  | commitRO hdb hph hempty =>
    simp at hval
  | rollback hdb hph =>
    obtain ⟨k₁, hk₁⟩ := hread
    rw [List.mem_append] at hk₁
    rcases hk₁ with hpre | htail
    · simp at hpre
    · exact absurd htail (treeRead_notin_abortEvs s k₁)
  | forceAbort hph =>
    obtain ⟨k₁, hk₁⟩ := hread
    rw [List.mem_append] at hk₁
    rcases hk₁ with hpre | htail
    · simp at hpre
    · exact absurd htail (treeRead_notin_abortEvs s k₁)

/-- ITEM (4) HEADLINE (abort half) — a releasing step is either a
clean commit or an abort covering its whole write set with undo
events before the release. -/
theorem abort_undo_then_release {s s' : TxLocal} {evs : List Ev}
    (h : TStep s s' evs) (hrel : Ev.ReleaseAll ∈ evs) :
    ((∀ e ∈ s.writeSet, Ev.UndoOne e.1 ∈ evs) ∧ s'.phase = .Aborted) ∨
      s'.phase = .Committed := by
  cases h with
  | blocked hdb =>
    simp at hrel
  | getOk k₀ v hdb hph =>
    simp at hrel
  | getDenied k₀ hdb hph =>
    exact Or.inl (⟨fun e he =>
      List.mem_append.mpr (Or.inr (abort_undo_covers he)), rfl⟩)
  | getInvalid k₀ hdb hph =>
    simp at hrel
  | getReadAbort k₀ hdb hph =>
    exact Or.inl (⟨fun e he =>
      List.mem_append.mpr (Or.inr (abort_undo_covers he)), rfl⟩)
  | putOk k₀ val₀ before₀ hdb hph =>
    simp at hrel
  | putDenied k₀ hdb hph =>
    exact Or.inl (⟨fun e he =>
      List.mem_append.mpr (Or.inr (abort_undo_covers he)), rfl⟩)
  | putInvalid k₀ hdb hph =>
    simp at hrel
  | putLeafReject k₀ before₀ hdb hph =>
    simp at hrel
  | putLookupAbort k₀ hdb hph =>
    exact Or.inl (⟨fun e he =>
      List.mem_append.mpr (Or.inr (abort_undo_covers he)), rfl⟩)
  | putAppendAbort k₀ before₀ hdb hph =>
    exact Or.inl (⟨fun e he =>
      List.mem_append.mpr (Or.inr (abort_undo_covers he)), rfl⟩)
  | putM3 k₀ val₀ before₀ hdb hph =>
    exact Or.inl (⟨fun e he =>
      List.mem_append.mpr (Or.inr (abort_undo_covers
        (mem_putMid_writeSet he))), rfl⟩)
  | deleteOk k₀ before₀ hdb hph =>
    simp at hrel
  | deleteMissing k₀ hdb hph =>
    simp at hrel
  | deleteDenied k₀ hdb hph =>
    exact Or.inl (⟨fun e he =>
      List.mem_append.mpr (Or.inr (abort_undo_covers he)), rfl⟩)
  | deleteInvalid k₀ hdb hph =>
    simp at hrel
  | deleteLookupAbort k₀ hdb hph =>
    exact Or.inl (⟨fun e he =>
      List.mem_append.mpr (Or.inr (abort_undo_covers he)), rfl⟩)
  | deleteAppendAbort k₀ before₀ hdb hph =>
    exact Or.inl (⟨fun e he =>
      List.mem_append.mpr (Or.inr (abort_undo_covers he)), rfl⟩)
  | deleteM3 k₀ before₀ hdb hph =>
    exact Or.inl (⟨fun e he =>
      List.mem_append.mpr (Or.inr (abort_undo_covers
        (mem_delMid_writeSet he))), rfl⟩)
  | scanOk ks vals hdb hph hlen =>
    rw [List.mem_append] at hrel
    rcases hrel with hc | hks
    · simp at hc
    · exact absurd hks (release_notin_scanOkEvs ks)
  | scanDenied ks kd hdb hph =>
    exact Or.inl (⟨fun e he =>
      List.mem_append.mpr (Or.inr (abort_undo_covers he)), rfl⟩)
  | scanInvalid hdb hph =>
    simp at hrel
  | scanEmpty hdb hph =>
    simp at hrel
  | scanTreeAbort ks kf hdb hph =>
    exact Or.inl (⟨fun e he =>
      List.mem_append.mpr (Or.inr (abort_undo_covers he)), rfl⟩)
  | commitRW hdb hph hne =>
    exact Or.inr rfl
  | commitRO hdb hph hempty =>
    exact Or.inr rfl
  | rollback hdb hph =>
    exact Or.inl (⟨fun e he =>
      List.mem_append.mpr (Or.inr (abort_undo_covers he)), rfl⟩)
  | forceAbort hph =>
    exact Or.inl (⟨fun e he =>
      List.mem_append.mpr (Or.inr (abort_undo_covers he)), rfl⟩)

/-- Every step ends Committed, Aborted, or with the phase it
started in (only commit/abort move the phase). -/
theorem step_phase {s s' : TxLocal} {evs : List Ev} (h : TStep s s' evs) :
    s'.phase = .Committed ∨ s'.phase = .Aborted ∨ s'.phase = s.phase := by
  cases h with
  | blocked hdb => exact Or.inr (Or.inr rfl)
  | getOk k₀ v hdb hph => exact Or.inr (Or.inr rfl)
  | getDenied k₀ hdb hph => exact Or.inr (Or.inl rfl)
  | getInvalid k₀ hdb hph => exact Or.inr (Or.inr rfl)
  | getReadAbort k₀ hdb hph => exact Or.inr (Or.inl rfl)
  | putOk k₀ val₀ before₀ hdb hph => exact Or.inr (Or.inr rfl)
  | putDenied k₀ hdb hph => exact Or.inr (Or.inl rfl)
  | putInvalid k₀ hdb hph => exact Or.inr (Or.inr rfl)
  | putLeafReject k₀ before₀ hdb hph => exact Or.inr (Or.inr rfl)
  | putLookupAbort k₀ hdb hph => exact Or.inr (Or.inl rfl)
  | putAppendAbort k₀ before₀ hdb hph => exact Or.inr (Or.inl rfl)
  | putM3 k₀ val₀ before₀ hdb hph => exact Or.inr (Or.inl rfl)
  | deleteOk k₀ before₀ hdb hph => exact Or.inr (Or.inr rfl)
  | deleteMissing k₀ hdb hph => exact Or.inr (Or.inr rfl)
  | deleteDenied k₀ hdb hph => exact Or.inr (Or.inl rfl)
  | deleteInvalid k₀ hdb hph => exact Or.inr (Or.inr rfl)
  | deleteLookupAbort k₀ hdb hph => exact Or.inr (Or.inl rfl)
  | deleteAppendAbort k₀ before₀ hdb hph => exact Or.inr (Or.inl rfl)
  | deleteM3 k₀ before₀ hdb hph => exact Or.inr (Or.inl rfl)
  | scanOk ks vals hdb hph hlen => exact Or.inr (Or.inr rfl)
  | scanDenied ks kd hdb hph => exact Or.inr (Or.inl rfl)
  | scanInvalid hdb hph => exact Or.inr (Or.inr rfl)
  | scanEmpty hdb hph => exact Or.inr (Or.inr rfl)
  | scanTreeAbort ks kf hdb hph => exact Or.inr (Or.inl rfl)
  | commitRW hdb hph hne => exact Or.inl rfl
  | commitRO hdb hph hempty => exact Or.inl rfl
  | rollback hdb hph => exact Or.inr (Or.inl rfl)
  | forceAbort hph => exact Or.inr (Or.inl rfl)

-- ------------------------------------------------------------------
-- Section 7: per-path exhibits (the audit, constructively).
-- ------------------------------------------------------------------

/-- `put`'s write path exists with the write-ahead order. -/
theorem putOk_effect (s : TxLocal) (k val : ByteArray) (before : Option ByteArray)
    (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
    ∃ s' evs, TStep s s' evs ∧
      Precedes (Ev.LockReq k .Exclusive true) (Ev.TreeWrite k) evs ∧
      Precedes (Ev.WalAppend (.Update k before (some val))) (Ev.TreeWrite k) evs ∧
      Precedes (Ev.WalAppend (.Update k before (some val)))
        (Ev.WriteSetPush k before) evs ∧
      (k, before) ∈ s'.writeSet := by
  exact ⟨putMid s k val before,
    [Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k,
     Ev.WalAppend (.Update k before (some val)),
     Ev.WriteSetPush k before, Ev.TreeWrite k],
    TStep.putOk s k val before hdb hph,
    ⟨[Ev.CheckUsable],
      [Ev.TreeRead k, Ev.WalAppend (.Update k before (some val)),
       Ev.WriteSetPush k before], [], rfl⟩,
    ⟨[Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k],
      [Ev.WriteSetPush k before], [], rfl⟩,
    ⟨[Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k],
      [], [Ev.TreeWrite k], rfl⟩,
    mem_putMid s k val before⟩

/-- The read-write commit exists with append → flush → release order. -/
theorem commitRW_effect (s : TxLocal)
    (hdb : s.dbUsable = true) (hph : s.phase = .Active)
    (hne : s.writeSet ≠ []) :
    ∃ s' evs, TStep s s' evs ∧ s'.phase = .Committed ∧
      s'.wal = s.wal ++ [.Commit] ∧ s'.locks = [] ∧
      Precedes (Ev.WalAppend .Commit) Ev.FlushPastEnd evs ∧
      Precedes Ev.FlushPastEnd Ev.ReleaseAll evs := by
  exact ⟨{ s with phase := .Committed, locks := [], wal := s.wal ++ [.Commit] },
    [Ev.CheckUsable, Ev.WalAppend .Commit, Ev.FlushPastEnd,
     Ev.ReleaseAll, Ev.ToCommitted],
    TStep.commitRW s hdb hph hne, rfl, rfl, rfl,
    ⟨[Ev.CheckUsable], [], [Ev.ReleaseAll, Ev.ToCommitted], rfl⟩,
    ⟨[Ev.CheckUsable, Ev.WalAppend .Commit], [], [Ev.ToCommitted], rfl⟩⟩

/-- The read-only commit exists and appends nothing. -/
theorem commitRO_effect (s : TxLocal)
    (hdb : s.dbUsable = true) (hph : s.phase = .Active)
    (hempty : s.writeSet = []) :
    ∃ s' evs, TStep s s' evs ∧ s'.phase = .Committed ∧ s'.wal = s.wal ∧
      s'.locks = [] ∧ Ev.ReleaseAll ∈ evs ∧
      ∀ r, Ev.WalAppend r ∉ evs := by
  refine ⟨{ s with phase := .Committed, locks := [] },
    [Ev.CheckUsable, Ev.ReleaseAll, Ev.ToCommitted],
    TStep.commitRO s hdb hph hempty, rfl, rfl, rfl,
    List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))), ?_⟩
  intro r
  simp

/-- The scan-denial abort exists: reads unchanged (partial
discarded), locks released. -/
theorem scanDenied_effect (s : TxLocal) (ks : List ByteArray) (kd : ByteArray)
    (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
    ∃ s' evs, TStep s s' evs ∧ s'.phase = .Aborted ∧ s'.reads = s.reads ∧
      s'.locks = [] ∧ Ev.DiscardPartial ∈ evs ∧ Ev.ReleaseAll ∈ evs := by
  refine ⟨abortOf (scanMid s ks),
    [Ev.CheckUsable] ++ scanOkEvs ks ++
      [Ev.LockReq kd .Shared false, Ev.DiscardPartial] ++
      abortEvs (scanMid s ks),
    TStep.scanDenied s ks kd hdb hph, rfl, rfl, rfl, ?_, ?_⟩
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))
  · exact List.mem_append.mpr (Or.inr (release_mem_abortEvs _))

/-- The leaf-limit rejection exists with the audited footprint. -/
theorem leafReject_effect (s : TxLocal) (k : ByteArray) (before : Option ByteArray)
    (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
    ∃ s' evs, TStep s s' evs ∧ s'.phase = .Active ∧ s'.wal = s.wal ∧
      s'.writeSet = s.writeSet ∧ (k, .Exclusive) ∈ s'.locks ∧
      Ev.ValidationReject ∈ evs ∧ Ev.TreeRead k ∈ evs := by
  refine ⟨afterAcq s k .Exclusive,
    [Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k,
     Ev.ValidationReject],
    TStep.putLeafReject s k before hdb hph, hph, rfl, rfl, acquired_mem_exclusive, ?_, ?_⟩
  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
      (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))
  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
      (List.mem_cons.mpr (Or.inl rfl)))))

/-- The M3 forced abort exists: the pushed entry is undone. -/
theorem putM3_effect (s : TxLocal) (k val : ByteArray) (before : Option ByteArray)
    (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
    ∃ s' evs, TStep s s' evs ∧ s'.phase = .Aborted ∧
      (k, before) ∈ s'.writeSet ∧ Ev.UndoOne k ∈ evs ∧
      Ev.ReleaseAll ∈ evs := by
  refine ⟨abortOf (putMid s k val before),
    [Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k,
     Ev.WalAppend (.Update k before (some val)),
     Ev.WriteSetPush k before, Ev.TreeFail k] ++
     abortEvs (putMid s k val before),
    TStep.putM3 s k val before hdb hph, rfl,
    show (k, before) ∈ s.writeSet ++ [(k, before)] from
      List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)),
    List.mem_append.mpr (Or.inr (abort_undo_covers (s := putMid s k val before)
      (e := (k, before)) (show (k, before) ∈ s.writeSet ++ [(k, before)] from
        List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))),
    List.mem_append.mpr (Or.inr (release_mem_abortEvs _))⟩

/-- The `delete_` M3 forced abort exists (mirror of `putM3`). -/
theorem deleteM3_effect (s : TxLocal) (k : ByteArray) (before : Option ByteArray)
    (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
    ∃ s' evs, TStep s s' evs ∧ s'.phase = .Aborted ∧
      (k, before) ∈ s'.writeSet ∧ Ev.UndoOne k ∈ evs ∧
      Ev.ReleaseAll ∈ evs := by
  refine ⟨abortOf (delMid s k before),
    [Ev.CheckUsable, Ev.LockReq k .Exclusive true, Ev.TreeRead k,
     Ev.WalAppend (.Update k before none),
     Ev.WriteSetPush k before, Ev.TreeFail k] ++
     abortEvs (delMid s k before),
    TStep.deleteM3 s k before hdb hph, rfl,
    show (k, before) ∈ s.writeSet ++ [(k, before)] from
      List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)),
    List.mem_append.mpr (Or.inr (abort_undo_covers (s := delMid s k before)
      (e := (k, before)) (show (k, before) ∈ s.writeSet ++ [(k, before)] from
        List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))),
    List.mem_append.mpr (Or.inr (release_mem_abortEvs _))⟩

/-- Explicit rollback exists with full undo coverage + release. -/
theorem rollback_effect (s : TxLocal)
    (hdb : s.dbUsable = true) (hph : s.phase = .Active) :
    ∃ s' evs, TStep s s' evs ∧ s'.phase = .Aborted ∧ s'.locks = [] ∧
      (∀ e ∈ s.writeSet, Ev.UndoOne e.1 ∈ evs) ∧ Ev.ReleaseAll ∈ evs := by
  refine ⟨abortOf s, [Ev.CheckUsable] ++ abortEvs s,
    TStep.rollback s hdb hph, rfl, rfl, ?_, ?_⟩
  · intro e he
    exact List.mem_append.mpr (Or.inr (abort_undo_covers he))
  · exact List.mem_append.mpr (Or.inr (release_mem_abortEvs s))

-- ------------------------------------------------------------------
-- Section 8: bridge to the lock-manager facts.
-- ------------------------------------------------------------------

/-- Our release steps ARE `LockFacts` tx-end steps: the per-tx
`locks := []` footprint is the projection of
`releaseKeys` over this transaction's keys
(`releaseLocks`, Tx.lean lines 97–102, funnels every commit/abort
release through one loop — the only caller of `releaseAll`). -/
theorem release_is_txend (s : LockState) (tx : TxId)
    (keys : List ByteArray) :
    LStep s (releaseKeys s tx keys) .TxEnd :=
  LStep.txEnd s tx keys

/-- Hence `step_removal_txend` (every holder-removing
step is `.TxEnd`) covers the same releases `locks_held_to_end`
is about: the tx-end step over this transaction's keys exhibits
its label characterization. -/
theorem release_covers_removal {s : LockState} {tx : TxId}
    {keys : List ByteArray} {key : ByteArray} {t : TxId}
    (hbefore : ∃ m, (t, m) ∈ holdersAt s key)
    (hafter : ∀ m, (t, m) ∉
      holdersAt (releaseKeys s tx keys) key) :
    ∃ l, LStep s (releaseKeys s tx keys) l ∧
      l = LLabel.TxEnd := by
  exact ⟨_, LStep.txEnd s tx keys,
    step_removal_txend (LStep.txEnd s tx keys) key t
      hbefore hafter⟩

end JomoDB.Proofs

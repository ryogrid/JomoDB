/-
Stage 6 — Theorem A assembly, item 8: the scan completion-point
ordering argument (the refinement obligation recorded in the
docstring of `Step.scanOk`, Proofs/Model.lean lines 480–497).

THE OBLIGATION. In the code, `Tx.scanRange` does NOT take its
locks atomically. It walks the tree leaf by leaf and, for each
entry, FIRST attempts a Shared lock on that entry's key and
only THEN copies the entry into the result buffer:

  * `JomoDB/Tx.lean:343` — `Tx.scanRange` (its docstring at
    Tx.lean:337–342 states the discipline: "A shared lock is
    taken on each key at the moment the scan copies it out of
    its leaf …; a denial stops the scan, aborts the
    transaction, and discards the partial result").
  * `JomoDB/Tx.lean:361–367` — the visitor passed to
    `Tree.scanRangeVisit`: at line 362 it runs
    `acquireLock inner sref k .Shared`; on success (line 363)
    it pushes the copied entry `{ key := k, value := v }` into
    the output array and returns `true` (continue); on denial
    (lines 365–367) it sets the `denied` flag and returns
    `false` (stop the scan).
  * `JomoDB/Tx.lean:373–376` — after the walk, if `denied` is
    set the transaction is aborted (`abortTransaction`,
    line 374) and `Error.TxAborted` is returned (line 375);
    the partially filled `out` array is NEVER returned. The
    only success return is line 376, reached when no key was
    denied. (A tree error mid-scan likewise aborts, lines
    368–371.)
  * `JomoDB/Tree.lean:941–955` — `Tree.scanRangeVisit`, and
    `JomoDB/Tree.lean:889` — its loop `scanLoop`. The loop is
    latch-coupled: the current leaf's `PageGuard` (a read
    latch) is held on entry (docstring at Tree.lean:884–888:
    "moving right fetches the next leaf while the current one
    is still held and releases the current one only after the
    fetch has latched the next (coupling)"), and each entry is
    copied out and handed to the visitor WHILE its leaf is
    still latched (Tree.lean:911–913: "Copy the entry out and
    hand it to the visitor while this leaf is still latched";
    `scanRangeVisit`'s own docstring at Tree.lean:936–940 says
    the same). So, for any single key, the lock attempt and
    the copy-out of that key happen inside one latch-held
    interval in which no writer can be modifying that leaf:
    a writer of the key would need the leaf's write latch.

The model, by contrast, takes all the Shared locks in ONE
atomic step (`Step.scanOk`) whose result is
`scanEntries s.content start end_` — the content of the
PRE-state, over the range. This module writes down why that
atomic step is a sound abstraction of the code's incremental
scan, and proves the two load-bearing model-level facts the
argument rests on:

  1. `scanOk_no_other_writer` — at the moment of a successful
     model scan step, NO other transaction holds Exclusive on
     any returned key in the pre-state. (Route: `scanOk`'s
     hypothesis `hLock` gives `canAcquire … .Shared = true`
     for each returned entry; Stage 3's
     `compat_of_canAcquire` + `compat_other` turn that into
     "every other holder of the key is Shared".)

  2. `scanOk_persists_no_other_writer` — after the scan step,
     in ANY continuation execution containing no label that
     ends the scanner, the scanner still holds every returned
     key (Shared, or the Exclusive it already held), and no
     other transaction holds Exclusive on any returned key at
     the end of the continuation. (Route:
     `TxScan.scanOk_locks_all_returned` for the holding at the
     scan's completion point, `TxReadWrite.
     holder_persists_execution` for hold-to-end, and
     `ConflictFree` — conflict-freedom of the lock table —
     transported over the continuation by the preservation
     lemmas proved below: `step_conflictFree_scan` and
     `execution_conflictFree`. No sibling lemma in-tree
     transported `ConflictFree` over `Execution`, so this
     module proves that transport itself, including the
     fold-preservation lemma `foldl_scanAcquire_conflictFree`
     for the `scanOk` lock fold; consequently the only
     conflict-freedom hypothesis needed is `ConflictFree
     s.locks` of the PRE-scan state, which Stage 6's invariant
     induction maintains from the initial state — it is NOT
     assumed of the post-scan state.)

THE COMPLETION-POINT ORDERING ARGUMENT. Consider a scan by
transaction `tx` that SUCCEEDS in the code (the denied case is
disposed of first, below), and fix one returned entry `(k, v)`.
Let the "copy-out of `k`" be the moment, inside the latch-held
interval for `k`'s leaf, at which the visitor at Tx.lean:362
successfully acquires Shared on `k` and copies `v` out
(Tx.lean:363). Let `w ≠ tx` be any other transaction that
writes `k` (Put/Delete — both take Exclusive on `k`). Exactly
one of three cases holds, relative to the copy-out of `k`:

  (a) `w` STILL HOLDS Exclusive on `k` when the scanner
      reaches `k`. Then the scanner's Shared request conflicts
      with `w`'s Exclusive holding: `LockManager.tryAcquire`
      denies it (NoWait — there is no waiting and no third
      outcome; Stage 3's `acquireTable_granted_iff` /
      `acquireTable_denied`). In the code the visitor returns
      `false` (Tx.lean:365–367), the walk stops, and
      Tx.lean:373–375 aborts the scanner and returns
      `Error.TxAborted` — the partial result is discarded and
      NO scan result is produced at all. In the model this is
      exactly the `Step.scanDenied` constructor (the F4 path
      audited in Stage 4, `Proofs/TxScan.lean`): some returned
      key has `canAcquire … .Shared = false`, the step is
      labelled `.denied tx`, and the post-state is
      `abortState s tx info`. So case (a) never contributes a
      returned entry: a successful scan's every returned key
      was, at its copy-out, NOT exclusively held by another
      transaction — the model-level content of this is
      `scanOk_no_other_writer` (fact 1 above), which is
      precisely the contrapositive at the atomic step.

  (b) `w` COMMITTED BEFORE the copy-out of `k` (or never wrote
      `k`). Committing releases all of `w`'s locks
      (`commitState` / `LockManager.releaseAll`), so at the
      copy-out nothing of `w`'s blocks the Shared request, and
      — because the copy-out happens under the leaf's read
      latch, which excludes any concurrent in-leaf
      modification — the value copied is the value `w`'s
      commit left in the tree: `w`'s committed value for `k`
      (composed with any earlier committed writers, in commit
      order). An UNCOMMITTED writer cannot be the source of
      `v`: while uncommitted it still holds Exclusive (case
      (a) applies), and its in-tree write is exactly what its
      Exclusive holding protects. This is the no-dirty-reads
      content for scans.

  (c) `w` STARTS (attempts its Exclusive acquisition on `k`)
      AFTER the copy-out of `k` but before the scan completes.
      The scanner now holds Shared on `k` — it acquired it at
      the copy-out and, by hold-to-end, keeps it until the
      scanner itself ends (commit/rollback/denial/forced
      abort are the only steps that release a transaction's
      locks). `w`'s Exclusive request conflicts with the
      scanner's held Shared, so `tryAcquire` denies it and
      `w` ABORTS (NoWait): `w` cannot change `k` at any point
      between the copy-out and the scan's completion. Hence
      the value of `k` at the scan's completion point is still
      the copied value `v`. The model-level content of this is
      `scanOk_persists_no_other_writer` (fact 2 above): the
      scanner's holdings persist to its end, and conflict-
      freedom turns "the scanner holds `k`" into "no other
      transaction holds Exclusive on `k`" at every later state
      up to the scanner's end — and any writer that acquired
      Exclusive would have to HOLD it at the moment of its
      write step, so no write to `k` by another transaction
      occurs in that interval at all.

CONCLUSION. Order the whole scan atomically at its COMPLETION
point (the moment the last copy-out has happened and
Tx.lean:376 returns the buffer). By case (b), every returned
entry's value is the value left by the last writer of its key
to commit before that key's copy-out; by case (c), no writer
changes any returned key between its copy-out and completion,
so that value is still the key's value at completion; by case
(a), the alternative — a value read out from under a live
Exclusive holder — produces no result at all. Therefore every
returned entry equals the committed state at the completion
point (a transaction's own earlier writes included, via its
own holdings, exactly as the model's content already reflects
them). That is exactly what the model's single atomic
`Step.scanOk` step asserts — its result is `scanEntries` of
one state, taken together with all its Shared locks — and it
is exactly the form Theorem A consumes: `NoDirtyReads`' scan
clause (Proofs/Model.lean, `NoDirtyReads`) requires each
returned `(k, v)` to equal `readExpected` of the committed
prefix at that point, and `NoNonRepeatableReads` constrains
re-reads of keys actually read. One boundary is NOT claimed
and needs none: a key INSERTED AND COMMITTED by another
transaction mid-scan, whose copy-out the scanner has not yet
reached (or which lies in a leaf not yet visited), may appear
in the result although it was absent when the scan began, and
a key inserted into an already-visited leaf may be missed.
These are membership differences — PHANTOMS. They are
permitted by the ANSI REPEATABLE READ statement of Theorem A
(Ryo's confirmed reading, Proofs/Model.lean header), which
constrains only the VALUES of returned entries, never the
membership of a re-read range beyond the keys actually read;
at the lock level the same boundary is Stage 4's proved
`scanOk_locks_only_returned` (a scan takes no lock on a key it
does not return, in particular on a not-yet-existing key, so a
later insert conflicts with nothing).

WHAT THIS MODULE DOES NOT PROVE. The latch-coupling fact
itself — that the visitor's lock attempt and copy-out for a
key execute while that key's leaf is read-latched, so no
writer can interleave INTO the copy-out of a key — is a
code-level discipline fact about `Tree.scanLoop` /
`PageGuard`, verified by the inspection cited above
(Tree.lean:884–888, 911–913, 936–940) and covered, insofar as
it concerns atomicity of the implementation's critical
sections, by the single platform assumption
`PlatformMutexAtomicity`. It is not, and is not presented as,
a theorem of this module. The theorems below are the
model-level facts (1) and (2); the ordering argument above is
the written refinement argument connecting them, and the code,
to the model's atomic `scanOk` step.
-/
import Proofs.Model
import Proofs.LockManager
import Proofs.TxReadWrite
import Proofs.TxScan
import Proofs.TxCoverage

namespace JomoDB.Proofs

open JomoDB
open JomoDB.Proofs.Model

-- ------------------------------------------------------------------
-- Auxiliary: conflict-freedom transport over steps/executions.
-- ------------------------------------------------------------------

/-- A Shared `canAcquire` fact for `tx` on `k` survives `tx`'s
own Shared acquire on any key `k'`: at `k'` the new holder list
is the old one (a Shared `updEntry` map is the identity) plus
possibly `tx`'s own appended entry, which is compatible with
itself; at every other key nothing changes. -/
theorem canAcquire_shared_preserved_by_own_shared
    {locks : LockTable} {tx : TxId} {k k' : Key}
    (h : canAcquire locks tx k .Shared = true) :
    canAcquire (lockAcquire locks tx k' .Shared) tx k .Shared = true := by
  rw [canAcquire_eq_all_compat] at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro p hp
  by_cases hkk : k = k'
  · subst hkk
    rw [lockAcquire_holders_self] at hp
    unfold listAcquire at hp
    by_cases hself : (holders locks k).any (fun q => q.1 == tx) = true
    · rw [if_pos hself, map_updEntry_shared] at hp
      exact h p hp
    · rw [if_neg hself, List.mem_append] at hp
      rcases hp with hp | hp
      · exact h p hp
      · have hpe : p = (tx, .Shared) := by simpa using hp
        rw [hpe]
        simp [compatEntry]
  · have hkf : (k == k') = false := by simp [hkk]
    rw [lockAcquire_holders_other hkf] at hp
    exact h p hp

/-- The `scanOk` lock fold preserves conflict-freedom: folding
Shared acquires by `tx` over the returned entries, each of
which was Shared-acquirable in the pre-fold table (and, by the
lemma above, remains so as the fold proceeds). -/
theorem foldl_scanAcquire_conflictFree {tx : TxId} :
    ∀ (es : List (Key × Value)) {locks : LockTable},
      ConflictFree locks →
      (∀ e ∈ es, canAcquire locks tx e.1 .Shared = true) →
      ConflictFree
        (es.foldl (fun ls e => lockAcquire ls tx e.1 .Shared) locks) := by
  intro es
  induction es with
  | nil => intro locks hCF _; exact hCF
  | cons e es ih =>
    intro locks hCF hcan
    simp only [List.foldl_cons]
    apply ih
    · exact conflictFree_lockAcquire (hcan e List.mem_cons_self) hCF
    · intro e' he'
      exact canAcquire_shared_preserved_by_own_shared
        (hcan e' (List.mem_cons_of_mem e he'))

/-- Conflict-freedom survives an abort state: its lock table
is `lockReleaseAll` of the pre-state's. -/
theorem conflictFree_abortState_scan {s : State} {tx : TxId}
    {info : TxInfo} (hCF : ConflictFree s.locks) :
    ConflictFree (abortState s tx info).locks := by
  intro k p hp q hq hne
  rw [abortState_locks] at hp hq
  exact conflictFree_lockReleaseAll hCF k p hp q hq hne

/-- Conflict-freedom survives a commit state: its lock table
is `lockReleaseAll` of the pre-state's. -/
theorem conflictFree_commitState_scan {s : State} {tx : TxId}
    {info : TxInfo} (hCF : ConflictFree s.locks) :
    ConflictFree (commitState s tx info).locks := by
  intro k p hp q hq hne
  rw [commitState_locks] at hp hq
  exact conflictFree_lockReleaseAll hCF k p hp q hq hne

/-- One model step preserves conflict-freedom of the lock
table. Granted acquires are gated on `canAcquire`
(`conflictFree_lockAcquire`); ending steps act through
`lockReleaseAll`; the remaining steps leave the lock table
unchanged; the scan step is the fold lemma above. -/
theorem step_conflictFree_scan {s s' : State} {l : Label}
    (hStep : Step s l s') (hCF : ConflictFree s.locks) :
    ConflictFree s'.locks := by
  cases hStep with
  | begin => exact hCF
  | getOk _ _ hLock => exact conflictFree_lockAcquire hLock hCF
  | getDenied _ _ _ => exact conflictFree_abortState_scan hCF
  | putOk _ _ hLock => exact conflictFree_lockAcquire hLock hCF
  | putDenied _ _ _ => exact conflictFree_abortState_scan hCF
  | deleteOk _ _ hLock _ => exact conflictFree_lockAcquire hLock hCF
  | deleteMissing _ _ hLock _ => exact conflictFree_lockAcquire hLock hCF
  | deleteDenied _ _ _ => exact conflictFree_abortState_scan hCF
  | scanOk _ _ hLock => exact foldl_scanAcquire_conflictFree _ hCF hLock
  | scanDenied _ _ _ => exact conflictFree_abortState_scan hCF
  | commit _ _ => exact conflictFree_commitState_scan hCF
  | rollback _ _ => exact conflictFree_abortState_scan hCF
  | forceAbort _ _ => exact conflictFree_abortState_scan hCF
  | flushDb => exact hCF
  | flushWal => exact hCF
  | checkpoint _ _ => exact hCF

/-- Conflict-freedom is transported over a whole execution. -/
theorem execution_conflictFree {s s' : State} {tr : List Label}
    (hExec : Execution s tr s') (hCF : ConflictFree s.locks) :
    ConflictFree s'.locks := by
  induction hExec with
  | nil => exact hCF
  | cons hStep _ ih => exact ih (step_conflictFree_scan hStep hCF)

-- ------------------------------------------------------------------
-- Fact 1: at a successful scan step, no other transaction holds
-- Exclusive on any returned key (in the pre-state).
-- ------------------------------------------------------------------

/-- FACT 1 (pre-state exclusion). For a `Step.scanOk` step from
`s` by `tx` with result `scanEntries s.content start end_`, no
OTHER transaction holds Exclusive on any returned key in `s`.
This is case (a) of the header argument, at the atomic step:
while another writer held Exclusive, the Shared request would
have been denied and the step would have been `scanDenied`,
not `scanOk`. -/
theorem scanOk_no_other_writer {s s' : State} {tx : TxId}
    {start end_ : Key}
    (h : Step s (.scan tx start end_
      (Model.scanEntries s.content start end_)) s') :
    ∀ e ∈ Model.scanEntries s.content start end_,
      ∀ u, u ≠ tx → (u, LockMode.Exclusive) ∉ holders s.locks e.1 := by
  cases h with
  | scanOk _ _ hLock =>
    intro e he u hu hmem
    have hcomp := compat_of_canAcquire (hLock e he) hmem
    have hboth := compat_other hcomp (p := (u, LockMode.Exclusive)) hu
    have h2 : LockMode.Exclusive = LockMode.Shared := hboth.2
    cases h2

-- ------------------------------------------------------------------
-- Fact 2: after a successful scan, the scanner's holdings on the
-- returned keys persist to its end and exclude any other
-- Exclusive holding throughout.
-- ------------------------------------------------------------------

/-- FACT 2 (persistence + exclusion after the scan). Let a
`Step.scanOk` step by `tx` take `s` to `s'` with result
`scanEntries s.content start end_`, in a conflict-free
pre-state, and let `Execution s' tr s''` be any continuation
containing NO label that ends `tx`. Then for every returned
entry `e`: the scanner still holds `e.1` in `s''` (Shared, or
the Exclusive it already held — a Shared acquire never
downgrades), and no other transaction holds Exclusive on
`e.1` in `s''`. This is case (c) of the header argument: a
writer starting after the copy-out would have to acquire
Exclusive while the scanner holds the key, which
conflict-freedom forbids — and since a write step's writer
holds Exclusive at its step, no other transaction writes a
returned key anywhere in the continuation either. -/
theorem scanOk_persists_no_other_writer {s s' s'' : State}
    {tx : TxId} {start end_ : Key} {tr : List Label}
    (hScan : Step s (.scan tx start end_
      (Model.scanEntries s.content start end_)) s')
    (hCF : ConflictFree s.locks)
    (hExec : Execution s' tr s'')
    (hNoEnd : ∀ l ∈ tr, ¬ labelEndsTx tx l) :
    ∀ e ∈ Model.scanEntries s.content start end_,
      ((tx, LockMode.Shared) ∈ holders s''.locks e.1 ∨
        (tx, LockMode.Exclusive) ∈ holders s''.locks e.1) ∧
      ∀ u, u ≠ tx → (u, LockMode.Exclusive) ∉ holders s''.locks e.1 := by
  have hCF'' : ConflictFree s''.locks :=
    execution_conflictFree hExec (step_conflictFree_scan hScan hCF)
  have hHolds := scanOk_locks_all_returned hScan
  intro e he
  -- The scanner's holding on `e.1` at the completion point,
  -- persisted along the continuation (hold-to-end).
  have hHold'' : (tx, LockMode.Shared) ∈ holders s''.locks e.1 ∨
      (tx, LockMode.Exclusive) ∈ holders s''.locks e.1 := by
    rcases hHolds e he with hHold | hHold
    · obtain ⟨m', hm', hmode⟩ :=
        holder_persists_execution hExec hNoEnd .Shared hHold
      rcases hmode with rfl | ⟨-, rfl⟩
      · exact Or.inl hm'
      · exact Or.inr hm'
    · obtain ⟨m', hm', hmode⟩ :=
        holder_persists_execution hExec hNoEnd .Exclusive hHold
      rcases hmode with rfl | ⟨hcontra, -⟩
      · exact Or.inr hm'
      · exact absurd hcontra (by decide)
  refine ⟨hHold'', fun u hu hmem => ?_⟩
  -- Conflict-freedom at `s''`: the scanner's entry and `u`'s
  -- putative Exclusive entry on the same key, held by distinct
  -- transactions, would both have to be Shared.
  rcases hHold'' with hHold | hHold
  · have hboth := hCF'' e.1 (tx, LockMode.Shared) hHold
      (u, LockMode.Exclusive) hmem (Ne.symm hu)
    have h2 : LockMode.Exclusive = LockMode.Shared := hboth.2
    cases h2
  · have hboth := hCF'' e.1 (tx, LockMode.Exclusive) hHold
      (u, LockMode.Exclusive) hmem (Ne.symm hu)
    have h2 : LockMode.Exclusive = LockMode.Shared := hboth.1
    cases h2

end JomoDB.Proofs

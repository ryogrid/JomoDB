/-
Stage 4 — Tx discipline audit, item 4: commit / abort ordering
(TODO-PROOF.md, Stage 4).

PURPOSE. This module proves the full post-state characterizations
of the model's two termination state functions, `Model.commitState`
and `Model.abortState` (Proofs/Model.lean), which are the state
changes of `Step.commit`, `Step.rollback`, every denied step and
`Step.forceAbort`. Stage 6 consumes `commit_flush_before_release`
(the headline ordering fact) and `abortState_facts` (the undo
discipline); Stage 5 consumes the WAL characterizations.

CODE CORRESPONDENCE (verified against this copy of the code in
the Stage 4 audit; line numbers are those of the working copy):

* `Tx.commit` (JomoDB/Tx.lean lines 383–409): `checkUsable`
  first (lines 386–388); if the write set is nonempty (line 390),
  `appendRecord { type := .Commit }` (line 393), then
  `inner.log.flushUpTo (lsn + recordSize)` (line 399) — the
  durability point — and only then `releaseLocks` (line 407) and
  `setPhase .Committed` (line 408). A read-only commit appends
  nothing and flushes nothing: just release + phase (lines
  405–409). This is exactly `commitState`: the Commit record is
  appended iff the write set is nonempty, `durableWal` is the
  whole post-append WAL, locks are released, phase is
  `.Committed`, and the tree content is untouched.

* Commit FAILURE paths (Tx.lean lines 394–397 append error,
  lines 400–403 flush error): `releaseLocks` + `setPhase
  .Aborted` + the error, WITHOUT runtime undo — the applied
  values stay in the tree. The model has no I/O-failure steps;
  the audit disposition of this unmodelled path is in the Stage 4
  report (every append/flush failure path in
  JomoDB/LogManager.lean latches the sticky error, after which
  `Tx.checkUsable` (Tx.lean lines 74–82) makes every subsequent
  Tx operation fail and `Db.begin` (Tx.lean lines 605–614)
  refuses new transactions, so the un-undone values can never be
  observed in-process; the transaction's outcome is decided by
  the durable WAL prefix at the next recovery — Theorem B's
  quantification).

* `Tx.abortTransaction` (Tx.lean lines 166–205): the Abort
  record is appended BEFORE the undo, iff the write set is
  nonempty (lines 180–187; stamp fallback `lastRecordEnd` on
  append failure, lines 179, 186–187); the undo iterates
  `st.writeSet.reverse` (line 194) applying before-images through
  raw tree ops (`undoStep`, lines 133–155: `tree.put` for
  `some`, `tree.erase` for `none`, with erase-`NotFound`
  tolerated as already-undone, lines 143–148), stamped with the
  Abort record's end LSN (lines 182–185); `releaseLocks` is LAST
  (line 201), then `setPhase .Aborted` (line 202); the procedure
  is best-effort — the first error is collected (lines 168,
  187, 197–198) and the release happens regardless. This is
  exactly `abortState`.

* `Tx.rollback` (Tx.lean lines 413–417) is `checkUsable` +
  `abortTransaction`; a non-active transaction is rejected by
  `checkUsable` (line 78–79), matching the model's absence of a
  step for it. `forceRollbackAll` (lines 429–433) snapshots the
  registry and runs `abortTransaction` on every still-`.Active`
  transaction; `DbInner.close` calls it (line 456) and
  `DbInner.shutdown` step 1b inlines the same pass over a
  registry snapshot (lines 520–526) — the model's `forceAbort`
  per transaction.

There is no `sorry`, `admit`, `axiom`, `native_decide` or
`bv_decide` in this module.
-/
import Proofs.Model
import Proofs.RecoveryFacts

namespace JomoDB.Proofs

open JomoDB.Proofs.Model

/-- Item 4, commit: full characterization of `Model.commitState`.

(i) WAL: unchanged for a read-only transaction; otherwise the
pre-state WAL with exactly one record appended — the Commit
record as `appendFor` builds it (`type .Commit`, `txId = tx`,
`prevLsn = info.lastLsn`, all other fields at their defaults).
(ii) The durable WAL of the post-state is the post-state's whole
WAL: the flush past the Commit record is part of the same atomic
state change. (iii) All of `tx`'s locks are released.
(iv) `tx`'s phase is `.Committed`. (v) The tree content is
untouched — commit never undoes or re-applies anything. -/
theorem commitState_facts (s : Model.State) (tx : TxId)
    (info : Model.TxInfo) :
    (Model.commitState s tx info).wal =
        (if info.writeSet = [] then s.wal
         else s.wal ++ [{ type := .Commit, txId := tx,
                          prevLsn := info.lastLsn }]) ∧
    (Model.commitState s tx info).durableWal =
      (Model.commitState s tx info).wal ∧
    (Model.commitState s tx info).locks =
      Model.lockReleaseAll s.locks tx ∧
    ((Model.commitState s tx info).txs tx).map Model.TxInfo.phase =
      some .Committed ∧
    (Model.commitState s tx info).content = s.content := by
  by_cases h : info.writeSet = []
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Model.commitState, Model.setTx, h]
  · have he : info.writeSet.isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Model.commitState, Model.appendFor, Model.setTx, he, h]

/-- Item 4, the headline ordering fact at model level: in the
commit post-state, `tx`'s locks are released ONLY in a state
whose durable WAL is already the whole WAL — Commit record
included (when one was appended). There is no model state in
which a commit has released `tx`'s locks while its Commit
record is not yet durable: release and durability are one
atomic state change, mirroring the code's
append → `flushUpTo` → `releaseLocks` order
(JomoDB/Tx.lean lines 393–407). Stated standalone for Stage 6. -/
theorem commit_flush_before_release (s : Model.State) (tx : TxId)
    (info : Model.TxInfo) :
    (Model.commitState s tx info).durableWal =
        (Model.commitState s tx info).wal ∧
    (Model.commitState s tx info).locks =
      Model.lockReleaseAll s.locks tx :=
  ⟨(commitState_facts s tx info).2.1, (commitState_facts s tx info).2.2.1⟩

/-- Item 4, abort: full characterization of `Model.abortState`.

(i) WAL: unchanged for a read-only transaction; otherwise the
pre-state WAL with exactly one record appended — the Abort
record as `appendFor` builds it. (ii) Content: the write set is
undone in REVERSE order, each entry restoring its before-image
(`contentApplyImage`); the Abort-record append itself does not
touch the content. (iii) All of `tx`'s locks are released.
(iv) `tx`'s phase is `.Aborted`. (v) Neither durable component
moves: abort appends at most an unsynced record and never
flushes. -/
theorem abortState_facts (s : Model.State) (tx : TxId)
    (info : Model.TxInfo) :
    (Model.abortState s tx info).wal =
        (if info.writeSet = [] then s.wal
         else s.wal ++ [{ type := .Abort, txId := tx,
                          prevLsn := info.lastLsn }]) ∧
    (Model.abortState s tx info).content =
      info.writeSet.reverse.foldl
        (fun c e => Model.contentApplyImage c e.key e.before)
        s.content ∧
    (Model.abortState s tx info).locks =
      Model.lockReleaseAll s.locks tx ∧
    ((Model.abortState s tx info).txs tx).map Model.TxInfo.phase =
      some .Aborted ∧
    (Model.abortState s tx info).durableWal = s.durableWal ∧
    (Model.abortState s tx info).durableContent =
      s.durableContent := by
  by_cases h : info.writeSet = []
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Model.abortState, Model.setTx, h]
  · have he : info.writeSet.isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Model.abortState, Model.appendFor, Model.setTx, he, h]

/-- Item 4, abort corollary: a transaction that wrote exactly
one key has that key restored to its before-image by the abort
procedure — `some v` restores the value, `none` restores
absence. -/
theorem abort_undo_restores_single_write (s : Model.State)
    (tx : TxId) (info : Model.TxInfo) (k : Model.Key)
    (b : Option Model.Value)
    (h : info.writeSet = [{ key := k, before := b }]) :
    Model.contentLookup (Model.abortState s tx info).content k =
      b := by
  have hcontent := (abortState_facts s tx info).2.1
  rw [hcontent, h]
  show Model.contentLookup
      (Model.contentApplyImage s.content k b) k = b
  exact JomoDB.Proofs.RecoveryFacts.lookup_applyImage_self
    s.content k b

end JomoDB.Proofs

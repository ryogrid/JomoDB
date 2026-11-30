/-
Stage 4 — Tx discipline audit, model-side coverage
(TODO-PROOF.md, Stage 4, items 5 and 6).

This module proves the model-side coverage facts for the Tx
discipline: which `Model.Step` labels can change the logical
content, which can append to the WAL, and that every step whose
label names a transaction requires that transaction to be
active in the pre-state (the model-side reflection of
`Tx.checkUsable` in `JomoDB/Tx.lean`).

It also records the corrected form of the release-only-by-end
statement: holder *identity* (the transaction id in the holder
list's first projection) is removed only by an ending step.
The literal pair-membership form is false — see the audit:
a granted Exclusive acquisition upgrades the acquirer's own
`(tx, .Shared)` entry in place to `(tx, .Exclusive)`, so the
pair `(tx, .Shared)` can disappear on a non-ending `put` /
`delete` step while the holder itself persists. The identity
form proved here is the statement Stage 6's hold-to-end
argument consumes.

Finally, `limit_state_conflictFree` discharges the lock part of
Stage 4 item 6 (`Tx.put`'s per-operation leaf-limit rejection):
that path's end state differs from its pre-state only by the
granted Exclusive `lockAcquire`, so conflict-freedom is
preserved by Stage 3's `conflictFree_lockAcquire`.
-/
import Proofs.Model
import Proofs.LockManager

namespace JomoDB.Proofs

open JomoDB
open JomoDB.Proofs.Model

/-- Labels that name no write and run no undo: the hypothesis
form for `step_content_eq_of_label`. -/
def ContentStableLabel (l : Label) : Prop :=
  (∃ tx, l = .begin tx) ∨
  (∃ tx k r, l = .get tx k r) ∨
  (∃ tx a b r, l = .scan tx a b r) ∨
  (∃ tx k, l = .deleteNotFound tx k) ∨
  (∃ tx, l = .commit tx) ∨
  l = .flushDb ∨ l = .flushWal ∨ l = .checkpoint

/-- Labels that append no WAL record: the hypothesis form for
`step_wal_eq_of_label`. -/
def WalStableLabel (l : Label) : Prop :=
  (∃ tx, l = .begin tx) ∨
  (∃ tx k r, l = .get tx k r) ∨
  (∃ tx a b r, l = .scan tx a b r) ∨
  (∃ tx k, l = .deleteNotFound tx k) ∨
  l = .flushDb ∨ l = .flushWal

/-- Labels that name a transaction: the hypothesis form for
`step_requires_active`. -/
def NamesTx (l : Label) (tx : TxId) : Prop :=
  (∃ k r, l = .get tx k r) ∨
  (∃ k v, l = .put tx k v) ∨
  (∃ k, l = .delete tx k) ∨
  (∃ k, l = .deleteNotFound tx k) ∨
  (∃ a b r, l = .scan tx a b r) ∨
  l = .commit tx ∨ l = .rollback tx ∨
  l = .denied tx ∨ l = .forceAbort tx

/-- Labels that end `tx` (release-all via `abortState` or
`commitState`). -/
def EndsTx (l : Label) (tx : TxId) : Prop :=
  l = .commit tx ∨ l = .rollback tx ∨
  l = .denied tx ∨ l = .forceAbort tx

theorem step_content_eq_of_label {s s' : State} {l : Label}
    (hl : ContentStableLabel l) (hstep : Step s l s') :
    s'.content = s.content := by
  cases hstep <;> simp_all [ContentStableLabel, setTx, commitState, appendFor]
  split <;> simp_all

theorem step_wal_eq_of_label {s s' : State} {l : Label}
    (hl : WalStableLabel l) (hstep : Step s l s') :
    s'.wal = s.wal := by
  cases hstep <;> simp_all [WalStableLabel, setTx]

theorem step_requires_active {s s' : State} {l : Label} {tx : TxId}
    (hl : NamesTx l tx) (hstep : Step s l s') :
    ∃ info, s.txs tx = some info ∧ info.phase = .Active := by
  cases hstep <;> simp_all [NamesTx]
  all_goals first
    | (exact ⟨_, ‹_›, ‹_›⟩)
    | simp_all

/-- Auxiliary: a fold of Shared acquisitions (the `scanOk` lock
fold) preserves holder identity on every key. -/
theorem mem_fst_foldl_scanAcquire (tx' : TxId) :
    ∀ (es : List (Key × Value)) (ls : LockTable) (tx : TxId)
      (k : Key),
      tx ∈ (holders ls k).map Prod.fst →
      tx ∈ (holders
        (es.foldl (fun acc e => lockAcquire acc tx' e.1 .Shared) ls)
        k).map Prod.fst := by
  intro es
  induction es with
  | nil =>
    intro ls tx k h
    simpa using h
  | cons e es ih =>
    intro ls tx k h
    simp only [List.foldl_cons]
    apply ih
    obtain ⟨m, hm⟩ := mem_fst_iff.mp h
    exact mem_holders_lockAcquire_fst hm

/-- The state `abortState` / `commitState` release locks from:
whether or not the Abort/Commit record was appended, its lock
table is the pre-state's (appending changes only the WAL). -/
theorem locks_if_appendFor (s : State) (tx : TxId) (info : TxInfo)
    (rec : LogRecord) :
    (if info.writeSet = [] then s
      else (appendFor s tx info rec).1).locks = s.locks := by
  by_cases h : info.writeSet = []
  · rw [if_pos h]
  · rw [if_neg h]
    simp [appendFor]

theorem step_release_only_by_end {s s' : State} {l : Label}
    {tx : TxId} {k : Key}
    (hstep : Step s l s')
    (hbefore : tx ∈ (holders s.locks k).map Prod.fst)
    (hafter : tx ∉ (holders s'.locks k).map Prod.fst) :
    EndsTx l tx := by
  cases hstep <;> simp_all [EndsTx, setTx, commitState, abortState]
  all_goals first
    | (obtain ⟨m, hm⟩ := hbefore
       obtain ⟨m2, hm2⟩ := mem_fst_iff.mp (mem_holders_lockAcquire_fst hm)
       exact hafter m2 hm2)
    | (obtain ⟨m, hm⟩ := hbefore
       obtain ⟨m2, hm2⟩ := mem_fst_iff.mp
         (mem_fst_foldl_scanAcquire _ _ _ _ _ (mem_fst_iff.mpr ⟨m, hm⟩))
       exact hafter m2 hm2)
    | (cases Classical.em _ with
       | inl heq => exact heq
       | inr hne =>
         obtain ⟨m, hm⟩ := hbefore
         simp only [locks_if_appendFor] at hafter
         exact absurd ((lockReleaseAll_other hne).mpr hm) (hafter m))

theorem limit_state_conflictFree {locks : LockTable} {tx : TxId}
    {k : Key}
    (hcan : canAcquire locks tx k .Exclusive = true)
    (h : ConflictFree locks) :
    ConflictFree (lockAcquire locks tx k .Exclusive) :=
  conflictFree_lockAcquire hcan h

end JomoDB.Proofs

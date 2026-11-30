import Proofs.RecoveryFacts
import Proofs.TxDiscipline
import Proofs.RedoUndo


/-!
Stage 2/5 — discharging the `SegConsistent` hypothesis to the discipline,
and the falsification of its literal form.

BACKGROUND.  `Proofs/RecoveryFacts.lean` proves the recovery-undo
characterization (TODO-PROOF.md Stage 2, item "Per-key undo correctness
on the recovery segment") under the hypothesis

  `SegConsistent S seg`:

every `Update` record in the segment carries the before-image the
all-images evolution `applyAny` from the segment-start content `S` holds
at that point. Qualification (i) of that item records `SegConsistent`
as a Stage 5/6 obligation: it must be discharged from the way the model
(and `Tx.put`/`Tx.delete_`) generate records, not assumed. This file
does that — after establishing that the LITERAL form cannot be
discharged, because it is false.

=========================================================================
1. FALSIFICATION OF THE LITERAL `SegConsistent` (falsification protocol)
=========================================================================

`SegConsistent` is NOT implied by the step discipline. A completed
abort inside the segment resets content through the before-images, but
`applyAny` skips `Abort` records, so a later rewrite of the same key
carries a before-image the `applyAny` evolution has already overwritten.

Executable model counterexample (proved here as
`exists_execution_not_segConsistent`, over the concrete states
`segCexS0 … segCexS5`, every step a `Model.Step` derivation):

  1. `begin`                       -- tx 1 becomes Active
  2. `put 1 k v1`                  -- Update1: before = none, after = v1
  3. `rollback 1`                  -- Abort; content reverts to empty
  4. `begin`                       -- tx 2 (fresh id)
  5. `put 2 k v2`                  -- Update2: before = none, after = v2

The trace is `[begin, put, rollback, begin, put]` and
`segCexS5.wal = [Update1, Abort, Update2]` (`segCex_wal`, checked by `rfl`).
The segment starts from `segCexS0.content = []`. `applyAny [] Update1`
holds `(k, v1)`, `applyAny` ignores the `Abort`, so `Update2`'s
before-image would have to be `some v1`; it is `none`
(`segConsistent_abort_rewrite_false`, `segConsistent_abort_rewrite_false'`).
Hence `¬ SegConsistent [] (segCexS5.wal.drop segCexS0.wal.length)`.

CONSEQUENCE. There is no honest theorem `segConsistent_of_discipline`
for segments that may contain an abort followed by a rewrite. The
strongest true form, and the one the undo proof actually consumes, is
below. `SegConsistent` remains the right hypothesis for
`RecoveryFacts`'s statement (nothing there is weakened); this file
supplies the executable condition that holds instead.

=========================================================================
2. THE STRONGEST TRUE FORM — `SegFirst`
=========================================================================

The predicate is `SegFirst S [] seg` (`SegFirst` below, with the
internal `seen` accumulator): for every `Update` record whose key has
not appeared in an EARLIER `Update` of the segment,

    r.before = contentLookup S r.key.

That is exactly the fact `firstBefores_invariant` uses: the undo
collection only ever consumes the FIRST before-image of a key, and a
later rewrite (aborted or not) may legitimately disagree with the
all-images evolution. `SegConsistent S seg → SegFirst S [] seg`, so
this is the consumed fragment, not an unrelated predicate.

MAIN DERIVED THEOREM.

SHAPE CHOSEN (task option (a), generalized as an equivalent honest
shape): over `Model.Execution`, with the prefix point an ARBITRARY
state `s0` rather than only `initialState`. This is the shape recovery
needs: the segment starts at a checkpoint state, not at the initial
state, and an arbitrary `s0` also makes the hypothesis set precise.

  `segFirst_of_execution :
     (s0 : State) → NoPendingWrites s0 →
     ∀ tr s, Execution s0 tr s →
       SegFirst s0.content [] (s.wal.drop s0.wal.length)`

where

  `NoPendingWrites s0 :=
     ∀ tx info, s0.txs tx = some info → info.phase = .Active →
       info.writeSet = []`

("no Active transaction holds a write from BEFORE the segment start").
That is the records appended after ANY prefix point `s0` of a model
execution satisfy `SegFirst` with `S = s0.content`, under exactly the
condition the initial write-set coverage needs — strictly weaker than
"no Active transaction". (`segFirst_of_execution_initial` is the
whole-WAL corollary for `s0 = initialState init`.)

RECOVERY CONSEQUENCE (the item-4(a) conclusion, now derived).

  `firstBefore_eq_segStart_of_segFirst`:
     `SegFirst S [] seg` → `(k,b) ∈ firstBefores recs seg` →
     `k ∉ segCommittedKeys recs seg` → `b = contentLookup S k`;

  `firstBefore_eq_segStart_of_execution`:
     the same with `seg = s.wal.drop s0.wal.length`, `S = s0.content`,
     from the execution alone.

This is exactly `RecoveryFacts.firstBefore_eq_segStart_of_not_committed`
with its `SegConsistent` hypothesis replaced by the discipline.

WHY `NoPendingWrites` IS THE EXACT HYPOTHESIS (and not a disguised
`SegConsistent`). An abort inside the segment restores before-images
only for keys its transaction wrote — and every such write is an
earlier `Update` of the segment (`WriteSetPush` and the `Update` append
are the same model step), so those keys are already in the accumulator
and the first-before argument does not need their later values. A
transaction that was ALREADY Active at the segment start with a PENDING
write (a `writeSet` entry from before the segment) is different: its
in-segment abort restores such a key, which has no segment `Update`,
so the content at a key that `SegFirst` still needs can change. That is
the only failure mode; an Active transaction with empty `writeSet` can
only write inside the segment, so its abort is harmless. `NoPendingWrites`
therefore names exactly the needed condition: sufficiency is the proof
below, and necessity is mechanized as `noPendingWrites_necessary` — the
same execution stopped at `segCexS2` (Active tx 1 with a pending write)
has a segment whose in-segment `Abort` makes `SegFirst` false
(`segCexS2_segFirst_false`).

The code supplies the condition at a checkpoint: `Model.Step.checkpoint`
carries `hNoActive` (shutdown aborts every active transaction and syncs
the DB before appending the `Checkpoint` record), which implies
`NoPendingWrites`, and the model's recovery segment starts just past a
checkpoint (`replayStart`). Instantiating `s0` with the model state
after the checkpoint step is therefore the intended use; the
model-level statement keeps the hypothesis explicit.

=========================================================================
3. PROOF SHAPE
=========================================================================

`SegInv S pre seg s` bundles four facts about a state `s` whose WAL is
`pre ++ seg`:

  * `s.wal = pre ++ seg`;
  * `SegFirst S [] seg` (the before-image discipline accumulated);
  * content agreement: `k ∉ updKeys seg` ⇒ `contentLookup s.content k
    = contentLookup S k` (untouched keys still hold the start value);
  * write-set coverage: every Active transaction's write-set keys lie
    in `updKeys seg` (a write-set entry from before the segment start
    is excluded by `NoPendingWrites s0`, and no step reactivates a
    transaction, so every subsequent entry was pushed in the segment).

`segInv_step` preserves `SegInv` over every one of the 16 `Model.Step`
constructors (`segInv_put`, `segInv_del`, `segInv_abort`,
`segInv_commit`, `segInv_append_plain`, `segInv_same`), with the
segment extended by the step's appended record (or unchanged). The
`putOk`/`deleteOk` cases are where the before-image
`contentLookup s.content k` meets the content invariant; the abort
cases use write-set coverage to show the reverse undo fold cannot touch
untouched keys. The lookup lemmas are the ones already in
`RecoveryFacts` — `lookup_set_of_ne`, `lookup_erase_of_ne`,
`lookup_applyImage_of_ne`, `lookup_applyImage_self`,
`lookup_applyAny_of_ne`, `applyAny_of_not_update`; the only new one is
the fold form `seg_lookup_foldl_writeEntry_of_ne`, which lifts
`lookup_applyImage_of_ne` over the abort's reverse write-set fold. `segInv_execution` lifts this over `Execution` by
induction carrying the invariant as a hypothesis (so the induction is
free to generalize the start state), and `segFirst_of_execution`
extracts the `SegFirst` component after `List.drop_left`.

=========================================================================
4. CODE-LINE CORRESPONDENCE
=========================================================================

  * `Model.putOk` (Model.lean 422–437): the appended
    `updRecord tx info k (contentLookup s.content k) (some v)` has its
    before-image from the PRE-APPLY content, and the same step applies
    `contentSet s.content k v`; the write-set entry carries the same
    lookup. `Model.deleteOk` (445–460) is the `contentErase`/`none`
    analogue. These are the two producers of before-images in the
    whole step relation.
  * `Tx.lean` `put` (228 lock, 232 before-image read under X, 247–249
    record, 250 append, 255–258 write-set push, 261 tree apply) and
    `delete_` (304/307/327–330/…): the same order, audited at the pure
    level by `TxDiscipline.putOk`/`deleteOk`/`writeahead_ordered`
    (`Ev.TreeRead` before `WalAppend`, `WriteSetPush`, `TreeWrite`).
  * `Model.abortState` (247–253) / `Tx.abortTransaction` (166–205):
    reverse write-set undo through the stored before-images; reached by
    `Step.getDenied/putDenied/deleteDenied/scanDenied/rollback/
    forceAbort`. This is the code path that makes the literal
    `SegConsistent` false and that `SegFirst` still tolerates.
  * `Model.commitState` (264–270) and `Step.checkpoint` (548–555): no
    content change (checkpoint appends its record and syncs the WAL);
    `Step.checkpoint`'s `hNoActive` is the code's checkpoint condition
    that implies `NoPendingWrites` at the segment start.

=========================================================================
5. REMAINING GAPS (not hidden; no IO-level transfer is claimed)
=========================================================================

  * This is a theorem about the MODEL's `State.wal`. The bridge from
    `s.wal.drop n` to `decodeValidPrefix d.walBytes` and to
    `replayStart` (WalAnalysis's prefix tiling and the LSN-to-index
    correspondence) is NOT done here; nor is the durable-state
    interface (`DurableStateOk`). Assembling `firstBefore_eq_…_of_execution`
    into `RecoveryFacts.recover_lookup_cases` needs that bridge and a
    choice of the checkpoint state as `s0`.
  * No mutexes, `IO.Ref`s, scheduler, or file bytes: the transfer from
    the implementation's `IO` paths to `Model.Step` is the Stage 0
    platform assumption / Stage 5/6 refinement obligation, as recorded
    in `Proofs/Model.lean` and `Proofs/TxDiscipline.lean`. The
    correspondence above is line-by-line, not an executable refinement.
  * `RecoveryFacts` and `RedoUndo` still state their theorems with
    `SegConsistent` (unchanged, per the task's one-file scope). The
    replacement hypothesis `SegFirst` and the derived conclusion are
    provided here; rewriting the downstream statements is not.
  * `SegFirst` is strictly weaker than `SegConsistent` only in that it
    forgets later before-images; it is not claimed that every
    `SegFirst` segment is realizable by an execution (only the derived
    direction is proved).
-/

namespace JomoDB.Proofs
open JomoDB
open JomoDB.Proofs.Model
open JomoDB.Proofs.RecoveryFacts

def updKeys : List LogRecord → List Key
  | [] => []
  | r :: rest => (if r.type == .Update then [r.key] else []) ++ updKeys rest

def seenAfter (seen : List Key) : List LogRecord → List Key
  | [] => seen
  | r :: rest =>
      seenAfter ((if r.type == .Update then [r.key] else []) ++ seen) rest

def SegFirst (S : Content) : List Key → List LogRecord → Prop
  | _, [] => True
  | seen, r :: rest =>
      (r.type = .Update → r.key ∉ seen → r.before = contentLookup S r.key) ∧
        SegFirst S ((if r.type == .Update then [r.key] else []) ++ seen) rest

theorem mem_updKeys_cons (r : LogRecord) (rs : List LogRecord) (k : Key) :
    k ∈ updKeys (r :: rs) ↔
      (r.type = .Update ∧ k = r.key) ∨ k ∈ updKeys rs := by
  by_cases hu : r.type = .Update <;> simp [updKeys, hu]

theorem updKeys_append (a b : List LogRecord) :
    updKeys (a ++ b) = updKeys a ++ updKeys b := by
  induction a with
  | nil => rfl
  | cons r rs ih => simp only [List.cons_append, updKeys, ih, List.append_assoc]

theorem updKeys_single_of_update (r : LogRecord) (h : r.type = .Update) :
    updKeys [r] = [r.key] := by
  have hb : (r.type == .Update) = true := beq_iff_eq.mpr h
  simp [updKeys, hb]

theorem updKeys_single_of_not (r : LogRecord) (h : r.type ≠ .Update) :
    updKeys [r] = [] := by
  have hb : (r.type == .Update) = false := beq_false_of_ne h
  simp [updKeys, hb]

theorem updKeys_append_single_update (seg : List LogRecord) (r : LogRecord)
    (h : r.type = .Update) :
    updKeys (seg ++ [r]) = updKeys seg ++ [r.key] := by
  rw [updKeys_append, updKeys_single_of_update r h]

theorem updKeys_append_single_not (seg : List LogRecord) (r : LogRecord)
    (h : r.type ≠ .Update) :
    updKeys (seg ++ [r]) = updKeys seg := by
  rw [updKeys_append, updKeys_single_of_not r h, List.append_nil]

theorem mem_seenAfter (seen : List Key) (seg : List LogRecord) (k : Key) :
    k ∈ seenAfter seen seg ↔ k ∈ seen ∨ k ∈ updKeys seg := by
  induction seg generalizing seen with
  | nil => simp [seenAfter, updKeys]
  | cons r rs ih =>
    simp only [seenAfter, updKeys]
    rw [ih]
    rw [List.mem_append, List.mem_append]
    constructor
    · intro h
      rcases h with (hA | hB) | hC
      · exact Or.inr (Or.inl hA)
      · exact Or.inl hB
      · exact Or.inr (Or.inr hC)
    · intro h
      rcases h with hB | (hA | hC)
      · exact Or.inl (Or.inr hB)
      · exact Or.inl (Or.inl hA)
      · exact Or.inr hC

theorem mem_seenAfter_nil (seg : List LogRecord) (k : Key) :
    k ∈ seenAfter [] seg ↔ k ∈ updKeys seg := by
  rw [mem_seenAfter]; simp

theorem segFirst_cons_iff (S : Content) (seen : List Key) (r : LogRecord)
    (rest : List LogRecord) :
    SegFirst S seen (r :: rest) ↔
      ((r.type = .Update → r.key ∉ seen → r.before = contentLookup S r.key) ∧
        SegFirst S ((if r.type == .Update then [r.key] else []) ++ seen) rest) :=
  Iff.rfl

theorem segFirst_append (S : Content) (seen : List Key) (a b : List LogRecord) :
    SegFirst S seen (a ++ b) ↔
      SegFirst S seen a ∧ SegFirst S (seenAfter seen a) b := by
  induction a generalizing seen with
  | nil => simp [SegFirst, seenAfter]
  | cons r rs ih =>
    simp only [List.cons_append, segFirst_cons_iff]
    rw [ih]
    constructor
    · intro h
      exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    · intro h
      exact ⟨h.1.1, h.1.2, h.2⟩

theorem segFirst_append_single (S : Content) (seen : List Key)
    (seg : List LogRecord) (r : LogRecord)
    (hf : SegFirst S seen seg)
    (hcond : r.type = .Update → r.key ∉ seenAfter seen seg →
      r.before = contentLookup S r.key) :
    SegFirst S seen (seg ++ [r]) := by
  rw [segFirst_append]
  refine ⟨hf, ?_⟩
  exact ⟨hcond, trivial⟩

/-- `SegConsistent` implies `SegFirst`: the all-images evolution fixes
every first per-key before-image (no earlier `Update` of the key means
`applyAny` has not moved that key), so `SegFirst` is the fragment of
`SegConsistent` the undo argument consumes. The converse fails on
segments with an abort followed by a rewrite (Section 1). -/
theorem segFirst_of_segConsistent_aux (S : Content) :
    ∀ (seg : List LogRecord) (seen : List Key) (cur : Content),
      SegConsistent cur seg →
      (∀ k, k ∉ seen → contentLookup cur k = contentLookup S k) →
      SegFirst S seen seg := by
  intro seg
  induction seg with
  | nil => intro seen cur _ _; trivial
  | cons r rest ih =>
    intro seen cur hcons hcur
    obtain ⟨hbefore, htail⟩ := hcons
    refine ⟨?_, ih ((if r.type == .Update then [r.key] else []) ++ seen)
      (applyAny cur r) htail ?_⟩
    · intro ht hk
      rw [hbefore ht]
      exact hcur r.key hk
    · intro k hk
      have hkseen : k ∉ seen := by
        intro hmem
        apply hk
        exact List.mem_append.mpr (Or.inr hmem)
      by_cases hu : r.type = .Update
      · have hkR : k ≠ r.key := by
          intro he
          apply hk
          subst he
          exact List.mem_append.mpr
            (Or.inl (by simp [hu]))
        rw [lookup_applyAny_of_ne cur r k hkR]
        exact hcur k hkseen
      · rw [applyAny_of_not_update cur r hu]
        exact hcur k hkseen

theorem segConsistent_imp_segFirst (S : Content) (seg : List LogRecord)
    (h : SegConsistent S seg) : SegFirst S [] seg :=
  segFirst_of_segConsistent_aux S seg [] S h (fun _ _ => rfl)

def SegInv (S : Content) (pre seg : List LogRecord) (s : State) : Prop :=
  s.wal = pre ++ seg ∧
  SegFirst S [] seg ∧
  (∀ k, k ∉ updKeys seg → contentLookup s.content k = contentLookup S k) ∧
  (∀ tx info, s.txs tx = some info → info.phase = .Active →
    ∀ e ∈ info.writeSet, e.key ∈ updKeys seg)

def segPutState (s : State) (tx : TxId) (info : TxInfo) (k : Key) (v : Value) : State :=
  setTx
    { s with
      locks := lockAcquire s.locks tx k .Exclusive
      wal := s.wal ++ [updRecord tx info k (contentLookup s.content k) (some v)]
      content := contentSet s.content k v }
    tx
    { noteLock info k with
      writeSet := info.writeSet ++ [{ key := k, before := contentLookup s.content k }]
      lastLsn := (walByteLength s.wal).toUInt64 }

def segDelState (s : State) (tx : TxId) (info : TxInfo) (k : Key) : State :=
  setTx
    { s with
      locks := lockAcquire s.locks tx k .Exclusive
      wal := s.wal ++ [updRecord tx info k (contentLookup s.content k) none]
      content := contentErase s.content k }
    tx
    { noteLock info k with
      writeSet := info.writeSet ++ [{ key := k, before := contentLookup s.content k }]
      lastLsn := (walByteLength s.wal).toUInt64 }

theorem segPutState_wal (s : State) (tx : TxId) (info : TxInfo) (k : Key) (v : Value) :
    (segPutState s tx info k v).wal =
      s.wal ++ [updRecord tx info k (contentLookup s.content k) (some v)] := by
  simp [segPutState, setTx]

theorem segPutState_content (s : State) (tx : TxId) (info : TxInfo) (k : Key) (v : Value) :
    (segPutState s tx info k v).content = contentSet s.content k v := by
  simp [segPutState, setTx]

theorem segPutState_txs_self (s : State) (tx : TxId) (info : TxInfo) (k : Key) (v : Value) :
    (segPutState s tx info k v).txs tx =
      some { noteLock info k with
        writeSet := info.writeSet ++ [{ key := k, before := contentLookup s.content k }]
        lastLsn := (walByteLength s.wal).toUInt64 } := by
  simp [segPutState, setTx]

theorem segPutState_txs_other (s : State) (tx : TxId) (info : TxInfo) (k : Key)
    (v : Value) (tx' : TxId) (h : tx' ≠ tx) :
    (segPutState s tx info k v).txs tx' = s.txs tx' := by
  simp [segPutState, setTx, h]

theorem segDelState_wal (s : State) (tx : TxId) (info : TxInfo) (k : Key) :
    (segDelState s tx info k).wal =
      s.wal ++ [updRecord tx info k (contentLookup s.content k) none] := by
  simp [segDelState, setTx]

theorem segDelState_content (s : State) (tx : TxId) (info : TxInfo) (k : Key) :
    (segDelState s tx info k).content = contentErase s.content k := by
  simp [segDelState, setTx]

theorem segDelState_txs_self (s : State) (tx : TxId) (info : TxInfo) (k : Key) :
    (segDelState s tx info k).txs tx =
      some { noteLock info k with
        writeSet := info.writeSet ++ [{ key := k, before := contentLookup s.content k }]
        lastLsn := (walByteLength s.wal).toUInt64 } := by
  simp [segDelState, setTx]

theorem segDelState_txs_other (s : State) (tx : TxId) (info : TxInfo) (k : Key)
    (tx' : TxId) (h : tx' ≠ tx) :
    (segDelState s tx info k).txs tx' = s.txs tx' := by
  simp [segDelState, setTx, h]



theorem segInv_put (S : Content) (pre seg : List LogRecord) (s : State)
    (tx : TxId) (info : TxInfo) (k : Key) (v : Value)
    (hinv : SegInv S pre seg s) (hTx : s.txs tx = some info)
    (hPhase : info.phase = .Active) :
    SegInv S pre
      (seg ++ [updRecord tx info k (contentLookup s.content k) (some v)])
      (segPutState s tx info k v) := by
  obtain ⟨hwal, hfirst, hcont, hcov⟩ := hinv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [segPutState_wal, hwal, List.append_assoc]
  · refine segFirst_append_single S [] seg _ hfirst ?_
    intro _ hmem
    have hk : k ∉ updKeys seg := by
      rw [mem_seenAfter_nil] at hmem; exact hmem
    simpa only [updRecord] using hcont k hk
  · intro k' hk'
    rw [segPutState_content]
    have hk'seg : k' ∉ updKeys seg := by
      intro hmem
      apply hk'
      rw [updKeys_append_single_update seg _ rfl]
      exact List.mem_append.mpr (Or.inl hmem)
    have hne : k' ≠ k := by
      intro he
      subst he
      apply hk'
      rw [updKeys_append_single_update seg _ rfl]
      exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
    rw [lookup_set_of_ne s.content k k' v hne]
    exact hcont k' hk'seg
  · intro tx' info' hTx' hPhase' e he
    by_cases hsame : tx' = tx
    · subst tx'
      rw [segPutState_txs_self] at hTx'
      cases hTx'
      change e ∈ info.writeSet ++ [{ key := k, before := contentLookup s.content k }] at he
      rw [List.mem_append] at he
      cases he with
      | inl hmem =>
        rw [updKeys_append_single_update seg _ rfl]
        exact List.mem_append.mpr (Or.inl (hcov tx info hTx hPhase e hmem))
      | inr hsingle =>
        rw [List.mem_singleton] at hsingle
        rw [updKeys_append_single_update seg _ rfl]
        exact List.mem_append.mpr (Or.inr (by rw [hsingle]; exact List.mem_singleton.mpr rfl))
    · rw [segPutState_txs_other s tx info k v tx' hsame] at hTx'
      rw [updKeys_append_single_update seg _ rfl]
      exact List.mem_append.mpr (Or.inl (hcov tx' info' hTx' hPhase' e he))



-- abort/commit/setTx helpers (seg-prefixed to avoid clashes with Isolation)

theorem seg_lookup_foldl_writeEntry_of_ne (k : Key) :
    ∀ (entries : List TxState.WriteEntry) (c : Content),
      (∀ e ∈ entries, e.key ≠ k) →
      contentLookup (entries.foldl
        (fun c e => contentApplyImage c e.key e.before) c) k =
        contentLookup c k := by
  intro entries
  induction entries with
  | nil => intro c _; rfl
  | cons e es ih =>
    intro c h
    simp only [List.foldl_cons]
    rw [ih (contentApplyImage c e.key e.before)
      (fun e' he' => h e' (List.mem_cons_of_mem e he'))]
    exact lookup_applyImage_of_ne c e.key k e.before
      (Ne.symm (h e List.mem_cons_self))

theorem seg_abortState_wal (s : State) (tx : TxId) (info : TxInfo) :
    (abortState s tx info).wal = s.wal ∨
      ∃ r, r.type = .Abort ∧ (abortState s tx info).wal = s.wal ++ [r] := by
  unfold abortState
  by_cases he : info.writeSet.isEmpty = true
  · left
    simp [he, setTx]
  · right
    refine ⟨{ type := .Abort, txId := tx, prevLsn := info.lastLsn }, rfl, ?_⟩
    simp [he, setTx, appendFor]

theorem seg_abortState_content (s : State) (tx : TxId) (info : TxInfo) :
    (abortState s tx info).content =
      info.writeSet.reverse.foldl
        (fun c e => contentApplyImage c e.key e.before) s.content := by
  unfold abortState
  by_cases he : info.writeSet.isEmpty = true
  · simp [he, setTx]
  · simp [he, setTx, appendFor]

theorem seg_abortState_txs_self (s : State) (tx : TxId) (info : TxInfo) :
    (abortState s tx info).txs tx =
      some { info with phase := .Aborted, lockKeys := [] } := by
  unfold abortState
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [he, setTx]

theorem seg_abortState_txs_other (s : State) (tx : TxId) (info : TxInfo)
    (tx' : TxId) (h : tx' ≠ tx) :
    (abortState s tx info).txs tx' = s.txs tx' := by
  unfold abortState
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [he, setTx, h, appendFor]

theorem seg_lookup_abortState_of_not (s : State) (tx : TxId) (info : TxInfo)
    (k : Key) (hk : ∀ e ∈ info.writeSet, e.key ≠ k) :
    contentLookup (abortState s tx info).content k =
      contentLookup s.content k := by
  rw [seg_abortState_content]
  exact seg_lookup_foldl_writeEntry_of_ne k info.writeSet.reverse s.content
    (fun e he => hk e (List.mem_reverse.mp he))

theorem seg_commitState_wal (s : State) (tx : TxId) (info : TxInfo) :
    (commitState s tx info).wal = s.wal ∨
      ∃ r, r.type = .Commit ∧ (commitState s tx info).wal = s.wal ++ [r] := by
  unfold commitState
  by_cases he : info.writeSet.isEmpty = true
  · left
    simp [he, setTx]
  · right
    refine ⟨{ type := .Commit, txId := tx, prevLsn := info.lastLsn }, rfl, ?_⟩
    simp [he, setTx, appendFor]

theorem seg_commitState_content (s : State) (tx : TxId) (info : TxInfo) :
    (commitState s tx info).content = s.content := by
  unfold commitState
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [he, setTx, appendFor]

theorem seg_commitState_txs_self (s : State) (tx : TxId) (info : TxInfo) :
    (commitState s tx info).txs tx =
      some { info with phase := .Committed, lockKeys := [] } := by
  unfold commitState
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [he, setTx]

theorem seg_commitState_txs_other (s : State) (tx : TxId) (info : TxInfo)
    (tx' : TxId) (h : tx' ≠ tx) :
    (commitState s tx info).txs tx' = s.txs tx' := by
  unfold commitState
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [he, setTx, h, appendFor]

theorem seg_setTx_self (s : State) (tx : TxId) (info : TxInfo) :
    (setTx s tx info).txs tx = some info := by
  simp [setTx]

theorem seg_setTx_other (s : State) (tx : TxId) (info : TxInfo)
    (tx' : TxId) (h : tx' ≠ tx) :
    (setTx s tx info).txs tx' = s.txs tx' := by
  simp [setTx, h]

theorem seg_noteLock_writeSet (info : TxInfo) (k : Key) :
    (noteLock info k).writeSet = info.writeSet := by
  unfold noteLock
  split <;> rfl

theorem seg_noteLock_phase (info : TxInfo) (k : Key) :
    (noteLock info k).phase = info.phase := by
  unfold noteLock
  split <;> rfl

theorem seg_foldl_noteLock_writeSet (entries : List (Key × Value)) (info : TxInfo) :
    (entries.foldl (fun inf e => noteLock inf e.1) info).writeSet =
      info.writeSet := by
  induction entries generalizing info with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih, seg_noteLock_writeSet]

theorem segInv_same (S : Content) (pre seg : List LogRecord) (s s' : State)
    (hinv : SegInv S pre seg s)
    (hwal : s'.wal = s.wal)
    (hcont : s'.content = s.content)
    (hcov : ∀ tx info, s'.txs tx = some info → info.phase = .Active →
      ∀ e ∈ info.writeSet, e.key ∈ updKeys seg) :
    SegInv S pre seg s' := by
  obtain ⟨hw, hf, hc, _⟩ := hinv
  exact ⟨by rw [hwal, hw], hf, by rw [hcont]; exact hc, hcov⟩


theorem segInv_del (S : Content) (pre seg : List LogRecord) (s : State)
    (tx : TxId) (info : TxInfo) (k : Key)
    (hinv : SegInv S pre seg s) (hTx : s.txs tx = some info)
    (hPhase : info.phase = .Active) :
    SegInv S pre
      (seg ++ [updRecord tx info k (contentLookup s.content k) none])
      (segDelState s tx info k) := by
  obtain ⟨hwal, hfirst, hcont, hcov⟩ := hinv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [segDelState_wal, hwal, List.append_assoc]
  · refine segFirst_append_single S [] seg _ hfirst ?_
    intro _ hmem
    have hk : k ∉ updKeys seg := by
      rw [mem_seenAfter_nil] at hmem; exact hmem
    simpa only [updRecord] using hcont k hk
  · intro k' hk'
    rw [segDelState_content]
    have hk'seg : k' ∉ updKeys seg := by
      intro hmem
      apply hk'
      rw [updKeys_append_single_update seg _ rfl]
      exact List.mem_append.mpr (Or.inl hmem)
    have hne : k' ≠ k := by
      intro he
      subst he
      apply hk'
      rw [updKeys_append_single_update seg _ rfl]
      exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
    rw [lookup_erase_of_ne s.content k k' hne]
    exact hcont k' hk'seg
  · intro tx' info' hTx' hPhase' e he
    by_cases hsame : tx' = tx
    · subst tx'
      rw [segDelState_txs_self] at hTx'
      cases hTx'
      change e ∈ info.writeSet ++ [{ key := k, before := contentLookup s.content k }] at he
      rw [List.mem_append] at he
      cases he with
      | inl hmem =>
        rw [updKeys_append_single_update seg _ rfl]
        exact List.mem_append.mpr (Or.inl (hcov tx info hTx hPhase e hmem))
      | inr hsingle =>
        rw [List.mem_singleton] at hsingle
        rw [updKeys_append_single_update seg _ rfl]
        exact List.mem_append.mpr (Or.inr (by rw [hsingle]; exact List.mem_singleton.mpr rfl))
    · rw [segDelState_txs_other s tx info k tx' hsame] at hTx'
      rw [updKeys_append_single_update seg _ rfl]
      exact List.mem_append.mpr (Or.inl (hcov tx' info' hTx' hPhase' e he))

theorem segInv_abort (S : Content) (pre seg : List LogRecord) (s : State)
    (tx : TxId) (info : TxInfo)
    (hinv : SegInv S pre seg s) (hTx : s.txs tx = some info)
    (hPhase : info.phase = .Active) :
    ∃ seg', SegInv S pre seg' (abortState s tx info) ∧
      (seg' = seg ∨ ∃ r, seg' = seg ++ [r]) := by
  obtain ⟨hwal, hfirst, hcont, hcov⟩ := hinv
  have hset : ∀ e ∈ info.writeSet, e.key ∈ updKeys seg :=
    hcov tx info hTx hPhase
  rcases seg_abortState_wal s tx info with hw | ⟨r, hrtype, hw⟩
  · refine ⟨seg, ?_, Or.inl rfl⟩
    refine ⟨?_, hfirst, ?_, ?_⟩
    · rw [hw]; exact hwal
    · intro k hk
      rw [seg_lookup_abortState_of_not s tx info k ?_]
      · exact hcont k hk
      · intro e he hek
        apply hk
        rw [← hek]
        exact hset e he
    · intro tx' info' hTx' hPhase' e he
      by_cases hsame : tx' = tx
      · subst tx'
        rw [seg_abortState_txs_self] at hTx'
        cases hTx'
        cases hPhase'
      · rw [seg_abortState_txs_other s tx info tx' hsame] at hTx'
        exact hcov tx' info' hTx' hPhase' e he
  · have hnU : r.type ≠ .Update := by
      intro h; rw [hrtype] at h; cases h
    refine ⟨seg ++ [r], ?_, Or.inr ⟨r, rfl⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hw, hwal, List.append_assoc]
    · refine segFirst_append_single S [] seg r hfirst ?_
      intro ht _
      rw [hrtype] at ht
      cases ht
    · intro k hk
      have hk' : k ∉ updKeys seg := by
        rw [updKeys_append_single_not seg r hnU] at hk
        exact hk
      rw [seg_lookup_abortState_of_not s tx info k ?_]
      · exact hcont k hk'
      · intro e he hek
        apply hk'
        rw [← hek]
        exact hset e he
    · intro tx' info' hTx' hPhase' e he
      by_cases hsame : tx' = tx
      · subst tx'
        rw [seg_abortState_txs_self] at hTx'
        cases hTx'
        cases hPhase'
      · rw [seg_abortState_txs_other s tx info tx' hsame] at hTx'
        rw [updKeys_append_single_not seg r hnU]
        exact hcov tx' info' hTx' hPhase' e he

theorem segInv_commit (S : Content) (pre seg : List LogRecord) (s : State)
    (tx : TxId) (info : TxInfo)
    (hinv : SegInv S pre seg s) (_hTx : s.txs tx = some info)
    (_hPhase : info.phase = .Active) :
    ∃ seg', SegInv S pre seg' (commitState s tx info) ∧
      (seg' = seg ∨ ∃ r, seg' = seg ++ [r]) := by
  obtain ⟨hwal, hfirst, hcont, hcov⟩ := hinv
  rcases seg_commitState_wal s tx info with hw | ⟨r, hrtype, hw⟩
  · refine ⟨seg, ?_, Or.inl rfl⟩
    refine ⟨?_, hfirst, ?_, ?_⟩
    · rw [hw]; exact hwal
    · rw [seg_commitState_content]; exact hcont
    · intro tx' info' hTx' hPhase' e he
      by_cases hsame : tx' = tx
      · subst tx'
        rw [seg_commitState_txs_self] at hTx'
        cases hTx'
        cases hPhase'
      · rw [seg_commitState_txs_other s tx info tx' hsame] at hTx'
        exact hcov tx' info' hTx' hPhase' e he
  · have hnU : r.type ≠ .Update := by
      intro h; rw [hrtype] at h; cases h
    refine ⟨seg ++ [r], ?_, Or.inr ⟨r, rfl⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hw, hwal, List.append_assoc]
    · refine segFirst_append_single S [] seg r hfirst ?_
      intro ht _
      rw [hrtype] at ht
      cases ht
    · intro k hk
      rw [seg_commitState_content]
      apply hcont k
      rwa [updKeys_append_single_not seg r hnU] at hk
    · intro tx' info' hTx' hPhase' e he
      by_cases hsame : tx' = tx
      · subst tx'
        rw [seg_commitState_txs_self] at hTx'
        cases hTx'
        cases hPhase'
      · rw [seg_commitState_txs_other s tx info tx' hsame] at hTx'
        rw [updKeys_append_single_not seg r hnU]
        exact hcov tx' info' hTx' hPhase' e he


theorem segInv_append_plain (S : Content) (pre seg : List LogRecord)
    (s s' : State) (r : LogRecord)
    (hinv : SegInv S pre seg s)
    (hr : r.type ≠ .Update)
    (hwal : s'.wal = s.wal ++ [r])
    (hcont : s'.content = s.content)
    (htxs : ∀ tx info, s'.txs tx = some info → s.txs tx = some info) :
    SegInv S pre (seg ++ [r]) s' := by
  obtain ⟨hw, hf, hc, hcov⟩ := hinv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hwal, hw, List.append_assoc]
  · refine segFirst_append_single S [] seg r hf ?_
    intro ht _
    exact absurd ht hr
  · intro k hk
    have hk' : k ∉ updKeys seg := by
      rwa [updKeys_append_single_not seg r hr] at hk
    rw [hcont]
    exact hc k hk'
  · intro tx info hTx' hPhase' e he
    rw [updKeys_append_single_not seg r hr]
    exact hcov tx info (htxs tx info hTx') hPhase' e he

theorem segInv_step (S : Content) (pre seg : List LogRecord) (s : State)
    (hinv : SegInv S pre seg s) {l : Label} {s' : State} (h : Step s l s') :
    ∃ seg', SegInv S pre seg' s' ∧
      (seg' = seg ∨ ∃ r, seg' = seg ++ [r]) := by
  obtain ⟨hwal, hfirst, hcont, hcov⟩ := hinv
  cases h with
  | begin =>
      refine ⟨seg, ?_, Or.inl rfl⟩
      refine segInv_same S pre seg _ _ ⟨hwal, hfirst, hcont, hcov⟩ ?_ ?_ ?_
      · simp [setTx]
      · simp [setTx]
      · intro tx info hTx hPhase e he
        by_cases hsame : tx = s.nextTxId
        · subst tx
          rw [seg_setTx_self] at hTx
          cases hTx
          simp at he
        · rw [seg_setTx_other _ _ _ _ hsame] at hTx
          exact hcov tx info hTx hPhase e he
  | getOk hTx0 hAct0 hLock =>
      rename_i tx info k
      refine ⟨seg, ?_, Or.inl rfl⟩
      refine segInv_same S pre seg _ _ ⟨hwal, hfirst, hcont, hcov⟩ ?_ ?_ ?_
      · simp [setTx]
      · simp [setTx]
      · intro tx' info' hTx' hPhase' e he
        by_cases hsame : tx' = tx
        · subst tx'
          rw [seg_setTx_self] at hTx'
          cases hTx'
          rw [seg_noteLock_writeSet] at he
          exact hcov tx info hTx0 hAct0 e he
        · rw [seg_setTx_other _ _ _ _ hsame] at hTx'
          exact hcov tx' info' hTx' hPhase' e he
  | getDenied hTx0 hAct0 hLock =>
      rename_i tx info k
      exact segInv_abort S pre seg s tx info ⟨hwal, hfirst, hcont, hcov⟩ hTx0 hAct0
  | putOk hTx0 hAct0 hLock =>
      rename_i tx info k v
      change ∃ seg', SegInv S pre seg' (segPutState s tx info k v) ∧
        (seg' = seg ∨ ∃ r, seg' = seg ++ [r])
      exact ⟨_, segInv_put S pre seg s tx info k v
        ⟨hwal, hfirst, hcont, hcov⟩ hTx0 hAct0, Or.inr ⟨_, rfl⟩⟩
  | putDenied hTx0 hAct0 hLock =>
      rename_i tx info k
      exact segInv_abort S pre seg s tx info ⟨hwal, hfirst, hcont, hcov⟩ hTx0 hAct0
  | deleteOk hTx0 hAct0 hLock hPresent =>
      rename_i tx info k
      change ∃ seg', SegInv S pre seg' (segDelState s tx info k) ∧
        (seg' = seg ∨ ∃ r, seg' = seg ++ [r])
      exact ⟨_, segInv_del S pre seg s tx info k
        ⟨hwal, hfirst, hcont, hcov⟩ hTx0 hAct0, Or.inr ⟨_, rfl⟩⟩
  | deleteMissing hTx0 hAct0 hLock hAbsent =>
      rename_i tx info k
      refine ⟨seg, ?_, Or.inl rfl⟩
      refine segInv_same S pre seg _ _ ⟨hwal, hfirst, hcont, hcov⟩ ?_ ?_ ?_
      · simp [setTx]
      · simp [setTx]
      · intro tx' info' hTx' hPhase' e he
        by_cases hsame : tx' = tx
        · subst tx'
          rw [seg_setTx_self] at hTx'
          cases hTx'
          rw [seg_noteLock_writeSet] at he
          exact hcov tx info hTx0 hAct0 e he
        · rw [seg_setTx_other _ _ _ _ hsame] at hTx'
          exact hcov tx' info' hTx' hPhase' e he
  | deleteDenied hTx0 hAct0 hLock =>
      rename_i tx info k
      exact segInv_abort S pre seg s tx info ⟨hwal, hfirst, hcont, hcov⟩ hTx0 hAct0
  | scanOk hTx0 hAct0 hLock =>
      rename_i tx info start end_
      refine ⟨seg, ?_, Or.inl rfl⟩
      refine segInv_same S pre seg _ _ ⟨hwal, hfirst, hcont, hcov⟩ ?_ ?_ ?_
      · simp [setTx]
      · simp [setTx]
      · intro tx' info' hTx' hPhase' e he
        by_cases hsame : tx' = tx
        · subst tx'
          rw [seg_setTx_self] at hTx'
          cases hTx'
          rw [seg_foldl_noteLock_writeSet] at he
          exact hcov tx info hTx0 hAct0 e he
        · rw [seg_setTx_other _ _ _ _ hsame] at hTx'
          exact hcov tx' info' hTx' hPhase' e he
  | scanDenied hTx0 hAct0 hLock =>
      rename_i tx info start end_
      exact segInv_abort S pre seg s tx info ⟨hwal, hfirst, hcont, hcov⟩ hTx0 hAct0
  | commit hTx0 hAct0 =>
      rename_i tx info
      exact segInv_commit S pre seg s tx info ⟨hwal, hfirst, hcont, hcov⟩ hTx0 hAct0
  | rollback hTx0 hAct0 =>
      rename_i tx info
      exact segInv_abort S pre seg s tx info ⟨hwal, hfirst, hcont, hcov⟩ hTx0 hAct0
  | forceAbort hTx0 hAct0 =>
      rename_i tx info
      exact segInv_abort S pre seg s tx info ⟨hwal, hfirst, hcont, hcov⟩ hTx0 hAct0
  | flushDb =>
      refine ⟨seg, ?_, Or.inl rfl⟩
      refine segInv_same S pre seg _ _ ⟨hwal, hfirst, hcont, hcov⟩ ?_ ?_ ?_
      · rfl
      · rfl
      · intro tx info hTx hPhase e he
        exact hcov tx info (by simpa using hTx) hPhase e he
  | flushWal =>
      refine ⟨seg, ?_, Or.inl rfl⟩
      refine segInv_same S pre seg _ _ ⟨hwal, hfirst, hcont, hcov⟩ ?_ ?_ ?_
      · rfl
      · rfl
      · intro tx info hTx hPhase e he
        exact hcov tx info (by simpa using hTx) hPhase e he
  | checkpoint hNoActive hDurable =>
      refine ⟨seg ++ [checkpointRecord s], ?_, Or.inr ⟨_, rfl⟩⟩
      refine segInv_append_plain S pre seg s _ (checkpointRecord s)
        ⟨hwal, hfirst, hcont, hcov⟩ ?_ ?_ ?_ ?_
      · intro hupd
        simp [checkpointRecord] at hupd
      · simp
      · simp
      · intro tx info hTx
        simpa using hTx


theorem segInv_execution (S : Content) (pre : List LogRecord) (s0 : State) :
    ∀ (tr : List Label) (s : State), Execution s0 tr s →
      ∀ seg, SegInv S pre seg s0 → ∃ seg', SegInv S pre seg' s := by
  intro tr s h
  induction h with
  | nil =>
      intro seg hinv
      exact ⟨seg, hinv⟩
  | cons hstep hrest ih =>
      intro seg hinv
      obtain ⟨seg1, hinv1, _⟩ := segInv_step S pre seg _ hinv hstep
      exact ih seg1 hinv1

/-- The precise condition on the segment start: no Active transaction
holds a pending write. This is what makes the initial write-set
coverage vacuous; it is strictly weaker than "no Active transaction"
(a read-only Active transaction is harmless, and its later writes are
all in the segment). `Step.checkpoint`'s `hNoActive` implies it. -/
def NoPendingWrites (s : State) : Prop :=
  ∀ tx info, s.txs tx = some info → info.phase = .Active →
    info.writeSet = []

/-- The code's checkpoint condition (no Active transaction) implies
`NoPendingWrites`: this is the bridge from `Step.checkpoint`'s
`hNoActive` to the segment-start hypothesis. -/
theorem noPendingWrites_of_noActive (s : State)
    (h : ∀ tx info, s.txs tx = some info → info.phase ≠ .Active) :
    NoPendingWrites s := by
  intro tx info hTx hPhase
  exact absurd hPhase (h tx info hTx)

theorem segFirst_of_execution (s0 : State)
    (hNoPending : NoPendingWrites s0)
    (tr : List Label) (s : State) (h : Execution s0 tr s) :
    SegFirst s0.content [] (s.wal.drop s0.wal.length) := by
  have hinit : SegInv s0.content s0.wal [] s0 :=
    ⟨by simp, trivial, (fun k _ => rfl),
      (fun tx info hTx hPhase e he => by
        rw [hNoPending tx info hTx hPhase] at he
        simp at he)⟩
  obtain ⟨seg, hinv⟩ :=
    segInv_execution s0.content s0.wal s0 tr s h [] hinit
  have hdrop : s.wal.drop s0.wal.length = seg := by
    rw [hinv.1]
    exact List.drop_left
  rw [hdrop]
  exact hinv.2.1


/-- `segFirst_of_execution` in the "no Active transaction" form, the
hypothesis `Step.checkpoint` directly supplies. -/
theorem segFirst_of_execution_of_noActive (s0 : State)
    (hNoActive : ∀ tx info, s0.txs tx = some info → info.phase ≠ .Active)
    (tr : List Label) (s : State) (h : Execution s0 tr s) :
    SegFirst s0.content [] (s.wal.drop s0.wal.length) :=
  segFirst_of_execution s0 (noPendingWrites_of_noActive s0 hNoActive) tr s h

theorem segFirst_of_execution_initial (init : Content) (tr : List Label)
    (s : State) (h : Execution (initialState init) tr s) :
    SegFirst init [] s.wal := by
  have hNoPending : NoPendingWrites (initialState init) := by
    intro tx info hTx
    simp [initialState] at hTx
  have hmain := segFirst_of_execution (initialState init) hNoPending tr s h
  simpa [initialState] using hmain


theorem mem_updKeys_append_single (pre : List LogRecord) (r : LogRecord) (k : Key) :
    k ∈ updKeys (pre ++ [r]) ↔
      k ∈ updKeys pre ∨ (r.type = .Update ∧ k = r.key) := by
  rw [updKeys_append, List.mem_append]
  by_cases hu : r.type = .Update
  · rw [updKeys_single_of_update r hu, List.mem_singleton]
    constructor
    · intro h
      cases h with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact Or.inr ⟨hu, h2⟩
    · intro h
      cases h with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact Or.inr (by rw [h2.2])
  · rw [updKeys_single_of_not r hu]
    simp [hu]

theorem segFirst_split_cons (S : Content) (pre : List LogRecord)
    (r : LogRecord) (rs : List LogRecord)
    (h : SegFirst S [] (pre ++ r :: rs)) :
    (r.type = .Update → r.key ∉ updKeys pre →
      r.before = contentLookup S r.key) ∧
      SegFirst S [] ((pre ++ [r]) ++ rs) := by
  have hassoc : pre ++ r :: rs = (pre ++ [r]) ++ rs := by
    rw [List.append_assoc]; rfl
  rw [hassoc] at h
  rw [segFirst_append] at h
  obtain ⟨hpre, hrest⟩ := h
  have hpre' := hpre
  rw [segFirst_append] at hpre'
  obtain ⟨_, hsingle⟩ := hpre'
  rw [segFirst_cons_iff] at hsingle
  obtain ⟨hcond, _⟩ := hsingle
  refine ⟨?_, ?_⟩
  · intro ht hk
    apply hcond ht
    intro hmem
    have h := (mem_seenAfter [] pre r.key).mp hmem
    cases h with
    | inl hnil => simp at hnil
    | inr hupd => exact hk hupd
  · rw [segFirst_append]
    exact ⟨hpre, hrest⟩

theorem firstBefores_invariant_first (recs : List LogRecord) (S : Content) :
    ∀ (seg pre : List LogRecord) (cur : Content) (C : List Key)
      (acc : List (Key × Option Value)),
      SegFirst S [] (pre ++ seg) →
      (∀ k, k ∉ updKeys pre → contentLookup cur k = contentLookup S k) →
      (∀ e ∈ acc, e.2 = contentLookup S e.1 ∨ e.1 ∈ C) →
      (∀ k, k ∈ updKeys pre → k ∈ C ∨ k ∈ acc.map Prod.fst) →
      ∀ e ∈ seg.foldl (firstBeforeStep recs) acc,
        e.2 = contentLookup S e.1 ∨
          e.1 ∈ committedKeysFrom recs C seg := by
  intro seg
  induction seg with
  | nil =>
      intro pre cur C acc _ _ hacc _ e he
      exact hacc e he
  | cons r rs ih =>
      intro pre cur C acc hfirst hcur hacc hT
      obtain ⟨hcondR, htailFirst⟩ := segFirst_split_cons S pre r rs hfirst
      have hacc' : ∀ e ∈ firstBeforeStep recs acc r,
          e.2 = contentLookup S e.1 ∨
            e.1 ∈ committedKeyStep recs C r := by
        intro e he
        by_cases hc : (r.type == .Update && !committedIn recs r.txId &&
            !(acc.any (fun e => e.1 == r.key))) = true
        · rw [firstBeforeStep_of_loser_new recs acc r hc] at he
          cases List.mem_append.mp he with
          | inl hmem =>
            cases hacc e hmem with
            | inl h1 => exact Or.inl h1
            | inr h2 => exact Or.inr (mem_committedKeyStep_of_mem recs C r h2)
          | inr hsingle =>
            rw [List.mem_singleton] at hsingle
            obtain ⟨hk1, hb1⟩ := Prod.ext_iff.mp hsingle
            have ht : r.type = .Update := by
              have hcc := hc
              rw [Bool.and_eq_true, Bool.and_eq_true] at hcc
              exact beq_iff_eq.mp hcc.1.1
            by_cases hkC : r.key ∈ C
            · refine Or.inr ?_
              rw [hk1]
              exact mem_committedKeyStep_of_mem recs C r hkC
            · have hkT : r.key ∉ updKeys pre := by
                intro hmem
                cases hT r.key hmem with
                | inl hC => exact hkC hC
                | inr hmap =>
                  obtain ⟨e', he'acc, he'1⟩ := List.mem_map.mp hmap
                  have hany : acc.any (fun e => e.1 == r.key) = true :=
                    List.any_eq_true.mpr ⟨e', he'acc, beq_iff_eq.mpr he'1⟩
                  have hcc := hc
                  rw [Bool.and_eq_true] at hcc
                  have h2 := hcc.2
                  rw [hany] at h2
                  simp at h2
              have hbef : r.before = contentLookup S r.key :=
                hcondR ht hkT
              refine Or.inl ?_
              rw [hb1, hbef, hk1]
        · rw [firstBeforeStep_of_not recs acc r hc] at he
          cases hacc e he with
          | inl h1 => exact Or.inl h1
          | inr h2 => exact Or.inr (mem_committedKeyStep_of_mem recs C r h2)
      have hT' : ∀ k, k ∈ updKeys (pre ++ [r]) →
          k ∈ committedKeyStep recs C r ∨
            k ∈ (firstBeforeStep recs acc r).map Prod.fst := by
        intro k hk
        have hk' := (mem_updKeys_append_single pre r k).mp hk
        cases hk' with
        | inl hmem =>
          cases hT k hmem with
          | inl hC => exact Or.inl (mem_committedKeyStep_of_mem recs C r hC)
          | inr hmap =>
            exact Or.inr (mem_firstBeforeStep_map_of_mem recs acc r hmap)
        | inr hpair =>
          obtain ⟨hu, hkkey⟩ := hpair
          subst hkkey
          by_cases hcc : (r.type == .Update && committedIn recs r.txId) = true
          · refine Or.inl ?_
            rw [show committedKeyStep recs C r = r.key :: C by
              simp [committedKeyStep, hcc]]
            exact List.mem_cons_self
          · have hcomm : committedIn recs r.txId = false := by
              cases hcm : committedIn recs r.txId with
              | false => rfl
              | true =>
                exfalso
                apply hcc
                rw [Bool.and_eq_true]
                exact ⟨beq_iff_eq.mpr hu, hcm⟩
            cases mem_firstBeforeStep_map_of_loser recs acc r hu hcomm rfl with
            | inl h1 => exact Or.inr h1
            | inr h2 =>
              exact Or.inr (mem_firstBeforeStep_map_of_mem recs acc r h2)
      have hcur' : ∀ k, k ∉ updKeys (pre ++ [r]) →
          contentLookup (applyAny cur r) k = contentLookup S k := by
        intro k hk
        have hkpre : k ∉ updKeys pre := by
          intro hmem
          apply hk
          exact (mem_updKeys_append_single pre r k).mpr (Or.inl hmem)
        by_cases hu : r.type = .Update
        · have hkR : k ≠ r.key := by
            intro he
            subst he
            apply hk
            exact (mem_updKeys_append_single pre r r.key).mpr
              (Or.inr ⟨hu, rfl⟩)
          rw [lookup_applyAny_of_ne cur r k hkR]
          exact hcur k hkpre
        · rw [applyAny_of_not_update cur r hu]
          exact hcur k hkpre
      exact ih (pre ++ [r]) (applyAny cur r) (committedKeyStep recs C r)
        (firstBeforeStep recs acc r) htailFirst hcur' hacc' hT'

theorem firstBefore_eq_or_mem_committed_first (recs seg : List LogRecord)
    (S : Content) (hfirst : SegFirst S [] seg) :
    ∀ e ∈ firstBefores recs seg,
      e.2 = contentLookup S e.1 ∨
        e.1 ∈ segCommittedKeys recs seg :=
  firstBefores_invariant_first recs S seg [] S [] [] hfirst
    (fun k _ => rfl) (fun e he => by simp at he)
    (fun k hk => by simp [updKeys] at hk)

theorem firstBefore_eq_segStart_of_segFirst (recs seg : List LogRecord)
    (S : Content) (hfirst : SegFirst S [] seg) {k : Key} {b : Option Value}
    (hmem : (k, b) ∈ firstBefores recs seg)
    (hk : k ∉ segCommittedKeys recs seg) :
    b = contentLookup S k := by
  cases firstBefore_eq_or_mem_committed_first recs seg S hfirst (k, b) hmem with
  | inl h => exact h
  | inr h => exact absurd h hk

/-- Item 4 (a) DERIVED FROM THE DISCIPLINE (strongest true form): for
a segment of WAL records produced by an execution from a state `s0`
with no active transaction, the first before-image of a loser-only
key equals the key's value at the segment start. This is the same
conclusion as `RecoveryFacts.firstBefore_eq_segStart_of_not_committed`,
with the `SegConsistent S seg` hypothesis replaced by the executable
discipline. -/
theorem firstBefore_eq_segStart_of_execution
    (s0 : State) (hNoPending : NoPendingWrites s0)
    (tr : List Label) (s : State) (h : Execution s0 tr s)
    (recs : List LogRecord) {k : Key} {b : Option Value}
    (hmem : (k, b) ∈ firstBefores recs (s.wal.drop s0.wal.length))
    (hk : k ∉ segCommittedKeys recs (s.wal.drop s0.wal.length)) :
    b = contentLookup s0.content k :=
  firstBefore_eq_segStart_of_segFirst recs (s.wal.drop s0.wal.length)
    s0.content (segFirst_of_execution s0 hNoPending tr s h) hmem hk

/-- The whole-WAL setting (`s0 = initialState init`): every execution
from a fresh model state starts with no active transaction. -/
theorem firstBefore_eq_segStart_of_execution_initial
    (init : Content) (tr : List Label) (s : State)
    (h : Execution (initialState init) tr s)
    (recs : List LogRecord) {k : Key} {b : Option Value}
    (hmem : (k, b) ∈ firstBefores recs s.wal)
    (hk : k ∉ segCommittedKeys recs s.wal) :
    b = contentLookup init k := by
  have hNoPending : NoPendingWrites (initialState init) := by
    intro tx info hTx
    simp [initialState] at hTx
  have hmain := firstBefore_eq_segStart_of_execution (initialState init)
    hNoPending tr s h recs hmem hk
  simpa [initialState] using hmain


-- Falsification, record level: an aborted write followed by a rewrite of
-- the same key makes the second record's before-image differ from the
-- all-images (applyAny) evolution, so full `SegConsistent` fails.

theorem segConsistent_abort_rewrite_false (k : Key) (v1 v2 : Value)
    (ab : LogRecord) (hAb : ab.type = .Abort) :
    ¬ SegConsistent ([] : Content)
      [{ type := .Update, key := k, before := none, after := some v1 },
       ab,
       { type := .Update, key := k, before := none, after := some v2 }] := by
  intro h
  have h2 := h.2
  have hb := h2.2.1 rfl
  have ha1 : applyAny ([] : Content)
      { type := .Update, key := k, before := none, after := some v1 } =
      contentApplyImage ([] : Content) k (some v1) := by
    simp [applyAny]
  have hnU : ab.type ≠ .Update := by
    intro h; rw [hAb] at h; cases h
  have ha2 : applyAny (applyAny ([] : Content)
      { type := .Update, key := k, before := none, after := some v1 }) ab =
      applyAny ([] : Content)
        { type := .Update, key := k, before := none, after := some v1 } :=
    applyAny_of_not_update _ ab hnU
  rw [ha2, ha1] at hb
  rw [lookup_applyImage_self] at hb
  exact absurd hb (by simp)


-- Falsification, execution level: the model's Step produces a segment
-- in which an aborted write is followed by a rewrite of the same key.

def segCexK : Key := ⟨#[1]⟩
def segCexV1 : Value := ⟨#[2]⟩
def segCexV2 : Value := ⟨#[3]⟩
def segCexS0 : State := initialState ([] : Content)
def segCexS1 : State := setTx { segCexS0 with nextTxId := segCexS0.nextTxId + 1 } segCexS0.nextTxId {}
def segCexInfo1 : TxInfo := {}
def segCexS2 : State := segPutState segCexS1 1 segCexInfo1 segCexK segCexV1
def segCexInfo2 : TxInfo :=
  { noteLock segCexInfo1 segCexK with
    writeSet := segCexInfo1.writeSet ++
      [{ key := segCexK, before := contentLookup segCexS1.content segCexK }]
    lastLsn := (walByteLength segCexS1.wal).toUInt64 }
def segCexS3 : State := abortState segCexS2 1 segCexInfo2
def segCexS4 : State := setTx { segCexS3 with nextTxId := segCexS3.nextTxId + 1 } segCexS3.nextTxId {}
def segCexS5 : State := segPutState segCexS4 segCexS3.nextTxId {} segCexK segCexV2

theorem segCex_step1 : Step segCexS0 (.begin segCexS0.nextTxId) segCexS1 :=
  Step.begin (s := segCexS0)

theorem segCex_step2 : Step segCexS1 (.put 1 segCexK segCexV1) segCexS2 := by
  refine Step.putOk (s := segCexS1) (tx := 1) (info := segCexInfo1) (k := segCexK)
    (v := segCexV1) ?_ ?_ ?_
  · exact seg_setTx_self segCexS0 segCexS0.nextTxId {}
  · rfl
  · simp [segCexS1, segCexS0, initialState, setTx, canAcquire, holders]

theorem segCex_step3 : Step segCexS2 (.rollback 1) segCexS3 := by
  refine Step.rollback (s := segCexS2) (tx := 1) (info := segCexInfo2) ?_ ?_
  · exact segPutState_txs_self segCexS1 1 segCexInfo1 segCexK segCexV1
  · simp [segCexInfo2, segCexInfo1, seg_noteLock_phase]

theorem segCex_step4 : Step segCexS3 (.begin segCexS3.nextTxId) segCexS4 :=
  Step.begin (s := segCexS3)

theorem segCex_step5 : Step segCexS4 (.put segCexS3.nextTxId segCexK segCexV2) segCexS5 := by
  refine Step.putOk (s := segCexS4) (tx := segCexS3.nextTxId) (info := {}) (k := segCexK)
    (v := segCexV2) ?_ ?_ ?_
  · exact seg_setTx_self segCexS3 segCexS3.nextTxId {}
  · rfl
  · simp [segCexS4, segCexS3, segCexS2, segCexS1, segCexS0, segCexInfo2, segCexInfo1, segPutState,
      initialState, setTx, canAcquire, holders, lockAcquire, lockReleaseAll,
      abortState, appendFor]

theorem segCex_exec : Execution segCexS0
    [.begin segCexS0.nextTxId, .put 1 segCexK segCexV1, .rollback 1,
     .begin segCexS3.nextTxId, .put segCexS3.nextTxId segCexK segCexV2] segCexS5 := by
  refine Execution.cons segCex_step1 ?_
  refine Execution.cons segCex_step2 ?_
  refine Execution.cons segCex_step3 ?_
  refine Execution.cons segCex_step4 ?_
  refine Execution.cons segCex_step5 ?_
  exact Execution.nil


theorem segConsistent_abort_rewrite_false' (k : Key) (v1 v2 : Value)
    (u1 ab u2 : LogRecord)
    (hu1 : u1.type = .Update) (hk1 : u1.key = k) (ha1 : u1.after = some v1)
    (hAb : ab.type = .Abort)
    (hu2 : u2.type = .Update) (hk2 : u2.key = k) (hb2 : u2.before = none)
    (_ha2 : u2.after = some v2) :
    ¬ SegConsistent ([] : Content) [u1, ab, u2] := by
  intro h
  have h20 := h.2
  have h2 := h20.2
  have hb := h2.1 hu2
  have ha1' : applyAny ([] : Content) u1 =
      contentApplyImage ([] : Content) k (some v1) := by
    simp [applyAny, hu1, hk1, ha1]
  have hnU : ab.type ≠ .Update := by
    intro hh; rw [hAb] at hh; cases hh
  have hcancel : applyAny (applyAny ([] : Content) u1) ab =
      applyAny ([] : Content) u1 :=
    applyAny_of_not_update _ ab hnU
  rw [hcancel, ha1'] at hb
  rw [hb2, hk2, lookup_applyImage_self] at hb
  exact absurd hb (by simp)

def segCexU1 : LogRecord := updRecord 1 segCexInfo1 segCexK (contentLookup segCexS1.content segCexK) (some segCexV1)
def segCexAb : LogRecord := { type := .Abort, txId := 1, prevLsn := segCexInfo2.lastLsn }
def segCexU2 : LogRecord := updRecord segCexS3.nextTxId {} segCexK (contentLookup segCexS3.content segCexK) (some segCexV2)

theorem segCexS3_lookup : contentLookup segCexS3.content segCexK = none := by
  decide

theorem segCex_wal : segCexS5.wal = [segCexU1, segCexAb, segCexU2] := by
  rfl

theorem segCex_not_segConsistent :
    ¬ SegConsistent segCexS0.content (segCexS5.wal.drop segCexS0.wal.length) := by
  have hdrop : segCexS5.wal.drop segCexS0.wal.length = segCexS5.wal := by
    simp [segCexS0, initialState]
  rw [show segCexS0.content = ([] : Content) from rfl, hdrop, segCex_wal]
  refine segConsistent_abort_rewrite_false' segCexK segCexV1 segCexV2 segCexU1 segCexAb segCexU2
    rfl rfl rfl rfl rfl rfl ?_ rfl
  show contentLookup segCexS3.content segCexK = none
  exact segCexS3_lookup

/-- The suffix of the same execution from `segCexS2` (after the first
`put`): an Active transaction with a pending write starts the segment. -/
theorem segCex_suffix_exec : Execution segCexS2
    [.rollback 1, .begin segCexS3.nextTxId,
     .put segCexS3.nextTxId segCexK segCexV2] segCexS5 := by
  refine Execution.cons segCex_step3 ?_
  refine Execution.cons segCex_step4 ?_
  refine Execution.cons segCex_step5 ?_
  exact Execution.nil

/-- `segCexS2` violates `NoPendingWrites`: transaction 1 is Active and
its write set holds the pending `(k, none)` from before the segment. -/
theorem segCexS2_pending : ¬ NoPendingWrites segCexS2 := by
  intro h
  have hTx : segCexS2.txs 1 = some segCexInfo2 :=
    segPutState_txs_self segCexS1 1 segCexInfo1 segCexK segCexV1
  have hPhase : segCexInfo2.phase = .Active := by
    simp [segCexInfo2, segCexInfo1, seg_noteLock_phase]
  have hws := h 1 segCexInfo2 hTx hPhase
  simp [segCexInfo2, segCexInfo1] at hws

theorem segCexS2_lookup :
    contentLookup segCexS2.content segCexK = some segCexV1 := by
  decide

theorem segCexS2_drop : segCexS5.wal.drop segCexS2.wal.length =
    [segCexAb, segCexU2] := by
  rw [segCex_wal]
  rfl

/-- Without `NoPendingWrites`, even `SegFirst` fails: the in-segment
`Abort` reverts key `k` from the pending write although the segment has
no earlier `Update` of `k` (only the `Abort`), so `Update2`'s
before-image `none` disagrees with the segment-start value `some v1`. -/
theorem segCexS2_segFirst_false :
    ¬ SegFirst segCexS2.content [] (segCexS5.wal.drop segCexS2.wal.length) := by
  intro h
  rw [segCexS2_drop] at h
  have hb := h.2.1 rfl
  have hknot : segCexK ∉
      ((if (segCexAb.type == LogRecordType.Update) = true then
        [segCexAb.key] else []) ++ ([] : List Key)) := by
    simp [segCexAb]
  have hval := hb hknot
  rw [show segCexU2.before = none from rfl,
      show segCexU2.key = segCexK from rfl,
      segCexS2_lookup] at hval
  exact absurd hval (by simp)

/-- NECESSITY of `NoPendingWrites`: the main theorem's hypothesis cannot
be dropped from the statement `∀ s0 tr s, Execution s0 tr s → SegFirst …`. -/
theorem noPendingWrites_necessary :
    ¬ (∀ (s0 : State) (tr : List Label) (s : State),
        Execution s0 tr s →
          SegFirst s0.content [] (s.wal.drop s0.wal.length)) := by
  intro h
  exact segCexS2_segFirst_false (h segCexS2 _ segCexS5 segCex_suffix_exec)

theorem exists_execution_not_segConsistent :
    ∃ (s0 : State) (tr : List Label) (s : State),
      Execution s0 tr s ∧
        ¬ SegConsistent s0.content (s.wal.drop s0.wal.length) :=
  ⟨segCexS0, _, segCexS5, segCex_exec, segCex_not_segConsistent⟩

/-!
## 6. Stage 5 loop closure — Theorem B's undo conjunct with `SegFirst`

This section re-proves the Stage 5 undo correctness chain with the
DERIVED `SegFirst` predicate in place of `SegConsistent`. Nothing in
`Proofs/RecoveryFacts.lean` or `Proofs/RedoUndo.lean` is modified; the
statements here are the same at the same `Content`/lookup level, with
one hypothesis weakened (`SegConsistent S seg` -> `SegFirst S [] seg`).
The committed-key branches reuse the `RecoveryFacts` lemmas unchanged
(they never inspect a before-image); only the loser-only branch is new,
and it is exactly `firstBefore_eq_segStart_of_segFirst`.

Hypothesis comparison (Section 3 item 3). `TheoremBAdoptedSegFirst`
below has the same hypothesis list as `RedoUndo.TheoremBAdopted` —
`DurableStateOk`, `CheckpointStartOk`, `RebuildCoversInit` — with the
undo-discipline hypothesis weakened from `SegConsistent S seg` to
`SegFirst S [] seg`. The latter is implied by the former
(`segConsistent_imp_segFirst`), so the hypothesis set is no stronger;
it is strictly weaker in the abort-rewrite segments where the literal
`SegConsistent` is false (Section 1).

EXECUTION-FLAVOURED REMOVAL. `undoSeg_redoSeg_cases_of_execution`
removes the segment hypothesis ENTIRELY for an execution whose segment
is the execution's own WAL suffix: for `s0` with `NoPendingWrites s0`
and any `Execution s0 tr s`, the three-case undo characterization holds
for `seg = s.wal.drop s0.wal.length` and `S = s0.content`, with no
`SegFirst`/`SegConsistent` premise. This is the strongest hypothesis-free
form available in this file.

REMAINING BRIDGE TO `recover` (stated, not hidden). To replace the
`SegFirst` hypothesis in `theoremB_adopted_segFirst` by
`NoPendingWrites` on a checkpoint state of the SAME execution, one needs
facts not present in the tree:

  (1) decode/encode inversion on model records,
      `decodeValidPrefix (walBytesOf recs) = recs`
      (LogRecordCodec gives `decodeLogRecord (encodeLogRecord r) =
       .ok ⟨normalize r, _⟩`; one additionally needs `normalize r = r`
       for every record the model appends, plus the prefix/fold lifting);
  (2) a correspondence between the record index
      `replayStart (decodeValidPrefix d.walBytes)` and the WAL length of
      the execution's checkpoint state `s0` (same decode bridge);
  (3) `s.durableWal` is a prefix of `s.wal`, so the decoded recovery
      segment is in general a PREFIX of the execution suffix; `SegFirst`
      is prefix-closed (`segFirst_append`), so (1)+(2) would close the
      gap, but (1) itself is not proved.

Consequently no `theoremB` with `NoPendingWrites` alone is claimed here;
the derived segment-level form is `undoSeg_redoSeg_cases_of_execution`.
-/

-- ------------------------------------------------------------------
-- 6.1 The loser-only clause with `SegFirst`.
-- ------------------------------------------------------------------

/-- The loser-only clause of item 4 (a) with the derived discipline:
undo restores the segment-start value, using
`firstBefore_eq_segStart_of_segFirst` instead of the (false-in-general)
`SegConsistent`. -/
theorem undoSeg_redoSeg_loserOnly_segFirst (recs seg : List LogRecord)
    (base S : Content) (hfirst : SegFirst S [] seg)
    {k : Key} {b : Option Value}
    (hmem : (k, b) ∈ firstBefores recs seg)
    (hk : k ∉ segCommittedKeys recs seg) :
    contentLookup (undoSeg recs seg (redoSeg recs seg base)) k =
      contentLookup S k := by
  rw [lookup_undoSeg_of_firstBefore recs seg (redoSeg recs seg base) hmem hk]
  exact firstBefore_eq_segStart_of_segFirst recs seg S hfirst hmem hk

/-- Item 4 (a), three-case characterization with `SegFirst S [] seg` in
place of `SegConsistent S seg`. The committed-key clause and the
untouched clause are the `RecoveryFacts` lemmas unchanged; only the
loser-only clause changes. -/
theorem undoSeg_redoSeg_cases_segFirst (recs seg : List LogRecord)
    (base S : Content) (hfirst : SegFirst S [] seg) (k : Key) :
    (k ∈ segCommittedKeys recs seg →
      ∃ pre r suf, seg = pre ++ r :: suf ∧
        committedUpdateFor recs r k ∧
        (∀ r' ∈ suf, ¬ committedUpdateFor recs r' k) ∧
        contentLookup (undoSeg recs seg (redoSeg recs seg base)) k =
          r.after) ∧
    ((∃ b, (k, b) ∈ firstBefores recs seg) →
      k ∉ segCommittedKeys recs seg →
      contentLookup (undoSeg recs seg (redoSeg recs seg base)) k =
        contentLookup S k) ∧
    (k ∉ segCommittedKeys recs seg →
      (∀ b, (k, b) ∉ firstBefores recs seg) →
      contentLookup (undoSeg recs seg (redoSeg recs seg base)) k =
        contentLookup base k) := by
  refine ⟨fun hk => undoSeg_redoSeg_committed recs seg base
      ((mem_segCommittedKeys recs seg k).mp hk), ?_, ?_⟩
  · intro hb hk
    obtain ⟨b, hbmem⟩ := hb
    exact undoSeg_redoSeg_loserOnly_segFirst recs seg base S hfirst hbmem hk
  · intro hk hno
    exact undoSeg_redoSeg_untouched recs seg base hk hno

-- ------------------------------------------------------------------
-- 6.2 Undo correctness at the committed-state lookup level.
-- ------------------------------------------------------------------

/-- Segment-level analogue of
`RedoUndo.undoSeg_redoSeg_lookup_eq_committedStateFrom` with the
undo-discipline hypothesis `SegFirst` (same `DurableStateOk` and
`CheckpointStartOk`). -/
theorem undoSeg_redoSeg_lookup_eq_committedStateFrom_segFirst
    (init : Content) (recs seg : List LogRecord) (S base : Content)
    (hseg : seg = recs.drop (replayStart recs))
    (hok : DurableStateOk init recs base)
    (hfirst : SegFirst S [] seg)
    (hck : CheckpointStartOk init recs S)
    (k : Key) :
    contentLookup (undoSeg recs seg (redoSeg recs seg base)) k =
      contentLookup (committedStateFrom init recs) k := by
  have hcases := undoSeg_redoSeg_cases_segFirst recs seg base S hfirst k
  by_cases hkC : k ∈ segCommittedKeys recs seg
  · rw [lookup_undoSeg_of_committedKey recs seg (redoSeg recs seg base) hkC]
    exact redoSeg_lookup_of_segment_committed init recs seg base
      ⟨replayStart recs, hseg⟩
      ((mem_segCommittedKeys recs seg k).mp hkC)
  · by_cases hb : ∃ b, (k, b) ∈ firstBefores recs seg
    · obtain ⟨b, hbmem⟩ := hb
      rw [hcases.2.1 ⟨b, hbmem⟩ hkC]
      exact hck k (fun r hr hcuf =>
        hkC ((mem_segCommittedKeys recs seg k).mpr
          ⟨r, hseg.symm ▸ hr, hcuf⟩))
    · have hno : ∀ r ∈ seg, ¬ (r.type = .Update ∧ r.key = k) := by
        intro r hr hupd
        obtain ⟨ht, hkk⟩ := hupd
        cases hcomm : committedIn recs r.txId with
        | true =>
          exact hkC ((mem_segCommittedKeys recs seg k).mpr
            ⟨r, hr, ⟨ht, hcomm, hkk⟩⟩)
        | false =>
          have hmem : k ∈ (firstBefores recs seg).map Prod.fst :=
            (mem_firstBefores_keys recs seg k).mpr ⟨r, hr, ht, hcomm, hkk⟩
          obtain ⟨e, he, hfst⟩ := List.mem_map.mp hmem
          exact hb ⟨e.2, by rw [← hfst]; exact he⟩
      rw [hcases.2.2 hkC (fun b hbmem => hb ⟨b, hbmem⟩)]
      exact hok.1 k (fun r hr => hno r (hseg.symm ▸ hr))

/-- `Model.recover` itself with the derived `SegFirst` hypothesis. -/
theorem recover_lookup_eq_committedStateFrom_segFirst
    (d : DurableState) (init S : Content)
    (hok : DurableStateOk init (decodeValidPrefix d.walBytes) d.dbContent)
    (hfirst : SegFirst S [] ((decodeValidPrefix d.walBytes).drop
      (replayStart (decodeValidPrefix d.walBytes))))
    (hck : CheckpointStartOk init (decodeValidPrefix d.walBytes) S)
    (k : Key) :
    contentLookup (recover d) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix d.walBytes)) k := by
  rw [recover_eq_undoSeg_redoSeg]
  exact undoSeg_redoSeg_lookup_eq_committedStateFrom_segFirst init
    (decodeValidPrefix d.walBytes)
    ((decodeValidPrefix d.walBytes).drop
      (replayStart (decodeValidPrefix d.walBytes)))
    S d.dbContent rfl hok hfirst hck k

-- ------------------------------------------------------------------
-- 6.3 Theorem B at lookup level, and in the adopted form.
-- ------------------------------------------------------------------

/-- Theorem B's two lookup conjuncts with `SegFirst` as the undo
hypothesis. The rebuild conjunct is unchanged (it never uses undo). -/
theorem theoremB_lookup_segFirst
    (init : Content) (tr : List Label) (s : State)
    (_hexec : Execution (initialState init) tr s)
    (S : Content)
    (hok : DurableStateOk init
      (decodeValidPrefix (durableOf s).walBytes)
      (durableOf s).dbContent)
    (hfirst : SegFirst S [] ((decodeValidPrefix (durableOf s).walBytes).drop
      (replayStart (decodeValidPrefix (durableOf s).walBytes))))
    (hck : CheckpointStartOk init
      (decodeValidPrefix (durableOf s).walBytes) S)
    (hcov : RebuildCoversInit init
      (decodeValidPrefix (durableOf s).walBytes)) :
    (∀ k, contentLookup (recover (durableOf s)) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix (durableOf s).walBytes)) k) ∧
    (∀ k, contentLookup (recoverRebuild (durableOf s)) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix (durableOf s).walBytes)) k) := by
  refine ⟨fun k => recover_lookup_eq_committedStateFrom_segFirst
      (durableOf s) init S hok hfirst hck k,
    fun k => recoverRebuild_lookup_eq_committedStateFrom
      (durableOf s) init hcov k⟩

/-- **Theorem B, adopted form with the derived discipline**: exactly
`RedoUndo.TheoremBAdopted` with `SegConsistent S seg` weakened to
`SegFirst S [] seg`. (Every `SegConsistent` instance yields a
`SegFirst` instance by `segConsistent_imp_segFirst`, so this hypothesis
set is no stronger.) -/
def TheoremBAdoptedSegFirst : Prop :=
  ∀ (init : Content) (tr : List Label) (s : State) (S : Content),
    Execution (initialState init) tr s →
    ∀ (_hok : DurableStateOk init
        (decodeValidPrefix (durableOf s).walBytes)
        (durableOf s).dbContent),
    ∀ (_hfirst : SegFirst S [] ((decodeValidPrefix (durableOf s).walBytes).drop
        (replayStart (decodeValidPrefix (durableOf s).walBytes)))),
    ∀ (_hck : CheckpointStartOk init
        (decodeValidPrefix (durableOf s).walBytes) S),
    ∀ (_hcov : RebuildCoversInit init
        (decodeValidPrefix (durableOf s).walBytes)),
    (∀ k, contentLookup (recover (durableOf s)) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix (durableOf s).walBytes)) k) ∧
    (∀ k, contentLookup (recoverRebuild (durableOf s)) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix (durableOf s).walBytes)) k)

/-- **Theorem B holds with the derived `SegFirst` discipline.** -/
theorem theoremB_adopted_segFirst : TheoremBAdoptedSegFirst := by
  intro init tr s S hexec hok hfirst hck hcov
  exact theoremB_lookup_segFirst init tr s hexec S hok hfirst hck hcov

/-- The new statement subsumes the old one: any `SegConsistent`
instance yields `SegFirst` (`segConsistent_imp_segFirst`), so
`TheoremBAdoptedSegFirst` implies `RedoUndo.TheoremBAdopted`. This is
the formal hypothesis-strength check: the new hypothesis set is weaker. -/
theorem theoremB_adopted_of_segFirst
    (h : TheoremBAdoptedSegFirst) : TheoremBAdopted := by
  intro init tr s S hexec hok hcons hck hcov
  exact h init tr s S hexec hok
    (segConsistent_imp_segFirst _ _ hcons) hck hcov

-- ------------------------------------------------------------------
-- 6.4 Execution-flavoured form: the segment hypothesis removed.
-- ------------------------------------------------------------------

/-- The three-case undo characterization for an execution's own WAL
suffix, with NO `SegFirst`/`SegConsistent` premise: `NoPendingWrites s0`
plus `Execution s0 tr s` derive it via `segFirst_of_execution`. -/
theorem undoSeg_redoSeg_cases_of_execution
    (s0 : State) (hNoPending : NoPendingWrites s0)
    (tr : List Label) (s : State) (h : Execution s0 tr s)
    (recs : List LogRecord) (base : Content) (k : Key) :
    (k ∈ segCommittedKeys recs (s.wal.drop s0.wal.length) →
      ∃ pre r suf, s.wal.drop s0.wal.length = pre ++ r :: suf ∧
        committedUpdateFor recs r k ∧
        (∀ r' ∈ suf, ¬ committedUpdateFor recs r' k) ∧
        contentLookup (undoSeg recs (s.wal.drop s0.wal.length)
          (redoSeg recs (s.wal.drop s0.wal.length) base)) k = r.after) ∧
    ((∃ b, (k, b) ∈ firstBefores recs (s.wal.drop s0.wal.length)) →
      k ∉ segCommittedKeys recs (s.wal.drop s0.wal.length) →
      contentLookup (undoSeg recs (s.wal.drop s0.wal.length)
        (redoSeg recs (s.wal.drop s0.wal.length) base)) k =
        contentLookup s0.content k) ∧
    (k ∉ segCommittedKeys recs (s.wal.drop s0.wal.length) →
      (∀ b, (k, b) ∉ firstBefores recs (s.wal.drop s0.wal.length)) →
      contentLookup (undoSeg recs (s.wal.drop s0.wal.length)
        (redoSeg recs (s.wal.drop s0.wal.length) base)) k =
        contentLookup base k) :=
  undoSeg_redoSeg_cases_segFirst recs (s.wal.drop s0.wal.length) base
    s0.content (segFirst_of_execution s0 hNoPending tr s h) k

/-- `SegFirst` is prefix-closed, the fact used in the remaining bridge
(see the section header): the recovery segment is in general a prefix
of an execution suffix when the durable WAL is shorter than the
in-memory WAL. -/
theorem segFirst_prefix (S : Content) (a b : List LogRecord)
    (h : SegFirst S [] (a ++ b)) : SegFirst S [] a :=
  (segFirst_append S [] a b).mp h |>.1

end JomoDB.Proofs

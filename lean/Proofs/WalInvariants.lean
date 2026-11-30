/-
Stage 5 — the WAL invariant package (TODO-PROOF.md, Stage 5).

PURPOSE. This module proves that every state reachable by a
model execution from `initialState init` satisfies `WalInv`:
the twelve-part invariant package tying the model state to the
replay semantics of `Proofs.WalEvolution` (the `evolveWal` fold
over the WAL). The package is exactly what Stage 5's Theorem B
assembly consumes: item 5 says the in-memory content and every
active transaction's undo list are precisely what replaying the
WAL produces; items 8 and 10 are the `TxBlocked` / `KeyBlocked` /
`Honest` hypotheses of the WalEvolution bridge
`evolveContent_lookup_eq_effFold`; and the corollary
`quiescent_content_eq_committed` chains item 5 with both
WalEvolution bridges to identify a quiescent state's content
with `committedStateFrom init s.wal`.

TWO RESTATEMENTS, recorded here rather than silently made
(the falsification protocol of this project):

  * Item 11 is stated with a Checkpoint exception:
    `r.type = .Checkpoint ∨ ∃ info, s.txs r.txId = some info`.
    The literal form (an info for EVERY record) is FALSE: the
    Checkpoint record appended by `Step.checkpoint` carries
    `txId = 0` (`Model.checkpointRecord`), and transaction 0
    never begins — ids are issued from `nextTxId`, which starts
    at 1 — so `s.txs 0 = none` in every reachable state while
    the Checkpoint record sits in the WAL. The exception costs
    nothing downstream: every use of item 11 is about Update /
    Commit / Abort records, whose types differ from Checkpoint.

  * The main theorem carries the side hypothesis
    `tr.length + 1 < 2^64`. Items 3 and 4 compare transaction
    ids with `nextTxId` in the `UInt64` order; a trace with
    `2^64 - 1` begins wraps the counter to 0 and falsifies both
    (the same wrap the Round 3 falsification recorded for the
    recovery seed). The bound excludes exactly the wrapping
    traces; every physically realisable trace satisfies it.
    Items 1–12 themselves are stated exactly as commissioned.

The induction also carries two side facts (`SideInv`):
`1 ≤ s.nextTxId.toNat` (so the Checkpoint record's `txId = 0`
is below `nextTxId`, item 3) and "no transaction id with an
info is 0" (so an end record's id is never the Checkpoint
record's id, item 8). Both hold initially and are preserved by
every step, using the no-wrap hypothesis at `begin`.
-/
import Proofs.Model
import Proofs.LockManager
import Proofs.TxReadWrite
import Proofs.TxScan
import Proofs.TxCommit
import Proofs.TxCoverage
import Proofs.LogRecordCodec
import Proofs.WalEvolution

namespace JomoDB.Proofs.WalInvariants

open JomoDB
open JomoDB.Proofs.Model
open JomoDB.Proofs.WalEvolution

/-- The spec of one transaction's undo list in item 5 of
`WalInv`: the mapped write set while Active, empty otherwise
or when the transaction does not exist. -/
def writeSpec (s : State) (tx : TxId) : List (Key × Option Value) :=
  match s.txs tx with
  | some info =>
      if info.phase = .Active then
        info.writeSet.map (fun e => (e.key, e.before))
      else []
  | none => []

/-- The twelve-part WAL invariant package. Item 11 carries the
Checkpoint exception documented in the module header. -/
def WalInv (init : Content) (s : State) : Prop :=
  (∃ t, s.wal = s.durableWal ++ t) ∧
  (∀ r ∈ s.wal, Canonical r) ∧
  (∀ r ∈ s.wal, r.txId < s.nextTxId) ∧
  (∀ tx info, s.txs tx = some info → tx < s.nextTxId) ∧
  ((evolveWal init s.wal).1 = s.content ∧
    ∀ tx, (evolveWal init s.wal).2 tx = writeSpec s tx) ∧
  (∀ tx info, s.txs tx = some info →
    info.writeSet.map (fun e => (e.key, e.before)) =
      (s.wal.filter (fun r => r.type == .Update && r.txId == tx)).map
        (fun r => (r.key, r.before))) ∧
  (∀ tx info, s.txs tx = some info →
    (info.phase = .Active → endedIn s.wal tx = false) ∧
    (endedIn s.wal tx = true → info.phase ≠ .Active)) ∧
  (TxBlocked s.wal ∧ KeyBlocked s.wal) ∧
  (∀ A k, (∃ u ∈ s.wal, u.type = .Update ∧ u.txId = A ∧ u.key = k) →
    endedIn s.wal A = false → (A, .Exclusive) ∈ s.locks k) ∧
  Honest init s.wal ∧
  (∀ r ∈ s.wal, r.type = .Checkpoint ∨
    ∃ info, s.txs r.txId = some info) ∧
  (∀ tx info, s.txs tx = some info → info.phase ≠ .Active →
    info.writeSet ≠ [] → endedIn s.wal tx = true)

/-- Side facts carried alongside `WalInv` in the induction:
the id counter never returns to 0, and transaction 0 never has
an info. -/
def SideInv (s : State) : Prop :=
  1 ≤ s.nextTxId.toNat ∧
  (∀ tx info, s.txs tx = some info → tx ≠ 0)

-- ------------------------------------------------------------------
-- List split helpers.
-- ------------------------------------------------------------------

/-- A member of a list splits it. -/
theorem mem_split {α : Type} {a : α} {l : List α} (h : a ∈ l) :
    ∃ pre post, l = pre ++ a :: post := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], xs, rfl⟩
    · obtain ⟨pre, post, rfl⟩ := ih h
      exact ⟨x :: pre, post, rfl⟩

/-- Splitting a list that is a one-element append: either the
split point is in the original list and the appended element
lands in the post part, or the split point IS the appended
element. -/
theorem split_append_single {α : Type} {l pre : List α} {e : α}
    {post : List α} {r : α} (h : pre ++ e :: post = l ++ [r]) :
    (∃ post', l = pre ++ e :: post' ∧ post = post' ++ [r]) ∨
    (pre = l ∧ e = r ∧ post = []) := by
  induction pre generalizing l with
  | nil =>
    cases l with
    | nil =>
      simp only [List.nil_append] at h
      have h' := List.cons.inj h
      exact Or.inr ⟨rfl, h'.1, h'.2⟩
    | cons x xs =>
      simp only [List.cons_append] at h
      have h' := List.cons.inj h
      exact Or.inl ⟨xs, by simp only [List.nil_append, ← h'.1], h'.2⟩
  | cons p pre ih =>
    cases l with
    | nil =>
      have hF : False := by
        have hlen := congrArg List.length h
        simp [List.length_append] at hlen
      exact hF.elim
    | cons x xs =>
      simp only [List.cons_append] at h
      have h' := List.cons.inj h
      rcases ih h'.2 with ⟨post', h1, h3⟩ | ⟨h1, h3, h4⟩
      · exact Or.inl ⟨post', by simp [h'.1, h1], h3⟩
      · exact Or.inr ⟨by simp [h'.1, h1], h3, h4⟩

-- ------------------------------------------------------------------
-- `endedIn` helpers.
-- ------------------------------------------------------------------

theorem endedIn_append_single (w : List LogRecord) (r : LogRecord)
    (tx : TxId) :
    endedIn (w ++ [r]) tx =
      (endedIn w tx ||
        ((r.type == .Commit || r.type == .Abort) && r.txId == tx)) := by
  simp [WalEvolution.endedIn, List.any_append]

theorem endedIn_of_mem {w : List LogRecord} {r : LogRecord}
    (hr : r ∈ w) (ht : r.type = .Commit ∨ r.type = .Abort)
    (tx : TxId) (hid : r.txId = tx) : endedIn w tx = true := by
  unfold WalEvolution.endedIn
  rw [List.any_eq_true]
  refine ⟨r, hr, ?_⟩
  have h1 : (r.type == .Commit || r.type == .Abort) = true := by
    rcases ht with h | h <;> simp [h]
  have h2 : (r.txId == tx) = true := by simp [hid]
  simp [h1, h2]

theorem mem_of_endedIn {w : List LogRecord} {tx : TxId}
    (h : endedIn w tx = true) :
    ∃ r ∈ w, (r.type = .Commit ∨ r.type = .Abort) ∧ r.txId = tx := by
  unfold WalEvolution.endedIn at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hcond⟩ := h
  rw [Bool.and_eq_true] at hcond
  obtain ⟨h1, h2⟩ := hcond
  rw [Bool.or_eq_true] at h1
  have ht : r.type = .Commit ∨ r.type = .Abort := by
    rcases h1 with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  exact ⟨r, hr, ht, by simpa using h2⟩

theorem endedIn_mono_single {w : List LogRecord} {tx : TxId}
    (r : LogRecord) (h : endedIn w tx = true) :
    endedIn (w ++ [r]) tx = true := by
  rw [endedIn_append_single, h]
  rfl

/-- An end record's id in the WAL is not the appended record's
id whenever the appended record is an Update by an active
transaction or an end record of one: the writer is Active, so
by item 7 it has not ended. -/
theorem end_id_ne_of_active {s : State} (h7 : ∀ tx info,
      s.txs tx = some info →
      (info.phase = .Active → endedIn s.wal tx = false) ∧
      (endedIn s.wal tx = true → info.phase ≠ .Active))
    {B : TxId} {info : TxInfo} (hTx : s.txs B = some info)
    (hPhase : info.phase = .Active) {e : LogRecord} (he : e ∈ s.wal)
    (ht : e.type = .Commit ∨ e.type = .Abort) : e.txId ≠ B := by
  intro hid
  have hend : endedIn s.wal B = true := endedIn_of_mem he ht B hid
  exact (h7 B info hTx).2 hend hPhase

-- ------------------------------------------------------------------
-- `evolveStep` / `evolveWal` helpers.
-- ------------------------------------------------------------------

theorem evolveStep_update (st : Content × (TxId → List (Key × Option Value)))
    (r : LogRecord) (h : r.type = .Update) :
    evolveStep st r = (contentApplyImage st.1 r.key r.after,
      fun tx => if tx == r.txId then st.2 tx ++ [(r.key, r.before)]
                else st.2 tx) := by
  simp [WalEvolution.evolveStep, h]

theorem evolveStep_commit (st : Content × (TxId → List (Key × Option Value)))
    (r : LogRecord) (h : r.type = .Commit) :
    evolveStep st r =
      (st.1, fun tx => if tx == r.txId then [] else st.2 tx) := by
  simp [WalEvolution.evolveStep, h]

theorem evolveStep_abort (st : Content × (TxId → List (Key × Option Value)))
    (r : LogRecord) (h : r.type = .Abort) :
    evolveStep st r = ((st.2 r.txId).reverse.foldl
        (fun c e => contentApplyImage c e.1 e.2) st.1,
      fun tx => if tx == r.txId then [] else st.2 tx) := by
  simp [WalEvolution.evolveStep, h]

theorem evolveStep_checkpoint
    (st : Content × (TxId → List (Key × Option Value)))
    (r : LogRecord) (h : r.type = .Checkpoint) :
    evolveStep st r = st := by
  simp [WalEvolution.evolveStep, h]

theorem evolveWal_append_single (init : Content) (w : List LogRecord)
    (r : LogRecord) :
    evolveWal init (w ++ [r]) = evolveStep (evolveWal init w) r := by
  simp [WalEvolution.evolveWal, List.foldl_append]

/-- The Abort replay fold over the mapped write set is the
model's undo fold over the write set itself. -/
theorem abort_fold_eq (ws : List TxState.WriteEntry) (c : Content) :
    (ws.map (fun e => (e.key, e.before))).reverse.foldl
        (fun cc e => contentApplyImage cc e.1 e.2) c =
      ws.reverse.foldl
        (fun cc e => contentApplyImage cc e.key e.before) c := by
  rw [← List.map_reverse, List.foldl_map]

-- ------------------------------------------------------------------
-- Canonical records (each is canonical by construction: the
-- fields `normalize` drops are at their defaults).
-- ------------------------------------------------------------------

theorem canonical_updRecord (tx : TxId) (info : TxInfo) (k : Key)
    (b a : Option Value) : Canonical (updRecord tx info k b a) := rfl

theorem canonical_commitRecord (tx : TxId) (info : TxInfo) :
    Canonical ({ type := .Commit, txId := tx,
                 prevLsn := info.lastLsn } : LogRecord) := rfl

theorem canonical_abortRecord (tx : TxId) (info : TxInfo) :
    Canonical ({ type := .Abort, txId := tx,
                 prevLsn := info.lastLsn } : LogRecord) := rfl

theorem canonical_checkpointRecord (s : State) :
    Canonical (checkpointRecord s) := rfl

-- ------------------------------------------------------------------
-- Blocked-ness under a one-record append.
-- ------------------------------------------------------------------

theorem txBlocked_append_single {w : List LogRecord} {r : LogRecord}
    (hTB : TxBlocked w)
    (hNew : ∀ e ∈ w, (e.type = .Commit ∨ e.type = .Abort) →
      e.txId ≠ r.txId) :
    TxBlocked (w ++ [r]) := by
  intro pre e post hdec hend r' hr'
  rcases split_append_single hdec.symm with ⟨post', h1, h2⟩ | ⟨h1, h2, h3⟩
  · have hew : e ∈ w := by
      rw [h1]
      exact List.mem_append_right _ (List.mem_cons_self)
    rw [h2] at hr'
    rw [List.mem_append] at hr'
    rcases hr' with hr' | hr'
    · exact hTB pre e post' h1 hend r' hr'
    · have hr'' : r' = r := by simpa using hr'
      have hne := hNew e hew hend
      rw [hr'']
      exact fun hh => hne hh.symm
  · rw [h3] at hr'
    simp at hr'

theorem keyBlocked_append_single {w : List LogRecord} {r : LogRecord}
    (hKB : KeyBlocked w) (hr : r.type = .Update)
    (hNew : ∀ pre u₁ mid, w = pre ++ u₁ :: mid →
      u₁.type = .Update → u₁.key = r.key → u₁.txId ≠ r.txId →
      ∃ e ∈ mid, (e.type = .Commit ∨ e.type = .Abort) ∧
        e.txId = u₁.txId) :
    KeyBlocked (w ++ [r]) := by
  intro pre u₁ mid u₂ post hdec h1 h2 hk hne
  rcases split_append_single hdec.symm with ⟨post', hw, hpost⟩ |
    ⟨hw, hu2, hpost⟩
  · exact hKB pre u₁ mid u₂ post' hw h1 h2 hk hne
  · exact hNew pre u₁ mid hw.symm h1
      (by rw [hu2] at hk; exact hk) (by rw [hu2] at hne; exact hne)

theorem keyBlocked_append_nonupdate {w : List LogRecord} {r : LogRecord}
    (hKB : KeyBlocked w) (hr : r.type ≠ .Update) :
    KeyBlocked (w ++ [r]) := by
  intro pre u₁ mid u₂ post hdec h1 h2 hk hne
  rcases split_append_single hdec.symm with ⟨post', hw, hpost⟩ |
    ⟨hw, hu2, hpost⟩
  · exact hKB pre u₁ mid u₂ post' hw h1 h2 hk hne
  · rw [hu2] at h2
    exact absurd h2 hr

/-- The new-Update case of `KeyBlocked`: an earlier Update of
the same key by another transaction either ended inside the
old WAL (and its end record sits between the two Updates, by
`TxBlocked`) or it never ended, in which case it still holds
the key Exclusively and the new writer could not have been
granted its Exclusive lock. -/
theorem keyBlocked_new_update {s : State} {B : TxId} {info : TxInfo}
    {k : Key} (hTB : TxBlocked s.wal)
    (h7 : ∀ tx info, s.txs tx = some info →
      (info.phase = .Active → endedIn s.wal tx = false) ∧
      (endedIn s.wal tx = true → info.phase ≠ .Active))
    (h9 : ∀ A k, (∃ u ∈ s.wal, u.type = .Update ∧ u.txId = A ∧
        u.key = k) → endedIn s.wal A = false →
        (A, .Exclusive) ∈ s.locks k)
    (hTx : s.txs B = some info) (hPhase : info.phase = .Active)
    (hLock : canAcquire s.locks B k .Exclusive = true)
    (r : LogRecord) (hrk : r.key = k) (hrid : r.txId = B)
    (pre : List LogRecord) (u₁ : LogRecord) (mid : List LogRecord)
    (hw : s.wal = pre ++ u₁ :: mid) (hu1 : u₁.type = .Update)
    (huk : u₁.key = r.key) (hne : u₁.txId ≠ r.txId) :
    ∃ e ∈ mid, (e.type = .Commit ∨ e.type = .Abort) ∧
      e.txId = u₁.txId := by
  have hAB : u₁.txId ≠ B := by rw [hrid] at hne; exact hne
  by_cases hend : endedIn s.wal u₁.txId = true
  · obtain ⟨e, hew, hEnd, hid⟩ := mem_of_endedIn hend
    have hu1w : u₁ ∈ s.wal := by
      rw [hw]
      exact List.mem_append_right _ (List.mem_cons_self)
    have hpos : e ∈ pre ∨ e = u₁ ∨ e ∈ mid := by
      rw [hw] at hew
      rw [List.mem_append] at hew
      rcases hew with h | h
      · exact Or.inl h
      · rw [List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
    rcases hpos with hpre | rfl | hmid
    · -- `e` sits before `u₁`: then `u₁` is a record of `A`
      -- after `A`'s end record, contradicting `TxBlocked`.
      obtain ⟨preE, preE', hpreEq⟩ := mem_split hpre
      have hw2 : s.wal = preE ++ e :: (preE' ++ u₁ :: mid) := by
        rw [hw, hpreEq]
        simp [List.append_assoc]
      have hcontra := hTB preE e (preE' ++ u₁ :: mid) hw2 hEnd u₁
        (by simp)
      exact (hcontra hid.symm).elim
    · -- `e = u₁`: an Update is not an end record.
      rw [hu1] at hEnd
      rcases hEnd with h | h <;> simp at h
    · exact ⟨e, hmid, hEnd, hid⟩
  · have hendF : endedIn s.wal u₁.txId = false := by
      cases e : endedIn s.wal u₁.txId with
      | true => exact absurd e hend
      | false => rfl
    have hu1w : u₁ ∈ s.wal := by
      rw [hw]
      exact List.mem_append_right _ (List.mem_cons_self)
    have hHold : (u₁.txId, .Exclusive) ∈ s.locks k :=
      h9 u₁.txId k ⟨u₁, hu1w, hu1, rfl, by rw [huk, hrk]⟩ hendF
    have hcomp := compat_of_canAcquire hLock hHold
    unfold compatEntry at hcomp
    have hAne : (u₁.txId == B) = false := by simp [hAB]
    simp [hAne] at hcomp

-- ------------------------------------------------------------------
-- State-function evaluation helpers.
-- ------------------------------------------------------------------

theorem abortState_txs (s : State) (B : TxId) (info : TxInfo)
    (tx' : TxId) :
    (abortState s B info).txs tx' =
      if tx' == B then
        some { info with phase := .Aborted, lockKeys := [] }
      else s.txs tx' := by
  unfold abortState setTx appendFor
  by_cases he : info.writeSet.isEmpty = true <;> simp [he]

theorem commitState_txs (s : State) (B : TxId) (info : TxInfo)
    (tx' : TxId) :
    (commitState s B info).txs tx' =
      if tx' == B then
        some { info with phase := .Committed, lockKeys := [] }
      else s.txs tx' := by
  unfold commitState setTx appendFor
  by_cases he : info.writeSet.isEmpty = true <;> simp [he]

theorem abortState_next (s : State) (B : TxId) (info : TxInfo) :
    (abortState s B info).nextTxId = s.nextTxId := by
  unfold abortState setTx appendFor
  by_cases he : info.writeSet.isEmpty = true <;> simp [he]

theorem commitState_next (s : State) (B : TxId) (info : TxInfo) :
    (commitState s B info).nextTxId = s.nextTxId := by
  unfold commitState setTx appendFor
  by_cases he : info.writeSet.isEmpty = true <;> simp [he]

theorem foldl_noteLock_writeSet (es : List (Key × Value))
    (info : TxInfo) :
    (es.foldl (fun inf e => noteLock inf e.1) info).writeSet =
      info.writeSet := by
  induction es generalizing info with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih]
    exact noteLock_writeSet info e.1

theorem foldl_noteLock_phase (es : List (Key × Value)) (info : TxInfo) :
    (es.foldl (fun inf e => noteLock inf e.1) info).phase =
      info.phase := by
  induction es generalizing info with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih]
    exact noteLock_phase info e.1

/-- The filter of the WAL by one transaction's Updates is empty
when no record of that transaction is in the WAL. -/
theorem filter_upd_eq_nil_of_forall {w : List LogRecord} {B : TxId}
    (h : ∀ r ∈ w, r.txId ≠ B) :
    w.filter (fun r => r.type == .Update && r.txId == B) = [] := by
  rw [List.filter_eq_nil_iff]
  intro r hr
  have h2 : (r.txId == B) = false := by simp [h r hr]
  simp [h2]

-- ------------------------------------------------------------------
-- The step-preservation bundle and its per-shape lemmas.
-- ------------------------------------------------------------------

/-- What every step lemma concludes: the invariant package and
the side facts hold in the post-state, and the id counter grew
by at most one. -/
def StepOk (init : Content) (s s' : State) : Prop :=
  WalInv init s' ∧ SideInv s' ∧
  s'.nextTxId.toNat ≤ s.nextTxId.toNat + 1

theorem setTx_txs_of_ne {s : State} {B tx' : TxId} {info' : TxInfo}
    (h : tx' ≠ B) : (setTx s B info').txs tx' = s.txs tx' := by
  simp [setTx, h]

theorem setTx_txs_self {s : State} {B : TxId} {info' : TxInfo} :
    (setTx s B info').txs B = some info' := by
  simp [setTx]

/-- `Step.flushDb`: only the durable content moves. -/
theorem flushDb_walInv {init : Content} {s : State}
    (hInv : WalInv init s) (hSide : SideInv s) :
    StepOk init s { s with durableContent := s.content } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hInv
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩,
    hSide, ?_⟩
  show s.nextTxId.toNat ≤ s.nextTxId.toNat + 1
  omega

/-- `Step.flushWal`: only the durable WAL moves, to the whole
current WAL. -/
theorem flushWal_walInv {init : Content} {s : State}
    (hInv : WalInv init s) (hSide : SideInv s) :
    StepOk init s { s with durableWal := s.wal } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hInv
  refine ⟨⟨⟨[], (List.append_nil s.wal).symm⟩, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, h12⟩, hSide, ?_⟩
  show s.nextTxId.toNat ≤ s.nextTxId.toNat + 1
  omega

/-- `Step.begin`: a fresh id from the counter. The no-wrap
hypothesis is used exactly here (and in item 3/4 above). -/
theorem begin_walInv {init : Content} {s : State}
    (hInv : WalInv init s) (hSide : SideInv s)
    (hNW : s.nextTxId.toNat + 1 < 18446744073709551616) :
    StepOk init s
      (setTx { s with nextTxId := s.nextTxId + 1 } s.nextTxId {}) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hInv
  obtain ⟨hS1, hS2⟩ := hSide
  have hB1 : (s.nextTxId + 1).toNat = s.nextTxId.toNat + 1 := by
    rw [UInt64.toNat_add]
    simp [Nat.mod_eq_of_lt hNW]
  have hlt_succ : ∀ {a : TxId}, a < s.nextTxId → a < s.nextTxId + 1 := by
    intro a ha
    rw [UInt64.lt_iff_toNat_lt] at ha ⊢
    rw [hB1]
    omega
  have htxsB : s.txs s.nextTxId = none := by
    cases h : s.txs s.nextTxId with
    | none => rfl
    | some info =>
      exact absurd (h4 _ info h) (by
        rw [UInt64.lt_iff_toNat_lt]
        simp)
  refine ⟨⟨h1, h2, ?_, ?_, ?_, ?_, ?_, h8, h9, h10, ?_, ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  · -- Item 3: old records are below the old counter, hence the new.
    intro r hr
    show r.txId < s.nextTxId + 1
    exact hlt_succ (h3 r hr)
  · -- Item 4.
    intro tx info' htx'
    show tx < s.nextTxId + 1
    by_cases h : tx = s.nextTxId
    · subst h
      rw [UInt64.lt_iff_toNat_lt, hB1]
      omega
    · have e : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs tx = s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact hlt_succ (h4 tx info' htx')
  · -- Item 5.
    refine ⟨h5.1, ?_⟩
    intro tx
    by_cases h : tx = s.nextTxId
    · subst h
      have hspec : writeSpec
          (setTx { s with nextTxId := s.nextTxId + 1 }
            s.nextTxId {}) s.nextTxId = [] := by
        simp [writeSpec, setTx_txs_self]
      have hspec0 : writeSpec s s.nextTxId = [] := by
        simp [writeSpec, htxsB]
      rw [hspec, ← hspec0]
      exact h5.2 s.nextTxId
    · have e : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs tx = s.txs tx := setTx_txs_of_ne h
      have hspec : writeSpec
          (setTx { s with nextTxId := s.nextTxId + 1 }
            s.nextTxId {}) tx = writeSpec s tx := by
        unfold writeSpec
        rw [e]
      rw [hspec]
      exact h5.2 tx
  · -- Item 6.
    intro tx info' htx'
    by_cases h : tx = s.nextTxId
    · subst h
      have e : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs s.nextTxId = some ({} : TxInfo) :=
        setTx_txs_self
      rw [e] at htx'
      have hinfo : info' = {} := (Option.some.inj htx').symm
      subst hinfo
      have hf : s.wal.filter
          (fun r => r.type == .Update && r.txId == s.nextTxId) = [] :=
        filter_upd_eq_nil_of_forall (fun r hr hid =>
          absurd (hid ▸ h3 r hr) (by
            rw [UInt64.lt_iff_toNat_lt]; simp))
      show ({} : TxInfo).writeSet.map (fun e => (e.key, e.before)) =
        (s.wal.filter
          (fun r => r.type == .Update && r.txId == s.nextTxId)).map
          (fun r => (r.key, r.before))
      rw [hf]
      rfl
    · have e : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs tx = s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact h6 tx info' htx'
  · -- Item 7.
    intro tx info' htx'
    by_cases h : tx = s.nextTxId
    · subst h
      have e : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs s.nextTxId = some ({} : TxInfo) :=
        setTx_txs_self
      rw [e] at htx'
      have hinfo : info' = {} := (Option.some.inj htx').symm
      subst hinfo
      have hendF : endedIn s.wal s.nextTxId = false := by
        cases he : endedIn s.wal s.nextTxId with
        | false => rfl
        | true =>
          obtain ⟨r, hr, -, hid⟩ := mem_of_endedIn he
          exact absurd (hid ▸ h3 r hr) (by
            rw [UInt64.lt_iff_toNat_lt]; simp)
      refine ⟨fun _ => hendF, ?_⟩
      intro hend
      have hend' : endedIn s.wal s.nextTxId = true := hend
      rw [hendF] at hend'
      exact absurd hend' (by decide)
    · have e : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs tx = s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact h7 tx info' htx'
  · -- Item 11.
    intro r hr
    rcases h11 r hr with h | ⟨info', htx'⟩
    · exact Or.inl h
    · by_cases h : r.txId = s.nextTxId
      · rw [h]
        exact Or.inr ⟨{}, setTx_txs_self⟩
      · have e : (setTx { s with nextTxId := s.nextTxId + 1 }
            s.nextTxId {}).txs r.txId = s.txs r.txId :=
          setTx_txs_of_ne h
        exact Or.inr ⟨info', by rw [e]; exact htx'⟩
  · -- Item 12.
    intro tx info' htx' hp hws
    by_cases h : tx = s.nextTxId
    · subst h
      have e : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs s.nextTxId = some ({} : TxInfo) :=
        setTx_txs_self
      rw [e] at htx'
      have hinfo : info' = {} := (Option.some.inj htx').symm
      subst hinfo
      exact (hws rfl).elim
    · have e : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs tx = s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact h12 tx info' htx' hp hws
  · -- SideInv: the counter stays ≥ 1.
    show 1 ≤ (s.nextTxId + 1).toNat
    rw [hB1]
    omega
  · -- SideInv: no id with an info is 0.
    intro tx info' htx'
    by_cases h : tx = s.nextTxId
    · subst h
      intro h0
      rw [h0] at hS1
      simp at hS1
    · have e : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs tx = s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact hS2 tx info' htx'
  · show (s.nextTxId + 1).toNat ≤ s.nextTxId.toNat + 1
    omega

theorem writeSpec_setTx_self {s : State} {B : TxId} {info' : TxInfo} :
    writeSpec (setTx s B info') B =
      if info'.phase = .Active then
        info'.writeSet.map (fun e => (e.key, e.before))
      else [] := by
  simp [writeSpec, setTx_txs_self]

theorem writeSpec_setTx_of_ne {s : State} {B tx : TxId}
    {info' : TxInfo} (h : tx ≠ B) :
    writeSpec (setTx s B info') tx = writeSpec s tx := by
  simp [writeSpec, setTx_txs_of_ne h]

theorem writeSpec_of_txs {s : State} {B : TxId} {info : TxInfo}
    (h : s.txs B = some info) :
    writeSpec s B =
      if info.phase = .Active then
        info.writeSet.map (fun e => (e.key, e.before))
      else [] := by
  simp [writeSpec, h]

/-- The lock-only steps (`Step.getOk`, `Step.deleteMissing`):
a granted acquire and a `noteLock` bookkeeping update; WAL,
content and durability are untouched. -/
theorem noteLockStep_walInv {init : Content} {s : State} {B : TxId}
    {info : TxInfo} {k : Key} {m : LockMode}
    (hInv : WalInv init s) (hSide : SideInv s)
    (hTx : s.txs B = some info) (hPhase : info.phase = .Active) :
    StepOk init s
      (setTx { s with locks := lockAcquire s.locks B k m } B
        (noteLock info k)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hInv
  obtain ⟨hS1, hS2⟩ := hSide
  have hTxB : (setTx { s with locks := lockAcquire s.locks B k m } B
      (noteLock info k)).txs B = some (noteLock info k) :=
    setTx_txs_self
  refine ⟨⟨h1, h2, h3, ?_, ?_, ?_, ?_, h8, ?_, h10, ?_, ?_⟩,
    ⟨hS1, ?_⟩, ?_⟩
  · -- Item 4.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      exact h4 B info hTx
    · have e : (setTx { s with locks := lockAcquire s.locks B k m } B
          (noteLock info k)).txs tx = s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact h4 tx info' htx'
  · -- Item 5.
    refine ⟨h5.1, ?_⟩
    intro tx
    by_cases h : tx = B
    · rw [h]
      have hs1 : writeSpec
          (setTx { s with locks := lockAcquire s.locks B k m } B
            (noteLock info k)) B =
          if info.phase = .Active then
            info.writeSet.map (fun e => (e.key, e.before)) else [] := by
        rw [writeSpec_setTx_self, noteLock_phase, noteLock_writeSet]
      have hs2 : writeSpec s B =
          if info.phase = .Active then
            info.writeSet.map (fun e => (e.key, e.before)) else [] :=
        writeSpec_of_txs hTx
      rw [hs1, ← hs2]
      exact h5.2 B
    · rw [writeSpec_setTx_of_ne h]
      exact h5.2 tx
  · -- Item 6.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      rw [hTxB] at htx'
      have hinfo : info' = noteLock info k := (Option.some.inj htx').symm
      subst hinfo
      rw [noteLock_writeSet]
      exact h6 B info hTx
    · have e : (setTx { s with locks := lockAcquire s.locks B k m } B
          (noteLock info k)).txs tx = s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact h6 tx info' htx'
  · -- Item 7.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      rw [hTxB] at htx'
      have hinfo : info' = noteLock info k := (Option.some.inj htx').symm
      subst hinfo
      refine ⟨?_, ?_⟩
      · intro hp
        rw [noteLock_phase] at hp
        exact (h7 B info hTx).1 hp
      · intro hend
        have hend' : endedIn s.wal B = true := hend
        have hne := (h7 B info hTx).2 hend'
        rw [noteLock_phase]
        exact hne
    · have e : (setTx { s with locks := lockAcquire s.locks B k m } B
          (noteLock info k)).txs tx = s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact h7 tx info' htx'
  · -- Item 9.
    intro A k' hEx hend
    have hHold := h9 A k' hEx hend
    obtain ⟨m', hm', hmode⟩ := lockAcquire_holder hHold
    have hm'' : (A, m') ∈
        (setTx { s with locks := lockAcquire s.locks B k m } B
          (noteLock info k)).locks k' := hm'
    rcases hmode with rfl | ⟨h, rfl⟩
    · exact hm''
    · exact absurd h (by decide)
  · -- Item 11.
    intro r hr
    rcases h11 r hr with h | ⟨info', htx'⟩
    · exact Or.inl h
    · by_cases h : r.txId = B
      · rw [h]
        exact Or.inr ⟨noteLock info k, hTxB⟩
      · exact Or.inr ⟨info', by
          rw [setTx_txs_of_ne h]; exact htx'⟩
  · -- Item 12.
    intro tx info' htx' hp hws
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      rw [hTxB] at htx'
      have hinfo : info' = noteLock info k := (Option.some.inj htx').symm
      subst hinfo
      rw [noteLock_phase] at hp
      exact (hp hPhase).elim
    · have e : (setTx { s with locks := lockAcquire s.locks B k m } B
          (noteLock info k)).txs tx = s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact h12 tx info' htx' hp hws
  · -- SideInv: no id with an info is 0.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      exact hS2 B info hTx
    · have e : (setTx { s with locks := lockAcquire s.locks B k m } B
          (noteLock info k)).txs tx = s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact hS2 tx info' htx'
  · show s.nextTxId.toNat ≤ s.nextTxId.toNat + 1
    omega

/-- `Step.scanOk`: a fold of Shared acquires over the returned
entries and a fold of `noteLock` over the same entries; WAL,
content and durability are untouched. -/
theorem scanStep_walInv {init : Content} {s : State} {B : TxId}
    {info : TxInfo} {start end_ : Key}
    (hInv : WalInv init s) (hSide : SideInv s)
    (hTx : s.txs B = some info) (hPhase : info.phase = .Active) :
    StepOk init s
      (setTx
        { s with locks := (scanEntries s.content start end_).foldl (fun ls e => lockAcquire ls B e.1 .Shared) s.locks }
        B
        ((scanEntries s.content start end_).foldl
          (fun inf e => noteLock inf e.1) info)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hInv
  obtain ⟨hS1, hS2⟩ := hSide
  have hTxB : (setTx
      { s with locks := (scanEntries s.content start end_).foldl (fun ls e => lockAcquire ls B e.1 .Shared) s.locks }
      B ((scanEntries s.content start end_).foldl
        (fun inf e => noteLock inf e.1) info)).txs B =
      some ((scanEntries s.content start end_).foldl
        (fun inf e => noteLock inf e.1) info) :=
    setTx_txs_self
  refine ⟨⟨h1, h2, h3, ?_, ?_, ?_, ?_, h8, ?_, h10, ?_, ?_⟩,
    ⟨hS1, ?_⟩, ?_⟩
  · -- Item 4.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      exact h4 B info hTx
    · have e : (setTx
          { s with locks := (scanEntries s.content start end_).foldl (fun ls e => lockAcquire ls B e.1 .Shared) s.locks }
          B ((scanEntries s.content start end_).foldl
            (fun inf e => noteLock inf e.1) info)).txs tx =
          s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact h4 tx info' htx'
  · -- Item 5.
    refine ⟨h5.1, ?_⟩
    intro tx
    by_cases h : tx = B
    · rw [h]
      have hs1 : writeSpec
          (setTx
            { s with locks := (scanEntries s.content start end_).foldl (fun ls e => lockAcquire ls B e.1 .Shared) s.locks }
            B ((scanEntries s.content start end_).foldl
              (fun inf e => noteLock inf e.1) info)) B =
          if info.phase = .Active then
            info.writeSet.map (fun e => (e.key, e.before)) else [] := by
        rw [writeSpec_setTx_self, foldl_noteLock_phase,
          foldl_noteLock_writeSet]
      have hs2 : writeSpec s B =
          if info.phase = .Active then
            info.writeSet.map (fun e => (e.key, e.before)) else [] :=
        writeSpec_of_txs hTx
      rw [hs1, ← hs2]
      exact h5.2 B
    · rw [writeSpec_setTx_of_ne h]
      exact h5.2 tx
  · -- Item 6.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      rw [hTxB] at htx'
      have hinfo : info' = (scanEntries s.content start end_).foldl
          (fun inf e => noteLock inf e.1) info :=
        (Option.some.inj htx').symm
      subst hinfo
      rw [foldl_noteLock_writeSet]
      exact h6 B info hTx
    · have e : (setTx
          { s with locks := (scanEntries s.content start end_).foldl (fun ls e => lockAcquire ls B e.1 .Shared) s.locks }
          B ((scanEntries s.content start end_).foldl
            (fun inf e => noteLock inf e.1) info)).txs tx =
          s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact h6 tx info' htx'
  · -- Item 7.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      rw [hTxB] at htx'
      have hinfo : info' = (scanEntries s.content start end_).foldl
          (fun inf e => noteLock inf e.1) info :=
        (Option.some.inj htx').symm
      subst hinfo
      refine ⟨?_, ?_⟩
      · intro hp
        rw [foldl_noteLock_phase] at hp
        exact (h7 B info hTx).1 hp
      · intro hend
        have hend' : endedIn s.wal B = true := hend
        have hne := (h7 B info hTx).2 hend'
        rw [foldl_noteLock_phase]
        exact hne
    · have e : (setTx
          { s with locks := (scanEntries s.content start end_).foldl (fun ls e => lockAcquire ls B e.1 .Shared) s.locks }
          B ((scanEntries s.content start end_).foldl
            (fun inf e => noteLock inf e.1) info)).txs tx =
          s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact h7 tx info' htx'
  · -- Item 9.
    intro A k' hEx hend
    have hHold := h9 A k' hEx hend
    obtain ⟨m', hm', hmode⟩ := lockAcquire_foldl_holder hHold
    have hm'' : (A, m') ∈
        (setTx
          { s with locks := (scanEntries s.content start end_).foldl (fun ls e => lockAcquire ls B e.1 .Shared) s.locks }
          B ((scanEntries s.content start end_).foldl
            (fun inf e => noteLock inf e.1) info)).locks k' := hm'
    rcases hmode with rfl | ⟨h, rfl⟩
    · exact hm''
    · exact absurd h (by decide)
  · -- Item 11.
    intro r hr
    rcases h11 r hr with h | ⟨info', htx'⟩
    · exact Or.inl h
    · by_cases h : r.txId = B
      · rw [h]
        exact Or.inr ⟨_, hTxB⟩
      · exact Or.inr ⟨info', by
          rw [setTx_txs_of_ne h]; exact htx'⟩
  · -- Item 12.
    intro tx info' htx' hp hws
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      rw [hTxB] at htx'
      have hinfo : info' = (scanEntries s.content start end_).foldl
          (fun inf e => noteLock inf e.1) info :=
        (Option.some.inj htx').symm
      subst hinfo
      rw [foldl_noteLock_phase] at hp
      exact (hp hPhase).elim
    · have e : (setTx
          { s with locks := (scanEntries s.content start end_).foldl (fun ls e => lockAcquire ls B e.1 .Shared) s.locks }
          B ((scanEntries s.content start end_).foldl
            (fun inf e => noteLock inf e.1) info)).txs tx =
          s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact h12 tx info' htx' hp hws
  · -- SideInv: no id with an info is 0.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      exact hS2 B info hTx
    · have e : (setTx
          { s with locks := (scanEntries s.content start end_).foldl (fun ls e => lockAcquire ls B e.1 .Shared) s.locks }
          B ((scanEntries s.content start end_).foldl
            (fun inf e => noteLock inf e.1) info)).txs tx =
          s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact hS2 tx info' htx'
  · show s.nextTxId.toNat ≤ s.nextTxId.toNat + 1
    omega

-- ------------------------------------------------------------------
-- Component equations for `evolveStep`.
-- ------------------------------------------------------------------

theorem evolveStep_fst_update
    (st : Content × (TxId → List (Key × Option Value))) (r : LogRecord)
    (h : r.type = .Update) :
    (evolveStep st r).1 = contentApplyImage st.1 r.key r.after := by
  rw [evolveStep_update _ _ h]

theorem evolveStep_snd_update_self
    (st : Content × (TxId → List (Key × Option Value))) (r : LogRecord)
    (h : r.type = .Update) :
    (evolveStep st r).2 r.txId = st.2 r.txId ++ [(r.key, r.before)] := by
  rw [evolveStep_update _ _ h]
  simp

theorem evolveStep_snd_update_of_ne
    (st : Content × (TxId → List (Key × Option Value))) (r : LogRecord)
    (h : r.type = .Update) {tx : TxId} (hne : tx ≠ r.txId) :
    (evolveStep st r).2 tx = st.2 tx := by
  rw [evolveStep_update _ _ h]
  simp [hne]

theorem evolveStep_fst_commit
    (st : Content × (TxId → List (Key × Option Value))) (r : LogRecord)
    (h : r.type = .Commit) : (evolveStep st r).1 = st.1 := by
  rw [evolveStep_commit _ _ h]

theorem evolveStep_snd_commit_self
    (st : Content × (TxId → List (Key × Option Value))) (r : LogRecord)
    (h : r.type = .Commit) : (evolveStep st r).2 r.txId = [] := by
  rw [evolveStep_commit _ _ h]
  simp

theorem evolveStep_snd_commit_of_ne
    (st : Content × (TxId → List (Key × Option Value))) (r : LogRecord)
    (h : r.type = .Commit) {tx : TxId} (hne : tx ≠ r.txId) :
    (evolveStep st r).2 tx = st.2 tx := by
  rw [evolveStep_commit _ _ h]
  simp [hne]

theorem evolveStep_fst_abort
    (st : Content × (TxId → List (Key × Option Value))) (r : LogRecord)
    (h : r.type = .Abort) :
    (evolveStep st r).1 = (st.2 r.txId).reverse.foldl
      (fun c e => contentApplyImage c e.1 e.2) st.1 := by
  rw [evolveStep_abort _ _ h]

theorem evolveStep_snd_abort_self
    (st : Content × (TxId → List (Key × Option Value))) (r : LogRecord)
    (h : r.type = .Abort) : (evolveStep st r).2 r.txId = [] := by
  rw [evolveStep_abort _ _ h]
  simp

theorem evolveStep_snd_abort_of_ne
    (st : Content × (TxId → List (Key × Option Value))) (r : LogRecord)
    (h : r.type = .Abort) {tx : TxId} (hne : tx ≠ r.txId) :
    (evolveStep st r).2 tx = st.2 tx := by
  rw [evolveStep_abort _ _ h]
  simp [hne]

/-- The abort procedure (`Step.rollback`, `Step.forceAbort`,
and every denied step): `Model.abortState`. -/
theorem abortStep_walInv {init : Content} {s : State} {B : TxId}
    {info : TxInfo}
    (hInv : WalInv init s) (hSide : SideInv s)
    (hTx : s.txs B = some info) (hPhase : info.phase = .Active) :
    StepOk init s (abortState s B info) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hInv
  obtain ⟨hS1, hS2⟩ := hSide
  have hF := abortState_facts s B info
  have hTxB : (abortState s B info).txs B =
      some { info with phase := .Aborted, lockKeys := [] } := by
    rw [abortState_txs]
    simp
  have hspecB : writeSpec s B =
      info.writeSet.map (fun e => (e.key, e.before)) := by
    rw [writeSpec_of_txs hTx, if_pos hPhase]
  have hspecA : writeSpec (abortState s B info) B = [] := by
    simp [writeSpec, abortState_txs]
  have hnext : (abortState s B info).nextTxId = s.nextTxId :=
    abortState_next s B info
  have hfilter : ∀ tx : TxId,
      ((abortState s B info).wal.filter
        (fun r => r.type == .Update && r.txId == tx)).map
          (fun r => (r.key, r.before)) =
        (s.wal.filter (fun r => r.type == .Update && r.txId == tx)).map
          (fun r => (r.key, r.before)) := by
    intro tx
    by_cases hws : info.writeSet = []
    · rw [hF.1, if_pos hws]
    · rw [hF.1, if_neg hws]
      simp [List.filter_append, List.map_append]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  · -- Item 1.
    obtain ⟨t, ht⟩ := h1
    by_cases hws : info.writeSet = []
    · rw [hF.1, if_pos hws, hF.2.2.2.2.1]
      exact ⟨t, ht⟩
    · rw [hF.1, if_neg hws, hF.2.2.2.2.1]
      exact ⟨t ++ [{ type := .Abort, txId := B, prevLsn := info.lastLsn }], by
        rw [ht]; simp [List.append_assoc]⟩
  · -- Item 2.
    intro r hr
    by_cases hws : info.writeSet = []
    · have hr' : r ∈ s.wal := by
        rwa [hF.1, if_pos hws] at hr
      exact h2 r hr'
    · have hr' : r ∈ s.wal ++ [{ type := .Abort, txId := B, prevLsn := info.lastLsn }] := by
        rwa [hF.1, if_neg hws] at hr
      rw [List.mem_append] at hr'
      rcases hr' with hr' | hr'
      · exact h2 r hr'
      · have : r = { type := .Abort, txId := B, prevLsn := info.lastLsn } := by simpa using hr'
        rw [this]
        exact canonical_abortRecord B info
  · -- Item 3.
    intro r hr
    rw [hnext]
    by_cases hws : info.writeSet = []
    · have hr' : r ∈ s.wal := by
        rwa [hF.1, if_pos hws] at hr
      exact h3 r hr'
    · have hr' : r ∈ s.wal ++ [{ type := .Abort, txId := B, prevLsn := info.lastLsn }] := by
        rwa [hF.1, if_neg hws] at hr
      rw [List.mem_append] at hr'
      rcases hr' with hr' | hr'
      · exact h3 r hr'
      · have hr'' : r = { type := .Abort, txId := B, prevLsn := info.lastLsn } := by simpa using hr'
        rw [hr'']
        exact h4 B info hTx
  · -- Item 4.
    intro tx info' htx'
    rw [hnext]
    by_cases h : tx = B
    · rw [h]
      exact h4 B info hTx
    · have e : (abortState s B info).txs tx = s.txs tx := by
        rw [abortState_txs]
        simp [h]
      rw [e] at htx'
      exact h4 tx info' htx'
  · -- Item 5.
    refine ⟨?_, ?_⟩
    · by_cases hws : info.writeSet = []
      · rw [hF.1, if_pos hws, hF.2.1, hws]
        simp [h5.1]
      · have hwal : (abortState s B info).wal =
            s.wal ++ [{ type := .Abort, txId := B, prevLsn := info.lastLsn }] := by
          rw [hF.1, if_neg hws]
        rw [hwal, evolveWal_append_single,
          evolveStep_fst_abort _ _ rfl, h5.2 B, hspecB,
          abort_fold_eq, h5.1, hF.2.1]
    · intro tx
      by_cases h : tx = B
      · rw [h, hspecA]
        by_cases hws : info.writeSet = []
        · rw [hF.1, if_pos hws, h5.2 B, hspecB, hws]
          rfl
        · have hwal : (abortState s B info).wal =
              s.wal ++ [{ type := .Abort, txId := B, prevLsn := info.lastLsn }] := by
            rw [hF.1, if_neg hws]
          rw [hwal, evolveWal_append_single,
            evolveStep_snd_abort_self _ _ rfl]
      · have hspec' : writeSpec (abortState s B info) tx =
            writeSpec s tx := by
          simp [writeSpec, abortState_txs, h]
        rw [hspec']
        by_cases hws : info.writeSet = []
        · rw [hF.1, if_pos hws]
          exact h5.2 tx
        · have hwal : (abortState s B info).wal =
              s.wal ++ [{ type := .Abort, txId := B, prevLsn := info.lastLsn }] := by
            rw [hF.1, if_neg hws]
          rw [hwal, evolveWal_append_single,
            evolveStep_snd_abort_of_ne _ _ rfl (by
              intro hh; exact h hh)]
          exact h5.2 tx
  · -- Item 6.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      rw [hTxB] at htx'
      have hinfo : info' =
          { info with phase := .Aborted, lockKeys := [] } :=
        (Option.some.inj htx').symm
      subst hinfo
      show info.writeSet.map (fun e => (e.key, e.before)) = _
      rw [hfilter]
      exact h6 B info hTx
    · have e : (abortState s B info).txs tx = s.txs tx := by
        rw [abortState_txs]
        simp [h]
      rw [e] at htx'
      rw [hfilter]
      exact h6 tx info' htx'
  · -- Item 7.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h] at htx'
      rw [hTxB] at htx'
      have hinfo : info' =
          { info with phase := .Aborted, lockKeys := [] } :=
        (Option.some.inj htx').symm
      subst hinfo
      refine ⟨fun hp => ?_, fun _ => ?_⟩
      · have hp' : TxPhase.Aborted = TxPhase.Active := hp
        exact absurd hp' (by decide)
      · show TxPhase.Aborted ≠ TxPhase.Active
        decide
    · have e : (abortState s B info).txs tx = s.txs tx := by
        rw [abortState_txs]
        simp [h]
      rw [e] at htx'
      have hendEq : endedIn (abortState s B info).wal tx =
          endedIn s.wal tx := by
        by_cases hws : info.writeSet = []
        · rw [hF.1, if_pos hws]
        · rw [hF.1, if_neg hws, endedIn_append_single]
          simp [show B ≠ tx from fun hh => h hh.symm]
      refine ⟨fun hp => ?_, fun hend => ?_⟩
      · rw [hendEq]
        exact (h7 tx info' htx').1 hp
      · rw [hendEq] at hend
        exact (h7 tx info' htx').2 hend
  · -- Item 8.
    constructor
    · by_cases hws : info.writeSet = []
      · have hwal : (abortState s B info).wal = s.wal := by
          rw [hF.1, if_pos hws]
        rw [hwal]
        exact h8.1
      · have hwal : (abortState s B info).wal =
            s.wal ++ [{ type := .Abort, txId := B, prevLsn := info.lastLsn }] := by
          rw [hF.1, if_neg hws]
        rw [hwal]
        exact txBlocked_append_single h8.1
          (fun e he ht => end_id_ne_of_active h7 hTx hPhase he ht)
    · by_cases hws : info.writeSet = []
      · have hwal : (abortState s B info).wal = s.wal := by
          rw [hF.1, if_pos hws]
        rw [hwal]
        exact h8.2
      · have hwal : (abortState s B info).wal =
            s.wal ++ [{ type := .Abort, txId := B, prevLsn := info.lastLsn }] := by
          rw [hF.1, if_neg hws]
        rw [hwal]
        exact keyBlocked_append_nonupdate h8.2
          (fun hh => LogRecordType.noConfusion
            (show LogRecordType.Abort = LogRecordType.Update from hh))
  · -- Item 9.
    intro A k' hEx hend
    obtain ⟨u, hu, huT, huId, huK⟩ := hEx
    by_cases hws : info.writeSet = []
    · have hu' : u ∈ s.wal := by
        rwa [hF.1, if_pos hws] at hu
      by_cases hAB : A = B
      · -- `B` aborted read-only, yet has an Update in the WAL:
        -- item 6 says its write set is the WAL filter, which
        -- contains `u` — contradiction.
        have hfmem : u ∈ s.wal.filter
            (fun r => r.type == .Update && r.txId == B) := by
          rw [List.mem_filter]
          exact ⟨hu', by simp [huT, huId, hAB]⟩
        have hmem : (u.key, u.before) ∈
            (s.wal.filter (fun r => r.type == .Update &&
              r.txId == B)).map (fun r => (r.key, r.before)) :=
          List.mem_map.mpr ⟨u, hfmem, rfl⟩
        have h6eq := h6 B info hTx
        have h6eq' : (s.wal.filter
            (fun r => r.type == .Update && r.txId == B)).map
              (fun r => (r.key, r.before)) = [] := by
          rw [← h6eq, hws]
          rfl
        rw [h6eq'] at hmem
        simp at hmem
      · have hendF : endedIn s.wal A = false := by
          rwa [hF.1, if_pos hws] at hend
        have hHold := h9 A k' ⟨u, hu', huT, huId, huK⟩ hendF
        have hmem : (A, .Exclusive) ∈
            holders (abortState s B info).locks k' := by
          rw [abortState_locks]
          exact (lockReleaseAll_other (fun hh => hAB hh.symm)).mpr
            hHold
        exact hmem
    · have hu' : u ∈ s.wal := by
        have hu'' : u ∈ s.wal ++ [{ type := .Abort, txId := B, prevLsn := info.lastLsn }] := by
          rwa [hF.1, if_neg hws] at hu
        rw [List.mem_append] at hu''
        rcases hu'' with h | h
        · exact h
        · have hu2 : u = { type := .Abort, txId := B, prevLsn := info.lastLsn } := by simpa using h
          rw [hu2] at huT
          simp at huT
      by_cases hAB : A = B
      · -- `B`'s Abort record is in the new WAL, so `B` has
        -- ended there — contradicting `hend`.
        have hmem : ({ type := .Abort, txId := B, prevLsn := info.lastLsn } : LogRecord) ∈
            (abortState s B info).wal := by
          rw [hF.1, if_neg hws]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        have hendT : endedIn (abortState s B info).wal B = true :=
          endedIn_of_mem hmem (Or.inr rfl) B rfl
        rw [hAB] at hend
        rw [hendT] at hend
        simp at hend
      · have hendEq : endedIn (abortState s B info).wal A =
            endedIn s.wal A := by
          rw [hF.1, if_neg hws, endedIn_append_single]
          simp [show B ≠ A from fun hh => hAB hh.symm]
        have hendF : endedIn s.wal A = false := by
          rw [← hendEq]
          exact hend
        have hHold := h9 A k' ⟨u, hu', huT, huId, huK⟩ hendF
        have hmem : (A, .Exclusive) ∈
            holders (abortState s B info).locks k' := by
          rw [abortState_locks]
          exact (lockReleaseAll_other (fun hh => hAB hh.symm)).mpr
            hHold
        exact hmem
  · -- Item 10.
    intro pre r post hdec hrT
    by_cases hws : info.writeSet = []
    · have hdec' : s.wal = pre ++ r :: post := by
        rwa [hF.1, if_pos hws] at hdec
      exact h10 pre r post hdec' hrT
    · have hdec' : s.wal ++ [{ type := .Abort, txId := B, prevLsn := info.lastLsn }] = pre ++ r :: post := by
        rwa [hF.1, if_neg hws] at hdec
      rcases split_append_single hdec'.symm with
        ⟨post', hw, hpost⟩ | ⟨hw, hr, hpost⟩
      · exact h10 pre r post' hw hrT
      · rw [hr] at hrT
        exact LogRecordType.noConfusion
          (show LogRecordType.Abort = LogRecordType.Update from hrT)
  · -- Item 11.
    intro r hr
    by_cases hws : info.writeSet = []
    · have hr' : r ∈ s.wal := by
        rwa [hF.1, if_pos hws] at hr
      rcases h11 r hr' with h | ⟨info', htx'⟩
      · exact Or.inl h
      · refine Or.inr ?_
        by_cases h : r.txId = B
        · rw [h]
          exact ⟨{ info with phase := .Aborted, lockKeys := [] }, hTxB⟩
        · have e : (abortState s B info).txs (r.txId) =
              s.txs (r.txId) := by
            rw [abortState_txs]
            simp [h]
          exact ⟨info', by rw [e]; exact htx'⟩
    · have hr' : r ∈ s.wal ++ [{ type := .Abort, txId := B, prevLsn := info.lastLsn }] := by
        rwa [hF.1, if_neg hws] at hr
      rw [List.mem_append] at hr'
      rcases hr' with hr' | hr'
      · rcases h11 r hr' with h | ⟨info', htx'⟩
        · exact Or.inl h
        · refine Or.inr ?_
          by_cases h : r.txId = B
          · rw [h]
            exact ⟨{ info with phase := .Aborted, lockKeys := [] }, hTxB⟩
          · have e : (abortState s B info).txs (r.txId) =
                s.txs (r.txId) := by
              rw [abortState_txs]
              simp [h]
            exact ⟨info', by rw [e]; exact htx'⟩
      · have hr'' : r = { type := .Abort, txId := B, prevLsn := info.lastLsn } := by simpa using hr'
        refine Or.inr ⟨{ info with phase := .Aborted, lockKeys := [] }, ?_⟩
        rw [hr'']
        exact hTxB
  · -- Item 12.
    intro tx info' htx' hp hws'
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      rw [hTxB] at htx'
      have hinfo : info' =
          { info with phase := .Aborted, lockKeys := [] } :=
        (Option.some.inj htx').symm
      subst hinfo
      have hws'' : info.writeSet ≠ [] := hws'
      have hmem : ({ type := .Abort, txId := B, prevLsn := info.lastLsn } : LogRecord) ∈
          (abortState s B info).wal := by
        rw [hF.1, if_neg hws'']
        exact List.mem_append_right _ (List.mem_singleton_self _)
      exact endedIn_of_mem hmem (Or.inr rfl) B rfl
    · have e : (abortState s B info).txs tx = s.txs tx := by
        rw [abortState_txs]
        simp [h]
      rw [e] at htx'
      by_cases hws : info.writeSet = []
      · rw [hF.1, if_pos hws]
        exact h12 tx info' htx' hp hws'
      · rw [hF.1, if_neg hws]
        exact endedIn_mono_single _ (h12 tx info' htx' hp hws')
  · -- SideInv.
    rw [hnext]
    exact hS1
  · intro tx info' htx'
    by_cases h : tx = B
    · rw [h]
      exact hS2 B info hTx
    · have e : (abortState s B info).txs tx = s.txs tx := by
        rw [abortState_txs]
        simp [h]
      rw [e] at htx'
      exact hS2 tx info' htx'
  · rw [hnext]
    omega

/-- `Step.commit`: `Model.commitState`. -/
theorem commitStep_walInv {init : Content} {s : State} {B : TxId}
    {info : TxInfo}
    (hInv : WalInv init s) (hSide : SideInv s)
    (hTx : s.txs B = some info) (hPhase : info.phase = .Active) :
    StepOk init s (commitState s B info) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hInv
  obtain ⟨hS1, hS2⟩ := hSide
  have hC := commitState_facts s B info
  have hTxB : (commitState s B info).txs B =
      some { info with phase := .Committed, lockKeys := [] } := by
    rw [commitState_txs]
    simp
  have hspecB : writeSpec s B =
      info.writeSet.map (fun e => (e.key, e.before)) := by
    rw [writeSpec_of_txs hTx, if_pos hPhase]
  have hspecC : writeSpec (commitState s B info) B = [] := by
    simp [writeSpec, commitState_txs]
  have hnext : (commitState s B info).nextTxId = s.nextTxId :=
    commitState_next s B info
  have hfilter : ∀ tx : TxId,
      ((commitState s B info).wal.filter
        (fun r => r.type == .Update && r.txId == tx)).map
          (fun r => (r.key, r.before)) =
        (s.wal.filter (fun r => r.type == .Update && r.txId == tx)).map
          (fun r => (r.key, r.before)) := by
    intro tx
    by_cases hws : info.writeSet = []
    · rw [hC.1, if_pos hws]
    · rw [hC.1, if_neg hws]
      simp [List.filter_append, List.map_append]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  · -- Item 1: commit makes the whole WAL durable.
    exact ⟨[], by
      rw [hC.2.1]
      exact (List.append_nil _).symm⟩
  · -- Item 2.
    intro r hr
    by_cases hws : info.writeSet = []
    · have hr' : r ∈ s.wal := by
        rwa [hC.1, if_pos hws] at hr
      exact h2 r hr'
    · have hr' : r ∈ s.wal ++ [{ type := .Commit, txId := B, prevLsn := info.lastLsn }] := by
        rwa [hC.1, if_neg hws] at hr
      rw [List.mem_append] at hr'
      rcases hr' with hr' | hr'
      · exact h2 r hr'
      · have hr'' : r = { type := .Commit, txId := B, prevLsn := info.lastLsn } := by
          simpa using hr'
        rw [hr'']
        exact canonical_commitRecord B info
  · -- Item 3.
    intro r hr
    rw [hnext]
    by_cases hws : info.writeSet = []
    · have hr' : r ∈ s.wal := by
        rwa [hC.1, if_pos hws] at hr
      exact h3 r hr'
    · have hr' : r ∈ s.wal ++ [{ type := .Commit, txId := B, prevLsn := info.lastLsn }] := by
        rwa [hC.1, if_neg hws] at hr
      rw [List.mem_append] at hr'
      rcases hr' with hr' | hr'
      · exact h3 r hr'
      · have hr'' : r = { type := .Commit, txId := B, prevLsn := info.lastLsn } := by
          simpa using hr'
        rw [hr'']
        exact h4 B info hTx
  · -- Item 4.
    intro tx info' htx'
    rw [hnext]
    by_cases h : tx = B
    · rw [h]
      exact h4 B info hTx
    · have e : (commitState s B info).txs tx = s.txs tx := by
        rw [commitState_txs]
        simp [h]
      rw [e] at htx'
      exact h4 tx info' htx'
  · -- Item 5.
    refine ⟨?_, ?_⟩
    · by_cases hws : info.writeSet = []
      · rw [hC.1, if_pos hws, hC.2.2.2.2]
        exact h5.1
      · rw [hC.1, if_neg hws, evolveWal_append_single,
          evolveStep_fst_commit _ _ rfl, hC.2.2.2.2]
        exact h5.1
    · intro tx
      by_cases h : tx = B
      · rw [h, hspecC]
        by_cases hws : info.writeSet = []
        · rw [hC.1, if_pos hws, h5.2 B, hspecB, hws]
          rfl
        · rw [hC.1, if_neg hws, evolveWal_append_single,
            evolveStep_snd_commit_self _ _ rfl]
      · have hspec' : writeSpec (commitState s B info) tx =
            writeSpec s tx := by
          simp [writeSpec, commitState_txs, h]
        rw [hspec']
        by_cases hws : info.writeSet = []
        · rw [hC.1, if_pos hws]
          exact h5.2 tx
        · rw [hC.1, if_neg hws, evolveWal_append_single,
            evolveStep_snd_commit_of_ne _ _ rfl (by
              intro hh; exact h hh)]
          exact h5.2 tx
  · -- Item 6.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      rw [hTxB] at htx'
      have hinfo : info' =
          { info with phase := .Committed, lockKeys := [] } :=
        (Option.some.inj htx').symm
      subst hinfo
      show info.writeSet.map (fun e => (e.key, e.before)) = _
      rw [hfilter]
      exact h6 B info hTx
    · have e : (commitState s B info).txs tx = s.txs tx := by
        rw [commitState_txs]
        simp [h]
      rw [e] at htx'
      rw [hfilter]
      exact h6 tx info' htx'
  · -- Item 7.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h] at htx'
      rw [hTxB] at htx'
      have hinfo : info' =
          { info with phase := .Committed, lockKeys := [] } :=
        (Option.some.inj htx').symm
      subst hinfo
      refine ⟨fun hp => ?_, fun _ => ?_⟩
      · have hp' : TxPhase.Committed = TxPhase.Active := hp
        exact absurd hp' (by decide)
      · show TxPhase.Committed ≠ TxPhase.Active
        decide
    · have e : (commitState s B info).txs tx = s.txs tx := by
        rw [commitState_txs]
        simp [h]
      rw [e] at htx'
      have hendEq : endedIn (commitState s B info).wal tx =
          endedIn s.wal tx := by
        by_cases hws : info.writeSet = []
        · rw [hC.1, if_pos hws]
        · rw [hC.1, if_neg hws, endedIn_append_single]
          simp [show B ≠ tx from fun hh => h hh.symm]
      refine ⟨fun hp => ?_, fun hend => ?_⟩
      · rw [hendEq]
        exact (h7 tx info' htx').1 hp
      · rw [hendEq] at hend
        exact (h7 tx info' htx').2 hend
  · -- Item 8.
    constructor
    · by_cases hws : info.writeSet = []
      · have hwal : (commitState s B info).wal = s.wal := by
          rw [hC.1, if_pos hws]
        rw [hwal]
        exact h8.1
      · have hwal : (commitState s B info).wal =
            s.wal ++ [{ type := .Commit, txId := B, prevLsn := info.lastLsn }] := by
          rw [hC.1, if_neg hws]
        rw [hwal]
        exact txBlocked_append_single h8.1
          (fun e he ht => end_id_ne_of_active h7 hTx hPhase he ht)
    · by_cases hws : info.writeSet = []
      · have hwal : (commitState s B info).wal = s.wal := by
          rw [hC.1, if_pos hws]
        rw [hwal]
        exact h8.2
      · have hwal : (commitState s B info).wal =
            s.wal ++ [{ type := .Commit, txId := B, prevLsn := info.lastLsn }] := by
          rw [hC.1, if_neg hws]
        rw [hwal]
        exact keyBlocked_append_nonupdate h8.2
          (fun hh => LogRecordType.noConfusion
            (show LogRecordType.Commit = LogRecordType.Update from hh))
  · -- Item 9.
    intro A k' hEx hend
    obtain ⟨u, hu, huT, huId, huK⟩ := hEx
    by_cases hws : info.writeSet = []
    · have hu' : u ∈ s.wal := by
        rwa [hC.1, if_pos hws] at hu
      by_cases hAB : A = B
      · have hfmem : u ∈ s.wal.filter
            (fun r => r.type == .Update && r.txId == B) := by
          rw [List.mem_filter]
          exact ⟨hu', by simp [huT, huId, hAB]⟩
        have hmem : (u.key, u.before) ∈
            (s.wal.filter (fun r => r.type == .Update &&
              r.txId == B)).map (fun r => (r.key, r.before)) :=
          List.mem_map.mpr ⟨u, hfmem, rfl⟩
        have h6eq := h6 B info hTx
        have h6eq' : (s.wal.filter
            (fun r => r.type == .Update && r.txId == B)).map
              (fun r => (r.key, r.before)) = [] := by
          rw [← h6eq, hws]
          rfl
        rw [h6eq'] at hmem
        simp at hmem
      · have hendF : endedIn s.wal A = false := by
          rwa [hC.1, if_pos hws] at hend
        have hHold := h9 A k' ⟨u, hu', huT, huId, huK⟩ hendF
        have hmem : (A, .Exclusive) ∈
            holders (commitState s B info).locks k' := by
          rw [commitState_locks]
          exact (lockReleaseAll_other (fun hh => hAB hh.symm)).mpr
            hHold
        exact hmem
    · have hu' : u ∈ s.wal := by
        have hu'' : u ∈ s.wal ++ [{ type := .Commit, txId := B, prevLsn := info.lastLsn }] := by
          rwa [hC.1, if_neg hws] at hu
        rw [List.mem_append] at hu''
        rcases hu'' with h | h
        · exact h
        · have hu2 : u = { type := .Commit, txId := B, prevLsn := info.lastLsn } := by
            simpa using h
          rw [hu2] at huT
          simp at huT
      by_cases hAB : A = B
      · have hmem : ({ type := .Commit, txId := B, prevLsn := info.lastLsn } : LogRecord) ∈
            (commitState s B info).wal := by
          rw [hC.1, if_neg hws]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        have hendT : endedIn (commitState s B info).wal B = true :=
          endedIn_of_mem hmem (Or.inl rfl) B rfl
        rw [hAB] at hend
        rw [hendT] at hend
        simp at hend
      · have hendEq : endedIn (commitState s B info).wal A =
            endedIn s.wal A := by
          rw [hC.1, if_neg hws, endedIn_append_single]
          simp [show B ≠ A from fun hh => hAB hh.symm]
        have hendF : endedIn s.wal A = false := by
          rw [← hendEq]
          exact hend
        have hHold := h9 A k' ⟨u, hu', huT, huId, huK⟩ hendF
        have hmem : (A, .Exclusive) ∈
            holders (commitState s B info).locks k' := by
          rw [commitState_locks]
          exact (lockReleaseAll_other (fun hh => hAB hh.symm)).mpr
            hHold
        exact hmem
  · -- Item 10.
    intro pre r post hdec hrT
    by_cases hws : info.writeSet = []
    · have hdec' : s.wal = pre ++ r :: post := by
        rwa [hC.1, if_pos hws] at hdec
      exact h10 pre r post hdec' hrT
    · have hdec' : s.wal ++ [{ type := .Commit, txId := B, prevLsn := info.lastLsn }] =
          pre ++ r :: post := by
        rwa [hC.1, if_neg hws] at hdec
      rcases split_append_single hdec'.symm with
        ⟨post', hw, hpost⟩ | ⟨hw, hr, hpost⟩
      · exact h10 pre r post' hw hrT
      · rw [hr] at hrT
        exact LogRecordType.noConfusion
          (show LogRecordType.Commit = LogRecordType.Update from hrT)
  · -- Item 11.
    intro r hr
    by_cases hws : info.writeSet = []
    · have hr' : r ∈ s.wal := by
        rwa [hC.1, if_pos hws] at hr
      rcases h11 r hr' with h | ⟨info', htx'⟩
      · exact Or.inl h
      · refine Or.inr ?_
        by_cases h : r.txId = B
        · rw [h]
          exact ⟨{ info with phase := .Committed, lockKeys := [] }, hTxB⟩
        · have e : (commitState s B info).txs (r.txId) =
              s.txs (r.txId) := by
            rw [commitState_txs]
            simp [h]
          exact ⟨info', by rw [e]; exact htx'⟩
    · have hr' : r ∈ s.wal ++ [{ type := .Commit, txId := B, prevLsn := info.lastLsn }] := by
        rwa [hC.1, if_neg hws] at hr
      rw [List.mem_append] at hr'
      rcases hr' with hr' | hr'
      · rcases h11 r hr' with h | ⟨info', htx'⟩
        · exact Or.inl h
        · refine Or.inr ?_
          by_cases h : r.txId = B
          · rw [h]
            exact ⟨{ info with phase := .Committed, lockKeys := [] }, hTxB⟩
          · have e : (commitState s B info).txs (r.txId) =
                s.txs (r.txId) := by
              rw [commitState_txs]
              simp [h]
            exact ⟨info', by rw [e]; exact htx'⟩
      · have hr'' : r = { type := .Commit, txId := B, prevLsn := info.lastLsn } := by
          simpa using hr'
        refine Or.inr ⟨{ info with phase := .Committed, lockKeys := [] }, ?_⟩
        rw [hr'']
        exact hTxB
  · -- Item 12.
    intro tx info' htx' hp hws'
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      rw [hTxB] at htx'
      have hinfo : info' =
          { info with phase := .Committed, lockKeys := [] } :=
        (Option.some.inj htx').symm
      subst hinfo
      have hws'' : info.writeSet ≠ [] := hws'
      have hmem : ({ type := .Commit, txId := B, prevLsn := info.lastLsn } : LogRecord) ∈
          (commitState s B info).wal := by
        rw [hC.1, if_neg hws'']
        exact List.mem_append_right _ (List.mem_singleton_self _)
      exact endedIn_of_mem hmem (Or.inl rfl) B rfl
    · have e : (commitState s B info).txs tx = s.txs tx := by
        rw [commitState_txs]
        simp [h]
      rw [e] at htx'
      by_cases hws : info.writeSet = []
      · rw [hC.1, if_pos hws]
        exact h12 tx info' htx' hp hws'
      · rw [hC.1, if_neg hws]
        exact endedIn_mono_single _ (h12 tx info' htx' hp hws')
  · -- SideInv.
    rw [hnext]
    exact hS1
  · intro tx info' htx'
    by_cases h : tx = B
    · rw [h]
      exact hS2 B info hTx
    · have e : (commitState s B info).txs tx = s.txs tx := by
        rw [commitState_txs]
        simp [h]
      rw [e] at htx'
      exact hS2 tx info' htx'
  · rw [hnext]
    omega

/-- The write steps (`Step.putOk`, `Step.deleteOk`): an
Update record is appended (write-ahead), the content is
updated in place through the record's after-image, the write
set grows by the before-image entry, and the writer holds the
key Exclusively. `putOk` is the `aft = some v` case with
`contentApplyImage _ _ (some v) = contentSet`, `deleteOk` the
`aft = none` case with `contentApplyImage _ _ none =
contentErase` — both by `rfl`. -/
theorem writeStep_walInv {init : Content} {s : State} {B : TxId}
    {info : TxInfo} {k : Key} {aft : Option Value}
    (hInv : WalInv init s) (hSide : SideInv s)
    (hTx : s.txs B = some info) (hPhase : info.phase = .Active)
    (hLock : canAcquire s.locks B k .Exclusive = true) :
    StepOk init s
      (setTx
        { s with
          locks := lockAcquire s.locks B k .Exclusive
          wal := s.wal ++ [updRecord B info k
            (contentLookup s.content k) aft]
          content := contentApplyImage s.content k aft }
        B
        { noteLock info k with
          writeSet := info.writeSet ++
            [{ key := k, before := contentLookup s.content k }]
          lastLsn := (walByteLength s.wal).toUInt64 }) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hInv
  obtain ⟨hS1, hS2⟩ := hSide
  have hrecType : (updRecord B info k (contentLookup s.content k)
      aft).type = .Update := rfl
  have hrecId : (updRecord B info k (contentLookup s.content k)
      aft).txId = B := rfl
  have hrecKey : (updRecord B info k (contentLookup s.content k)
      aft).key = k := rfl
  have hrecBefore : (updRecord B info k (contentLookup s.content k)
      aft).before = contentLookup s.content k := rfl
  have hrecAfter : (updRecord B info k (contentLookup s.content k)
      aft).after = aft := rfl
  have hWphase : (({ noteLock info k with
      writeSet := info.writeSet ++
        [{ key := k, before := contentLookup s.content k }]
      lastLsn := (walByteLength s.wal).toUInt64 } : TxInfo)).phase =
      info.phase := noteLock_phase info k
  have hWws : (({ noteLock info k with
      writeSet := info.writeSet ++
        [{ key := k, before := contentLookup s.content k }]
      lastLsn := (walByteLength s.wal).toUInt64 } : TxInfo)).writeSet =
      info.writeSet ++
        [{ key := k, before := contentLookup s.content k }] := rfl
  have hspecB : writeSpec s B =
      info.writeSet.map (fun e => (e.key, e.before)) := by
    rw [writeSpec_of_txs hTx, if_pos hPhase]
  have hendEqB : endedIn
      (s.wal ++ [updRecord B info k (contentLookup s.content k)
        aft]) B = endedIn s.wal B := by
    simp [endedIn_append_single, hrecType]
  have hendEq : ∀ tx : TxId, tx ≠ B → endedIn
      (s.wal ++ [updRecord B info k (contentLookup s.content k)
        aft]) tx = endedIn s.wal tx := by
    intro tx h
    simp [endedIn_append_single, hrecType, hrecId,
      show B ≠ tx from fun hh => h hh.symm]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  · -- Item 1.
    obtain ⟨t, ht⟩ := h1
    show ∃ t, s.wal ++ [updRecord B info k
        (contentLookup s.content k) aft] = s.durableWal ++ t
    exact ⟨t ++ [updRecord B info k (contentLookup s.content k)
      aft], by rw [ht]; simp [List.append_assoc]⟩
  · -- Item 2.
    intro r hr
    have hr' : r ∈ s.wal ++ [updRecord B info k
        (contentLookup s.content k) aft] := hr
    rw [List.mem_append] at hr'
    rcases hr' with hr' | hr'
    · exact h2 r hr'
    · have hr'' : r = updRecord B info k
          (contentLookup s.content k) aft := by simpa using hr'
      rw [hr'']
      exact canonical_updRecord B info k _ _
  · -- Item 3.
    intro r hr
    have hr' : r ∈ s.wal ++ [updRecord B info k
        (contentLookup s.content k) aft] := hr
    rw [List.mem_append] at hr'
    rcases hr' with hr' | hr'
    · exact h3 r hr'
    · have hr'' : r = updRecord B info k
          (contentLookup s.content k) aft := by simpa using hr'
      rw [hr'']
      exact h4 B info hTx
  · -- Item 4.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h]
      exact h4 B info hTx
    · have e : (setTx
          { s with
            locks := lockAcquire s.locks B k .Exclusive
            wal := s.wal ++ [updRecord B info k
              (contentLookup s.content k) aft]
            content := contentApplyImage s.content k aft }
          B
          { noteLock info k with
            writeSet := info.writeSet ++
              [{ key := k, before := contentLookup s.content k }]
            lastLsn := (walByteLength s.wal).toUInt64 }).txs tx =
          s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact h4 tx info' htx'
  · -- Item 5.
    show (evolveWal init (s.wal ++ [updRecord B info k
        (contentLookup s.content k) aft])).1 =
        contentApplyImage s.content k aft ∧
      ∀ tx, (evolveWal init (s.wal ++ [updRecord B info k
        (contentLookup s.content k) aft])).2 tx = _
    refine ⟨?_, ?_⟩
    · rw [evolveWal_append_single, evolveStep_fst_update _ _
        hrecType, hrecKey, hrecAfter, h5.1]
    · intro tx
      by_cases h : tx = B
      · have hstep := evolveStep_snd_update_self
          (evolveWal init s.wal)
          (updRecord B info k (contentLookup s.content k) aft)
          hrecType
        rw [hrecId, hrecKey, hrecBefore] at hstep
        rw [h, evolveWal_append_single, hstep, h5.2 B, hspecB]
        rw [writeSpec_setTx_self]
        simp [noteLock_phase info k, hPhase]
      · rw [evolveWal_append_single,
          evolveStep_snd_update_of_ne _ _ hrecType (by
            rw [hrecId]; exact h), writeSpec_setTx_of_ne h]
        exact h5.2 tx
  · -- Item 6.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      rw [setTx_txs_self] at htx'
      have hinfo : info' = { noteLock info k with
          writeSet := info.writeSet ++
            [{ key := k, before := contentLookup s.content k }],
          lastLsn := (walByteLength s.wal).toUInt64 } :=
        (Option.some.inj htx').symm
      subst hinfo
      rw [hWws, List.map_append]
      show info.writeSet.map (fun e => (e.key, e.before)) ++
          [({ key := k, before := contentLookup s.content k } :
            TxState.WriteEntry)].map
            (fun e => (e.key, e.before)) =
        ((s.wal ++ [updRecord B info k (contentLookup s.content k)
          aft]).filter
          (fun r => r.type == .Update && r.txId == B)).map
          (fun r => (r.key, r.before))
      rw [List.filter_append, List.map_append]
      have hf1 : [updRecord B info k (contentLookup s.content k)
          aft].filter
          (fun r => r.type == .Update && r.txId == B) =
          [updRecord B info k (contentLookup s.content k) aft] := by
        simp [hrecType, hrecId]
      have hf2 : [updRecord B info k (contentLookup s.content k)
          aft].map (fun r => (r.key, r.before)) =
          [(k, contentLookup s.content k)] := by
        simp [hrecKey, hrecBefore]
      rw [hf1, hf2]
      have h6eq := h6 B info hTx
      rw [← h6eq]
      rfl
    · have e : (setTx
          { s with
            locks := lockAcquire s.locks B k .Exclusive
            wal := s.wal ++ [updRecord B info k
              (contentLookup s.content k) aft]
            content := contentApplyImage s.content k aft }
          B
          { noteLock info k with
            writeSet := info.writeSet ++
              [{ key := k, before := contentLookup s.content k }]
            lastLsn := (walByteLength s.wal).toUInt64 }).txs tx =
          s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      show info'.writeSet.map (fun e => (e.key, e.before)) =
        ((s.wal ++ [updRecord B info k (contentLookup s.content k)
          aft]).filter
          (fun r => r.type == .Update && r.txId == tx)).map
          (fun r => (r.key, r.before))
      have hf1 : [updRecord B info k (contentLookup s.content k)
          aft].filter
          (fun r => r.type == .Update && r.txId == tx) = [] := by
        simp [hrecType, hrecId, show B ≠ tx from
          fun hh => h hh.symm]
      rw [List.filter_append, List.map_append, hf1]
      simp
      exact h6 tx info' htx'
  · -- Item 7.
    intro tx info' htx'
    by_cases h : tx = B
    · rw [h] at htx' ⊢
      rw [setTx_txs_self] at htx'
      have hinfo : info' = { noteLock info k with
          writeSet := info.writeSet ++
            [{ key := k, before := contentLookup s.content k }],
          lastLsn := (walByteLength s.wal).toUInt64 } :=
        (Option.some.inj htx').symm
      subst hinfo
      refine ⟨?_, ?_⟩
      · intro _
        show endedIn (s.wal ++ [updRecord B info k
            (contentLookup s.content k) aft]) B = false
        rw [hendEqB]
        exact (h7 B info hTx).1 hPhase
      · intro hend
        have hend' : endedIn (s.wal ++ [updRecord B info k
            (contentLookup s.content k) aft]) B = true := hend
        rw [hendEqB] at hend'
        have hne := (h7 B info hTx).2 hend'
        rw [hWphase]
        exact hne
    · have e : (setTx
          { s with
            locks := lockAcquire s.locks B k .Exclusive
            wal := s.wal ++ [updRecord B info k
              (contentLookup s.content k) aft]
            content := contentApplyImage s.content k aft }
          B
          { noteLock info k with
            writeSet := info.writeSet ++
              [{ key := k, before := contentLookup s.content k }]
            lastLsn := (walByteLength s.wal).toUInt64 }).txs tx =
          s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      refine ⟨fun hp => ?_, fun hend => ?_⟩
      · show endedIn (s.wal ++ [updRecord B info k
            (contentLookup s.content k) aft]) tx = false
        rw [hendEq tx h]
        exact (h7 tx info' htx').1 hp
      · have hend' : endedIn (s.wal ++ [updRecord B info k
            (contentLookup s.content k) aft]) tx = true := hend
        rw [hendEq tx h] at hend'
        exact (h7 tx info' htx').2 hend'
  · -- Item 8.
    show TxBlocked (s.wal ++ [updRecord B info k
        (contentLookup s.content k) aft]) ∧
      KeyBlocked (s.wal ++ [updRecord B info k
        (contentLookup s.content k) aft])
    constructor
    · exact txBlocked_append_single h8.1
        (fun e he ht => end_id_ne_of_active h7 hTx hPhase he ht)
    · exact keyBlocked_append_single h8.2 hrecType
        (fun pre u₁ mid hw hu1 huk hne =>
          keyBlocked_new_update h8.1 h7 h9 hTx hPhase hLock
            (updRecord B info k (contentLookup s.content k) aft)
            hrecKey hrecId pre u₁ mid hw hu1 huk hne)
  · -- Item 9.
    intro A k' hEx hend
    obtain ⟨u, hu, huT, huId, huK⟩ := hEx
    have hu' : u ∈ s.wal ++ [updRecord B info k
        (contentLookup s.content k) aft] := hu
    rw [List.mem_append] at hu'
    rcases hu' with hu' | hu'
    · have hend' : endedIn (s.wal ++ [updRecord B info k
          (contentLookup s.content k) aft]) A = false := hend
      have hendF : endedIn s.wal A = false := by
        by_cases hAB : A = B
        · rw [hAB] at hend'
          rw [hendEqB] at hend'
          rw [hAB]
          exact hend'
        · rw [hendEq A hAB] at hend'
          exact hend'
      have hHold := h9 A k' ⟨u, hu', huT, huId, huK⟩ hendF
      obtain ⟨m', hm', hmode⟩ := lockAcquire_holder hHold
      have hm'' : (A, m') ∈
          (setTx
            { s with
              locks := lockAcquire s.locks B k .Exclusive
              wal := s.wal ++ [updRecord B info k
                (contentLookup s.content k) aft]
              content := contentApplyImage s.content k aft }
            B
            { noteLock info k with
              writeSet := info.writeSet ++
                [{ key := k, before := contentLookup s.content k }]
              lastLsn := (walByteLength s.wal).toUInt64 }).locks
          k' := hm'
      rcases hmode with rfl | ⟨h, rfl⟩
      · exact hm''
      · exact absurd h (by decide)
    · have hu'' : u = updRecord B info k
          (contentLookup s.content k) aft := by simpa using hu'
      have hAB : A = B := by
        rw [hu''] at huId
        exact huId.symm
      have hk' : k' = k := by
        rw [hu''] at huK
        exact huK.symm
      rw [← hAB, ← hk']
      exact lockAcquire_self_exclusive s.locks A k'
  · -- Item 10.
    intro pre r post hdec hrT
    have hdec' : s.wal ++ [updRecord B info k
        (contentLookup s.content k) aft] = pre ++ r :: post := hdec
    rcases split_append_single hdec'.symm with
      ⟨post', hw, hpost⟩ | ⟨hw, hr, hpost⟩
    · exact h10 pre r post' hw hrT
    · rw [hr, hw] at *
      show (updRecord B info k (contentLookup s.content k)
          aft).before =
        contentLookup (effFold init s.wal)
          (updRecord B info k (contentLookup s.content k) aft).key
      rw [hrecBefore, hrecKey, ← h5.1]
      exact WalEvolution.evolveContent_lookup_eq_effFold
        init s.wal h8.1 h8.2 h10 k
  · -- Item 11.
    intro r hr
    have hr' : r ∈ s.wal ++ [updRecord B info k
        (contentLookup s.content k) aft] := hr
    rw [List.mem_append] at hr'
    rcases hr' with hr' | hr'
    · rcases h11 r hr' with h | ⟨info', htx'⟩
      · exact Or.inl h
      · refine Or.inr ?_
        by_cases h : r.txId = B
        · rw [h]
          exact ⟨_, setTx_txs_self⟩
        · exact ⟨info', by
            rw [setTx_txs_of_ne h]; exact htx'⟩
    · have hr'' : r = updRecord B info k
          (contentLookup s.content k) aft := by simpa using hr'
      refine Or.inr ?_
      rw [hr'', hrecId]
      exact ⟨_, setTx_txs_self⟩
  · -- Item 12.
    intro tx info' htx' hp hws
    by_cases h : tx = B
    · rw [h] at htx'
      rw [setTx_txs_self] at htx'
      have hinfo : info' = { noteLock info k with
          writeSet := info.writeSet ++
            [{ key := k, before := contentLookup s.content k }],
          lastLsn := (walByteLength s.wal).toUInt64 } :=
        (Option.some.inj htx').symm
      subst hinfo
      rw [hWphase] at hp
      exact (hp hPhase).elim
    · have e : (setTx
          { s with
            locks := lockAcquire s.locks B k .Exclusive
            wal := s.wal ++ [updRecord B info k
              (contentLookup s.content k) aft]
            content := contentApplyImage s.content k aft }
          B
          { noteLock info k with
            writeSet := info.writeSet ++
              [{ key := k, before := contentLookup s.content k }]
            lastLsn := (walByteLength s.wal).toUInt64 }).txs tx =
          s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      show endedIn (s.wal ++ [updRecord B info k
          (contentLookup s.content k) aft]) tx = true
      exact endedIn_mono_single _ (h12 tx info' htx' hp hws)
  · -- SideInv.
    show 1 ≤ s.nextTxId.toNat
    exact hS1
  · intro tx info' htx'
    by_cases h : tx = B
    · rw [h]
      exact hS2 B info hTx
    · have e : (setTx
          { s with
            locks := lockAcquire s.locks B k .Exclusive
            wal := s.wal ++ [updRecord B info k
              (contentLookup s.content k) aft]
            content := contentApplyImage s.content k aft }
          B
          { noteLock info k with
            writeSet := info.writeSet ++
              [{ key := k, before := contentLookup s.content k }]
            lastLsn := (walByteLength s.wal).toUInt64 }).txs tx =
          s.txs tx := setTx_txs_of_ne h
      rw [e] at htx'
      exact hS2 tx info' htx'
  · show s.nextTxId.toNat ≤ s.nextTxId.toNat + 1
    omega

/-- `Step.checkpoint`: a Checkpoint record is appended and
the WAL is flushed; nothing else moves. -/
theorem checkpointStep_walInv {init : Content} {s : State}
    (hInv : WalInv init s) (hSide : SideInv s) :
    StepOk init s
      { s with
        wal := s.wal ++ [checkpointRecord s]
        durableWal := s.wal ++ [checkpointRecord s] } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hInv
  obtain ⟨hS1, hS2⟩ := hSide
  have hckT : (checkpointRecord s).type = .Checkpoint := rfl
  have hendEq : ∀ tx : TxId, endedIn
      (s.wal ++ [checkpointRecord s]) tx = endedIn s.wal tx := by
    intro tx
    simp [endedIn_append_single, hckT]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hS1, ?_⟩, ?_⟩
  · -- Item 1.
    show ∃ t, s.wal ++ [checkpointRecord s] =
      (s.wal ++ [checkpointRecord s]) ++ t
    exact ⟨[], (List.append_nil _).symm⟩
  · -- Item 2.
    intro r hr
    have hr' : r ∈ s.wal ++ [checkpointRecord s] := hr
    rw [List.mem_append] at hr'
    rcases hr' with hr' | hr'
    · exact h2 r hr'
    · have hr'' : r = checkpointRecord s := by simpa using hr'
      rw [hr'']
      exact canonical_checkpointRecord s
  · -- Item 3.
    intro r hr
    have hr' : r ∈ s.wal ++ [checkpointRecord s] := hr
    rw [List.mem_append] at hr'
    rcases hr' with hr' | hr'
    · exact h3 r hr'
    · have hr'' : r = checkpointRecord s := by simpa using hr'
      rw [hr'']
      show (0 : TxId) < s.nextTxId
      rw [UInt64.lt_iff_toNat_lt]
      have h0 : (0 : TxId).toNat = 0 := rfl
      rw [h0]
      omega
  · -- Item 4.
    intro tx info' htx'
    exact h4 tx info' htx'
  · -- Item 5.
    refine ⟨?_, ?_⟩
    · show (evolveWal init (s.wal ++ [checkpointRecord s])).1 =
        s.content
      rw [evolveWal_append_single, evolveStep_checkpoint _ _ rfl]
      exact h5.1
    · intro tx
      show (evolveWal init (s.wal ++ [checkpointRecord s])).2 tx =
        writeSpec _ tx
      rw [evolveWal_append_single, evolveStep_checkpoint _ _ rfl]
      exact h5.2 tx
  · -- Item 6.
    intro tx info' htx'
    have hfilter : ((s.wal ++ [checkpointRecord s]).filter
        (fun r => r.type == .Update && r.txId == tx)).map
          (fun r => (r.key, r.before)) =
        (s.wal.filter (fun r => r.type == .Update &&
          r.txId == tx)).map (fun r => (r.key, r.before)) := by
      simp [List.filter_append, List.map_append, hckT]
    show info'.writeSet.map (fun e => (e.key, e.before)) =
      ((s.wal ++ [checkpointRecord s]).filter
        (fun r => r.type == .Update && r.txId == tx)).map
        (fun r => (r.key, r.before))
    rw [hfilter]
    exact h6 tx info' htx'
  · -- Item 7.
    intro tx info' htx'
    refine ⟨fun hp => ?_, fun hend => ?_⟩
    · show endedIn (s.wal ++ [checkpointRecord s]) tx = false
      rw [hendEq]
      exact (h7 tx info' htx').1 hp
    · have hend' : endedIn (s.wal ++ [checkpointRecord s]) tx =
          true := hend
      rw [hendEq] at hend'
      exact (h7 tx info' htx').2 hend'
  · -- Item 8.
    show TxBlocked (s.wal ++ [checkpointRecord s]) ∧
      KeyBlocked (s.wal ++ [checkpointRecord s])
    constructor
    · exact txBlocked_append_single h8.1 (fun e he ht => by
        rcases h11 e he with h | ⟨info', htx'⟩
        · rw [h] at ht
          rcases ht with hh | hh <;> exact LogRecordType.noConfusion hh
        · exact hS2 e.txId info' htx')
    · exact keyBlocked_append_nonupdate h8.2
        (fun hh => LogRecordType.noConfusion
          (show LogRecordType.Checkpoint = LogRecordType.Update
            from hh))
  · -- Item 9.
    intro A k' hEx hend
    obtain ⟨u, hu, huT, huId, huK⟩ := hEx
    have hu' : u ∈ s.wal ++ [checkpointRecord s] := hu
    rw [List.mem_append] at hu'
    rcases hu' with hu' | hu'
    · have hend' : endedIn (s.wal ++ [checkpointRecord s]) A =
          false := hend
      rw [hendEq] at hend'
      exact h9 A k' ⟨u, hu', huT, huId, huK⟩ hend'
    · have hu'' : u = checkpointRecord s := by simpa using hu'
      rw [hu''] at huT
      exact LogRecordType.noConfusion
        (show LogRecordType.Checkpoint = LogRecordType.Update
          from huT)
  · -- Item 10.
    intro pre r post hdec hrT
    have hdec' : s.wal ++ [checkpointRecord s] =
        pre ++ r :: post := hdec
    rcases split_append_single hdec'.symm with
      ⟨post', hw, hpost⟩ | ⟨hw, hr, hpost⟩
    · exact h10 pre r post' hw hrT
    · rw [hr] at hrT
      exact LogRecordType.noConfusion
        (show LogRecordType.Checkpoint = LogRecordType.Update
          from hrT)
  · -- Item 11.
    intro r hr
    have hr' : r ∈ s.wal ++ [checkpointRecord s] := hr
    rw [List.mem_append] at hr'
    rcases hr' with hr' | hr'
    · exact h11 r hr'
    · have hr'' : r = checkpointRecord s := by simpa using hr'
      rw [hr'']
      exact Or.inl rfl
  · -- Item 12.
    intro tx info' htx' hp hws
    show endedIn (s.wal ++ [checkpointRecord s]) tx = true
    rw [hendEq]
    exact h12 tx info' htx' hp hws
  · -- SideInv: no id with an info is 0.
    intro tx info' htx'
    exact hS2 tx info' htx'
  · show s.nextTxId.toNat ≤ s.nextTxId.toNat + 1
    omega

/-- The WAL form of the abort procedure: unchanged when
the write set is empty, one Abort record appended
otherwise. -/
theorem abort_wal_form (s : State) (tx : TxId) (info : TxInfo) :
    (abortState s tx info).wal = s.wal ∨
    ∃ r, (abortState s tx info).wal = s.wal ++ [r] := by
  by_cases h : info.writeSet = []
  · exact Or.inl (by
      rw [(abortState_facts s tx info).1, if_pos h])
  · exact Or.inr ⟨{ type := .Abort, txId := tx, prevLsn := info.lastLsn }, by rw [(abortState_facts s tx info).1, if_neg h]⟩

/-- The WAL form of the commit procedure: unchanged when
the write set is empty, one Commit record appended
otherwise. -/
theorem commit_wal_form (s : State) (tx : TxId)
    (info : TxInfo) :
    (commitState s tx info).wal = s.wal ∨
    ∃ r, (commitState s tx info).wal = s.wal ++ [r] := by
  by_cases h : info.writeSet = []
  · exact Or.inl (by
      rw [(commitState_facts s tx info).1, if_pos h])
  · exact Or.inr ⟨{ type := .Commit, txId := tx, prevLsn := info.lastLsn }, by rw [(commitState_facts s tx info).1, if_neg h]⟩

/-- A step either leaves the WAL alone or appends exactly
one record. -/
theorem step_wal_form {s s' : State} {l : Label}
    (hStep : Step s l s') :
    s'.wal = s.wal ∨ ∃ r, s'.wal = s.wal ++ [r] := by
  cases hStep with
  | begin => exact Or.inl rfl
  | getOk hTx hPhase hLock => exact Or.inl rfl
  | getDenied hTx hPhase hLock => exact abort_wal_form _ _ _
  | putOk hTx hPhase hLock => exact Or.inr ⟨_, rfl⟩
  | putDenied hTx hPhase hLock => exact abort_wal_form _ _ _
  | deleteOk hTx hPhase hLock hPresent => exact Or.inr ⟨_, rfl⟩
  | deleteMissing hTx hPhase hLock hAbsent => exact Or.inl rfl
  | deleteDenied hTx hPhase hLock => exact abort_wal_form _ _ _
  | scanOk hTx hPhase hLock => exact Or.inl rfl
  | scanDenied hTx hPhase hLock => exact abort_wal_form _ _ _
  | commit hTx hPhase => exact commit_wal_form _ _ _
  | rollback hTx hPhase => exact abort_wal_form _ _ _
  | forceAbort hTx hPhase => exact abort_wal_form _ _ _
  | flushDb => exact Or.inl rfl
  | flushWal => exact Or.inl rfl
  | checkpoint hNoActive hDurable => exact Or.inr ⟨_, rfl⟩

/-- The WAL only grows by appends along an execution. -/
theorem wal_prefix_of_execution {s s' : State} {tr : List Label}
    (hExec : Execution s tr s') : ∃ t, s'.wal = s.wal ++ t := by
  induction hExec with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons hStep hRest ih =>
    obtain ⟨t, ht⟩ := ih
    rcases step_wal_form hStep with h | ⟨r, h⟩
    · exact ⟨t, by rw [ht, h]⟩
    · exact ⟨r :: t, by rw [ht, h, List.append_assoc, List.singleton_append]⟩

/-- One step preserves the package: case analysis dispatching
to the per-step lemmas. The extra hypothesis `hNW` says the
id counter does not wrap at this step; only `begin` needs it
(see the header note). -/
theorem step_walInv {init : Content} {s s' : State} {l : Label}
    (hInv : WalInv init s) (hSide : SideInv s)
    (hNW : s.nextTxId.toNat + 1 < 18446744073709551616)
    (hStep : Step s l s') : StepOk init s s' := by
  cases hStep with
  | begin => exact begin_walInv hInv hSide hNW
  | getOk hTx hPhase hLock =>
    exact noteLockStep_walInv hInv hSide hTx hPhase
  | getDenied hTx hPhase hLock =>
    exact abortStep_walInv hInv hSide hTx hPhase
  | putOk hTx hPhase hLock =>
    exact writeStep_walInv hInv hSide hTx hPhase hLock
  | putDenied hTx hPhase hLock =>
    exact abortStep_walInv hInv hSide hTx hPhase
  | deleteOk hTx hPhase hLock hPresent =>
    exact writeStep_walInv hInv hSide hTx hPhase hLock
  | deleteMissing hTx hPhase hLock hAbsent =>
    exact noteLockStep_walInv hInv hSide hTx hPhase
  | deleteDenied hTx hPhase hLock =>
    exact abortStep_walInv hInv hSide hTx hPhase
  | scanOk hTx hPhase hLock =>
    exact scanStep_walInv hInv hSide hTx hPhase
  | scanDenied hTx hPhase hLock =>
    exact abortStep_walInv hInv hSide hTx hPhase
  | commit hTx hPhase =>
    exact commitStep_walInv hInv hSide hTx hPhase
  | rollback hTx hPhase =>
    exact abortStep_walInv hInv hSide hTx hPhase
  | forceAbort hTx hPhase =>
    exact abortStep_walInv hInv hSide hTx hPhase
  | flushDb => exact flushDb_walInv hInv hSide
  | flushWal => exact flushWal_walInv hInv hSide
  | checkpoint hNoActive hDurable =>
    exact checkpointStep_walInv hInv hSide

/-- The package at the initial state: empty WAL, no
transactions, counter at 1. -/
theorem walInv_initial (init : Content) :
    WalInv init (initialState init) ∧
      SideInv (initialState init) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · exact ⟨[], rfl⟩
  · intro r hr
    have hr' : r ∈ ([] : List LogRecord) := hr
    exact (List.not_mem_nil hr').elim
  · intro r hr
    have hr' : r ∈ ([] : List LogRecord) := hr
    exact (List.not_mem_nil hr').elim
  · intro tx info h
    have h' : (none : Option TxInfo) = some info := h
    nomatch h'
  · exact ⟨rfl, fun tx => rfl⟩
  · intro tx info h
    have h' : (none : Option TxInfo) = some info := h
    nomatch h'
  · intro tx info h
    have h' : (none : Option TxInfo) = some info := h
    nomatch h'
  · constructor
    · intro pre r post h
      cases pre <;> nomatch h
    · intro pre u₁ mid u₂ post h
      cases pre <;> nomatch h
  · intro A k hEx _
    obtain ⟨u, hu, -⟩ := hEx
    have hu' : u ∈ ([] : List LogRecord) := hu
    exact (List.not_mem_nil hu').elim
  · intro pre r post h
    cases pre <;> nomatch h
  · intro r hr
    have hr' : r ∈ ([] : List LogRecord) := hr
    exact (List.not_mem_nil hr').elim
  · intro tx info h
    have h' : (none : Option TxInfo) = some info := h
    nomatch h'
  · have h1 : (initialState init).nextTxId.toNat = 1 := rfl
    omega
  · intro tx info h
    have h' : (none : Option TxInfo) = some info := h
    nomatch h'

/-- The execution induction: the package and the side
invariant are preserved, and the id counter grows by at most
the trace length — the bound that keeps the counter from
wrapping (see the header note). -/
theorem execInv {init : Content} {s₀ s : State}
    {tr : List Label}
    (hExec : Execution s₀ tr s) (hInv : WalInv init s₀)
    (hSide : SideInv s₀)
    (hLen : s₀.nextTxId.toNat + tr.length <
      18446744073709551616) :
    WalInv init s ∧ SideInv s ∧
      s.nextTxId.toNat ≤ s₀.nextTxId.toNat + tr.length := by
  revert hInv hSide hLen
  induction hExec with
  | nil =>
    intro hInv hSide _
    exact ⟨hInv, hSide, by simp⟩
  | cons hStep hRest ih =>
    rename_i a b c d e
    intro hInv hSide hLen
    simp only [List.length_cons] at hLen
    have hNW : a.nextTxId.toNat + 1 <
        18446744073709551616 := by omega
    obtain ⟨hInv', hSide', hNext⟩ :=
      step_walInv hInv hSide hNW hStep
    have hLen' : b.nextTxId.toNat + e.length <
        18446744073709551616 := by omega
    obtain ⟨hInv'', hSide'', hBound⟩ := ih hInv' hSide' hLen'
    refine ⟨hInv'', hSide'', ?_⟩
    rw [List.length_cons]
    omega

/-- **Main theorem.** Every state reachable by a model
execution satisfies the twelve-item WAL invariant package —
under the no-wrap side condition on the trace length (see
the header note; the items themselves are unconditional). -/
theorem walInv_of_execution {init : Content} {tr : List Label}
    {s : State}
    (hExec : Execution (initialState init) tr s)
    (hLen : tr.length + 1 < 18446744073709551616) :
    WalInv init s := by
  obtain ⟨hInv0, hSide0⟩ := walInv_initial init
  have h1 : (initialState init).nextTxId.toNat = 1 := rfl
  have hLen' : (initialState init).nextTxId.toNat + tr.length <
      18446744073709551616 := by omega
  exact (execInv hExec hInv0 hSide0 hLen').1

/-- **Corollary (quiescent content = committed content).**
When no transaction is active, the in-memory content equals
the committed-prefix content of the WAL: item 5 identifies
the content with the undo-aware evolution, the first bridge
theorem of `WalEvolution` rewrites that as the effective
fold, and the second bridge theorem evaluates the fold at a
quiescent WAL — quiescence in the bridge's sense follows
from items 11, 6 and 12 plus the hypothesis. -/
theorem quiescent_content_eq_committed {init : Content}
    {tr : List Label} {s : State}
    (hExec : Execution (initialState init) tr s)
    (hLen : tr.length + 1 < 18446744073709551616)
    (hQ : ∀ tx info, s.txs tx = some info →
      info.phase ≠ .Active)
    (k : Key) :
    contentLookup s.content k =
      contentLookup (committedStateFrom init s.wal) k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    walInv_of_execution hExec hLen
  have hQuies : ∀ tx, (∃ r ∈ s.wal, r.type = .Update ∧
      r.txId = tx) → WalEvolution.endedIn s.wal tx = true := by
    intro tx hEx
    obtain ⟨r, hr, hrT, hrId⟩ := hEx
    rcases h11 r hr with hCk | ⟨info, hTx⟩
    · rw [hCk] at hrT
      exact LogRecordType.noConfusion hrT
    · subst hrId
      have hmem : r ∈ s.wal.filter
          (fun q => q.type == .Update && q.txId == r.txId) := by
        rw [List.mem_filter]
        exact ⟨hr, by simp [hrT]⟩
      have hne : info.writeSet ≠ [] := by
        intro hws
        have h6eq := h6 r.txId info hTx
        rw [hws, List.map_nil] at h6eq
        have hnil : (s.wal.filter
            (fun q => q.type == .Update &&
              q.txId == r.txId)).map
              (fun q => (q.key, q.before)) = [] := h6eq.symm
        rw [List.map_eq_nil_iff] at hnil
        rw [hnil] at hmem
        exact List.not_mem_nil hmem
      exact h12 r.txId info hTx (hQ r.txId info hTx) hne
  calc contentLookup s.content k
      = contentLookup (WalEvolution.evolveContent init s.wal)
          k := by
        show contentLookup s.content k =
          contentLookup (evolveWal init s.wal).1 k
        rw [← h5.1]
    _ = contentLookup (WalEvolution.effFold init s.wal) k :=
        WalEvolution.evolveContent_lookup_eq_effFold
          init s.wal h8.1 h8.2 h10 k
    _ = contentLookup (committedStateFrom init s.wal) k :=
        WalEvolution.effFold_lookup_eq_committed_of_quiescent
          init s.wal hQuies k

/-- **Corollary (append steps are located in the final
WAL).** The `i`-th record of the final WAL (0-based) was
appended by a single step of the execution: some prefix
execution reaches a state whose WAL is the first `i`
records, and one more step appends exactly the `i`-th.
Proved in the generalized form over an arbitrary start
state (whose WAL has at most `i` records). -/
theorem execution_append_step_at_gen {s₀ s : State}
    {tr : List Label}
    (hExec : Execution s₀ tr s) :
    ∀ i, s₀.wal.length ≤ i → i < s.wal.length →
    ∃ s₁ l s₂ tr₁, Execution s₀ tr₁ s₁ ∧ Step s₁ l s₂ ∧
      s₁.wal = s.wal.take i ∧
      s₂.wal = s.wal.take (i + 1) := by
  induction hExec with
  | nil =>
    intro i hi0 hi1
    exact (Nat.not_lt_of_ge hi0 hi1).elim
  | cons hStep hRest ih =>
    rename_i a b c d e
    intro i hi0 hi1
    rcases step_wal_form hStep with hform | ⟨r, hform⟩
    · obtain ⟨s₁, l, s₂, tr₁, hE, hS, ht1, ht2⟩ :=
        ih i (by rw [hform]; exact hi0) hi1
      exact ⟨s₁, l, s₂, _, Execution.cons hStep hE, hS, ht1,
        ht2⟩
    · by_cases hi : i = a.wal.length
      · obtain ⟨t, ht⟩ :=
          wal_prefix_of_execution (Execution.cons hStep hRest)
        obtain ⟨t', ht'⟩ := wal_prefix_of_execution hRest
        have hlen : b.wal.length = i + 1 := by
          rw [hform, List.length_append]
          simp only [List.length_singleton]
          omega
        refine ⟨a, _, b, _, Execution.nil, hStep, ?_, ?_⟩
        · rw [ht, hi]
          exact (List.take_left' rfl).symm
        · rw [ht', ← hlen]
          exact (List.take_left' rfl).symm
      · have hi0' : b.wal.length ≤ i := by
          rw [hform, List.length_append]
          simp only [List.length_singleton]
          omega
        obtain ⟨s₁, l, s₂, tr₁, hE, hS, ht1, ht2⟩ :=
          ih i hi0' hi1
        exact ⟨s₁, l, s₂, _, Execution.cons hStep hE, hS, ht1,
          ht2⟩

theorem execution_append_step_at {init : Content}
    {tr : List Label} {s : State}
    (hExec : Execution (initialState init) tr s)
    (i : Nat) (hi : i < s.wal.length) :
    ∃ s₁ l s₂ tr₁, Execution (initialState init) tr₁ s₁ ∧
      Step s₁ l s₂ ∧
      s₁.wal = s.wal.take i ∧
      s₂.wal = s.wal.take (i + 1) :=
  execution_append_step_at_gen hExec i (Nat.zero_le i) hi

end JomoDB.Proofs.WalInvariants

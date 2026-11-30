/-
Round 7 (Stage 5) — Theorem B assembly: the strongest true
restatement of `Model.TheoremB`.

`Model.TheoremB` as originally stated is FALSE (see
`Proofs/TheoremBCounterexamples.lean` and
`Proofs/TheoremBCounterexamplesPure.lean`). This module assembles
the landed Stage 5 results — the decode-prefix identity, the WAL
invariant package, the WAL-evolution bridges, the segment facts
and the replay-start specification — into the strongest true
form, `theoremB_strongest_true` below. See that theorem's doc
comment for the exact differences from the original statement
and why each is forced.
-/
import Proofs.Model
import Proofs.RecoveryFacts
import Proofs.DecodePrefix
import Proofs.WalEvolution
import Proofs.SegmentFacts
import Proofs.AnalysisScan
import Proofs.WalInvariants

namespace JomoDB.Proofs.RecoveryTheorem

open JomoDB
open JomoDB.Proofs
open JomoDB.Proofs.Model
open JomoDB.Proofs.RecoveryFacts

-- ------------------------------------------------------------------
-- Deliverable 1: append steps of an execution, with a trace-length
-- bound on the prefix execution.
-- ------------------------------------------------------------------

/-- Generalized form of `execution_append_step_at_bounded`, over an
arbitrary start state: the prefix execution reaching the appending
step is no longer than the whole execution. -/
theorem execution_append_step_at_bounded_gen {s₀ s : State}
    {tr : List Label}
    (hExec : Execution s₀ tr s) :
    ∀ i, s₀.wal.length ≤ i → i < s.wal.length →
    ∃ s₁ l s₂ tr₁, Execution s₀ tr₁ s₁ ∧ Step s₁ l s₂ ∧
      s₁.wal = s.wal.take i ∧
      s₂.wal = s.wal.take (i + 1) ∧ tr₁.length ≤ tr.length := by
  induction hExec with
  | nil =>
    intro i hi0 hi1
    exact (Nat.not_lt_of_ge hi0 hi1).elim
  | cons hStep hRest ih =>
    rename_i a b c d e
    intro i hi0 hi1
    rcases WalInvariants.step_wal_form hStep with hform | ⟨r, hform⟩
    · obtain ⟨s₁, l, s₂, tr₁, hE, hS, ht1, ht2, hlen⟩ :=
        ih i (by rw [hform]; exact hi0) hi1
      exact ⟨s₁, l, s₂, _, Execution.cons hStep hE, hS, ht1, ht2,
        by simp only [List.length_cons]; omega⟩
    · by_cases hi : i = a.wal.length
      · obtain ⟨t, ht⟩ :=
          WalInvariants.wal_prefix_of_execution
            (Execution.cons hStep hRest)
        obtain ⟨t', ht'⟩ :=
          WalInvariants.wal_prefix_of_execution hRest
        have hlenb : b.wal.length = i + 1 := by
          rw [hform, List.length_append]
          simp only [List.length_singleton]
          omega
        refine ⟨a, _, b, _, Execution.nil, hStep, ?_, ?_, by simp⟩
        · rw [ht, hi]
          exact (List.take_left' rfl).symm
        · rw [ht', ← hlenb]
          exact (List.take_left' rfl).symm
      · have hi0' : b.wal.length ≤ i := by
          rw [hform, List.length_append]
          simp only [List.length_singleton]
          omega
        obtain ⟨s₁, l, s₂, tr₁, hE, hS, ht1, ht2, hlen⟩ :=
          ih i hi0' hi1
        exact ⟨s₁, l, s₂, _, Execution.cons hStep hE, hS, ht1, ht2,
          by simp only [List.length_cons]; omega⟩

/-- Deliverable 1: the `i`-th record of the final WAL was appended
by a single step, reached by a prefix execution whose trace is no
longer than the whole trace (so the no-wrap length bound is
inherited by the prefix). -/
theorem execution_append_step_at_bounded {init : Content}
    {tr : List Label} {s : State}
    (hExec : Execution (initialState init) tr s) :
    ∀ i, i < s.wal.length →
    ∃ s₁ l s₂ tr₁, Execution (initialState init) tr₁ s₁ ∧
      Step s₁ l s₂ ∧
      s₁.wal = s.wal.take i ∧
      s₂.wal = s.wal.take (i + 1) ∧ tr₁.length ≤ tr.length :=
  fun i hi => execution_append_step_at_bounded_gen hExec i
    (Nat.zero_le i) hi

-- ------------------------------------------------------------------
-- Deliverable 3: `committedStateFrom` over a snoc of a record that
-- is neither an Update nor a Commit.
-- ------------------------------------------------------------------

theorem committedIn_append_noncommit (l : List LogRecord)
    (r : LogRecord) (h : r.type ≠ .Commit) (tx : TxId) :
    committedIn (l ++ [r]) tx = committedIn l tx := by
  have hf : (r.type == .Commit) = false := by
    cases h' : r.type == .Commit with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp h') h
  simp [committedIn, List.any_append, hf]

/-- Deliverable 3: appending a record that is neither an Update
nor a Commit does not change the committed state: no transaction's
committedness changes, and the appended record's own redo step is
the identity. -/
theorem committedStateFrom_snoc_nonupdate (init : Content)
    (l : List LogRecord) (r : LogRecord)
    (hU : r.type ≠ .Update) (hC : r.type ≠ .Commit) :
    committedStateFrom init (l ++ [r]) = committedStateFrom init l := by
  have hfun : applyCommitted (l ++ [r]) = applyCommitted l := by
    funext c x
    unfold applyCommitted
    rw [committedIn_append_noncommit l r hC x.txId]
  unfold committedStateFrom
  rw [hfun, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold applyCommitted
  have hf : (r.type == .Update) = false := by
    cases h' : r.type == .Update with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp h') hU
  simp [hf]

-- ------------------------------------------------------------------
-- Deliverable 2: step inversion for appending steps.
-- ------------------------------------------------------------------

/-- Two one-record appends of the same list have the same record. -/
theorem eq_of_append_single_eq {α : Type} {l : List α} {a b : α}
    (h : l ++ [a] = l ++ [b]) : a = b := by
  have h2 := congrArg List.getLast? h
  simp at h2
  exact h2

/-- A list is not a proper one-record extension of itself. -/
theorem wal_ne_append_single {l : List LogRecord} {r : LogRecord}
    (h : l = l ++ [r]) : False := by
  have h2 := congrArg List.length h
  simp only [List.length_append, List.length_singleton] at h2
  omega

/-- The abort procedure's WAL form, with the appended record's
type (a typed strengthening of `WalInvariants.abort_wal_form`). -/
theorem abort_wal_typed (s : State) (tx : TxId) (info : TxInfo) :
    (abortState s tx info).wal = s.wal ∨
    ∃ r, (abortState s tx info).wal = s.wal ++ [r] ∧
      r.type = .Abort := by
  by_cases h : info.writeSet = []
  · exact Or.inl (by rw [(abortState_facts s tx info).1, if_pos h])
  · exact Or.inr ⟨{ type := .Abort, txId := tx, prevLsn := info.lastLsn }, by rw [(abortState_facts s tx info).1, if_neg h], rfl⟩

/-- The commit procedure's WAL form, with the appended record's
type (a typed strengthening of `WalInvariants.commit_wal_form`). -/
theorem commit_wal_typed (s : State) (tx : TxId) (info : TxInfo) :
    (commitState s tx info).wal = s.wal ∨
    ∃ r, (commitState s tx info).wal = s.wal ++ [r] ∧
      r.type = .Commit := by
  by_cases h : info.writeSet = []
  · exact Or.inl (by rw [(commitState_facts s tx info).1, if_pos h])
  · exact Or.inr ⟨{ type := .Commit, txId := tx, prevLsn := info.lastLsn }, by rw [(commitState_facts s tx info).1, if_neg h], rfl⟩

/-- Deliverable 2(a): a step that appends a Checkpoint record is
`Step.checkpoint`. (Note: the checkpoint constructor's hypotheses
concern the pre-state's transactions and durable *content*; the
pre-state's `durableWal` is unconstrained — the *post*-state's
durable WAL is the whole new WAL, which is what is extracted
here.) -/
theorem step_appends_checkpoint_inv {s₁ : State} {l : Label}
    {s₂ : State} {r : LogRecord}
    (hStep : Step s₁ l s₂) (hwal : s₂.wal = s₁.wal ++ [r])
    (ht : r.type = .Checkpoint) :
    (∀ tx info, s₁.txs tx = some info → info.phase ≠ .Active) ∧
    s₁.durableContent = s₁.content ∧
    r = checkpointRecord s₁ ∧
    s₂.durableWal = s₂.wal := by
  cases hStep with
  | begin =>
    change s₁.wal = s₁.wal ++ [r] at hwal
    exact (wal_ne_append_single hwal).elim
  | getOk _ _ _ =>
    change s₁.wal = s₁.wal ++ [r] at hwal
    exact (wal_ne_append_single hwal).elim
  | getDenied hTx hPhase hLock =>
    rcases abort_wal_typed _ _ _ with h | ⟨r', h, hr't⟩
    · rw [h] at hwal
      exact (wal_ne_append_single hwal).elim
    · rw [h] at hwal
      have hrr : r' = r := eq_of_append_single_eq hwal
      rw [← hrr, hr't] at ht
      exact absurd ht (by decide)
  | putOk _ _ _ =>
    have hrr := eq_of_append_single_eq (b := r) hwal
    rw [← hrr] at ht
    unfold updRecord at ht
    exact LogRecordType.noConfusion ht
  | putDenied hTx hPhase hLock =>
    rcases abort_wal_typed _ _ _ with h | ⟨r', h, hr't⟩
    · rw [h] at hwal
      exact (wal_ne_append_single hwal).elim
    · rw [h] at hwal
      have hrr : r' = r := eq_of_append_single_eq hwal
      rw [← hrr, hr't] at ht
      exact absurd ht (by decide)
  | deleteOk _ _ _ _ =>
    have hrr := eq_of_append_single_eq (b := r) hwal
    rw [← hrr] at ht
    unfold updRecord at ht
    exact LogRecordType.noConfusion ht
  | deleteMissing _ _ _ _ =>
    change s₁.wal = s₁.wal ++ [r] at hwal
    exact (wal_ne_append_single hwal).elim
  | deleteDenied hTx hPhase hLock =>
    rcases abort_wal_typed _ _ _ with h | ⟨r', h, hr't⟩
    · rw [h] at hwal
      exact (wal_ne_append_single hwal).elim
    · rw [h] at hwal
      have hrr : r' = r := eq_of_append_single_eq hwal
      rw [← hrr, hr't] at ht
      exact absurd ht (by decide)
  | scanOk _ _ _ =>
    change s₁.wal = s₁.wal ++ [r] at hwal
    exact (wal_ne_append_single hwal).elim
  | scanDenied hTx hPhase hLock =>
    rcases abort_wal_typed _ _ _ with h | ⟨r', h, hr't⟩
    · rw [h] at hwal
      exact (wal_ne_append_single hwal).elim
    · rw [h] at hwal
      have hrr : r' = r := eq_of_append_single_eq hwal
      rw [← hrr, hr't] at ht
      exact absurd ht (by decide)
  | commit hTx hPhase =>
    rcases commit_wal_typed _ _ _ with h | ⟨r', h, hr't⟩
    · rw [h] at hwal
      exact (wal_ne_append_single hwal).elim
    · rw [h] at hwal
      have hrr : r' = r := eq_of_append_single_eq hwal
      rw [← hrr, hr't] at ht
      exact absurd ht (by decide)
  | rollback hTx hPhase =>
    rcases abort_wal_typed _ _ _ with h | ⟨r', h, hr't⟩
    · rw [h] at hwal
      exact (wal_ne_append_single hwal).elim
    · rw [h] at hwal
      have hrr : r' = r := eq_of_append_single_eq hwal
      rw [← hrr, hr't] at ht
      exact absurd ht (by decide)
  | forceAbort hTx hPhase =>
    rcases abort_wal_typed _ _ _ with h | ⟨r', h, hr't⟩
    · rw [h] at hwal
      exact (wal_ne_append_single hwal).elim
    · rw [h] at hwal
      have hrr : r' = r := eq_of_append_single_eq hwal
      rw [← hrr, hr't] at ht
      exact absurd ht (by decide)
  | flushDb =>
    change s₁.wal = s₁.wal ++ [r] at hwal
    exact (wal_ne_append_single hwal).elim
  | flushWal =>
    change s₁.wal = s₁.wal ++ [r] at hwal
    exact (wal_ne_append_single hwal).elim
  | checkpoint hNoActive hDurable =>
    have hrr := eq_of_append_single_eq (b := r) hwal
    refine ⟨hNoActive, hDurable, hrr.symm, ?_⟩
    show s₁.wal ++ [checkpointRecord s₁] = _
    rw [hwal, ← hrr]

/-- Deliverable 2(b): a step that appends an Update record is a
`putOk` or a `deleteOk`, and in both cases the appended record's
before-image is the pre-state content's value for its key. -/
theorem step_appends_update_inv {s₁ : State} {l : Label}
    {s₂ : State} {r : LogRecord}
    (hStep : Step s₁ l s₂) (hwal : s₂.wal = s₁.wal ++ [r])
    (ht : r.type = .Update) :
    r.before = contentLookup s₁.content r.key := by
  cases hStep with
  | begin =>
    change s₁.wal = s₁.wal ++ [r] at hwal
    exact (wal_ne_append_single hwal).elim
  | getOk _ _ _ =>
    change s₁.wal = s₁.wal ++ [r] at hwal
    exact (wal_ne_append_single hwal).elim
  | getDenied hTx hPhase hLock =>
    rcases abort_wal_typed _ _ _ with h | ⟨r', h, hr't⟩
    · rw [h] at hwal
      exact (wal_ne_append_single hwal).elim
    · rw [h] at hwal
      have hrr : r' = r := eq_of_append_single_eq hwal
      rw [← hrr, hr't] at ht
      exact absurd ht (by decide)
  | putOk _ _ _ =>
    have hrr := eq_of_append_single_eq (b := r) hwal
    rw [← hrr]
    rfl
  | putDenied hTx hPhase hLock =>
    rcases abort_wal_typed _ _ _ with h | ⟨r', h, hr't⟩
    · rw [h] at hwal
      exact (wal_ne_append_single hwal).elim
    · rw [h] at hwal
      have hrr : r' = r := eq_of_append_single_eq hwal
      rw [← hrr, hr't] at ht
      exact absurd ht (by decide)
  | deleteOk _ _ _ _ =>
    have hrr := eq_of_append_single_eq (b := r) hwal
    rw [← hrr]
    rfl
  | deleteMissing _ _ _ _ =>
    change s₁.wal = s₁.wal ++ [r] at hwal
    exact (wal_ne_append_single hwal).elim
  | deleteDenied hTx hPhase hLock =>
    rcases abort_wal_typed _ _ _ with h | ⟨r', h, hr't⟩
    · rw [h] at hwal
      exact (wal_ne_append_single hwal).elim
    · rw [h] at hwal
      have hrr : r' = r := eq_of_append_single_eq hwal
      rw [← hrr, hr't] at ht
      exact absurd ht (by decide)
  | scanOk _ _ _ =>
    change s₁.wal = s₁.wal ++ [r] at hwal
    exact (wal_ne_append_single hwal).elim
  | scanDenied hTx hPhase hLock =>
    rcases abort_wal_typed _ _ _ with h | ⟨r', h, hr't⟩
    · rw [h] at hwal
      exact (wal_ne_append_single hwal).elim
    · rw [h] at hwal
      have hrr : r' = r := eq_of_append_single_eq hwal
      rw [← hrr, hr't] at ht
      exact absurd ht (by decide)
  | commit hTx hPhase =>
    rcases commit_wal_typed _ _ _ with h | ⟨r', h, hr't⟩
    · rw [h] at hwal
      exact (wal_ne_append_single hwal).elim
    · rw [h] at hwal
      have hrr : r' = r := eq_of_append_single_eq hwal
      rw [← hrr, hr't] at ht
      exact absurd ht (by decide)
  | rollback hTx hPhase =>
    rcases abort_wal_typed _ _ _ with h | ⟨r', h, hr't⟩
    · rw [h] at hwal
      exact (wal_ne_append_single hwal).elim
    · rw [h] at hwal
      have hrr : r' = r := eq_of_append_single_eq hwal
      rw [← hrr, hr't] at ht
      exact absurd ht (by decide)
  | forceAbort hTx hPhase =>
    rcases abort_wal_typed _ _ _ with h | ⟨r', h, hr't⟩
    · rw [h] at hwal
      exact (wal_ne_append_single hwal).elim
    · rw [h] at hwal
      have hrr : r' = r := eq_of_append_single_eq hwal
      rw [← hrr, hr't] at ht
      exact absurd ht (by decide)
  | flushDb =>
    change s₁.wal = s₁.wal ++ [r] at hwal
    exact (wal_ne_append_single hwal).elim
  | flushWal =>
    change s₁.wal = s₁.wal ++ [r] at hwal
    exact (wal_ne_append_single hwal).elim
  | checkpoint _ _ =>
    have hrr := eq_of_append_single_eq (b := r) hwal
    rw [← hrr] at ht
    unfold checkpointRecord at ht
    exact LogRecordType.noConfusion ht

-- ------------------------------------------------------------------
-- Deliverable 4, infrastructure: prefix heredity and status
-- stability for transactions that have already ended.
-- ------------------------------------------------------------------

/-- `TxBlocked` is hereditary to prefixes. -/
theorem txBlocked_prefix_append {w rest : List LogRecord}
    (h : WalEvolution.TxBlocked (w ++ rest)) :
    WalEvolution.TxBlocked w := by
  intro pre r post hw hend r' hr'
  exact h pre r (post ++ rest)
    (by rw [hw]; simp [List.append_assoc]) hend r'
    (List.mem_append.mpr (Or.inl hr'))

/-- A transaction that has ended in a prefix stays ended in any
extension. -/
theorem endedIn_append_of_ended {p rest : List LogRecord} {B : TxId}
    (hend : WalEvolution.endedIn p B = true) :
    WalEvolution.endedIn (p ++ rest) B = true := by
  obtain ⟨e, he, hendty, hetx⟩ := WalInvariants.mem_of_endedIn hend
  exact WalEvolution.endedIn_of_mem
    (List.mem_append.mpr (Or.inl he)) hendty B hetx

/-- Committedness of a transaction that has already ended in a
prefix does not change when the list is extended (any later
Commit record of it would be a record of it after its end
record, which `TxBlocked` forbids). -/
theorem committedIn_eq_of_ended_append {p rest : List LogRecord}
    {B : TxId} (hTx : WalEvolution.TxBlocked (p ++ rest))
    (hend : WalEvolution.endedIn p B = true) :
    committedIn (p ++ rest) B = committedIn p B := by
  obtain ⟨e, he, hendty, hetx⟩ := WalInvariants.mem_of_endedIn hend
  exact WalEvolution.committed_eq_of_ended_prefix hTx rfl he hendty hetx

/-- The checkpoint context: if the durable WAL decomposes as
`pre' ++ ck :: suf` with `ck` a Checkpoint record, then the step
that appended `ck` started from a state whose WAL is exactly
`pre'`, which is quiescent (the checkpoint step's hypothesis),
reachable by a bounded prefix execution, and which therefore
satisfies the WAL invariant package. -/
theorem checkpoint_context {init : Content} {tr : List Label}
    {s : State}
    (hExec : Execution (initialState init) tr s)
    (hLen : tr.length + 1 < 18446744073709551616)
    {pre' : List LogRecord} {ck : LogRecord} {suf : List LogRecord}
    (hrecs : s.durableWal = pre' ++ ck :: suf)
    (hck : ck.type = .Checkpoint) :
    ∃ tr₁ s₁, Execution (initialState init) tr₁ s₁ ∧
      tr₁.length ≤ tr.length ∧ s₁.wal = pre' ∧
      (∀ tx info, s₁.txs tx = some info → info.phase ≠ .Active) ∧
      WalInvariants.WalInv init s₁ := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    WalInvariants.walInv_of_execution hExec hLen
  obtain ⟨t, ht⟩ := h1
  have hlenrecs : (pre' ++ ck :: suf).length =
      pre'.length + suf.length + 1 := by simp; omega
  have hi_lt : pre'.length < s.wal.length := by
    rw [ht, hrecs, List.length_append, List.length_append]
    simp
    omega
  obtain ⟨s₁, l, s₂, tr₁, hE1, hStep, ht1, ht2, hlen1⟩ :=
    execution_append_step_at_bounded hExec pre'.length hi_lt
  have ht1' : s₁.wal = pre' := by
    rw [ht1, ht, hrecs]
    rw [List.take_append_of_le_length (by omega),
      List.take_left' rfl]
  have ht2' : s₂.wal = pre' ++ [ck] := by
    rw [ht2, ht, hrecs]
    rw [List.take_append_of_le_length (by omega)]
    rw [List.take_append, List.take_of_length_le (by omega)]
    simp
  have hwal12 : s₂.wal = s₁.wal ++ [ck] := by rw [ht2', ht1']
  obtain ⟨hNoAct, -, -, -⟩ :=
    step_appends_checkpoint_inv hStep hwal12 hck
  have hInv1 := WalInvariants.walInv_of_execution hE1 (by omega)
  exact ⟨tr₁, s₁, hE1, hlen1, ht1', hNoAct, hInv1⟩

/-- In the checkpoint pre-state, every transaction that wrote in
`pre'` has ended in `pre'`: it has an info (item 11), the info is
not Active (quiescence), its write set is nonempty (item 6, since
the Update itself is in the filter), so item 12 applies. -/
theorem endedIn_of_update_mem {init : Content} {s₁ : State}
    {pre' : List LogRecord}
    (hwal1 : s₁.wal = pre')
    (hInv1 : WalInvariants.WalInv init s₁)
    (hNoAct : ∀ tx info, s₁.txs tx = some info →
      info.phase ≠ .Active)
    {r : LogRecord} (hr : r ∈ pre') (hrT : r.type = .Update) :
    WalEvolution.endedIn pre' r.txId = true := by
  obtain ⟨-, -, -, -, -, h6, -, -, -, -, h11, h12⟩ := hInv1
  have hrwal : r ∈ s₁.wal := by rw [hwal1]; exact hr
  rcases h11 r hrwal with hCk | ⟨info, hTx⟩
  · rw [hCk] at hrT
    exact LogRecordType.noConfusion hrT
  · have hws : info.writeSet ≠ [] := by
      intro hws
      have h6eq := h6 r.txId info hTx
      have hfmem : r ∈ s₁.wal.filter
          (fun q => q.type == .Update && q.txId == r.txId) := by
        rw [List.mem_filter]
        exact ⟨hrwal, by simp [hrT]⟩
      have hmem : (r.key, r.before) ∈
          (s₁.wal.filter (fun q => q.type == .Update &&
            q.txId == r.txId)).map (fun q => (q.key, q.before)) :=
        List.mem_map.mpr ⟨r, hfmem, rfl⟩
      rw [← h6eq, hws] at hmem
      simp at hmem
    have hend := h12 r.txId info hTx (hNoAct r.txId info hTx) hws
    rw [hwal1] at hend
    exact hend

-- ------------------------------------------------------------------
-- Deliverable 4 (MAIN): recovery, at lookup level, reaches the
-- committed state of the decodable valid prefix.
-- ------------------------------------------------------------------

/-- Deliverable 4 (MAIN): for every key, the content recovered
from the durable state of a reachable state equals the committed
state of the decodable valid prefix of the durable WAL.

Proof outline (letters refer to the commissioned plan):
(a) the decodable prefix IS `s.durableWal` — every durable record
is canonical (WalInv item 2, via item 1) and well-formed by
hypothesis, so `DecodePrefix.decodeValidPrefix_walBytesOf_eq`
applies; (b) `recover` is undo-after-redo over the D18 segment
(`recover_eq_undoSeg_redoSeg`); (c) the segment-start content is
the committed state of the prefix before the segment — at a
positive replay start this is the checkpoint pre-state's content,
identified by `quiescent_content_eq_committed` at that state and
deliverable 3; (d) the first loser before-image of a key is the
segment-start value of the key, via `Honest` (WalInv item 10) and
the two last-image characterizations; (e) the three cases of
`undoSeg_redoSeg_*` assemble per key. -/
theorem theoremB_recover_lookup (init : Content) (tr : List Label)
    (s : State)
    (hExec : Execution (initialState init) tr s)
    (hLen : tr.length + 1 < 18446744073709551616)
    (hWF : ∀ r ∈ s.durableWal, WellFormed r)
    (hDur : DurableStateOk init
      (decodeValidPrefix (durableOf s).walBytes) (durableOf s).dbContent)
    (k : Key) :
    contentLookup (recover (durableOf s)) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix (durableOf s).walBytes)) k := by
  obtain ⟨h1, h2, -, -, -, -, -, h8, -, h10, -, -⟩ :=
    WalInvariants.walInv_of_execution hExec hLen
  obtain ⟨t, ht⟩ := h1
  let recs : List LogRecord := decodeValidPrefix (durableOf s).walBytes
  have hrecs : recs = s.durableWal := by
    show decodeValidPrefix (walBytesOf s.durableWal) = s.durableWal
    apply DecodePrefix.decodeValidPrefix_walBytesOf_eq
    intro r hr
    exact ⟨h2 r (by rw [ht]; exact List.mem_append.mpr (Or.inl hr)),
      hWF r hr⟩
  rw [← hrecs] at ht
  let pre : List LogRecord := recs.take (replayStart recs)
  let seg : List LogRecord := recs.drop (replayStart recs)
  have hsplit : recs = pre ++ seg := (List.take_append_drop _ _).symm
  have hTxRecs : WalEvolution.TxBlocked recs :=
    txBlocked_prefix_append (w := recs) (rest := t)
      (by rw [← ht]; exact h8.1)
  obtain ⟨hDur1, -⟩ := hDur
  have hRecover : contentLookup (recover (durableOf s)) k =
      contentLookup (undoSeg recs seg
        (redoSeg recs seg (durableOf s).dbContent)) k :=
    congrArg (fun c => contentLookup c k)
      (RecoveryFacts.recover_eq_undoSeg_redoSeg (durableOf s))
  by_cases hCommSeg : ∃ r ∈ seg, committedUpdateFor recs r k
  · -- Case 1: a committed Update of `k` occurs in the segment.
    obtain ⟨P', r₀, S, hsegdec, hc₀, hS, hR⟩ :=
      undoSeg_redoSeg_committed recs seg (durableOf s).dbContent
        hCommSeg
    have htarget : contentLookup (committedStateFrom init recs) k =
        r₀.after := by
      have hrecdec : recs = (pre ++ P') ++ r₀ :: S := by
        rw [hsplit, hsegdec]; simp [List.append_assoc]
      show contentLookup (recs.foldl (applyCommitted recs) init) k =
        r₀.after
      have h := lookup_foldl_applyCommitted_last recs k (pre ++ P') S
        r₀ init hc₀ hS
      rw [← hrecdec] at h
      exact h
    rw [hRecover, hR]
    exact htarget.symm
  · have hNoComm : ∀ r ∈ seg, ¬ committedUpdateFor recs r k :=
      fun r hr hc => hCommSeg ⟨r, hr, hc⟩
    have hkNotComm : k ∉ segCommittedKeys recs seg := by
      intro hm
      obtain ⟨r, hr, hc⟩ :=
        (RecoveryFacts.mem_segCommittedKeys recs seg k).mp hm
      exact hNoComm r hr hc
    by_cases hFB : ∃ b, (k, b) ∈ firstBefores recs seg
    · -- Case 2: no committed Update of `k` in the segment, but a
      -- loser wrote `k` there: recovery restores the first
      -- before-image, which is the segment-start committed value.
      obtain ⟨b, hbmem⟩ := hFB
      have hR : contentLookup (recover (durableOf s)) k = b := by
        rw [hRecover]
        exact lookup_undoSeg_of_firstBefore recs seg _ hbmem hkNotComm
      obtain ⟨preSeg, u, sufSeg, hsegdec, huT, huComm, huK, huB,
        hpreSeg⟩ :=
        SegmentFacts.firstBefores_first_update recs seg k b hbmem
          hNoComm
      have hwaldec : s.wal = (pre ++ preSeg) ++ u :: (sufSeg ++ t) := by
        have h1 : s.wal = (pre ++ (preSeg ++ u :: sufSeg)) ++ t := by
          rw [ht, hsplit, hsegdec]
        rw [h1]; simp [List.append_assoc]
      have hb_eff : b = contentLookup
          (WalEvolution.effFold init (pre ++ preSeg)) k := by
        have hh := h10 (pre ++ preSeg) u (sufSeg ++ t) hwaldec huT
        rw [huK, huB] at hh
        exact hh
      have hsegfil : preSeg.filter (fun r => r.type == .Update &&
            (r.key == k) && (committedIn (pre ++ preSeg) r.txId ||
              !WalEvolution.endedIn (pre ++ preSeg) r.txId)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr htrue
        rw [Bool.and_eq_true, Bool.and_eq_true] at htrue
        rcases hpreSeg r hr with h | h
        · exact h (beq_iff_eq.mp htrue.1.1)
        · exact h (beq_iff_eq.mp htrue.1.2)
      have hsegfilC : seg.filter (fun r => r.type == .Update &&
            (r.key == k) && committedIn recs r.txId) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr htrue
        rw [Bool.and_eq_true, Bool.and_eq_true] at htrue
        exact hNoComm r hr ⟨beq_iff_eq.mp htrue.1.1, htrue.2,
          beq_iff_eq.mp htrue.1.2⟩
      have keyFacts : b = contentLookup (committedStateFrom init pre) k ∧
          contentLookup (committedStateFrom init recs) k =
            contentLookup (committedStateFrom init pre) k := by
        cases AnalysisScan.replayStart_spec recs with
        | inl hspec =>
          have hpre : pre = [] := by
            show recs.take (replayStart recs) = []
            simp [hspec.1]
          have hpreEq : contentLookup (committedStateFrom init pre) k =
              contentLookup init k := by
            rw [hpre]
            have e := WalEvolution.lookup_committedStateFrom_last init
              ([] : List LogRecord) k
            simpa using e
          have hb_eq : b = contentLookup (committedStateFrom init pre)
              k := by
            have h2 : pre ++ preSeg = preSeg := by
              rw [hpre]; exact List.nil_append _
            have hsegfil2 := hsegfil
            rw [h2] at hsegfil2
            have e1 : contentLookup
                (WalEvolution.effFold init (pre ++ preSeg)) k =
                contentLookup (WalEvolution.effFold init preSeg) k := by
              rw [h2]
            have e2 : contentLookup (WalEvolution.effFold init preSeg)
                k = contentLookup init k := by
              have e := WalEvolution.effFold_lookup_last init preSeg k
              rw [hsegfil2] at e
              exact e
            rw [hb_eff]
            exact e1.trans (e2.trans hpreEq.symm)
          have htgt : contentLookup (committedStateFrom init recs) k =
              contentLookup (committedStateFrom init pre) k := by
            have hfil2 : recs.filter (fun r => r.type == .Update &&
                  (r.key == k) && committedIn recs r.txId) = [] := by
              have h2 : recs = seg := by
                rw [hsplit, hpre]; exact List.nil_append _
              have h3 : seg.filter (fun r => r.type == .Update &&
                    (r.key == k) && committedIn seg r.txId) = [] := by
                rw [List.filter_eq_nil_iff]
                intro r hr htrue
                rw [Bool.and_eq_true, Bool.and_eq_true] at htrue
                apply hNoComm r hr
                refine ⟨beq_iff_eq.mp htrue.1.1, ?_,
                  beq_iff_eq.mp htrue.1.2⟩
                rw [h2]; exact htrue.2
              rw [← h2] at h3
              exact h3
            have e1 : contentLookup (committedStateFrom init recs) k =
                contentLookup init k := by
              have e := WalEvolution.lookup_committedStateFrom_last init
                recs k
              rw [hfil2] at e
              exact e
            exact e1.trans hpreEq.symm
          exact ⟨hb_eq, htgt⟩
        | inr hspec =>
          obtain ⟨pre', ck, suf, hdecomp, hck, hrs, hsuf⟩ := hspec
          obtain ⟨tr₁, s₁, hE1, hlen1, hwal1, hNoAct, hInv1⟩ :=
            checkpoint_context hExec hLen (hrecs.symm.trans hdecomp)
              hck
          have hpre : pre = pre' ++ [ck] := by
            show recs.take (replayStart recs) = pre' ++ [ck]
            rw [hrs, hdecomp, List.take_append,
              List.take_of_length_le (by omega)]
            simp
          have hmem' : ∀ {r : LogRecord}, r ∈ pre →
              r.type = .Update → r ∈ pre' := by
            intro r hr hTU
            rw [hpre] at hr
            rcases List.mem_append.mp hr with h | h
            · exact h
            · have h2 : r = ck := List.mem_singleton.mp h
              rw [h2, hck] at hTU
              exact LogRecordType.noConfusion hTU
          -- The status bundle for writers in `pre'`: they have
          -- ended in `pre'`, and their committedness is the same
          -- in `pre'`, in `pre`, in the whole prefix `recs`, and
          -- in `pre ++ preSeg`.
          have hstatus : ∀ {r : LogRecord}, r ∈ pre' →
              r.type = .Update →
              committedIn recs r.txId = committedIn pre r.txId ∧
              committedIn (pre ++ preSeg) r.txId =
                committedIn pre r.txId ∧
              WalEvolution.endedIn (pre ++ preSeg) r.txId = true := by
            intro r hr' hTU
            have hendr : WalEvolution.endedIn pre' r.txId = true :=
              endedIn_of_update_mem hwal1 hInv1 hNoAct hr' hTU
            have hckNC : ck.type ≠ .Commit := by
              intro h
              rw [hck] at h
              exact LogRecordType.noConfusion h
            have hcommPre' : committedIn pre r.txId =
                committedIn pre' r.txId := by
              rw [hpre]
              exact committedIn_append_noncommit pre' ck hckNC r.txId
            have hTx' : WalEvolution.TxBlocked (pre' ++ ck :: suf) := by
              rw [← hdecomp]; exact hTxRecs
            have hcommRecs : committedIn recs r.txId =
                committedIn pre' r.txId := by
              have h6 := committedIn_eq_of_ended_append hTx' hendr
              rw [← hdecomp] at h6
              exact h6
            have h4 : pre' ++ ([ck] ++ preSeg) = pre ++ preSeg := by
              rw [hpre]; simp [List.append_assoc]
            have hTxW : WalEvolution.TxBlocked
                (pre' ++ ([ck] ++ preSeg)) := by
              rw [h4]
              apply txBlocked_prefix_append (rest := u :: sufSeg)
              have h5 : (pre ++ preSeg) ++ u :: sufSeg = recs := by
                have e1 : (pre ++ preSeg) ++ u :: sufSeg =
                    pre ++ (preSeg ++ u :: sufSeg) := by
                  simp [List.append_assoc]
                rw [e1, ← hsegdec]; exact hsplit.symm
              rw [h5]; exact hTxRecs
            have hcommW : committedIn (pre ++ preSeg) r.txId =
                committedIn pre' r.txId := by
              have h6 := committedIn_eq_of_ended_append hTxW hendr
              rw [h4] at h6
              exact h6
            have hendW : WalEvolution.endedIn (pre ++ preSeg) r.txId =
                true := by
              have h6 := endedIn_append_of_ended
                (p := pre') (rest := [ck] ++ preSeg) hendr
              rw [h4] at h6
              exact h6
            exact ⟨hcommRecs.trans hcommPre'.symm,
              hcommW.trans hcommPre'.symm, hendW⟩
          have hb_eq : b = contentLookup (committedStateFrom init pre)
              k := by
            have hfil : (pre ++ preSeg).filter (fun r =>
                  r.type == .Update && (r.key == k) &&
                    (committedIn (pre ++ preSeg) r.txId ||
                      !WalEvolution.endedIn (pre ++ preSeg) r.txId)) =
                pre.filter (fun r => r.type == .Update &&
                  (r.key == k) && committedIn pre r.txId) := by
              rw [List.filter_append, hsegfil, List.append_nil]
              apply List.filter_congr
              intro r hr
              by_cases hTU : r.type = .Update
              · by_cases hK : r.key = k
                · have hr' : r ∈ pre' := hmem' hr hTU
                  have hstat := (hstatus hr' hTU).2.1
                  have hendW := (hstatus hr' hTU).2.2
                  have hstat' : (committedIn (pre ++ preSeg) r.txId ||
                      !WalEvolution.endedIn (pre ++ preSeg) r.txId) =
                      committedIn pre r.txId := by
                    rw [hendW, hstat]; simp
                  simp [beq_iff_eq.mpr hTU, beq_iff_eq.mpr hK, hstat']
                · have hf : (r.key == k) = false := by simp [hK]
                  simp [hf]
              · have hf : (r.type == .Update) = false := by simp [hTU]
                simp [hf]
            have e := WalEvolution.effFold_lookup_last init
              (pre ++ preSeg) k
            have e' := WalEvolution.lookup_committedStateFrom_last init
              pre k
            rw [hfil] at e
            rw [hb_eff]
            exact e.trans e'.symm
          have htgt : contentLookup (committedStateFrom init recs) k =
              contentLookup (committedStateFrom init pre) k := by
            have hfil2 : recs.filter (fun r => r.type == .Update &&
                  (r.key == k) && committedIn recs r.txId) =
                pre.filter (fun r => r.type == .Update &&
                  (r.key == k) && committedIn pre r.txId) := by
              have ha : recs.filter (fun r => r.type == .Update &&
                    (r.key == k) && committedIn recs r.txId) =
                  (pre ++ seg).filter (fun r => r.type == .Update &&
                    (r.key == k) && committedIn (pre ++ seg) r.txId) := by
                rw [hsplit]
              have hsegfilC' : seg.filter (fun r => r.type == .Update &&
                    (r.key == k) && committedIn (pre ++ seg) r.txId) =
                  [] := by
                rw [List.filter_eq_nil_iff]
                intro r hr htrue
                rw [Bool.and_eq_true, Bool.and_eq_true] at htrue
                apply hNoComm r hr
                refine ⟨beq_iff_eq.mp htrue.1.1, ?_,
                  beq_iff_eq.mp htrue.1.2⟩
                rw [hsplit]; exact htrue.2
              rw [ha, List.filter_append, hsegfilC', List.append_nil]
              apply List.filter_congr
              intro r hr
              by_cases hTU : r.type = .Update
              · by_cases hK : r.key = k
                · have hr' : r ∈ pre' := hmem' hr hTU
                  have hcomm : committedIn (pre ++ seg) r.txId =
                      committedIn pre r.txId := by
                    rw [← hsplit]; exact (hstatus hr' hTU).1
                  simp [beq_iff_eq.mpr hTU, beq_iff_eq.mpr hK, hcomm]
                · have hf : (r.key == k) = false := by simp [hK]
                  simp [hf]
              · have hf : (r.type == .Update) = false := by simp [hTU]
                simp [hf]
            have e := WalEvolution.lookup_committedStateFrom_last init
              recs k
            have e' := WalEvolution.lookup_committedStateFrom_last init
              pre k
            rw [hfil2] at e
            exact e.trans e'.symm
          exact ⟨hb_eq, htgt⟩
      rw [hR, keyFacts.1]
      exact keyFacts.2.symm
    · -- Case 3: the segment never wrote `k` at all (neither a
      -- committed nor a loser Update): recovery leaves the durable
      -- content's value, which `DurableStateOk` clause 1
      -- identifies with the committed state.
      have hno : ∀ b, (k, b) ∉ firstBefores recs seg :=
        fun b hb => hFB ⟨b, hb⟩
      have hR : contentLookup (recover (durableOf s)) k =
          contentLookup (durableOf s).dbContent k := by
        rw [hRecover]
        exact undoSeg_redoSeg_untouched recs seg _ hkNotComm hno
      have hnotmem : k ∉ (firstBefores recs seg).map Prod.fst := by
        intro hm
        obtain ⟨e, he, hf⟩ := List.mem_map.mp hm
        have he' : (e.1, e.2) ∈ firstBefores recs seg := he
        rw [hf] at he'
        exact hno e.2 he'
      have hnoUpd : ∀ r ∈ seg, ¬ (r.type = .Update ∧ r.key = k) := by
        intro r hr hcon
        rcases SegmentFacts.firstBefores_no_update_of_not_mem recs seg
            k hnotmem hNoComm r hr with h | h
        · exact h hcon.1
        · exact h hcon.2
      rw [hR]
      exact hDur1 k hnoUpd

-- ------------------------------------------------------------------
-- Deliverable 5: the D8(b) rebuild.
-- ------------------------------------------------------------------

/-- Deliverable 5: the rebuild is, by definition, the committed
state of the decodable prefix over empty initial content. -/
theorem theoremB_rebuild_eq (s : State) :
    recoverRebuild (durableOf s) =
      committedStateFrom [] (decodeValidPrefix (durableOf s).walBytes) :=
  rfl

/-- Deliverable 5, implemented case: when the initial content is
empty — as it is for the implementation's D8(b) path, where
`DbInner.create` starts from an empty file — the rebuild conjunct
of the original `TheoremB` holds verbatim. -/
theorem theoremB_rebuild_of_init_nil {init : Content} (s : State)
    (h : init = []) :
    recoverRebuild (durableOf s) =
      committedStateFrom init (decodeValidPrefix (durableOf s).walBytes) := by
  rw [h]
  exact theoremB_rebuild_eq s

-- ------------------------------------------------------------------
-- Deliverable 6: the package — the strongest true form of
-- `Model.TheoremB`.
-- ------------------------------------------------------------------

/-- Deliverable 6: **the strongest true form of `Model.TheoremB`.**

The original statement is refuted in
`Proofs/TheoremBCounterexamples.lean` (`theoremB_false`). The
differences from the original, each forced by a named
counterexample or a named implementation fact:

(i) `recover` is identified with the committed state at the
level of per-key lookup, not as list equality — forced by
`recover_order_counterexample` and
`recover_order_counterexample_init_nil`: recovery's undo phase
can leave the recovered entry list in a different order than
the committed fold's, while every key's value agrees.

(ii) The rebuild target is `committedStateFrom []`, not
`committedStateFrom init` — the implementation's D8(b) path
(`Recovery.replayCommitted`, via `DbInner.openExisting`'s
fallback) replays committed records from offset 0 over a FRESH
file: it is exactly the `applyCommitted` fold over all of the
decodable prefix from empty content, with no undo phase, i.e.
`committedStateFrom [] recs`. The implemented case is
`init = []` (`DbInner.create` starts from an empty file), and
there the original rebuild conjunct holds verbatim
(`theoremB_rebuild_of_init_nil`).

(iii) `DurableStateOk` remains a hypothesis — it is not
derivable from the execution (`durableStateOk_not_derivable`:
the model's `Step.flushDb` over-approximates the code's per-page
write-back, so a durable content the model can produce need not
satisfy it).

(iv) The `WellFormed` hypothesis on the durable WAL —
the implementation's `Tx.put` validates key/value sizes before
appending, so every record it writes is well-formed; without
it, a record whose key is at least 65536 bytes can be
mis-parsed by `decodeLogRecord` (see the `SmallSizes` analysis
in `Proofs/DecodePrefix.lean`), and the decodable prefix need
not be the durable WAL.

(v) The no-wrap trace bound `tr.length + 1 < 2^64` — the same
UInt64 wrap that falsified the Round 3 txId-seed claim: a trace
with `2^64 - 1` begins wraps the transaction-id counter and
falsifies the WAL invariant package's id comparisons. -/
theorem theoremB_strongest_true (init : Content) (tr : List Label)
    (s : State)
    (hExec : Execution (initialState init) tr s)
    (hLen : tr.length + 1 < 18446744073709551616)
    (hWF : ∀ r ∈ s.durableWal, WellFormed r)
    (hDur : DurableStateOk init
      (decodeValidPrefix (durableOf s).walBytes) (durableOf s).dbContent) :
    (∀ k, contentLookup (recover (durableOf s)) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix (durableOf s).walBytes)) k) ∧
    recoverRebuild (durableOf s) = committedStateFrom []
      (decodeValidPrefix (durableOf s).walBytes) :=
  ⟨fun k => theoremB_recover_lookup init tr s hExec hLen hWF hDur k,
    theoremB_rebuild_eq s⟩

/-- Adoption (Ryo, 2026-12-01, option 3): `Model.TheoremB` was
amended to exactly the proposition `theoremB_strongest_true`
proves — lookup-level recover equality, the rebuild against
`committedStateFrom []`, `DurableStateOk` and `WellFormed`
retained as hypotheses (their implementation-side derivations
are Stage 6 obligations), and the no-wrap trace bound — so the
strongest true form IS Theorem B, established here under its
own name. -/
theorem theoremB : Model.TheoremB :=
  theoremB_strongest_true

end JomoDB.Proofs.RecoveryTheorem

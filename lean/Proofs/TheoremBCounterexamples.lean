/-
Round 7 (Stage 5) — falsifications of `Model.TheoremB` as
originally stated (Round 2 form), and of two related claims
the Stage 5 proof would have needed. (`Model.TheoremB` itself
was amended to the corrected form on 2026-12-01, Ryo's
option 3; `theoremB_false` below is stated against the
verbatim original form, `TheoremBOriginalForm`, so the
falsification stays machine-checked against the statement it
actually refutes.)

Everything here is a machine-checked counterexample over the
definitions of `Proofs/Model.lean` (and `SegConsistent` /
`applyAny` from `Proofs/RecoveryFacts.lean`). The witnesses are
short, fully concrete model executions; the point of each theorem
is that the corresponding statement is FALSE as stated, so any
Stage 5 proof must first restate it (the falsification protocol:
counterexample + strongest true restatement + Ryo's decision,
never a silent weakening).
-/
import Proofs.Model
import Proofs.RecoveryFacts

namespace JomoDB.Proofs.TheoremBCounterexamples

open JomoDB
open JomoDB.Proofs.Model
open JomoDB.Proofs.RecoveryFacts

/-- The key `a` used in the counterexamples below. -/
def keyA : Key := ⟨#[97]⟩

/-- The key `b` used in the counterexamples below. -/
def keyB : Key := ⟨#[98]⟩

/-- The decodable valid prefix of the empty WAL byte string is
the empty record list: `decodeLogRecord` on 0 bytes hits the
`size < logRecordMinSize` guard and errors immediately. -/
theorem decodeValidPrefix_empty :
    decodeValidPrefix ByteArray.empty = [] := by
  rfl

/-- The ORIGINAL (Round 2) form of `Model.TheoremB`, quoted
verbatim. On 2026-12-01 `Model.TheoremB` was amended to the
corrected form (Ryo, option 3 — see `Proofs/RecoveryTheorem.lean`'s
`theoremB`); this local copy keeps `theoremB_false` below
machine-checked against the statement it actually refutes. -/
def TheoremBOriginalForm : Prop :=
  ∀ (init : Content) (tr : List Label) (s : State),
    Execution (initialState init) tr s →
    let d := durableOf s
    let recs := decodeValidPrefix d.walBytes
    DurableStateOk init recs d.dbContent →
    recover d = committedStateFrom init recs ∧
    recoverRebuild d = committedStateFrom init recs

/-- F2 (headline): `Model.TheoremB` as originally stated
(the Round 2 form, `TheoremBOriginalForm` above) is FALSE.

The empty execution over the initial content
`[(⟨#[1]⟩, ⟨#[2]⟩)]` already satisfies every hypothesis:
the durable WAL is empty (so `recs = []`), the durable content
is the initial content, and `DurableStateOk` holds (clause 1 is
about the empty segment, clause 2 takes its left disjunct).
Theorem B's second conjunct then demands
`recoverRebuild d = committedStateFrom init [] = init`, but
`recoverRebuild` replays into EMPTY content by definition
(the D8(b) rebuild), so it yields `[]`, not `init`. The
rebuild conjunct confuses the rebuild's empty base with the
theorem's initial-content base. -/
theorem theoremB_false : ¬ TheoremBOriginalForm := by
  intro hThm
  let init : Content := [(⟨#[1]⟩, ⟨#[2]⟩)]
  have hOk : DurableStateOk init
      (decodeValidPrefix (durableOf (initialState init)).walBytes)
      (durableOf (initialState init)).dbContent := by
    refine ⟨?_, ?_⟩
    · intro k _hk
      rfl
    · intro k
      exact Or.inl rfl
  have h := hThm init [] (initialState init) Execution.nil hOk
  obtain ⟨_hrec, hreb⟩ := h
  have hreb' : recoverRebuild (durableOf (initialState init)) =
      [(⟨#[1]⟩, ⟨#[2]⟩)] := hreb
  have h1 : recoverRebuild (durableOf (initialState init)) = [] := rfl
  rw [h1] at hreb'
  exact (by decide : ([] : Content) ≠ [(⟨#[1]⟩, ⟨#[2]⟩)]) hreb'

-- ------------------------------------------------------------------
-- F1: the normal recovery path is order-sensitive in a way
-- `committedStateFrom` is not.
-- ------------------------------------------------------------------

/-- F1's initial content: `a ↦ 0`, `b ↦ 0`, in that order. -/
def f1Init : Content := [(keyA, ⟨#[0]⟩), (keyB, ⟨#[0]⟩)]

/-- F1, state after `.begin 1`. -/
def f1S1 : State :=
  setTx { initialState f1Init with nextTxId := 2 } 1 {}

/-- F1, transaction 1's info after its `.put 1 b ⟨#[5]⟩`. -/
def f1Info2 : TxInfo :=
  { noteLock ({} : TxInfo) keyB with
    writeSet := ({} : TxInfo).writeSet ++
      [{ key := keyB, before := contentLookup f1S1.content keyB }]
    lastLsn := (walByteLength f1S1.wal).toUInt64 }

/-- F1, state after `.put 1 b ⟨#[5]⟩` (the `Step.putOk` target). -/
def f1S2 : State :=
  setTx
    { f1S1 with
      locks := lockAcquire f1S1.locks 1 keyB .Exclusive
      wal := f1S1.wal ++ [updRecord 1 ({} : TxInfo) keyB
        (contentLookup f1S1.content keyB) (some ⟨#[5]⟩)]
      content := contentSet f1S1.content keyB ⟨#[5]⟩ }
    1 f1Info2

/-- F1, state after `.rollback 1`. -/
def f1S3 : State := abortState f1S2 1 f1Info2

/-- F1, state after `.flushDb`: the durable content is the
post-rollback content, while the durable WAL is still empty
(no step ever flushed it, and rollback does not). -/
def f1S4 : State := { f1S3 with durableContent := f1S3.content }

/-- F1's execution: begin, put, rollback, flushDb. -/
theorem f1_execution :
    Execution (initialState f1Init)
      [.begin 1, .put 1 keyB ⟨#[5]⟩, .rollback 1, .flushDb] f1S4 :=
  Execution.cons Step.begin
    (Execution.cons (Step.putOk rfl rfl rfl)
      (Execution.cons (Step.rollback rfl rfl)
        (Execution.cons Step.flushDb Execution.nil)))

/-- The two contents of F1 agree on every key's lookup: they
are the same finite map, in different list order. -/
theorem f1_lookup_eq (k : Key) :
    contentLookup [(keyB, ⟨#[0]⟩), (keyA, ⟨#[0]⟩)] k =
      contentLookup f1Init k := by
  by_cases hA : k = keyA <;> by_cases hB : k = keyB
  · exact absurd (hA.symm.trans hB) (by decide)
  · subst hA; rfl
  · subst hB; rfl
  · have hb : (keyB == k) = false :=
      beq_false_of_ne (fun h => hB h.symm)
    have ha : (keyA == k) = false :=
      beq_false_of_ne (fun h => hA h.symm)
    simp only [f1Init, contentLookup, List.find?_cons, hb, ha,
      List.find?_nil, Option.map_none]

/-- F1's durable state satisfies `DurableStateOk`: the durable
WAL is empty, and the durable content agrees with `init` on
every key (clause 2's left disjunct). -/
theorem f1_durableOk :
    DurableStateOk f1Init
      (decodeValidPrefix (durableOf f1S4).walBytes)
      (durableOf f1S4).dbContent := by
  refine ⟨?_, ?_⟩
  · intro k _hk
    exact f1_lookup_eq k
  · intro k
    exact Or.inl (f1_lookup_eq k)

/-- F1: even the NORMAL recovery path need not reach
`committedStateFrom init recs`, although `DurableStateOk`
holds. The execution writes `b := 5`, rolls back (the abort
undo re-sets `b` through `contentSet`, which moves `b` to the
HEAD of the content list), then flushes the DB — but never
flushes the WAL, so `recs = []` and
`committedStateFrom init [] = init = [(a, 0), (b, 0)]`.
Recovery over the empty WAL returns the durable content
unchanged, namely `[(b, 0), (a, 0)]`: the same finite map as
`init`, but a different LIST. `recover` and
`committedStateFrom` are compared as `Content` (list)
equality in Theorem B, and list order is not preserved by
the model's undo — so the first conjunct of Theorem B fails
here too, independently of F2's rebuild-base defect. -/
theorem recover_order_counterexample :
    ∃ (init : Content) (tr : List Label) (s : State),
      Execution (initialState init) tr s ∧
      DurableStateOk init (decodeValidPrefix (durableOf s).walBytes)
        (durableOf s).dbContent ∧
      recover (durableOf s) ≠
        committedStateFrom init (decodeValidPrefix (durableOf s).walBytes) := by
  refine ⟨f1Init, [.begin 1, .put 1 keyB ⟨#[5]⟩, .rollback 1, .flushDb],
    f1S4, f1_execution, f1_durableOk, ?_⟩
  have hRec : recover (durableOf f1S4) =
      [(keyB, ⟨#[0]⟩), (keyA, ⟨#[0]⟩)] := rfl
  have hComm : committedStateFrom f1Init
      (decodeValidPrefix (durableOf f1S4).walBytes) = f1Init := rfl
  rw [hRec, hComm]
  decide

-- ------------------------------------------------------------------
-- F3: `DurableStateOk` is not derivable from executions.
-- ------------------------------------------------------------------

/-- F3, state after `.begin 1` over the empty initial content. -/
def f3S1 : State :=
  setTx { initialState [] with nextTxId := 2 } 1 {}

/-- F3, transaction 1's info after its `.put 1 a ⟨#[2]⟩`. -/
def f3Info2 : TxInfo :=
  { noteLock ({} : TxInfo) keyA with
    writeSet := ({} : TxInfo).writeSet ++
      [{ key := keyA, before := contentLookup f3S1.content keyA }]
    lastLsn := (walByteLength f3S1.wal).toUInt64 }

/-- F3, state after `.put 1 a ⟨#[2]⟩` (the `Step.putOk` target). -/
def f3S2 : State :=
  setTx
    { f3S1 with
      locks := lockAcquire f3S1.locks 1 keyA .Exclusive
      wal := f3S1.wal ++ [updRecord 1 ({} : TxInfo) keyA
        (contentLookup f3S1.content keyA) (some ⟨#[2]⟩)]
      content := contentSet f3S1.content keyA ⟨#[2]⟩ }
    1 f3Info2

/-- F3, state after `.flushDb` — with NO `.flushWal` anywhere:
the durable content holds the uncommitted, unflushed write,
while the durable WAL is still empty. -/
def f3S3 : State := { f3S2 with durableContent := f3S2.content }

/-- F3's execution: begin, put, flushDb. -/
theorem f3_execution :
    Execution (initialState [])
      [.begin 1, .put 1 keyA ⟨#[2]⟩, .flushDb] f3S3 :=
  Execution.cons Step.begin
    (Execution.cons (Step.putOk rfl rfl rfl)
      (Execution.cons Step.flushDb Execution.nil))

/-- F3: `DurableStateOk` does NOT follow from being the durable
state of a model execution. Here the durable content is
`[(a, ⟨#[2]⟩)]` — a write that was logged only in the
in-memory WAL, never flushed, and never committed — while the
durable WAL is empty, so `recs = []`. Clause 2 of
`DurableStateOk` at key `a` then demands that the durable
value be either the initial value (`none`) or the after/before
image of an Update record in `recs` — there are no records at
all, and the value is `some ⟨#[2]⟩ ≠ none`. So the hypothesis
Theorem B quantifies over is an extra assumption about the
flush discipline (the WAL rule), not a consequence of the
model's step relation: the model's whole-content `flushDb`
step does not enforce it. -/
theorem durableStateOk_not_derivable :
    ∃ (init : Content) (tr : List Label) (s : State),
      Execution (initialState init) tr s ∧
      ¬ DurableStateOk init (decodeValidPrefix (durableOf s).walBytes)
        (durableOf s).dbContent := by
  refine ⟨[], [.begin 1, .put 1 keyA ⟨#[2]⟩, .flushDb], f3S3,
    f3_execution, ?_⟩
  intro hOk
  have h2 := hOk.2 keyA
  cases h2 with
  | inl h =>
    have h' : (some ⟨#[2]⟩ : Option Value) = none := h
    simp at h'
  | inr hex =>
    obtain ⟨r, hr, _hrest⟩ := hex
    have hr' : r ∈ ([] : List LogRecord) := hr
    simp at hr'

-- ------------------------------------------------------------------
-- F4: `SegConsistent` fails for a segment an execution produces.
-- ------------------------------------------------------------------

/-- F4's first Update record: transaction 1 writes `a := 1`
over the empty content, so its before-image is `none`. -/
def f4U1 : LogRecord :=
  updRecord 1 ({} : TxInfo) keyA none (some ⟨#[1]⟩)

/-- F4, state after `.begin 1` over the empty initial content. -/
def f4S1 : State :=
  setTx { initialState [] with nextTxId := 2 } 1 {}

/-- F4, transaction 1's info after its `.put 1 a ⟨#[1]⟩`. -/
def f4Info2 : TxInfo :=
  { noteLock ({} : TxInfo) keyA with
    writeSet := ({} : TxInfo).writeSet ++
      [{ key := keyA, before := contentLookup f4S1.content keyA }]
    lastLsn := (walByteLength f4S1.wal).toUInt64 }

/-- F4, state after `.put 1 a ⟨#[1]⟩` (the `Step.putOk` target). -/
def f4S2 : State :=
  setTx
    { f4S1 with
      locks := lockAcquire f4S1.locks 1 keyA .Exclusive
      wal := f4S1.wal ++ [updRecord 1 ({} : TxInfo) keyA
        (contentLookup f4S1.content keyA) (some ⟨#[1]⟩)]
      content := contentSet f4S1.content keyA ⟨#[1]⟩ }
    1 f4Info2

/-- F4, state after `.rollback 1`: the WAL is `[U1, A1]` (the
Abort record `abortState` appends) and the content is empty
again — the runtime abort has undone transaction 1's write. -/
def f4S3 : State := abortState f4S2 1 f4Info2

/-- F4, state after `.begin 2`. -/
def f4S4 : State :=
  setTx { f4S3 with nextTxId := f4S3.nextTxId + 1 } f4S3.nextTxId {}

/-- F4, transaction 2's info after its `.put 2 a ⟨#[2]⟩`. -/
def f4Info5 : TxInfo :=
  { noteLock ({} : TxInfo) keyA with
    writeSet := ({} : TxInfo).writeSet ++
      [{ key := keyA, before := contentLookup f4S4.content keyA }]
    lastLsn := (walByteLength f4S4.wal).toUInt64 }

/-- F4, state after `.put 2 a ⟨#[2]⟩` (the `Step.putOk` target):
its WAL is `[U1, A1, U2]`, where `U2`'s before-image is `none`
because the rollback restored the empty content. -/
def f4S5 : State :=
  setTx
    { f4S4 with
      locks := lockAcquire f4S4.locks 2 keyA .Exclusive
      wal := f4S4.wal ++ [updRecord 2 ({} : TxInfo) keyA
        (contentLookup f4S4.content keyA) (some ⟨#[2]⟩)]
      content := contentSet f4S4.content keyA ⟨#[2]⟩ }
    2 f4Info5

/-- F4's execution: begin, put, rollback, begin, put. -/
theorem f4_execution :
    Execution (initialState [])
      [.begin 1, .put 1 keyA ⟨#[1]⟩, .rollback 1, .begin 2,
        .put 2 keyA ⟨#[2]⟩] f4S5 :=
  Execution.cons Step.begin
    (Execution.cons (Step.putOk rfl rfl rfl)
      (Execution.cons (Step.rollback rfl rfl)
        (Execution.cons Step.begin
          (Execution.cons (Step.putOk rfl rfl rfl) Execution.nil))))

/-- F4: `SegConsistent` — the hypothesis Stage 2's first-before
theorem needs — is FALSE for the WAL segment this execution
actually produces, `s.wal = [U1, A1, U2]`. Note what does and
does not fail: the FIRST update's before-image (`none`) IS the
segment-start value of `a`, exactly as it should be. The
falsity is in `SegConsistent`'s per-record condition itself:
it evolves the segment state by `applyAny` over ALL records,
ignoring the runtime abort-undo — after stepping over `U1`
(and the Abort record `A1`, a no-op) its state still holds
`a ↦ ⟨#[1]⟩`, so it demands `U2.before = some ⟨#[1]⟩`. But
the real execution rolled transaction 1 back, restoring the
empty content, so transaction 2 correctly read
`U2.before = none`. The replacement used downstream is the
first-update-per-key form (only the first Update of each key
in the segment must carry the segment-start value), which
this segment satisfies. -/
theorem segConsistent_false_for_execution_segment :
    ∃ (init : Content) (tr : List Label) (s : State),
      Execution (initialState init) tr s ∧
      ¬ SegConsistent init s.wal := by
  refine ⟨[], [.begin 1, .put 1 keyA ⟨#[1]⟩, .rollback 1, .begin 2,
      .put 2 keyA ⟨#[2]⟩], f4S5, f4_execution, ?_⟩
  intro h
  have hwal : f4S5.wal =
      [f4U1,
       { type := .Abort, txId := 1, prevLsn := 0 },
       updRecord 2 ({} : TxInfo) keyA none (some ⟨#[2]⟩)] := rfl
  rw [hwal] at h
  have hU2 := h.2.2.1 rfl
  have h' : (none : Option Value) = some ⟨#[1]⟩ := hU2
  simp at h'

end JomoDB.Proofs.TheoremBCounterexamples

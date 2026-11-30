/-
Stage 5 — a pure (execution-free) counterexample to the LIST-level
reading of the `recover` conjunct of `Model.TheoremB`.

The witness is as small as possible: the initial content is empty
(`init = []`), one transaction writes two distinct keys and
commits, and the log ends with a Checkpoint record. The durable
content `c` holds the two committed entries with `a` stored
FIRST. Because the log ends with a checkpoint, the D18 replay
segment (`recs.drop (replayStart recs)`) is empty, so `recover`
performs no redo and no undo at all: it returns the durable
content exactly as stored, `[(a, v), (b, v)]`. But
`committedStateFrom [] recs` rebuilds the committed state by
folding the log in order — `contentSet` conses each new entry —
and returns `[(b, v), (a, v)]`, the same entries in the opposite
order. The two contents agree on every key's lookup, and the
durable content satisfies `DurableStateOk [] recs c`, yet they
are different LISTS.

This shows the list-equality failure is not an artifact of a
nonempty init or of abort-undo — even for the implementation's
own case (init = [], checkpoint-terminated log), recover's
result is the durable content in stored order, so ANY
list-level Theorem B is false and the lookup-level reading is
the strongest available for the recover conjunct.
-/
import Proofs.Model
import Proofs.RecoveryFacts
import Proofs.DecodePrefix

namespace JomoDB.Proofs.TheoremBCounterexamplesPure

open JomoDB
open JomoDB.Proofs
open JomoDB.Proofs.Model
open JomoDB.Proofs.RecoveryFacts
open JomoDB.Proofs.DecodePrefix

-- ------------------------------------------------------------------
-- The witness.
-- ------------------------------------------------------------------

/-- First key: the single byte `97` (`'a'`). -/
def a : Key := ⟨#[97]⟩

/-- Second key: the single byte `98` (`'b'`). -/
def b : Key := ⟨#[98]⟩

/-- The value both updates write: the single byte `1`. -/
def v : Value := ⟨#[1]⟩

/-- Transaction 1 inserts `a ↦ v`. -/
def Ua : LogRecord :=
  { type := .Update, txId := 1, prevLsn := 0, key := a,
    before := none, after := some v }

/-- Transaction 1 inserts `b ↦ v`. -/
def Ub : LogRecord :=
  { type := .Update, txId := 1, prevLsn := 0, key := b,
    before := none, after := some v }

/-- Transaction 1 commits. -/
def C1 : LogRecord := { type := .Commit, txId := 1 }

/-- A terminal Checkpoint record (as `DbInner.shutdown` appends). -/
def Ck : LogRecord := { type := .Checkpoint, txId := 0, checkpointLsn := 0 }

/-- The whole log: two committed updates, the commit, and a
checkpoint in last position. -/
def recs : List LogRecord := [Ua, Ub, C1, Ck]

/-- The durable content: both committed entries, `a` stored
FIRST (the opposite of the fold order `committedStateFrom`
produces). -/
def c : Content := [(a, v), (b, v)]

-- ------------------------------------------------------------------
-- Fact 1: the WAL bytes of `recs` decode back to `recs`.
-- ------------------------------------------------------------------

theorem wellFormed_Ua : WellFormed Ua := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro b hb; cases hb
  · intro b hb; injection hb with h; subst h; decide

theorem wellFormed_Ub : WellFormed Ub := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro b hb; cases hb
  · intro b hb; injection hb with h; subst h; decide

/-- Every record of the witness log is canonical (a fixed point
of `normalize` — each closes by `rfl`, since the records carry
no field the wire format would drop) and well-formed. -/
theorem canonical_wellFormed_recs :
    ∀ r ∈ recs, Canonical r ∧ WellFormed r := by
  intro r hr
  have hr' : r = Ua ∨ r = Ub ∨ r = C1 ∨ r = Ck := by
    have h : r ∈ [Ua, Ub, C1, Ck] := hr
    simpa using h
  rcases hr' with rfl | rfl | rfl | rfl
  · exact ⟨rfl, wellFormed_Ua⟩
  · exact ⟨rfl, wellFormed_Ub⟩
  · exact ⟨rfl, trivial⟩
  · exact ⟨rfl, trivial⟩

theorem decode_prefix_recs :
    decodeValidPrefix (walBytesOf recs) = recs :=
  decodeValidPrefix_walBytesOf_eq recs canonical_wellFormed_recs

-- ------------------------------------------------------------------
-- Fact 2: the D18 replay segment is empty — the checkpoint is
-- the last record (index 3), so the replay start is 4.
-- ------------------------------------------------------------------

theorem replayStart_recs : replayStart recs = 4 := by decide

-- ------------------------------------------------------------------
-- Fact 3: recovery returns the durable content untouched, in
-- its stored order (empty segment: no redo, no undo).
-- ------------------------------------------------------------------

theorem recover_witness : recover ⟨c, walBytesOf recs⟩ = c := by
  have h := recover_eq_undoSeg_redoSeg ⟨c, walBytesOf recs⟩
  dsimp only at h
  rw [decode_prefix_recs, replayStart_recs] at h
  rw [h]
  rfl

-- ------------------------------------------------------------------
-- Fact 4: the committed state rebuilt from the log is the same
-- entries in FOLD order — `b` first.
-- ------------------------------------------------------------------

theorem committedStateFrom_recs :
    committedStateFrom [] recs = [(b, v), (a, v)] := rfl

-- ------------------------------------------------------------------
-- Lookup-level agreement: `c` and the rebuilt committed state
-- hold the same value for every key. This is what makes
-- `DurableStateOk`'s first clause hold despite the list-level
-- difference.
-- ------------------------------------------------------------------

theorem lookup_c_eq (k : Key) :
    contentLookup c k = contentLookup [(b, v), (a, v)] k := by
  by_cases hka : k = a
  · subst hka; rfl
  · by_cases hkb : k = b
    · subst hkb; rfl
    · have hak : (a == k) = false := beq_false_of_ne (fun h => hka h.symm)
      have hbk : (b == k) = false := beq_false_of_ne (fun h => hkb h.symm)
      show contentLookup [(a, v), (b, v)] k =
        contentLookup [(b, v), (a, v)] k
      simp only [contentLookup, List.find?_cons, hak, hbk,
        List.find?_nil, Option.map_none]

-- ------------------------------------------------------------------
-- Fact 5, clause 2: every value in `c` is either the (empty)
-- initial value or the after-image of a logged Update.
-- ------------------------------------------------------------------

theorem durable_clause_two (k : Key) :
    contentLookup c k = contentLookup [] k ∨
      ∃ r ∈ recs, r.type = .Update ∧ r.key = k ∧
        (contentLookup c k = r.after ∨
         contentLookup c k = r.before) := by
  by_cases hka : k = a
  · subst hka
    exact Or.inr ⟨Ua, List.mem_cons_self, rfl, rfl, Or.inl rfl⟩
  · by_cases hkb : k = b
    · subst hkb
      exact Or.inr ⟨Ub, List.mem_cons_of_mem _ List.mem_cons_self,
        rfl, rfl, Or.inl rfl⟩
    · refine Or.inl ?_
      have hak : (a == k) = false := beq_false_of_ne (fun h => hka h.symm)
      have hbk : (b == k) = false := beq_false_of_ne (fun h => hkb h.symm)
      show contentLookup [(a, v), (b, v)] k = contentLookup [] k
      simp only [contentLookup, List.find?_cons, hak, hbk,
        List.find?_nil, Option.map_none]

-- ------------------------------------------------------------------
-- Fact 6: the two lists really are different.
-- ------------------------------------------------------------------

theorem c_ne_committed : c ≠ [(b, v), (a, v)] := by decide

-- ------------------------------------------------------------------
-- The counterexample.
-- ------------------------------------------------------------------

/-- Even with `init = []`, the `recover` conjunct of
`Model.TheoremB` fails at the LIST level: the durable content
`c` is a legitimate durable content for the checkpoint-
terminated log `recs` (`DurableStateOk [] recs c` — the segment
after the checkpoint is empty, and `c` agrees with the rebuilt
committed state on every lookup), yet `recover` returns `c` in
its stored order `[(a, v), (b, v)]` while `committedStateFrom`
rebuilds `[(b, v), (a, v)]`. -/
theorem recover_order_counterexample_init_nil :
    DurableStateOk [] recs c ∧
      recover ⟨c, walBytesOf recs⟩ ≠ committedStateFrom [] recs := by
  refine ⟨⟨?_, durable_clause_two⟩, ?_⟩
  · -- Clause 1 of `DurableStateOk`: the segment is empty, and
    -- in fact the lookups agree for every key outright.
    intro k _h
    rw [committedStateFrom_recs]
    exact lookup_c_eq k
  · intro hcontra
    rw [recover_witness, committedStateFrom_recs] at hcontra
    exact c_ne_committed hcontra

end JomoDB.Proofs.TheoremBCounterexamplesPure

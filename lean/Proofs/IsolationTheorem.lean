/-
Round 8 (Stage 6) — Theorem A assembly: the strongest true form
of `Model.TheoremA`, carried alongside the unchanged statement,
and the formal falsification of that statement.

`Model.TheoremA` AS STATED IS FALSE, for two independent
reasons:

(a) Duplicate-key initial content.  `TheoremA` quantifies over
    an arbitrary initial content `init : Content`, and `Content`
    is a bare entry list: nothing in the statement excludes the
    same key occurring twice with different values.  A scan over
    such a content returns BOTH entries, while `readExpected`
    (the first-match lookup of the committed-prefix fold)
    yields only the first, so the second scan entry is a dirty
    read by the statement's own definition.  This is formalized
    below as `theoremA_false`, reusing the machine-checked
    counterexample of `Proofs/IsolationReads.lean`
    (`cxDupInit`, `cxDup_execution_scan`,
    `no_dirty_reads_counterexample`).  The implementation never
    produces such an initial content: a created DB is empty and
    tree keys are unique, so `NodupKeys init` holds by
    construction for real executions.

(b) UInt64 transaction-id wrap.  `Step.begin` issues
    `s.nextTxId` with no side condition, so after `2^64 - 1`
    begins a transaction id is reused and the unbounded
    content-correspondence behind the read results fails.
    Because exhibiting it needs a trace of length at least
    `2^64`, it cannot be exhibited as a finite counterexample
    term; it is falsified at the content-correspondence level
    in `Proofs/IsolationContent.lean` (see that module's
    header), and it is the reason for the no-wrap antecedent
    `tr.length + 1 < 2^64` in `theoremA_strongest_true` below.
    The implementation allocates ids sequentially from 1, so
    the bound holds by construction for any physically
    realizable trace.

Ryo's decision (2026-12-01, OPTION 2): the statement of
`Model.TheoremA` is kept UNCHANGED; `theoremA_strongest_true`
is carried alongside as the project's Theorem A result, with
`PlatformMutexAtomicity` as the only non-derived hypothesis
beyond the two by-construction antecedents above (`NodupKeys
init` and the no-wrap trace bound).

There is no `sorry`, `admit`, `axiom` or `native_decide` in
this module.
-/
import Proofs.Model
import Proofs.IsolationReads

namespace JomoDB.Proofs.IsolationTheorem

open JomoDB
open JomoDB.Proofs
open JomoDB.Proofs.Model

/-- THEOREM A, strongest true form (Ryo, 2026-12-01, option 2;
the statement of `Model.TheoremA` itself is unchanged and is
false — see `theoremA_false` below and the module header).

Under the single platform assumption
(`PlatformMutexAtomicity`), every realizable trace whose
initial content has distinct keys (`NodupKeys init` — by
construction for real executions: a created DB is empty and
tree keys are unique) and whose length respects the UInt64
no-wrap bound (`tr.length + 1 < 2^64` — by construction for
any physically realizable trace, ids being allocated
sequentially from 1) satisfies the ANSI REPEATABLE READ
reading: no dirty reads and no non-repeatable reads, with
phantoms permitted.

Proof: the platform assumption turns the realizable trace
into a model execution, and the two component theorems of
`Proofs/IsolationReads.lean` (`no_dirty_reads_of_execution`,
`no_nonrepeatable_reads_of_execution`) close both halves
under exactly these antecedents. -/
theorem theoremA_strongest_true :
    ∀ (init : Model.Content) (Realizable : List Model.Label → Prop),
      Model.PlatformMutexAtomicity init Realizable →
      NodupKeys init →
      ∀ tr, Realizable tr →
        tr.length + 1 < 18446744073709551616 →
        Model.NoDirtyReads init tr ∧ Model.NoNonRepeatableReads tr := by
  intro init Realizable hAtomic hNodup tr hReal hLen
  obtain ⟨s, hExec⟩ := hAtomic tr hReal
  exact ⟨no_dirty_reads_of_execution hExec hLen hNodup,
    no_nonrepeatable_reads_of_execution hExec hLen hNodup⟩

/-- FALSIFICATION of `Model.TheoremA` as stated: the
duplicate-key initial content `cxDupInit` (one key, two
values) is a counterexample.  Take `Realizable` to be
exactly the model executions from `cxDupInit` — for this
predicate `PlatformMutexAtomicity` holds definitionally —
and apply the assumed Theorem A to the two-step execution
`begin 1`, then a full-range scan (`cxDup_execution_scan`).
The scan's second entry `(⟨#[1]⟩, ⟨#[9]⟩)` must then equal
`readExpected` at that point, which is the first-match
lookup `some ⟨#[5]⟩` — a contradiction, by exactly the
final steps of `no_dirty_reads_counterexample` in
`Proofs/IsolationReads.lean`. -/
theorem theoremA_false : ¬ Model.TheoremA := by
  intro h
  obtain ⟨sfin, hExec⟩ := cxDup_execution_scan
  have hAtomic : Model.PlatformMutexAtomicity cxDupInit
      (fun tr => ∃ s, Model.Execution (Model.initialState cxDupInit) tr s) :=
    fun tr htr => htr
  have hND := ((h cxDupInit _ hAtomic
    [.begin 1, .scan 1 ⟨#[]⟩ ⟨#[]⟩
      [(⟨#[1]⟩, ⟨#[5]⟩), (⟨#[1]⟩, ⟨#[9]⟩)]]
    ⟨sfin, hExec⟩).1).2 [.begin 1] 1 ⟨#[]⟩ ⟨#[]⟩
    [(⟨#[1]⟩, ⟨#[5]⟩), (⟨#[1]⟩, ⟨#[9]⟩)] [] ⟨#[1]⟩ ⟨#[9]⟩ rfl
    (by simp)
  have hexp : readExpected (specEval cxDupInit [.begin 1]) 1
      ⟨#[1]⟩ = some ⟨#[5]⟩ := rfl
  rw [hexp] at hND
  simp at hND

end JomoDB.Proofs.IsolationTheorem

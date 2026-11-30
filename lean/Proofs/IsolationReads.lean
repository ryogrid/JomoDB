/-
Stage 6 — read isolation over model executions: read stability,
no dirty reads, no non-repeatable reads
(TODO-PROOF.md, Stage 6, items 2–3).

OUTCOME OF THIS MODULE — READ FIRST.  Two of the three
deliverable statements, taken literally as assigned, are FALSE,
and the third is false for the same root cause as the second.
Per the falsification protocol this module does NOT weaken them
silently: it proves machine-checked negations of the literal
statements (`read_stability_counterexample`,
`no_dirty_reads_counterexample`,
`no_nonrepeatable_reads_counterexample`), identifies the
missing hypotheses exactly, and then proves the strongest true
forms found, under names that say what was added:

  * `read_stability` as assigned quantifies over an ARBITRARY
    starting state `s` with only `ConflictFree s.locks` and a
    holding of `tx` on `k`.  That does not exclude a second
    transaction `u ≠ tx` that is Active with `k` in its write
    set but holds NO lock on `k`; `u`'s rollback then undoes
    `k` and changes its value while `tx` still holds `k`, no
    label ends `tx`, and no label is `tx`'s own write of `k`.
    Such an `s` is unreachable from `initialState` — in a
    reachable state every Active transaction's write-set keys
    are held Exclusive by it — but the assigned statement does
    not say so.  The corrected form
    (`read_stability_of_writeSetHeld`) adds exactly that
    invariant (`WriteSetHeld`) as a hypothesis and proves it
    is preserved by every step (`step_writeSetHeld`), so the
    assembly can discharge it at `initialState` (vacuous) and
    carry it along any execution.

  * `no_dirty_reads_of_execution` as assigned quantifies over
    an ARBITRARY initial content `init`.  If `init` contains
    the same key twice with different values — impossible for
    a real tree content, but not excluded by the statement —
    a scan returns BOTH entries, while `readExpected` (a
    first-match lookup of the committed fold) yields only the
    first.  The second entry is then a scan observation the
    statement declares impossible
    (`no_dirty_reads_counterexample`, a two-step execution
    that also satisfies the length bound below, so the bound
    does not rescue the statement).  INDEPENDENTLY, the
    statement is false for a second reason, found by the
    parallel content worker and verified there: the coherence
    between model content and the `specEval` fold
    (`contentLookup_of_execution`) fails after the UInt64
    tx-id counter wraps — after ~2^64 `begin` steps an id is
    REUSED while its first incarnation is still active; the
    second incarnation's rollback undoes only its own write
    set, but the fold discards BOTH incarnations' pending
    writes for that id, so a later reader observes the
    surviving first-incarnation value where `readExpected`
    predicts the initial value.  Theorem A over this model
    therefore needs the same no-wrap bound Round 7 adopted
    for Theorem B (`tr.length + 1 < 2^64`); adopting it is
    Ryo's decision, and the assembly should take the bounded
    form as the strongest true form.  Accordingly the form
    proved here (`no_dirty_reads_of_execution`) carries BOTH
    missing hypotheses: the no-wrap bound `hLen` (which even
    the `get` half needs, via the bounded coherence
    `contentLookup_of_execution_of_length_lt`) and
    duplicate-freeness of `init`'s keys (needed only for the
    scan half; duplicate-freeness is shown preserved by every
    step — `step_nodupKeys` — hence along executions).

  * `no_nonrepeatable_reads_of_execution` as assigned is false
    by the same duplicate-key scan: one scan reads the second
    duplicate entry, a following `get` reads the first-match
    value, no intervening own write — the two reads disagree
    (`no_nonrepeatable_reads_counterexample`).  The corrected
    form proved here carries the same two hypotheses as the
    corrected no-dirty-reads (no-wrap bound + duplicate-free
    `init`); its proof runs through the corrected read
    stability over the intervening segment, with the reader's
    non-termination in that segment derived from its being
    Active at the second read via the phase/id lemmas of
    Section 4 (a phase never returns to Active except by a
    `begin` of the same id, and a `begin` of an id below the
    current counter is impossible).

ID-REUSE CHECK FOR DELIVERABLE 1 (requested with the interface
update).  The corrected `read_stability_of_writeSetHeld` is
NOT affected by tx-id wrap/reuse: its proof is by step
induction using only state-local facts (conflict-freedom and
`WriteSetHeld` preserved by every step, holder persistence,
and the single-step content analysis).  The abort-undo case
concerns `abortState s a info`, where `info` is the info the
CURRENT state records for `a` — under reuse that is the
current incarnation's info, whose write set is exactly what
`abortState` undoes and exactly what `WriteSetHeld` links to
`a`'s Exclusive holdings in the current state; a stale
incarnation's write set no longer exists in the state (its
`begin` overwrote the entry with an empty write set, and the
invariant's `begin` case is proved for exactly that
overwrite).  No step of the proof mentions `specEval`,
pending writes, or id freshness.

The positive results rest on the parallel content worker's
interface (`Proofs/IsolationContent.lean`:
`contentLookup_of_execution`, `contentLookup_effContent`,
`pending_single_writer`, `pending_holds_exclusive`,
`conflictFree_of_execution`), on Stage 3's lock theory
(`Proofs/LockManager.lean`), on Stage 4's hold-to-end and
point-of-acquisition facts (`Proofs/TxReadWrite.lean`,
`Proofs/TxScan.lean`, `Proofs/TxCoverage.lean`) and on the
content-lookup facts of `Proofs/RecoveryFacts.lean`.

There is no `sorry`, `admit`, `axiom` or `native_decide` in
this module.
-/
import Proofs.Model
import Proofs.LockManager
import Proofs.TxReadWrite
import Proofs.TxScan
import Proofs.TxCommit
import Proofs.TxCoverage
import Proofs.RecoveryFacts
import Proofs.IsolationContent

namespace JomoDB.Proofs

open JomoDB
open JomoDB.Proofs.Model

-- ------------------------------------------------------------------
-- Section 1: falsifications of the literal statements.
-- ------------------------------------------------------------------

/-- The starting state of the read-stability counterexample:
`tx = 1` holds `⟨#[1]⟩` Shared (the only lock in the table, so
the table is conflict-free), the content at `⟨#[1]⟩` is
`⟨#[5]⟩`, and transaction `2` is Active with `⟨#[1]⟩` in its
write set (before-image `⟨#[9]⟩`) while holding no lock at
all.  Nothing in the assigned statement's hypotheses excludes
this state. -/
noncomputable def cxReadStabState : State where
  content := [(⟨#[1]⟩, ⟨#[5]⟩)]
  locks := fun k' => if k' == ⟨#[1]⟩ then [(1, .Shared)] else []
  txs := fun id => if id == 2 then
    some { phase := .Active,
           writeSet := [{ key := ⟨#[1]⟩, before := some ⟨#[9]⟩ }] }
    else none
  wal := []
  nextTxId := 3
  durableContent := [(⟨#[1]⟩, ⟨#[5]⟩)]
  durableWal := []

/-- The abort of transaction `2` in `cxReadStabState` restores
its claimed before-image at `⟨#[1]⟩`. -/
theorem cxReadStab_lookup_after :
    contentLookup (abortState cxReadStabState 2
      { phase := .Active,
        writeSet := [{ key := ⟨#[1]⟩, before := some ⟨#[9]⟩ }] }).content
      ⟨#[1]⟩ = some ⟨#[9]⟩ := by
  have h := (abortState_facts cxReadStabState 2
    { phase := .Active,
      writeSet := [{ key := ⟨#[1]⟩, before := some ⟨#[9]⟩ }] }).2.1
  rw [h]
  rfl

/-- FALSIFICATION of deliverable 1 as assigned: `read_stability`
over an arbitrary starting state, with only conflict-freedom
and a holding as hypotheses, is false.  The one-step execution
`[.rollback 2]` in `cxReadStabState` satisfies every hypothesis
(transaction `1` holds the key, no label ends it, no label is
its own write of the key, the lock table is conflict-free) and
changes the key's value from `⟨#[5]⟩` to `⟨#[9]⟩`.  The missing
hypothesis is the write-set/lock linkage (`WriteSetHeld`
below): in this state transaction `2` has the key in its write
set without holding it Exclusive. -/
theorem read_stability_counterexample :
    ¬ ∀ (s s' : State) (tr : List Label) (tx : TxId) (k : Key),
      Execution s tr s' →
      (∃ m, (tx, m) ∈ holders s.locks k) →
      (∀ l ∈ tr, ¬ labelEndsTx tx l) →
      (∀ l ∈ tr, ¬ l.writesOwn tx k) →
      ConflictFree s.locks →
      contentLookup s'.content k = contentLookup s.content k := by
  intro h
  have hExec : Execution cxReadStabState [.rollback 2]
      (abortState cxReadStabState 2
        { phase := .Active,
          writeSet := [{ key := ⟨#[1]⟩, before := some ⟨#[9]⟩ }] }) :=
    Execution.cons (Step.rollback (by rfl) rfl) Execution.nil
  have hHold : ∃ m, (1, m) ∈ holders cxReadStabState.locks ⟨#[1]⟩ :=
    ⟨.Shared, by simp [cxReadStabState, holders]⟩
  have hCF : ConflictFree cxReadStabState.locks := by
    intro k' p hp q hq hne
    by_cases hk : (k' == ⟨#[1]⟩) = true
    · have hkk : holders cxReadStabState.locks k' =
          [(1, LockMode.Shared)] := by
        show ((if k' == ⟨#[1]⟩ then [(1, LockMode.Shared)] else []) :
            List (TxId × LockMode)) =
          [(1, LockMode.Shared)]
        rw [if_pos hk]
      rw [hkk] at hp hq
      simp at hp hq
      rw [hp, hq] at hne
      exact absurd rfl hne
    · have hf : (k' == ⟨#[1]⟩) = false := by
        cases e : (k' == ⟨#[1]⟩) with
        | false => rfl
        | true => exact absurd e hk
      have hkk : holders cxReadStabState.locks k' = [] := by
        show ((if k' == ⟨#[1]⟩ then [(1, LockMode.Shared)] else []) :
            List (TxId × LockMode)) = []
        rw [if_neg (by rw [hf]; simp)]
      rw [hkk] at hp
      simp at hp
  have heq := h cxReadStabState _ [.rollback 2] 1 ⟨#[1]⟩ hExec hHold
    (by intro l hl; simp at hl; rw [hl]; simp [labelEndsTx])
    (by intro l hl; simp at hl; rw [hl]; simp [Label.writesOwn])
    hCF
  rw [cxReadStab_lookup_after] at heq
  have hpre : contentLookup cxReadStabState.content ⟨#[1]⟩ =
      some ⟨#[5]⟩ := rfl
  rw [hpre] at heq
  simp at heq

/-- Initial content with one key twice: the seed of the
dirty-read and non-repeatable-read counterexamples.  A real
tree content never looks like this (a key occupies one cell),
but `Content` is a bare entry list and the assigned statements
quantify over all of it. -/
def cxDupInit : Content := [(⟨#[1]⟩, ⟨#[5]⟩), (⟨#[1]⟩, ⟨#[9]⟩)]

/-- A scan over `cxDupInit` returns both duplicate entries. -/
theorem cxDup_scanEntries :
    Model.scanEntries cxDupInit ⟨#[]⟩ ⟨#[]⟩ =
      [(⟨#[1]⟩, ⟨#[5]⟩), (⟨#[1]⟩, ⟨#[9]⟩)] := rfl

/-- The two-step execution `begin 1`, then a full-range scan,
over `cxDupInit`.  The witness state is the `scanOk`
post-state, written out. -/
theorem cxDup_execution_scan :
    ∃ s, Execution (initialState cxDupInit)
      [.begin 1, .scan 1 ⟨#[]⟩ ⟨#[]⟩
        [(⟨#[1]⟩, ⟨#[5]⟩), (⟨#[1]⟩, ⟨#[9]⟩)]] s := by
  refine ⟨setTx
    { (setTx { initialState cxDupInit with
          nextTxId := (initialState cxDupInit).nextTxId + 1 }
        1 ({} : TxInfo)) with
      locks := (([(⟨#[1]⟩, ⟨#[5]⟩), (⟨#[1]⟩, ⟨#[9]⟩)] :
          List (Key × Value)).foldl
        (fun ls e => lockAcquire ls 1 e.1 .Shared)
        (setTx { initialState cxDupInit with
            nextTxId := (initialState cxDupInit).nextTxId + 1 }
          1 ({} : TxInfo)).locks) }
    1
    (([(⟨#[1]⟩, ⟨#[5]⟩), (⟨#[1]⟩, ⟨#[9]⟩)] :
        List (Key × Value)).foldl
      (fun inf e => noteLock inf e.1) ({} : TxInfo)), ?_⟩
  apply Execution.cons Step.begin
  apply Execution.cons _ Execution.nil
  apply Step.scanOk (by rfl) rfl
  intro e _
  rfl

/-- FALSIFICATION of deliverable 2 as assigned:
`no_dirty_reads_of_execution` over an arbitrary initial
content is false.  In the execution above, the scan's second
entry `(⟨#[1]⟩, ⟨#[9]⟩)` is an observation, but
`readExpected` at that point is the first-match lookup of the
initial content, `some ⟨#[5]⟩`.  The missing hypothesis is
duplicate-freeness of the initial content's keys (the `get`
half of the statement needs no such hypothesis and is proved
below as `no_dirty_gets_of_execution`). -/
theorem no_dirty_reads_counterexample :
    ¬ ∀ (init : Content) (tr : List Label) (s : State),
      Execution (initialState init) tr s → NoDirtyReads init tr := by
  intro h
  obtain ⟨sfin, hExec⟩ := cxDup_execution_scan
  have hND := (h cxDupInit _ _ hExec).2 [.begin 1] 1 ⟨#[]⟩ ⟨#[]⟩
    [(⟨#[1]⟩, ⟨#[5]⟩), (⟨#[1]⟩, ⟨#[9]⟩)] [] ⟨#[1]⟩ ⟨#[9]⟩ rfl
    (by simp)
  have hexp : readExpected (specEval cxDupInit [.begin 1]) 1
      ⟨#[1]⟩ = some ⟨#[5]⟩ := rfl
  rw [hexp] at hND
  simp at hND

/-- The state after `begin 1` over `cxDupInit`, named for the
non-repeatable-read counterexample. -/
def cxDupBeginState : State :=
  setTx { initialState cxDupInit with
      nextTxId := (initialState cxDupInit).nextTxId + 1 }
    (initialState cxDupInit).nextTxId ({} : TxInfo)

/-- The scan-fold info of transaction `1` in the counterexample. -/
def cxDupScanInfo : TxInfo :=
  (Model.scanEntries cxDupBeginState.content ⟨#[]⟩ ⟨#[]⟩).foldl
    (fun inf e => noteLock inf e.1) ({} : TxInfo)

/-- The state after the full-range scan of the counterexample. -/
def cxDupScanState : State :=
  setTx
    { cxDupBeginState with
      locks := (Model.scanEntries cxDupBeginState.content ⟨#[]⟩
          ⟨#[]⟩).foldl
        (fun ls e => lockAcquire ls 1 e.1 .Shared)
        cxDupBeginState.locks }
    1 cxDupScanInfo

/-- Transaction `1`'s info after the scan is Active (a fold of
`noteLock` over the empty info). -/
theorem cxDupScanInfo_phase : cxDupScanInfo.phase = .Active := by
  have h : ∀ (es : List (Key × Value)) (info : TxInfo),
      (es.foldl (fun inf e => noteLock inf e.1) info).phase =
        info.phase := by
    intro es
    induction es with
    | nil => intro info; rfl
    | cons e es ih =>
      intro info
      simp only [List.foldl_cons]
      rw [ih]
      exact noteLock_phase info e.1
  have h2 := h (Model.scanEntries cxDupBeginState.content ⟨#[]⟩
    ⟨#[]⟩) ({} : TxInfo)
  exact h2

/-- After the scan, transaction `1` can still acquire `⟨#[1]⟩`
Shared: it holds it Shared itself, and nobody else holds it. -/
theorem cxDupScan_canAcquire :
    canAcquire cxDupScanState.locks 1 ⟨#[1]⟩ .Shared = true := by
  decide

/-- The three-step execution `begin 1`, full-range scan,
`get ⟨#[1]⟩` over `cxDupInit`: the scan observes the second
duplicate entry, the get observes the first-match value. -/
theorem cxDup_execution_scan_get :
    ∃ s, Execution (initialState cxDupInit)
      [.begin 1,
       .scan 1 ⟨#[]⟩ ⟨#[]⟩ [(⟨#[1]⟩, ⟨#[5]⟩), (⟨#[1]⟩, ⟨#[9]⟩)],
       .get 1 ⟨#[1]⟩ (some ⟨#[5]⟩)] s := by
  refine ⟨setTx
    { cxDupScanState with
      locks := lockAcquire cxDupScanState.locks 1 ⟨#[1]⟩ .Shared }
    1 (noteLock cxDupScanInfo ⟨#[1]⟩), ?_⟩
  apply Execution.cons Step.begin
  refine Execution.cons (s' := cxDupScanState) ?_
    (Execution.cons
      (s' := setTx
        { cxDupScanState with
          locks := lockAcquire cxDupScanState.locks 1 ⟨#[1]⟩
            .Shared }
        1 (noteLock cxDupScanInfo ⟨#[1]⟩)) ?_ Execution.nil)
  · exact Step.scanOk (by rfl) rfl (fun e _ => rfl)
  · exact Step.getOk (by rfl) cxDupScanInfo_phase
      cxDupScan_canAcquire

/-- FALSIFICATION of deliverable 3 as assigned:
`no_nonrepeatable_reads_of_execution` over an arbitrary
initial content is false.  In the execution above, transaction
`1` reads `⟨#[1]⟩` first by scan (yielding the second duplicate
entry `⟨#[9]⟩`) and then by `get` (yielding the first-match
value `⟨#[5]⟩`), with no intervening label at all — in
particular no intervening write of its own.  Same root cause
and same missing hypothesis as `no_dirty_reads_counterexample`:
duplicate-freeness of the initial content's keys. -/
theorem no_nonrepeatable_reads_counterexample :
    ¬ ∀ (init : Content) (tr : List Label) (s : State),
      Execution (initialState init) tr s →
      NoNonRepeatableReads tr := by
  intro h
  obtain ⟨sfin, hExec⟩ := cxDup_execution_scan_get
  have hNRR := h cxDupInit _ _ hExec [.begin 1]
    (.scan 1 ⟨#[]⟩ ⟨#[]⟩ [(⟨#[1]⟩, ⟨#[5]⟩), (⟨#[1]⟩, ⟨#[9]⟩)])
    [] (.get 1 ⟨#[1]⟩ (some ⟨#[5]⟩)) [] 1 ⟨#[1]⟩ ⟨#[9]⟩ ⟨#[5]⟩
    rfl ⟨rfl, by simp⟩ ⟨rfl, rfl, rfl⟩
    (by intro l hl; simp at hl)
  exact absurd hNRR (by decide)

-- ------------------------------------------------------------------
-- Section 2: read stability, corrected form.
--
-- The missing hypothesis of deliverable 1 is the linkage
-- between write sets and locks in a reachable state: an Active
-- transaction's write-set keys are held Exclusive by it.  The
-- counterexample state violates exactly this.  This section
-- defines the invariant, proves every step preserves it (so it
-- holds in every state reachable from `initialState`, where it
-- is vacuous), proves conflict-freedom is preserved by every
-- step, and proves read stability under the invariant.
-- ------------------------------------------------------------------

/-- The write-set/lock linkage invariant: every key in an
Active transaction's write set is held Exclusive by that
transaction.  True at `initialState` (no transactions), and
preserved by every step (`step_writeSetHeld` below). -/
def WriteSetHeld (s : State) : Prop :=
  ∀ u info, s.txs u = some info → info.phase = .Active →
    ∀ e ∈ info.writeSet, (u, .Exclusive) ∈ holders s.locks e.key

/-- An Exclusive holding survives any single granted acquire,
by anyone, on any key, with its mode unchanged (an Exclusive
entry is never downgraded and never removed by `lockAcquire`;
the mode relation of `lockAcquire_holder` collapses to
equality at Exclusive). -/
theorem exclusive_holder_lockAcquire {locks : LockTable}
    {u a : TxId} {kk k' : Key} {mode : LockMode}
    (h : (u, .Exclusive) ∈ holders locks kk) :
    (u, .Exclusive) ∈ holders (lockAcquire locks a k' mode) kk := by
  obtain ⟨m', hm', hmode⟩ := lockAcquire_holder h
  rcases hmode with rfl | ⟨hS, -⟩
  · exact hm'
  · simp at hS

/-- An Exclusive holding survives a scan's fold of Shared
acquires, with its mode unchanged. -/
theorem exclusive_holder_foldl_scan {es : List (Key × Value)}
    {locks : LockTable} {u a : TxId} {kk : Key}
    (h : (u, .Exclusive) ∈ holders locks kk) :
    (u, .Exclusive) ∈ holders
      (es.foldl (fun ls e => lockAcquire ls a e.1 .Shared) locks)
      kk := by
  obtain ⟨m', hm', hmode⟩ := lockAcquire_foldl_holder h
  rcases hmode with rfl | ⟨hS, -⟩
  · exact hm'
  · simp at hS

/-- A fold of `noteLock` preserves the phase. -/
theorem foldl_noteLock_phase_reads (es : List (Key × Value))
    (info : TxInfo) :
    (es.foldl (fun inf e => noteLock inf e.1) info).phase =
      info.phase := by
  induction es generalizing info with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih]
    exact noteLock_phase info e.1

/-- A fold of `noteLock` preserves the write set. -/
theorem foldl_noteLock_writeSet' (es : List (Key × Value))
    (info : TxInfo) :
    (es.foldl (fun inf e => noteLock inf e.1) info).writeSet =
      info.writeSet := by
  induction es generalizing info with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih]
    exact noteLock_writeSet info e.1

/-- `commitState` at another transaction: the recorded info is
the pre-state's. -/
theorem commitState_txs_other {s : State} {a u : TxId}
    {info : TxInfo} (hne : u ≠ a) :
    (commitState s a info).txs u = s.txs u := by
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [commitState, setTx, appendFor, he] <;>
    intro h <;> exact absurd h hne

/-- `abortState` at another transaction: the recorded info is
the pre-state's. -/
theorem abortState_txs_other {s : State} {a u : TxId}
    {info : TxInfo} (hne : u ≠ a) :
    (abortState s a info).txs u = s.txs u := by
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [abortState, setTx, appendFor, he] <;>
    intro h <;> exact absurd h hne

/-- The committing transaction's own phase after `commitState`
is Committed (from `commitState_facts`). -/
theorem commitState_phase_self (s : State) (a : TxId)
    (info : TxInfo) (info' : TxInfo)
    (h : (commitState s a info).txs a = some info') :
    info'.phase = .Committed := by
  have hf := (commitState_facts s a info).2.2.2.1
  rw [h] at hf
  simp at hf
  exact hf

/-- The aborting transaction's own phase after `abortState`
is Aborted (from `abortState_facts`). -/
theorem abortState_phase_self (s : State) (a : TxId)
    (info : TxInfo) (info' : TxInfo)
    (h : (abortState s a info).txs a = some info') :
    info'.phase = .Aborted := by
  have hf := (abortState_facts s a info).2.2.2.1
  rw [h] at hf
  simp at hf
  exact hf

/-- `setTx` at the updated transaction. -/
theorem setTx_txs_self_reads (X : State) (a : TxId) (ia : TxInfo) :
    (setTx X a ia).txs a = some ia := by simp [setTx]

/-- `setTx` at another transaction whose recorded info is the
underlying state's. -/
theorem setTx_txs_other {X s : State} {a u : TxId} {ia : TxInfo}
    (hne : u ≠ a) (hX : X.txs = s.txs) :
    (setTx X a ia).txs u = s.txs u := by
  show (if u == a then some ia else X.txs u) = s.txs u
  rw [if_neg (by simp [beq_false_of_ne hne]), hX]

/-- The linkage invariant after an abort of `a`: vacuous for
`a` itself (its phase is Aborted), and for everyone else the
abort only releases `a`'s locks. -/
theorem writeSetHeld_abortState {s : State} {a : TxId}
    {infoa : TxInfo} (hWS : WriteSetHeld s) :
    WriteSetHeld (abortState s a infoa) := by
  intro u info' hTx' hPh e he
  by_cases hu : u = a
  · subst u
    have hph := abortState_phase_self s a infoa info' hTx'
    rw [hPh] at hph
    simp at hph
  · have hTxu : s.txs u = some info' := by
      rw [← abortState_txs_other hu]
      exact hTx'
    have hmem := hWS u info' hTxu hPh e he
    rw [abortState_locks]
    exact (lockReleaseAll_other (Ne.symm hu)).mpr hmem

/-- The linkage invariant after a commit of `a`: as for abort. -/
theorem writeSetHeld_commitState {s : State} {a : TxId}
    {infoa : TxInfo} (hWS : WriteSetHeld s) :
    WriteSetHeld (commitState s a infoa) := by
  intro u info' hTx' hPh e he
  by_cases hu : u = a
  · subst u
    have hph := commitState_phase_self s a infoa info' hTx'
    rw [hPh] at hph
    simp at hph
  · have hTxu : s.txs u = some info' := by
      rw [← commitState_txs_other hu]
      exact hTx'
    have hmem := hWS u info' hTxu hPh e he
    rw [commitState_locks]
    exact (lockReleaseAll_other (Ne.symm hu)).mpr hmem

/-- Every step preserves the write-set/lock linkage.  The
content of the proof, case by case: an ending step removes
its actor from the Active set (so the invariant is vacuous
for it) and releases only its actor's locks; an acquiring
step never removes an Exclusive holding; a writing step's new
write-set entry is exactly the key it just took Exclusive. -/
theorem step_writeSetHeld {s s' : State} {l : Label}
    (hStep : Step s l s') (hWS : WriteSetHeld s) :
    WriteSetHeld s' := by
  cases hStep with
  | begin =>
    intro u info' hTx' hPhase e he
    by_cases hu : u = s.nextTxId
    · subst u
      have hinfo : info' = {} :=
        Option.some.inj (hTx'.symm.trans (setTx_txs_self_reads _ _ _))
      rw [hinfo] at he
      simp at he
    · have hTxu : s.txs u = some info' := by
        have h2 : (setTx { s with nextTxId := s.nextTxId + 1 }
            s.nextTxId {}).txs u = s.txs u :=
          setTx_txs_other hu rfl
        rw [← h2]
        exact hTx'
      exact hWS u info' hTxu hPhase e he
  | getOk hTx hPhase _ =>
    rename_i a infoa k hLock
    intro u info' hTx' hPh e he
    by_cases hu : u = a
    · subst u
      have hinfo : info' = noteLock infoa k :=
        Option.some.inj (hTx'.symm.trans (setTx_txs_self_reads _ _ _))
      rw [hinfo, noteLock_writeSet] at he
      have hPh' : infoa.phase = .Active := by
        rw [← hPh, hinfo]; exact (noteLock_phase _ _).symm
      exact exclusive_holder_lockAcquire (hWS a infoa hTx hPh' e he)
    · have hTxu : s.txs u = some info' := by
        have h2 : (setTx { s with
            locks := lockAcquire s.locks a k .Shared }
            a (noteLock infoa k)).txs u = s.txs u :=
          setTx_txs_other hu rfl
        rw [← h2]
        exact hTx'
      exact exclusive_holder_lockAcquire (hWS u info' hTxu hPh e he)
  | getDenied _ _ _ =>
    exact writeSetHeld_abortState hWS
  | putOk hTx hPhase _ =>
    rename_i a infoa k v hLock
    intro u info' hTx' hPh e he
    by_cases hu : u = a
    · subst u
      have hinfo : info' =
          { noteLock infoa k with
            writeSet := infoa.writeSet ++
              [{ key := k, before := contentLookup s.content k }]
            lastLsn := (walByteLength s.wal).toUInt64 } :=
        Option.some.inj (hTx'.symm.trans (setTx_txs_self_reads _ _ _))
      rw [hinfo] at he
      rw [List.mem_append] at he
      rcases he with he | he
      · exact exclusive_holder_lockAcquire
          (hWS a infoa hTx hPhase e he)
      · rw [List.mem_singleton] at he
        have hkey : e.key = k :=
          congrArg (fun w : TxState.WriteEntry => w.key) he
        rw [hkey]
        exact lockAcquire_self_exclusive _ _ _
    · have hTxu : s.txs u = some info' := by
        have h2 : (setTx
            { s with
              locks := lockAcquire s.locks a k .Exclusive
              wal := s.wal ++ [updRecord a infoa k
                (contentLookup s.content k) (some v)]
              content := contentSet s.content k v }
            a
            { noteLock infoa k with
              writeSet := infoa.writeSet ++
                [{ key := k, before := contentLookup s.content k }]
              lastLsn := (walByteLength s.wal).toUInt64 }).txs u =
            s.txs u :=
          setTx_txs_other hu rfl
        rw [← h2]
        exact hTx'
      exact exclusive_holder_lockAcquire (hWS u info' hTxu hPh e he)
  | putDenied _ _ _ =>
    exact writeSetHeld_abortState hWS
  | deleteOk hTx hPhase _ _ =>
    rename_i a infoa k hLock hPresent
    intro u info' hTx' hPh e he
    by_cases hu : u = a
    · subst u
      have hinfo : info' =
          { noteLock infoa k with
            writeSet := infoa.writeSet ++
              [{ key := k, before := contentLookup s.content k }]
            lastLsn := (walByteLength s.wal).toUInt64 } :=
        Option.some.inj (hTx'.symm.trans (setTx_txs_self_reads _ _ _))
      rw [hinfo] at he
      rw [List.mem_append] at he
      rcases he with he | he
      · exact exclusive_holder_lockAcquire
          (hWS a infoa hTx hPhase e he)
      · rw [List.mem_singleton] at he
        have hkey : e.key = k :=
          congrArg (fun w : TxState.WriteEntry => w.key) he
        rw [hkey]
        exact lockAcquire_self_exclusive _ _ _
    · have hTxu : s.txs u = some info' := by
        have h2 : (setTx
            { s with
              locks := lockAcquire s.locks a k .Exclusive
              wal := s.wal ++ [updRecord a infoa k
                (contentLookup s.content k) none]
              content := contentErase s.content k }
            a
            { noteLock infoa k with
              writeSet := infoa.writeSet ++
                [{ key := k, before := contentLookup s.content k }]
              lastLsn := (walByteLength s.wal).toUInt64 }).txs u =
            s.txs u :=
          setTx_txs_other hu rfl
        rw [← h2]
        exact hTx'
      exact exclusive_holder_lockAcquire (hWS u info' hTxu hPh e he)
  | deleteMissing hTx hPhase _ _ =>
    rename_i a infoa k hLock hAbsent
    intro u info' hTx' hPh e he
    by_cases hu : u = a
    · subst u
      have hinfo : info' = noteLock infoa k :=
        Option.some.inj (hTx'.symm.trans (setTx_txs_self_reads _ _ _))
      rw [hinfo, noteLock_writeSet] at he
      have hPh' : infoa.phase = .Active := by
        rw [← hPh, hinfo]; exact (noteLock_phase _ _).symm
      exact exclusive_holder_lockAcquire (hWS a infoa hTx hPh' e he)
    · have hTxu : s.txs u = some info' := by
        have h2 : (setTx { s with
            locks := lockAcquire s.locks a k .Exclusive }
            a (noteLock infoa k)).txs u = s.txs u :=
          setTx_txs_other hu rfl
        rw [← h2]
        exact hTx'
      exact exclusive_holder_lockAcquire (hWS u info' hTxu hPh e he)
  | deleteDenied _ _ _ =>
    exact writeSetHeld_abortState hWS
  | scanOk hTx hPhase _ =>
    rename_i a infoa st en hLock
    intro u info' hTx' hPh e he
    by_cases hu : u = a
    · subst u
      have hinfo : info' =
          (Model.scanEntries s.content st en).foldl
            (fun inf en' => noteLock inf en'.1) infoa :=
        Option.some.inj (hTx'.symm.trans (setTx_txs_self_reads _ _ _))
      rw [hinfo, foldl_noteLock_writeSet'] at he
      have hPh' : infoa.phase = .Active := by
        rw [← hPh, hinfo]; exact (foldl_noteLock_phase_reads _ _).symm
      exact exclusive_holder_foldl_scan (hWS a infoa hTx hPh' e he)
    · have hTxu : s.txs u = some info' := by
        have h2 : (setTx
            { s with
              locks := (Model.scanEntries s.content st en).foldl
                (fun ls en' => lockAcquire ls a en'.1 .Shared)
                s.locks }
            a
            ((Model.scanEntries s.content st en).foldl
              (fun inf en' => noteLock inf en'.1) infoa)).txs u =
            s.txs u :=
          setTx_txs_other hu rfl
        rw [← h2]
        exact hTx'
      exact exclusive_holder_foldl_scan (hWS u info' hTxu hPh e he)
  | scanDenied _ _ _ =>
    exact writeSetHeld_abortState hWS
  | commit _ _ =>
    exact writeSetHeld_commitState hWS
  | rollback _ _ =>
    exact writeSetHeld_abortState hWS
  | forceAbort _ _ =>
    exact writeSetHeld_abortState hWS
  | flushDb =>
    intro u info' hTx' hPh e he
    exact hWS u info' hTx' hPh e he
  | flushWal =>
    intro u info' hTx' hPh e he
    exact hWS u info' hTx' hPh e he
  | checkpoint _ _ =>
    intro u info' hTx' hPh e he
    exact hWS u info' hTx' hPh e he

/-- A Shared `canAcquire` for `tx` on `k` survives `tx`'s own
Shared acquire on any key: at the acquired key the holder list
is updated in place (Shared update is the identity on entries)
or appended with `tx`'s own compatible entry; at other keys it
is unchanged. -/
theorem canAcquire_shared_step_reads {locks : LockTable} {tx : TxId}
    {k k' : Key} (h : canAcquire locks tx k .Shared = true) :
    canAcquire (lockAcquire locks tx k' .Shared) tx k .Shared =
      true := by
  rw [canAcquire_eq_all_compat] at h ⊢
  apply List.all_eq_true.mpr
  intro p hp
  by_cases hkk : k = k'
  · subst hkk
    rw [lockAcquire_holders_self] at hp
    unfold listAcquire at hp
    by_cases hself :
        (holders locks k).any (fun q => q.1 == tx) = true
    · rw [if_pos hself] at hp
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      rw [updEntry_shared]
      exact List.all_eq_true.mp h p₀ hp₀
    · rw [if_neg hself] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact List.all_eq_true.mp h p hp
      · rw [List.mem_singleton] at hp
        rw [hp]
        simp [compatEntry]
  · have hkf : (k == k') = false := beq_false_of_ne hkk
    rw [lockAcquire_holders_other hkf] at hp
    exact List.all_eq_true.mp h p hp

/-- Conflict-freedom survives a scan's fold of Shared acquires,
given that every folded key was acquirable in the pre-state
(the `scanOk` hypothesis): each acquire is gated by a
`canAcquire` that the previous acquires preserve
(`canAcquire_shared_step_reads`). -/
theorem conflictFree_foldl_scanAcquire_reads {tx : TxId} :
    ∀ (es : List (Key × Value)) (locks : LockTable),
      (∀ e ∈ es, canAcquire locks tx e.1 .Shared = true) →
      ConflictFree locks →
      ConflictFree
        (es.foldl (fun ls e => lockAcquire ls tx e.1 .Shared)
          locks) := by
  intro es
  induction es with
  | nil => intro locks _ hCF; exact hCF
  | cons e es ih =>
    intro locks hcan hCF
    simp only [List.foldl_cons]
    apply ih
    · intro e' he'
      exact canAcquire_shared_step_reads
        (hcan e' (List.mem_cons_of_mem e he'))
    · exact conflictFree_lockAcquire
        (hcan e List.mem_cons_self) hCF

/-- Conflict-freedom is preserved by every step. -/
theorem step_conflictFree_reads {s s' : State} {l : Label}
    (hStep : Step s l s') (hCF : ConflictFree s.locks) :
    ConflictFree s'.locks := by
  cases hStep with
  | begin => exact hCF
  | getOk _ _ hLock => exact conflictFree_lockAcquire hLock hCF
  | getDenied _ _ _ =>
    intro k p hp q hq hne
    rw [abortState_locks] at hp hq
    exact (conflictFree_lockReleaseAll hCF) k p hp q hq hne
  | putOk _ _ hLock => exact conflictFree_lockAcquire hLock hCF
  | putDenied _ _ _ =>
    intro k p hp q hq hne
    rw [abortState_locks] at hp hq
    exact (conflictFree_lockReleaseAll hCF) k p hp q hq hne
  | deleteOk _ _ hLock _ =>
    exact conflictFree_lockAcquire hLock hCF
  | deleteMissing _ _ hLock _ =>
    exact conflictFree_lockAcquire hLock hCF
  | deleteDenied _ _ _ =>
    intro k p hp q hq hne
    rw [abortState_locks] at hp hq
    exact (conflictFree_lockReleaseAll hCF) k p hp q hq hne
  | scanOk _ _ hLock =>
    exact conflictFree_foldl_scanAcquire_reads _ _ hLock hCF
  | scanDenied _ _ _ =>
    intro k p hp q hq hne
    rw [abortState_locks] at hp hq
    exact (conflictFree_lockReleaseAll hCF) k p hp q hq hne
  | commit _ _ =>
    intro k p hp q hq hne
    rw [commitState_locks] at hp hq
    exact (conflictFree_lockReleaseAll hCF) k p hp q hq hne
  | rollback _ _ =>
    intro k p hp q hq hne
    rw [abortState_locks] at hp hq
    exact (conflictFree_lockReleaseAll hCF) k p hp q hq hne
  | forceAbort _ _ =>
    intro k p hp q hq hne
    rw [abortState_locks] at hp hq
    exact (conflictFree_lockReleaseAll hCF) k p hp q hq hne
  | flushDb => exact hCF
  | flushWal => exact hCF
  | checkpoint _ _ => exact hCF

/-- An undo fold over write entries that never touch `k`
leaves `k`'s lookup unchanged (each `contentApplyImage` at a
different key preserves it, `RecoveryFacts`). -/
theorem lookup_foldl_applyImage_of_ne {k : Key} :
    ∀ (l : List TxState.WriteEntry) (c : Content),
      (∀ e ∈ l, e.key ≠ k) →
      contentLookup
          (l.foldl (fun c e => contentApplyImage c e.key e.before)
            c) k =
        contentLookup c k := by
  intro l
  induction l with
  | nil => intro c _; rfl
  | cons e l ih =>
    intro c h
    simp only [List.foldl_cons]
    rw [ih _ (fun e' he' => h e' (List.mem_cons_of_mem e he'))]
    exact RecoveryFacts.lookup_applyImage_of_ne c e.key k e.before
      (Ne.symm (h e List.mem_cons_self))

/-- The abort of `a ≠ tx` does not change the lookup at a key
`tx` holds: every write-set entry of `a` concerns a key other
than `k` — an entry for `k` would make `a` an Exclusive holder
of `k` (by `WriteSetHeld`), contradicting conflict-freedom
against `tx`'s holding. -/
theorem contentLookup_abortState_of_ne {s : State} {a tx : TxId}
    {infoa : TxInfo} {k : Key} {m : LockMode}
    (hTx : s.txs a = some infoa) (hPhase : infoa.phase = .Active)
    (ha : a ≠ tx) (hm : (tx, m) ∈ holders s.locks k)
    (hCF : ConflictFree s.locks) (hWS : WriteSetHeld s) :
    contentLookup (abortState s a infoa).content k =
      contentLookup s.content k := by
  have hcontent := (abortState_facts s a infoa).2.1
  rw [hcontent]
  apply lookup_foldl_applyImage_of_ne
  intro e he
  rw [List.mem_reverse] at he
  intro hkey
  have hX : (a, .Exclusive) ∈ holders s.locks k := by
    have h1 := hWS a infoa hTx hPhase e he
    rwa [hkey] at h1
  have hboth := hCF k (tx, m) hm (a, .Exclusive) hX (Ne.symm ha)
  have h2 : (a, LockMode.Exclusive).2 = LockMode.Shared := hboth.2
  simp at h2

/-- One step that does not end `tx` and is not `tx`'s own write
of `k` does not change `k`'s value, provided `tx` holds `k`,
the pre-state is conflict-free, and the write-set/lock linkage
holds.  Content changes only via `putOk`/`deleteOk` (by a
transaction holding the key Exclusive — conflict-freedom plus
`tx`'s holding force that transaction to be `tx` itself,
excluded) and via abort undo (excluded by
`contentLookup_abortState_of_ne`, or the aborting transaction
is `tx`, excluded as an ending label). -/
theorem step_contentLookup_stable {s s' : State} {l : Label}
    {tx : TxId} {k : Key}
    (hStep : Step s l s')
    (hHold : ∃ m, (tx, m) ∈ holders s.locks k)
    (hNoEnd : ¬ labelEndsTx tx l)
    (hNoOwn : ¬ l.writesOwn tx k)
    (hCF : ConflictFree s.locks) (hWS : WriteSetHeld s) :
    contentLookup s'.content k = contentLookup s.content k := by
  obtain ⟨m, hm⟩ := hHold
  cases hStep with
  | begin => rfl
  | getOk _ _ _ => rfl
  | getDenied hTx hPhase _ =>
    rename_i a infoa kk hLock
    by_cases ha : a = tx
    · rw [ha] at hNoEnd
      exact absurd rfl hNoEnd
    · exact contentLookup_abortState_of_ne hTx hPhase ha hm hCF hWS
  | putOk hTx hPhase hLock =>
    rename_i a infoa kk v
    show contentLookup (contentSet s.content kk v) k =
      contentLookup s.content k
    by_cases hkk : k = kk
    · subst kk
      by_cases ha : a = tx
      · rw [ha] at hNoOwn
        exact absurd ⟨rfl, rfl⟩ hNoOwn
      · have hcomp := compat_of_canAcquire hLock hm
        have hboth := compat_other hcomp (Ne.symm ha)
        exact absurd hboth.1 (by decide)
    · exact RecoveryFacts.lookup_set_of_ne s.content kk k v hkk
  | putDenied hTx hPhase _ =>
    rename_i a infoa kk hLock
    by_cases ha : a = tx
    · rw [ha] at hNoEnd
      exact absurd rfl hNoEnd
    · exact contentLookup_abortState_of_ne hTx hPhase ha hm hCF hWS
  | deleteOk hTx hPhase hLock _ =>
    rename_i a infoa kk hPresent
    show contentLookup (contentErase s.content kk) k =
      contentLookup s.content k
    by_cases hkk : k = kk
    · subst kk
      by_cases ha : a = tx
      · rw [ha] at hNoOwn
        exact absurd ⟨rfl, rfl⟩ hNoOwn
      · have hcomp := compat_of_canAcquire hLock hm
        have hboth := compat_other hcomp (Ne.symm ha)
        exact absurd hboth.1 (by decide)
    · exact RecoveryFacts.lookup_erase_of_ne s.content kk k hkk
  | deleteMissing _ _ _ _ => rfl
  | deleteDenied hTx hPhase _ =>
    rename_i a infoa kk hLock
    by_cases ha : a = tx
    · rw [ha] at hNoEnd
      exact absurd rfl hNoEnd
    · exact contentLookup_abortState_of_ne hTx hPhase ha hm hCF hWS
  | scanOk _ _ _ => rfl
  | scanDenied hTx hPhase _ =>
    rename_i a infoa st en hLock
    by_cases ha : a = tx
    · rw [ha] at hNoEnd
      exact absurd rfl hNoEnd
    · exact contentLookup_abortState_of_ne hTx hPhase ha hm hCF hWS
  | commit hTx hPhase =>
    rename_i a infoa
    rw [(commitState_facts s a infoa).2.2.2.2]
  | rollback hTx hPhase =>
    rename_i a infoa
    by_cases ha : a = tx
    · rw [ha] at hNoEnd
      exact absurd rfl hNoEnd
    · exact contentLookup_abortState_of_ne hTx hPhase ha hm hCF hWS
  | forceAbort hTx hPhase =>
    rename_i a infoa
    by_cases ha : a = tx
    · rw [ha] at hNoEnd
      exact absurd rfl hNoEnd
    · exact contentLookup_abortState_of_ne hTx hPhase ha hm hCF hWS
  | flushDb => rfl
  | flushWal => rfl
  | checkpoint _ _ => rfl

/-- READ STABILITY, corrected form of deliverable 1: while
`tx` holds `k`, stays live, and does not itself write `k`, the
value at `k` cannot change — provided the pre-state satisfies
the write-set/lock linkage `WriteSetHeld` (the hypothesis the
counterexample of Section 1 shows to be necessary; it holds
at `initialState` and is preserved by every step, so the
assembly discharges it for every reachable state).  The proof
is induction on the execution: the single-step lemma
`step_contentLookup_stable`, with conflict-freedom, the
linkage, and `tx`'s holding all carried forward
(`step_conflictFree_reads`, `step_writeSetHeld`,
`step_holder_preserves`). -/
theorem read_stability_of_writeSetHeld {s s' : State}
    {tr : List Label} {tx : TxId} {k : Key}
    (hExec : Execution s tr s') :
    (∃ m, (tx, m) ∈ holders s.locks k) →
    (∀ l ∈ tr, ¬ labelEndsTx tx l) →
    (∀ l ∈ tr, ¬ l.writesOwn tx k) →
    ConflictFree s.locks → WriteSetHeld s →
    contentLookup s'.content k = contentLookup s.content k := by
  induction hExec with
  | nil => intro _ _ _ _ _; rfl
  | cons hStep hRest ih =>
    intro hHold hNoEnd hNoOwn hCF hWS
    have hStepEq := step_contentLookup_stable hStep hHold
      (hNoEnd _ List.mem_cons_self) (hNoOwn _ List.mem_cons_self)
      hCF hWS
    obtain ⟨m, hm⟩ := hHold
    obtain ⟨m', hm', -⟩ := step_holder_preserves hStep
      (hNoEnd _ List.mem_cons_self) hm
    have hRestEq := ih ⟨m', hm'⟩
      (fun l hl => hNoEnd l (List.mem_cons_of_mem _ hl))
      (fun l hl => hNoOwn l (List.mem_cons_of_mem _ hl))
      (step_conflictFree_reads hStep hCF) (step_writeSetHeld hStep hWS)
    rw [hRestEq, hStepEq]

-- ------------------------------------------------------------------
-- Section 3: no dirty reads, corrected form.
-- ------------------------------------------------------------------

/-- Executions compose over appended traces. -/
theorem execution_append {s sm s' : State} {tr₁ tr₂ : List Label}
    (h₁ : Execution s tr₁ sm) (h₂ : Execution sm tr₂ s') :
    Execution s (tr₁ ++ tr₂) s' := by
  induction h₁ with
  | nil => exact h₂
  | cons hStep _ ih => exact Execution.cons hStep (ih h₂)

/-- An execution over an appended trace splits at the seam. -/
theorem execution_append_split {s s' : State}
    {tr₁ tr₂ : List Label} (h : Execution s (tr₁ ++ tr₂) s') :
    ∃ sm, Execution s tr₁ sm ∧ Execution sm tr₂ s' := by
  induction tr₁ generalizing s with
  | nil => exact ⟨s, Execution.nil, h⟩
  | cons l tr₁ ih =>
    cases h with
    | cons hStep hRest =>
      obtain ⟨sm, h1, h2⟩ := ih hRest
      exact ⟨sm, Execution.cons hStep h1, h2⟩

/-- The linkage invariant holds at `initialState` (there are
no transactions). -/
theorem writeSetHeld_initial (init : Content) :
    WriteSetHeld (initialState init) := by
  intro u info hTx _ e _
  simp [initialState] at hTx

/-- The linkage invariant is carried along any execution. -/
theorem writeSetHeld_of_execution {s s' : State}
    {tr : List Label} (hExec : Execution s tr s') :
    WriteSetHeld s → WriteSetHeld s' := by
  induction hExec with
  | nil => intro h; exact h
  | cons hStep _ ih => intro h; exact ih (step_writeSetHeld hStep h)

/-- Duplicate-freeness of a content's keys — the hypothesis
the scan half of NoDirtyReads needs (Section 1). -/
def NodupKeys (c : Content) : Prop := (c.map Prod.fst).Nodup

/-- Erasing a key preserves duplicate-freeness: the erased
content's key list is a sublist of the original's. -/
theorem nodupKeys_erase {c : Content} {k : Key}
    (h : NodupKeys c) : NodupKeys (contentErase c k) := by
  show ((c.filter (fun e => !(e.1 == k))).map Prod.fst).Nodup
  exact ((List.filter_sublist (p := fun e => !(e.1 == k)) (l := c)).map
    Prod.fst).nodup h

/-- Setting a key preserves duplicate-freeness: the new key
list is the key consed onto the erased key list, and the key
does not occur in the erased list. -/
theorem nodupKeys_set {c : Content} {k : Key} {v : Value}
    (h : NodupKeys c) : NodupKeys (contentSet c k v) := by
  have hnotmem : k ∉
      (c.filter (fun e => !(e.1 == k))).map Prod.fst := by
    intro hmem
    obtain ⟨e, he, he1⟩ := List.mem_map.mp hmem
    rw [List.mem_filter] at he
    have hbf : (e.1 == k) = false := by
      have h2 := he.2
      cases hb : (e.1 == k) with
      | false => rfl
      | true => rw [hb] at h2; simp at h2
    have hne : e.1 ≠ k := by
      intro hh
      rw [hh] at hbf
      simp at hbf
    exact hne he1
  show ((contentSet c k v).map Prod.fst).Nodup
  simp only [contentSet, List.map_cons]
  exact List.nodup_cons.mpr ⟨hnotmem, nodupKeys_erase h⟩

/-- Applying one image preserves duplicate-freeness. -/
theorem nodupKeys_applyImage {c : Content} {k : Key}
    {img : Option Value} (h : NodupKeys c) :
    NodupKeys (contentApplyImage c k img) := by
  cases img with
  | none => exact nodupKeys_erase h
  | some v => exact nodupKeys_set h

/-- An abort's undo fold preserves duplicate-freeness. -/
theorem nodupKeys_foldl_applyImage :
    ∀ (l : List TxState.WriteEntry) (c : Content),
      NodupKeys c →
      NodupKeys
        (l.foldl (fun c e => contentApplyImage c e.key e.before) c) := by
  intro l
  induction l with
  | nil => intro c h; exact h
  | cons e l ih =>
    intro c h
    simp only [List.foldl_cons]
    exact ih _ (nodupKeys_applyImage h)

/-- Every step preserves duplicate-freeness of the content. -/
theorem step_nodupKeys {s s' : State} {l : Label}
    (hStep : Step s l s') (h : NodupKeys s.content) :
    NodupKeys s'.content := by
  cases hStep with
  | begin => exact h
  | getOk _ _ _ => exact h
  | getDenied hTx _ _ =>
    rename_i a infoa kk hPhase hLock
    rw [(abortState_facts s a infoa).2.1]
    exact nodupKeys_foldl_applyImage _ _ h
  | putOk _ _ _ => exact nodupKeys_set h
  | putDenied hTx _ _ =>
    rename_i a infoa kk hPhase hLock
    rw [(abortState_facts s a infoa).2.1]
    exact nodupKeys_foldl_applyImage _ _ h
  | deleteOk _ _ _ _ => exact nodupKeys_erase h
  | deleteMissing _ _ _ _ => exact h
  | deleteDenied hTx _ _ =>
    rename_i a infoa kk hPhase hLock
    rw [(abortState_facts s a infoa).2.1]
    exact nodupKeys_foldl_applyImage _ _ h
  | scanOk _ _ _ => exact h
  | scanDenied hTx _ _ =>
    rename_i a infoa st en hPhase hLock
    rw [(abortState_facts s a infoa).2.1]
    exact nodupKeys_foldl_applyImage _ _ h
  | commit hTx _ =>
    rename_i a infoa hPhase
    rw [(commitState_facts s a infoa).2.2.2.2]
    exact h
  | rollback hTx _ =>
    rename_i a infoa hPhase
    rw [(abortState_facts s a infoa).2.1]
    exact nodupKeys_foldl_applyImage _ _ h
  | forceAbort hTx _ =>
    rename_i a infoa hPhase
    rw [(abortState_facts s a infoa).2.1]
    exact nodupKeys_foldl_applyImage _ _ h
  | flushDb => exact h
  | flushWal => exact h
  | checkpoint _ _ => exact h

/-- Duplicate-freeness is carried along any execution. -/
theorem execution_nodupKeys {s s' : State} {tr : List Label}
    (hExec : Execution s tr s') :
    NodupKeys s.content → NodupKeys s'.content := by
  induction hExec with
  | nil => intro h; exact h
  | cons hStep _ ih => intro h; exact ih (step_nodupKeys hStep h)

/-- In a duplicate-free content, a member entry is THE lookup
result for its key: membership determines the first match
because there is no other entry for the key. -/
theorem contentLookup_of_mem_of_nodupKeys {c : Content}
    {k : Key} {v : Value} (hmem : (k, v) ∈ c)
    (hnd : NodupKeys c) : contentLookup c k = some v := by
  induction c with
  | nil => simp at hmem
  | cons e es ih =>
    have hndEs : NodupKeys es := (List.nodup_cons.mp hnd).2
    by_cases hk : (e.1 == k) = true
    · have hek : e.1 = k := beq_iff_eq.mp hk
      cases List.mem_cons.mp hmem with
      | inl hEq =>
        have hv : v = e.2 := congrArg Prod.snd hEq
        rw [hv]
        simp [contentLookup, List.find?_cons, hk]
      | inr hMemEs =>
        exfalso
        have h1 : e.1 ∉ es.map Prod.fst :=
          (List.nodup_cons.mp hnd).1
        apply h1
        rw [hek]
        exact List.mem_map.mpr ⟨(k, v), hMemEs, rfl⟩
    · have hkf : (e.1 == k) = false := by
        cases hb : (e.1 == k) with
        | false => rfl
        | true => exact absurd hb hk
      cases List.mem_cons.mp hmem with
      | inl hEq =>
        have hfst : k = e.1 := congrArg Prod.fst hEq
        rw [← hfst] at hkf
        simp at hkf
      | inr hMemEs =>
        simp only [contentLookup, List.find?_cons, hkf]
        exact ih hMemEs hndEs

/-- Membership from a `getLast?` witness, by induction
(the library lemma is not relied on). -/
theorem mem_of_getLast?_reads : ∀ {l : List α} {a : α},
    l.getLast? = some a → a ∈ l := by
  intro l
  induction l with
  | nil => intro a h; simp at h
  | cons x l ih =>
    intro a h
    cases l with
    | nil =>
      simp only [List.getLast?_singleton] at h
      exact List.mem_singleton.mpr (Option.some.inj h).symm
    | cons y l' =>
      have h2 : (x :: y :: l').getLast? = (y :: l').getLast? := rfl
      rw [h2] at h
      exact List.mem_cons_of_mem x (ih h)

/-- A list whose `getLast?` is `none` is empty. -/
theorem eq_nil_of_getLast?_eq_none :
    ∀ {l : List α}, l.getLast? = none → l = []
  | [], _ => rfl
  | [x], h => by simp at h
  | _x :: y :: l, h => by
      have h2 := eq_nil_of_getLast?_eq_none (l := y :: l) h
      simp at h2

/-- If every entry of `l` for key `k` belongs to `tx` (the
single-writer situation), filtering `l` by key alone and by
transaction-and-key gives the same list. -/
theorem filter_key_eq_filter_tx_key
    {l : List (TxId × Key × Option Value)} {tx : TxId} {k : Key}
    (h : ∀ e ∈ l, e.2.1 = k → e.1 = tx) :
    l.filter (fun e => e.2.1 == k) =
      l.filter (fun e => e.1 == tx && e.2.1 == k) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have ih' := ih (fun e' he' hk' =>
      h e' (List.mem_cons_of_mem e he') hk')
    simp only [List.filter_cons]
    by_cases hk : (e.2.1 == k) = true
    · have htx : (e.1 == tx) = true :=
        beq_iff_eq.mpr (h e List.mem_cons_self (beq_iff_eq.mp hk))
      simp [hk, htx, ih']
    · have hkf : (e.2.1 == k) = false := by
        cases hb : (e.2.1 == k) with
        | false => rfl
        | true => exact absurd hb hk
      simp [hkf, ih']

/-- THE CORE READ LEMMA.  At any point of a (length-bounded)
execution, the model content's lookup at `k` equals what the
speculative fold prescribes for a reader `tx` whose Shared
request on `k` is grantable in that state: the reader's own
latest pending write if it has one (then every pending entry
for `k` is its own, by `pending_single_writer`, so the
key-filtered and tx-filtered last entries agree), else the
committed value (then no other transaction has a pending
write on `k` — it would hold `k` Exclusive by
`pending_holds_exclusive`, and the grantable Shared request
excludes that by conflict-freedom). -/
theorem contentLookup_eq_readExpected {init : Content}
    {pre : List Label} {sPre : State} {tx : TxId} {k : Key}
    (hPre : Execution (initialState init) pre sPre)
    (hLen : pre.length + 1 < 18446744073709551616)
    (hCan : canAcquire sPre.locks tx k .Shared = true) :
    contentLookup sPre.content k =
      readExpected (specEval init pre) tx k := by
  have hCoh := contentLookup_of_execution_of_length_lt hPre hLen k
  have hEff := contentLookup_effContent (specEval init pre) k
  by_cases hPend : pendingLookup (specEval init pre) tx k = none
  · have hKeyNone :
        ((specEval init pre).pending.filter
          (fun e => e.2.1 == k)).getLast? = none := by
      cases hG : ((specEval init pre).pending.filter
          (fun e => e.2.1 == k)).getLast? with
      | none => rfl
      | some e1 =>
        exfalso
        have hMem : e1 ∈ (specEval init pre).pending.filter
            (fun e => e.2.1 == k) := mem_of_getLast?_reads hG
        rw [List.mem_filter] at hMem
        obtain ⟨hMemP, hKeyB⟩ := hMem
        have hKey : e1.2.1 = k := beq_iff_eq.mp hKeyB
        by_cases hu : e1.1 = tx
        · have hMemT : e1 ∈ (specEval init pre).pending.filter
              (fun e => e.1 == tx && e.2.1 == k) := by
            rw [List.mem_filter]
            exact ⟨hMemP, by
              rw [Bool.and_eq_true]
              exact ⟨beq_iff_eq.mpr hu, hKeyB⟩⟩
          have hNe : ((specEval init pre).pending.filter
              (fun e => e.1 == tx && e.2.1 == k)).getLast? ≠ none := by
            intro hNone
            have hNil := eq_nil_of_getLast?_eq_none hNone
            rw [hNil] at hMemT
            simp at hMemT
          obtain ⟨e2, hG2⟩ : ∃ e2,
              ((specEval init pre).pending.filter
                (fun e => e.1 == tx && e.2.1 == k)).getLast? =
                some e2 := by
            cases hG2 : ((specEval init pre).pending.filter
                (fun e => e.1 == tx && e.2.1 == k)).getLast? with
            | none => exact absurd hG2 hNe
            | some e2 => exact ⟨e2, rfl⟩
          have hPend2 : pendingLookup (specEval init pre) tx k =
              some e2.2.2 := by
            show (match ((specEval init pre).pending.filter
                (fun e => e.1 == tx && e.2.1 == k)).getLast? with
              | some e => some e.2.2
              | none => none) = some e2.2.2
            rw [hG2]
          rw [hPend2] at hPend
          simp at hPend
        · have hX : (e1.1, .Exclusive) ∈ holders sPre.locks k := by
            have h1 := pending_holds_exclusive hPre hMemP
            rwa [hKey] at h1
          have hcomp := compat_of_canAcquire hCan hX
          have hboth := compat_other hcomp hu
          have h2 : (e1.1, LockMode.Exclusive).2 = LockMode.Shared :=
            hboth.2
          simp at h2
    rw [hCoh, hEff, hKeyNone]
    show contentLookup (specEval init pre).committed k =
      readExpected (specEval init pre) tx k
    show contentLookup (specEval init pre).committed k =
      (match pendingLookup (specEval init pre) tx k with
       | some ov => ov
       | none => contentLookup (specEval init pre).committed k)
    rw [hPend]
  · obtain ⟨ov, hOv⟩ : ∃ ov,
        pendingLookup (specEval init pre) tx k = some ov := by
      cases hP : pendingLookup (specEval init pre) tx k with
      | none => exact absurd hP hPend
      | some ov => exact ⟨ov, rfl⟩
    have hTxGet : ∃ e0,
        ((specEval init pre).pending.filter
          (fun e => e.1 == tx && e.2.1 == k)).getLast? = some e0 ∧
        e0.2.2 = ov ∧ e0 ∈ (specEval init pre).pending ∧
        e0.1 = tx ∧ e0.2.1 = k := by
      have hP := hOv
      unfold pendingLookup at hP
      cases hG : ((specEval init pre).pending.filter
          (fun e => e.1 == tx && e.2.1 == k)).getLast? with
      | none => simp [hG] at hP
      | some e0 =>
        rw [hG] at hP
        have hMem : e0 ∈ (specEval init pre).pending.filter
            (fun e => e.1 == tx && e.2.1 == k) :=
          mem_of_getLast?_reads hG
        rw [List.mem_filter] at hMem
        obtain ⟨hMemP, hCond⟩ := hMem
        rw [Bool.and_eq_true] at hCond
        exact ⟨e0, rfl, Option.some.inj hP, hMemP,
          beq_iff_eq.mp hCond.1, beq_iff_eq.mp hCond.2⟩
    obtain ⟨e0, hG0, hOv0, hMem0, hTx0, hKey0⟩ := hTxGet
    have hFilters : (specEval init pre).pending.filter
          (fun e => e.2.1 == k) =
        (specEval init pre).pending.filter
          (fun e => e.1 == tx && e.2.1 == k) := by
      apply filter_key_eq_filter_tx_key
      intro e he hke
      have he' : (e.1, k, e.2.2) ∈ (specEval init pre).pending := by
        rw [← hke]
        exact he
      have he0' : (e0.1, k, e0.2.2) ∈
          (specEval init pre).pending := by
        rw [← hKey0]
        exact hMem0
      exact (pending_single_writer hPre he' he0').trans hTx0
    rw [hCoh, hEff, hFilters, hG0]
    show e0.2.2 = readExpected (specEval init pre) tx k
    show e0.2.2 =
      (match pendingLookup (specEval init pre) tx k with
       | some ov => ov
       | none => contentLookup (specEval init pre).committed k)
    rw [hOv]
    exact hOv0

/-- NO DIRTY READS, corrected form of deliverable 2 (exact
name; the statement as assigned — and even the revised
statement carrying only the no-wrap bound — is false, see
Section 1 and the header: the duplicate-key counterexample
satisfies the length bound).  This form carries both missing
hypotheses: the no-wrap bound `hLen` (Round 7's Theorem B
form) and duplicate-freeness of the initial content's keys.
Every `get` observation is the pre-state lookup by the
`getOk` constructor, and every `scan` entry is a member of
the pre-state content (hence its lookup, by
duplicate-freeness); the core lemma identifies that lookup
with `readExpected` at the trace prefix. -/
theorem no_dirty_reads_of_execution {init : Content}
    {tr : List Label} {s : State}
    (h : Execution (initialState init) tr s)
    (hLen : tr.length + 1 < 18446744073709551616)
    (hNodup : NodupKeys init) :
    NoDirtyReads init tr := by
  constructor
  · intro pre tx k res post hTr
    have hTrLen : pre.length + 1 < 18446744073709551616 := by
      have h1 : pre.length ≤ tr.length := by
        rw [hTr]
        simp only [List.length_append, List.length_cons]
        omega
      omega
    subst hTr
    obtain ⟨sm, hPre, hRest⟩ := execution_append_split h
    cases hRest with
    | cons hStep _ =>
      cases hStep with
      | getOk _ _ hLock =>
        exact contentLookup_eq_readExpected hPre hTrLen hLock
  · intro pre tx start end_ result post k v hTr hMem
    have hTrLen : pre.length + 1 < 18446744073709551616 := by
      have h1 : pre.length ≤ tr.length := by
        rw [hTr]
        simp only [List.length_append, List.length_cons]
        omega
      omega
    subst hTr
    obtain ⟨sm, hPre, hRest⟩ := execution_append_split h
    cases hRest with
    | cons hStep _ =>
      cases hStep with
      | scanOk _ _ hLock =>
        have hCan : canAcquire sm.locks tx k .Shared = true :=
          hLock (k, v) hMem
        have hLookup : contentLookup sm.content k = some v :=
          contentLookup_of_mem_of_nodupKeys
            (mem_scanEntries.mp hMem).1
            (execution_nodupKeys hPre hNodup)
        have hCore := contentLookup_eq_readExpected hPre hTrLen hCan
        rw [hLookup] at hCore
        exact hCore.symm

-- ------------------------------------------------------------------
-- Section 4: no non-repeatable reads, corrected form.
--
-- Infrastructure: the transaction-id counter only grows, ids
-- in use are below it, and a phase that has left Active never
-- returns except by a `begin` of the same id — which the
-- counter bound forbids for an id already in use.  From these,
-- a transaction that is Active at the end of a segment was
-- not ended anywhere in the segment.
-- ------------------------------------------------------------------

/-- `abortState` does not move the id counter. -/
theorem abortState_nextTxId_reads (s : State) (a : TxId) (info : TxInfo) :
    (abortState s a info).nextTxId = s.nextTxId := by
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [abortState, appendFor, setTx, he]

/-- `commitState` does not move the id counter. -/
theorem commitState_nextTxId_reads (s : State) (a : TxId) (info : TxInfo) :
    (commitState s a info).nextTxId = s.nextTxId := by
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [commitState, appendFor, setTx, he]

/-- The counter's `toNat` after an increment, when it does
not wrap: `(c + 1).toNat = c.toNat + 1`. -/
theorem toNat_add_one_of_lt {c : UInt64}
    (h : c.toNat + 1 < 18446744073709551616) :
    (c + 1).toNat = c.toNat + 1 := by
  have h1 : (c + 1).toNat = (c.toNat + 1) % 2 ^ 64 := by
    rw [UInt64.toNat_add]
    simp
  have h2 : (18446744073709551616 : Nat) = 2 ^ 64 := by decide
  rw [h1, ← h2]
  exact Nat.mod_eq_of_lt h

/-- One step raises the counter's `toNat` by at most one
(unconditionally: at the wrap the `toNat` drops to 0, which
is also ≤). -/
theorem step_nextTxId_toNat_le {s s' : State} {l : Label}
    (hStep : Step s l s') :
    s'.nextTxId.toNat ≤ s.nextTxId.toNat + 1 := by
  cases hStep with
  | begin =>
    show (s.nextTxId + 1).toNat ≤ s.nextTxId.toNat + 1
    have h1 : (s.nextTxId + 1).toNat =
        (s.nextTxId.toNat + 1) % 2 ^ 64 := by
      rw [UInt64.toNat_add]
      simp
    rw [h1]
    exact Nat.mod_le _ _
  | getOk _ _ _ => exact Nat.le_succ _
  | getDenied hTx _ _ =>
    rename_i a infoa kk hPhase hLock
    rw [abortState_nextTxId_reads]; exact Nat.le_succ _
  | putOk _ _ _ => exact Nat.le_succ _
  | putDenied hTx _ _ =>
    rename_i a infoa kk hPhase hLock
    rw [abortState_nextTxId_reads]; exact Nat.le_succ _
  | deleteOk _ _ _ _ => exact Nat.le_succ _
  | deleteMissing _ _ _ _ => exact Nat.le_succ _
  | deleteDenied hTx _ _ =>
    rename_i a infoa kk hPhase hLock
    rw [abortState_nextTxId_reads]; exact Nat.le_succ _
  | scanOk _ _ _ => exact Nat.le_succ _
  | scanDenied hTx _ _ =>
    rename_i a infoa st en hPhase hLock
    rw [abortState_nextTxId_reads]; exact Nat.le_succ _
  | commit hTx _ =>
    rename_i a infoa hPhase
    rw [commitState_nextTxId_reads]; exact Nat.le_succ _
  | rollback hTx _ =>
    rename_i a infoa hPhase
    rw [abortState_nextTxId_reads]; exact Nat.le_succ _
  | forceAbort hTx _ =>
    rename_i a infoa hPhase
    rw [abortState_nextTxId_reads]; exact Nat.le_succ _
  | flushDb => exact Nat.le_succ _
  | flushWal => exact Nat.le_succ _
  | checkpoint _ _ => exact Nat.le_succ _

/-- One step does not decrease the counter's `toNat`,
provided the counter is at least one below the wrap point
(so a `begin`'s increment does not wrap). -/
theorem step_nextTxId_toNat_ge {s s' : State} {l : Label}
    (hStep : Step s l s')
    (hBound : s.nextTxId.toNat + 1 < 18446744073709551616) :
    s.nextTxId.toNat ≤ s'.nextTxId.toNat := by
  cases hStep with
  | begin =>
    show s.nextTxId.toNat ≤ (s.nextTxId + 1).toNat
    rw [toNat_add_one_of_lt hBound]
    exact Nat.le_succ _
  | getOk _ _ _ => exact Nat.le_refl _
  | getDenied hTx _ _ =>
    rename_i a infoa kk hPhase hLock
    rw [abortState_nextTxId_reads]
    exact Nat.le_refl _
  | putOk _ _ _ => exact Nat.le_refl _
  | putDenied hTx _ _ =>
    rename_i a infoa kk hPhase hLock
    rw [abortState_nextTxId_reads]
    exact Nat.le_refl _
  | deleteOk _ _ _ _ => exact Nat.le_refl _
  | deleteMissing _ _ _ _ => exact Nat.le_refl _
  | deleteDenied hTx _ _ =>
    rename_i a infoa kk hPhase hLock
    rw [abortState_nextTxId_reads]
    exact Nat.le_refl _
  | scanOk _ _ _ => exact Nat.le_refl _
  | scanDenied hTx _ _ =>
    rename_i a infoa st en hPhase hLock
    rw [abortState_nextTxId_reads]
    exact Nat.le_refl _
  | commit hTx _ =>
    rename_i a infoa hPhase
    rw [commitState_nextTxId_reads]
    exact Nat.le_refl _
  | rollback hTx _ =>
    rename_i a infoa hPhase
    rw [abortState_nextTxId_reads]
    exact Nat.le_refl _
  | forceAbort hTx _ =>
    rename_i a infoa hPhase
    rw [abortState_nextTxId_reads]
    exact Nat.le_refl _
  | flushDb => exact Nat.le_refl _
  | flushWal => exact Nat.le_refl _
  | checkpoint _ _ => exact Nat.le_refl _

/-- The counter invariant, carried along an execution from
any state whose recorded ids are below its counter, as long
as the counter plus the remaining length stays below the
wrap point: recorded ids stay below the counter (in `toNat`
terms), the counter grows by at most the length, and it
never decreases.  At `initialState` the ids-below hypothesis
is vacuous and the counter is 1, so the assembly instantiates
this with the trace bound `tr.length + 1 < 2^64`. -/
theorem counter_invariant_from {s₀ : State} {tr : List Label}
    {s : State} (hExec : Execution s₀ tr s) :
    (∀ id info, s₀.txs id = some info →
      id.toNat < s₀.nextTxId.toNat) →
    s₀.nextTxId.toNat + tr.length < 18446744073709551616 →
    (∀ id info, s.txs id = some info →
      id.toNat < s.nextTxId.toNat) ∧
    s.nextTxId.toNat ≤ s₀.nextTxId.toNat + tr.length ∧
    s₀.nextTxId.toNat ≤ s.nextTxId.toNat := by
  induction hExec with
  | nil =>
    intro hBelow _
    exact ⟨hBelow, by simp, Nat.le_refl _⟩
  | cons hStep hRest ih =>
    rename_i sA sMid sEnd lA trA
    intro hBelow hBound
    simp only [List.length_cons] at hBound
    have hMidLe : _ ≤ sA.nextTxId.toNat + 1 :=
      step_nextTxId_toNat_le hStep
    have hMidGe : sA.nextTxId.toNat ≤ _ :=
      step_nextTxId_toNat_ge hStep (by omega)
    have hNW : (sA.nextTxId + 1).toNat = sA.nextTxId.toNat + 1 :=
      toNat_add_one_of_lt (by omega)
    -- ids-below at the intermediate state, by step analysis.
    have hMidBelow : ∀ id info, sMid.txs id = some info →
        id.toNat < sMid.nextTxId.toNat := by
      cases hStep with
      | begin =>
        intro id info hTx'
        show id.toNat < (sA.nextTxId + 1).toNat
        rw [hNW]
        by_cases hid : id = sA.nextTxId
        · subst hid
          exact Nat.lt_succ_self _
        · have hTx : sA.txs id = some info := by
            have h2 : (setTx { sA with
                nextTxId := sA.nextTxId + 1 }
                sA.nextTxId {}).txs id = sA.txs id :=
              setTx_txs_other hid rfl
            rw [← h2]
            exact hTx'
          have hlt := hBelow id info hTx
          exact Nat.lt_succ_of_lt hlt
      | getOk hTx _ _ =>
        rename_i a infoa kk hPhase hLock
        intro id info hTx'
        by_cases hid : id = a
        · rw [hid]
          exact hBelow a infoa hTx
        · have hTxu : sA.txs id = some info := by
            have h2 : (setTx { sA with
                locks := lockAcquire sA.locks a kk .Shared }
                a (noteLock infoa kk)).txs id = sA.txs id :=
              setTx_txs_other hid rfl
            rw [← h2]
            exact hTx'
          exact hBelow id info hTxu
      | getDenied hTx _ _ =>
        rename_i a infoa kk hPhase hLock
        intro id info hTx'
        rw [abortState_nextTxId_reads]
        by_cases hid : id = a
        · rw [hid]
          exact hBelow a infoa hTx
        · have hTxu : sA.txs id = some info := by
            rw [← abortState_txs_other hid]
            exact hTx'
          exact hBelow id info hTxu
      | putOk hTx _ _ =>
        rename_i a infoa kk v hPhase hLock
        intro id info hTx'
        by_cases hid : id = a
        · rw [hid]
          exact hBelow a infoa hTx
        · have hTxu : sA.txs id = some info := by
            have h2 : (setTx
                { sA with
                  locks := lockAcquire sA.locks a kk .Exclusive
                  wal := sA.wal ++ [updRecord a infoa kk
                    (contentLookup sA.content kk) (some v)]
                  content := contentSet sA.content kk v }
                a
                { noteLock infoa kk with
                  writeSet := infoa.writeSet ++
                    [{ key := kk,
                       before := contentLookup sA.content kk }]
                  lastLsn := (walByteLength sA.wal).toUInt64 }).txs
                id = sA.txs id :=
              setTx_txs_other hid rfl
            rw [← h2]
            exact hTx'
          exact hBelow id info hTxu
      | putDenied hTx _ _ =>
        rename_i a infoa kk hPhase hLock
        intro id info hTx'
        rw [abortState_nextTxId_reads]
        by_cases hid : id = a
        · rw [hid]
          exact hBelow a infoa hTx
        · have hTxu : sA.txs id = some info := by
            rw [← abortState_txs_other hid]
            exact hTx'
          exact hBelow id info hTxu
      | deleteOk hTx _ _ _ =>
        rename_i a infoa kk hPhase hLock hPresent
        intro id info hTx'
        by_cases hid : id = a
        · rw [hid]
          exact hBelow a infoa hTx
        · have hTxu : sA.txs id = some info := by
            have h2 : (setTx
                { sA with
                  locks := lockAcquire sA.locks a kk .Exclusive
                  wal := sA.wal ++ [updRecord a infoa kk
                    (contentLookup sA.content kk) none]
                  content := contentErase sA.content kk }
                a
                { noteLock infoa kk with
                  writeSet := infoa.writeSet ++
                    [{ key := kk,
                       before := contentLookup sA.content kk }]
                  lastLsn := (walByteLength sA.wal).toUInt64 }).txs
                id = sA.txs id :=
              setTx_txs_other hid rfl
            rw [← h2]
            exact hTx'
          exact hBelow id info hTxu
      | deleteMissing hTx _ _ _ =>
        rename_i a infoa kk hPhase hLock hAbsent
        intro id info hTx'
        by_cases hid : id = a
        · rw [hid]
          exact hBelow a infoa hTx
        · have hTxu : sA.txs id = some info := by
            have h2 : (setTx { sA with
                locks := lockAcquire sA.locks a kk .Exclusive }
                a (noteLock infoa kk)).txs id = sA.txs id :=
              setTx_txs_other hid rfl
            rw [← h2]
            exact hTx'
          exact hBelow id info hTxu
      | deleteDenied hTx _ _ =>
        rename_i a infoa kk hPhase hLock
        intro id info hTx'
        rw [abortState_nextTxId_reads]
        by_cases hid : id = a
        · rw [hid]
          exact hBelow a infoa hTx
        · have hTxu : sA.txs id = some info := by
            rw [← abortState_txs_other hid]
            exact hTx'
          exact hBelow id info hTxu
      | scanOk hTx _ _ =>
        rename_i a infoa st en hPhase hLock
        intro id info hTx'
        by_cases hid : id = a
        · rw [hid]
          exact hBelow a infoa hTx
        · have hTxu : sA.txs id = some info := by
            have h2 : (setTx
                { sA with
                  locks := (Model.scanEntries sA.content st
                    en).foldl
                    (fun ls en' => lockAcquire ls a en'.1 .Shared)
                    sA.locks }
                a
                ((Model.scanEntries sA.content st en).foldl
                  (fun inf en' => noteLock inf en'.1) infoa)).txs
                id = sA.txs id :=
              setTx_txs_other hid rfl
            rw [← h2]
            exact hTx'
          exact hBelow id info hTxu
      | scanDenied hTx _ _ =>
        rename_i a infoa st en hPhase hLock
        intro id info hTx'
        rw [abortState_nextTxId_reads]
        by_cases hid : id = a
        · rw [hid]
          exact hBelow a infoa hTx
        · have hTxu : sA.txs id = some info := by
            rw [← abortState_txs_other hid]
            exact hTx'
          exact hBelow id info hTxu
      | commit hTx _ =>
        rename_i a infoa hPhase
        intro id info hTx'
        rw [commitState_nextTxId_reads]
        by_cases hid : id = a
        · rw [hid]
          exact hBelow a infoa hTx
        · have hTxu : sA.txs id = some info := by
            rw [← commitState_txs_other hid]
            exact hTx'
          exact hBelow id info hTxu
      | rollback hTx _ =>
        rename_i a infoa hPhase
        intro id info hTx'
        rw [abortState_nextTxId_reads]
        by_cases hid : id = a
        · rw [hid]
          exact hBelow a infoa hTx
        · have hTxu : sA.txs id = some info := by
            rw [← abortState_txs_other hid]
            exact hTx'
          exact hBelow id info hTxu
      | forceAbort hTx _ =>
        rename_i a infoa hPhase
        intro id info hTx'
        rw [abortState_nextTxId_reads]
        by_cases hid : id = a
        · rw [hid]
          exact hBelow a infoa hTx
        · have hTxu : sA.txs id = some info := by
            rw [← abortState_txs_other hid]
            exact hTx'
          exact hBelow id info hTxu
      | flushDb =>
        intro id info hTx'
        exact hBelow id info hTx'
      | flushWal =>
        intro id info hTx'
        exact hBelow id info hTx'
      | checkpoint _ _ =>
        intro id info hTx'
        exact hBelow id info hTx'
    have hLenC : (lA :: trA).length = trA.length + 1 := rfl
    obtain ⟨ihBelow, ihLe, ihGe⟩ := ih hMidBelow (by omega)
    refine ⟨ihBelow, by omega, Nat.le_trans hMidGe ihGe⟩

/-! ## Section 4b: phases, ids, and no-non-repeatable-reads

The remaining ingredient for deliverable 3 is that the reading
transaction cannot END in the middle segment: it is Active at
the second read (its step requires Active), phases never return
to Active once left, and the only step that creates an Active
phase is `begin` — which consumes the CURRENT `nextTxId`.  The
counter invariant of Section 4a then shows the id cannot be
re-issued within the length bound: every live id is strictly
below the counter, and the counter never decreases, so a
`begin tx` after the end of `tx` would need `tx` to equal a
counter value exceeding `tx` itself. -/

/-- After `commitState`, the committing transaction's phase is
not Active. -/
theorem commitState_phase_ne_active (s : State) (a : TxId)
    (info info' : TxInfo)
    (h : (commitState s a info).txs a = some info') :
    info'.phase ≠ .Active := by
  have hph := commitState_phase_self s a info info' h
  rw [hph]
  exact fun hh => TxPhase.noConfusion hh

/-- After `abortState`, the aborting transaction's phase is
not Active. -/
theorem abortState_phase_ne_active (s : State) (a : TxId)
    (info info' : TxInfo)
    (h : (abortState s a info).txs a = some info') :
    info'.phase ≠ .Active := by
  have hph := abortState_phase_self s a info info' h
  rw [hph]
  exact fun hh => TxPhase.noConfusion hh

/-- A single step that takes `tx`'s phase from not-Active to
Active must be `begin tx`: every other constructor either
requires `tx` to be Active already (its own steps), leaves
`tx`'s record untouched (other transactions' steps, flushes,
checkpoint), or ends `tx` with a non-Active phase. -/
theorem step_phase_active {s s' : State} {l : Label} {tx : TxId}
    (hStep : Step s l s')
    (hPre : ∀ info, s.txs tx = some info → info.phase ≠ .Active)
    (info' : TxInfo) (hPost : s'.txs tx = some info')
    (hAct : info'.phase = .Active) : l = .begin tx := by
  cases hStep with
  | begin =>
    by_cases h : tx = s.nextTxId
    · subst h
      rfl
    · exfalso
      have h2 : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs tx = s.txs tx :=
        setTx_txs_other h rfl
      rw [h2] at hPost
      exact hPre info' hPost hAct
  | getOk hTx _ _ =>
    rename_i a infoa kk hPhase hLock
    by_cases h : tx = a
    · subst h
      exact absurd hPhase (hPre infoa hTx)
    · exfalso
      have h2 : (setTx { s with
          locks := lockAcquire s.locks a kk .Shared }
          a (noteLock infoa kk)).txs tx = s.txs tx :=
        setTx_txs_other h rfl
      rw [h2] at hPost
      exact hPre info' hPost hAct
  | getDenied hTx _ _ =>
    rename_i a infoa kk hPhase hLock
    by_cases h : tx = a
    · subst h
      exact absurd hAct
        (abortState_phase_ne_active s _ infoa info' hPost)
    · exfalso
      rw [abortState_txs_other h] at hPost
      exact hPre info' hPost hAct
  | putOk hTx _ _ =>
    rename_i a infoa kk v hPhase hLock
    by_cases h : tx = a
    · subst h
      exact absurd hPhase (hPre infoa hTx)
    · exfalso
      have h2 : (setTx
          { s with
            locks := lockAcquire s.locks a kk .Exclusive
            wal := s.wal ++ [updRecord a infoa kk
              (contentLookup s.content kk) (some v)]
            content := contentSet s.content kk v }
          a
          { noteLock infoa kk with
            writeSet := infoa.writeSet ++
              [{ key := kk,
                 before := contentLookup s.content kk }]
            lastLsn := (walByteLength s.wal).toUInt64 }).txs tx =
          s.txs tx :=
        setTx_txs_other h rfl
      rw [h2] at hPost
      exact hPre info' hPost hAct
  | putDenied hTx _ _ =>
    rename_i a infoa kk hPhase hLock
    by_cases h : tx = a
    · subst h
      exact absurd hAct
        (abortState_phase_ne_active s _ infoa info' hPost)
    · exfalso
      rw [abortState_txs_other h] at hPost
      exact hPre info' hPost hAct
  | deleteOk hTx _ _ _ =>
    rename_i a infoa kk hPhase hLock hPresent
    by_cases h : tx = a
    · subst h
      exact absurd hPhase (hPre infoa hTx)
    · exfalso
      have h2 : (setTx
          { s with
            locks := lockAcquire s.locks a kk .Exclusive
            wal := s.wal ++ [updRecord a infoa kk
              (contentLookup s.content kk) none]
            content := contentErase s.content kk }
          a
          { noteLock infoa kk with
            writeSet := infoa.writeSet ++
              [{ key := kk,
                 before := contentLookup s.content kk }]
            lastLsn := (walByteLength s.wal).toUInt64 }).txs tx =
          s.txs tx :=
        setTx_txs_other h rfl
      rw [h2] at hPost
      exact hPre info' hPost hAct
  | deleteMissing hTx _ _ _ =>
    rename_i a infoa kk hPhase hLock hAbsent
    by_cases h : tx = a
    · subst h
      exact absurd hPhase (hPre infoa hTx)
    · exfalso
      have h2 : (setTx { s with
          locks := lockAcquire s.locks a kk .Exclusive }
          a (noteLock infoa kk)).txs tx = s.txs tx :=
        setTx_txs_other h rfl
      rw [h2] at hPost
      exact hPre info' hPost hAct
  | deleteDenied hTx _ _ =>
    rename_i a infoa kk hPhase hLock
    by_cases h : tx = a
    · subst h
      exact absurd hAct
        (abortState_phase_ne_active s _ infoa info' hPost)
    · exfalso
      rw [abortState_txs_other h] at hPost
      exact hPre info' hPost hAct
  | scanOk hTx _ _ =>
    rename_i a infoa st en hPhase hLock
    by_cases h : tx = a
    · subst h
      exact absurd hPhase (hPre infoa hTx)
    · exfalso
      have h2 : (setTx
          { s with
            locks := (Model.scanEntries s.content st en).foldl
              (fun ls en' => lockAcquire ls a en'.1 .Shared)
              s.locks }
          a
          ((Model.scanEntries s.content st en).foldl
            (fun inf en' => noteLock inf en'.1) infoa)).txs tx =
          s.txs tx :=
        setTx_txs_other h rfl
      rw [h2] at hPost
      exact hPre info' hPost hAct
  | scanDenied hTx _ _ =>
    rename_i a infoa st en hPhase hLock
    by_cases h : tx = a
    · subst h
      exact absurd hAct
        (abortState_phase_ne_active s _ infoa info' hPost)
    · exfalso
      rw [abortState_txs_other h] at hPost
      exact hPre info' hPost hAct
  | commit hTx _ =>
    rename_i a infoa hPhase
    by_cases h : tx = a
    · subst h
      exact absurd hAct
        (commitState_phase_ne_active s _ infoa info' hPost)
    · exfalso
      rw [commitState_txs_other h] at hPost
      exact hPre info' hPost hAct
  | rollback hTx _ =>
    rename_i a infoa hPhase
    by_cases h : tx = a
    · subst h
      exact absurd hAct
        (abortState_phase_ne_active s _ infoa info' hPost)
    · exfalso
      rw [abortState_txs_other h] at hPost
      exact hPre info' hPost hAct
  | forceAbort hTx _ =>
    rename_i a infoa hPhase
    by_cases h : tx = a
    · subst h
      exact absurd hAct
        (abortState_phase_ne_active s _ infoa info' hPost)
    · exfalso
      rw [abortState_txs_other h] at hPost
      exact hPre info' hPost hAct
  | flushDb =>
    exact absurd hAct (hPre info' hPost)
  | flushWal =>
    exact absurd hAct (hPre info' hPost)
  | checkpoint _ _ =>
    exact absurd hAct (hPre info' hPost)

/-- Along an execution, if `tx` is not Active at the start and
is Active at the end, some step of the trace is `begin tx`. -/
theorem phase_active_only_via_begin {s s' : State}
    {tr : List Label} {tx : TxId} (hExec : Execution s tr s') :
    (∀ info, s.txs tx = some info → info.phase ≠ .Active) →
    ∀ info', s'.txs tx = some info' → info'.phase = .Active →
    .begin tx ∈ tr := by
  induction hExec with
  | nil =>
    intro hPre info' hPost hAct
    exact (hPre info' hPost hAct).elim
  | cons hStep hRest ih =>
    rename_i sA sMid sEnd lA trA
    intro hPre info' hPost hAct
    by_cases hMid : ∃ infom, sMid.txs tx = some infom ∧
        infom.phase = .Active
    · obtain ⟨infom, hM, hAM⟩ := hMid
      have hLab : lA = .begin tx :=
        step_phase_active hStep hPre infom hM hAM
      rw [hLab]
      exact List.mem_cons_self
    · have hMidNA : ∀ info, sMid.txs tx = some info →
          info.phase ≠ .Active := by
        intro info h1 h2
        exact hMid ⟨info, h1, h2⟩
      exact List.mem_cons_of_mem _
        (ih hMidNA info' hPost hAct)

/-- A `begin n` step consumes the current counter: the
pre-state's `nextTxId` is `n`. -/
theorem begin_step_inv {s s' : State} {n : TxId}
    (h : Step s (.begin n) s') : s.nextTxId = n := by
  cases h with
  | begin => rfl

/-- A step whose label ends `tx` leaves `tx` recorded with a
non-Active phase. -/
theorem step_endsTx {s s' : State} {l : Label} {tx : TxId}
    (hStep : Step s l s') (hEnd : labelEndsTx tx l) :
    ∃ info', s'.txs tx = some info' ∧
      info'.phase ≠ .Active := by
  cases hStep with
  | begin => exact False.elim hEnd
  | getOk _ _ _ => exact False.elim hEnd
  | getDenied _ _ _ =>
    rename_i a infoa kk hTx hPhase hLock
    have ha : a = tx := hEnd
    subst ha
    refine ⟨{ infoa with phase := .Aborted, lockKeys := [] },
      setTx_txs_self_reads _ _ _, fun hh => TxPhase.noConfusion hh⟩
  | putOk _ _ _ => exact False.elim hEnd
  | putDenied _ _ _ =>
    rename_i a infoa kk hTx hPhase hLock
    have ha : a = tx := hEnd
    subst ha
    refine ⟨{ infoa with phase := .Aborted, lockKeys := [] },
      setTx_txs_self_reads _ _ _, fun hh => TxPhase.noConfusion hh⟩
  | deleteOk _ _ _ _ => exact False.elim hEnd
  | deleteMissing _ _ _ _ => exact False.elim hEnd
  | deleteDenied _ _ _ =>
    rename_i a infoa kk hTx hPhase hLock
    have ha : a = tx := hEnd
    subst ha
    refine ⟨{ infoa with phase := .Aborted, lockKeys := [] },
      setTx_txs_self_reads _ _ _, fun hh => TxPhase.noConfusion hh⟩
  | scanOk _ _ _ => exact False.elim hEnd
  | scanDenied _ _ _ =>
    rename_i a infoa st en hTx hPhase hLock
    have ha : a = tx := hEnd
    subst ha
    refine ⟨{ infoa with phase := .Aborted, lockKeys := [] },
      setTx_txs_self_reads _ _ _, fun hh => TxPhase.noConfusion hh⟩
  | commit _ _ =>
    rename_i a infoa hTx hPhase
    have ha : a = tx := hEnd
    subst ha
    refine ⟨{ infoa with phase := .Committed, lockKeys := [] },
      setTx_txs_self_reads _ _ _, fun hh => TxPhase.noConfusion hh⟩
  | rollback _ _ =>
    rename_i a infoa hTx hPhase
    have ha : a = tx := hEnd
    subst ha
    refine ⟨{ infoa with phase := .Aborted, lockKeys := [] },
      setTx_txs_self_reads _ _ _, fun hh => TxPhase.noConfusion hh⟩
  | forceAbort _ _ =>
    rename_i a infoa hTx hPhase
    have ha : a = tx := hEnd
    subst ha
    refine ⟨{ infoa with phase := .Aborted, lockKeys := [] },
      setTx_txs_self_reads _ _ _, fun hh => TxPhase.noConfusion hh⟩
  | flushDb => exact False.elim hEnd
  | flushWal => exact False.elim hEnd
  | checkpoint _ _ => exact False.elim hEnd

/-- If `tx` is Active at the end of `mid` (started from a state
reached by an execution from the initial state), and the whole
`pre ++ mid` respects the no-wrap length bound, then no label
of `mid` ends `tx`: ending it would leave it non-Active, and
becoming Active again would need a `begin tx` whose counter
value exceeds every live id — in particular `tx` itself, which
was live (below the counter) at the seam. -/
theorem tx_not_ended_of_active {init : Content}
    {pre mid : List Label} {s₁ s₂ : State} {tx : TxId}
    (hPre : Execution (initialState init) pre s₁)
    (hMid : Execution s₁ mid s₂)
    (hActive : ∃ info, s₂.txs tx = some info ∧
      info.phase = .Active)
    (hBound : (pre ++ mid).length + 1 < 18446744073709551616) :
    ∀ l ∈ mid, ¬ labelEndsTx tx l := by
  intro l hl hEnd
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hl
  obtain ⟨sA, hExecA, hRestA⟩ := execution_append_split hMid
  obtain ⟨sB, hStepL, hExecB⟩ :
      ∃ sB, Step sA l sB ∧ Execution sB B s₂ := by
    cases hRestA with
    | cons h1 h2 => exact ⟨_, h1, h2⟩
  have hToB : Execution (initialState init) ((pre ++ A) ++ [l])
      sB :=
    execution_append (execution_append hPre hExecA)
      (Execution.cons hStepL Execution.nil)
  have hInitNext : (initialState init).nextTxId.toNat = 1 := rfl
  have hLenT : ((pre ++ A) ++ [l]).length =
      pre.length + A.length + 1 := by
    have e1 : ((pre ++ A) ++ [l]).length = (pre ++ A).length + [l].length := List.length_append
    have e2 : (pre ++ A).length = pre.length + A.length := List.length_append
    have e3 : [l].length = 1 := rfl
    omega
  have hLenB : (pre ++ (A ++ l :: B)).length =
      pre.length + A.length + 1 + B.length := by
    have e1 : (pre ++ (A ++ l :: B)).length = pre.length + (A ++ l :: B).length := List.length_append
    have e2 : (A ++ l :: B).length = A.length + (l :: B).length := List.length_append
    have e3 : (l :: B).length = B.length + 1 := List.length_cons
    omega
  obtain ⟨hBelowB, hLeB, -⟩ := counter_invariant_from hToB
    (by intro id info hh; simp [initialState] at hh)
    (by omega)
  obtain ⟨infoB, hB, hBNA⟩ := step_endsTx hStepL hEnd
  have hBelowTx : tx.toNat < sB.nextTxId.toNat :=
    hBelowB tx infoB hB
  obtain ⟨info₂, h₂, hA₂⟩ := hActive
  have hBeginMem : .begin tx ∈ B :=
    phase_active_only_via_begin hExecB
      (by
        intro info h1 h2
        have hEq : info = infoB :=
          Option.some.inj (h1.symm.trans hB)
        subst hEq
        exact hBNA h2)
      info₂ h₂ hA₂
  obtain ⟨C, D, rfl⟩ := List.append_of_mem hBeginMem
  obtain ⟨sC, hExecC, hRestC⟩ := execution_append_split hExecB
  obtain ⟨sD, hStepBegin, -⟩ :
      ∃ sD, Step sC (.begin tx) sD ∧ Execution sD D s₂ := by
    cases hRestC with
    | cons h1 h2 => exact ⟨_, h1, h2⟩
  have hBeginId : sC.nextTxId = tx := begin_step_inv hStepBegin
  have hLenC : (C ++ .begin tx :: D).length =
      C.length + 1 + D.length := by
    have e1 : (C ++ .begin tx :: D).length = C.length + (.begin tx :: D).length := List.length_append
    have e2 : (.begin tx :: D).length = D.length + 1 := List.length_cons
    omega
  obtain ⟨-, -, hGeC⟩ := counter_invariant_from hExecC hBelowB
    (by omega)
  have hTxNat : sC.nextTxId.toNat = tx.toNat := by
    rw [hBeginId]
  omega

/-- A read step's value is the pre-state content lookup at the
key, and after the step the reader holds the key (Shared, or
the Exclusive it already had). -/
theorem read_step_value {s s' : State} {l : Label}
    {tx : TxId} {k : Key} {v : Value}
    (hStep : Step s l s') (hRead : l.reads tx k v)
    (hNodup : NodupKeys s.content) :
    contentLookup s.content k = some v ∧
      ∃ m, (tx, m) ∈ holders s'.locks k := by
  cases hStep with
  | getOk _ _ _ =>
    rename_i a infoa kk hTx hPhase hLock
    cases hw : contentLookup s.content kk with
    | none =>
      rw [hw] at hRead
      exact False.elim hRead
    | some w =>
      rw [hw] at hRead
      obtain ⟨rfl, rfl, rfl⟩ := hRead
      rcases lockAcquire_self_shared s.locks a kk with hS | hX
      · exact ⟨hw, _, hS⟩
      · exact ⟨hw, _, hX⟩
  | scanOk _ _ _ =>
    rename_i a infoa st en hTx hPhase hLock
    obtain ⟨rfl, hMem⟩ := hRead
    refine ⟨contentLookup_of_mem_of_nodupKeys
      (mem_scanEntries.mp hMem).1 hNodup, ?_⟩
    rcases foldl_lockAcquire_holds a
        (Model.scanEntries s.content st en) s.locks (k, v) hMem with
      hS | hX
    · exact ⟨.Shared, hS⟩
    · exact ⟨.Exclusive, hX⟩
  | begin => exact False.elim hRead
  | getDenied _ _ _ => exact False.elim hRead
  | putOk _ _ _ => exact False.elim hRead
  | putDenied _ _ _ => exact False.elim hRead
  | deleteOk _ _ _ _ => exact False.elim hRead
  | deleteMissing _ _ _ _ => exact False.elim hRead
  | deleteDenied _ _ _ => exact False.elim hRead
  | scanDenied _ _ _ => exact False.elim hRead
  | commit _ _ => exact False.elim hRead
  | rollback _ _ => exact False.elim hRead
  | forceAbort _ _ => exact False.elim hRead
  | flushDb => exact False.elim hRead
  | flushWal => exact False.elim hRead
  | checkpoint _ _ => exact False.elim hRead

/-- A step whose label is a read does not change the content. -/
theorem step_content_eq_of_reads {s s' : State} {l : Label}
    {tx : TxId} {k : Key} {v : Value}
    (hStep : Step s l s') (hRead : l.reads tx k v) :
    s'.content = s.content := by
  cases hStep with
  | getOk _ _ _ => rfl
  | scanOk _ _ _ => rfl
  | begin => exact False.elim hRead
  | getDenied _ _ _ => exact False.elim hRead
  | putOk _ _ _ => exact False.elim hRead
  | putDenied _ _ _ => exact False.elim hRead
  | deleteOk _ _ _ _ => exact False.elim hRead
  | deleteMissing _ _ _ _ => exact False.elim hRead
  | deleteDenied _ _ _ => exact False.elim hRead
  | scanDenied _ _ _ => exact False.elim hRead
  | commit _ _ => exact False.elim hRead
  | rollback _ _ => exact False.elim hRead
  | forceAbort _ _ => exact False.elim hRead
  | flushDb => exact False.elim hRead
  | flushWal => exact False.elim hRead
  | checkpoint _ _ => exact False.elim hRead

/-- The transaction performing a read step is Active in the
step's pre-state. -/
theorem active_of_step_reads {s s' : State} {l : Label}
    {tx : TxId} {k : Key} {v : Value}
    (hStep : Step s l s') (hRead : l.reads tx k v) :
    ∃ info, s.txs tx = some info ∧ info.phase = .Active := by
  cases hStep with
  | getOk hTx hPhase _ =>
    rename_i a infoa kk hLock
    cases hw : contentLookup s.content kk with
    | none =>
      rw [hw] at hRead
      exact False.elim hRead
    | some w =>
      rw [hw] at hRead
      obtain ⟨rfl, -, -⟩ := hRead
      exact ⟨infoa, hTx, hPhase⟩
  | scanOk hTx hPhase _ =>
    rename_i a infoa st en hLock
    obtain ⟨rfl, -⟩ := hRead
    exact ⟨infoa, hTx, hPhase⟩
  | begin => exact False.elim hRead
  | getDenied _ _ _ => exact False.elim hRead
  | putOk _ _ _ => exact False.elim hRead
  | putDenied _ _ _ => exact False.elim hRead
  | deleteOk _ _ _ _ => exact False.elim hRead
  | deleteMissing _ _ _ _ => exact False.elim hRead
  | deleteDenied _ _ _ => exact False.elim hRead
  | scanDenied _ _ _ => exact False.elim hRead
  | commit _ _ => exact False.elim hRead
  | rollback _ _ => exact False.elim hRead
  | forceAbort _ _ => exact False.elim hRead
  | flushDb => exact False.elim hRead
  | flushWal => exact False.elim hRead
  | checkpoint _ _ => exact False.elim hRead

/-- Deliverable 3, corrected form (see the header: the
statement as originally assigned is FALSE — the duplicate-key
counterexample `no_nonrepeatable_reads_counterexample`, and
independently the id-reuse issue, which forces the no-wrap
bound): no non-repeatable reads along any execution from the
initial state whose initial content has distinct keys and
whose length respects the no-wrap bound.  Route: both read
values are content lookups at their pre-states; the first read
leaves the content unchanged and makes `tx` hold `k`; `tx`
stays live across `mid` (`tx_not_ended_of_active`), does not
write `k` there (the clause's own hypothesis), and the start
of `mid` is ConflictFree with the write-set linkage — so
read stability (deliverable 1, corrected form) equates the
two lookups. -/
theorem no_nonrepeatable_reads_of_execution {init : Content}
    {tr : List Label} {s : State}
    (h : Execution (initialState init) tr s)
    (hLen : tr.length + 1 < 18446744073709551616)
    (hNodup : NodupKeys init) :
    NoNonRepeatableReads tr := by
  intro pre l₁ mid l₂ post tx k v₁ v₂ hTr hR1 hR2 hNoOwn
  subst hTr
  obtain ⟨s₀, hPre, hRest⟩ := execution_append_split h
  obtain ⟨s₁, hStep₁, hRest₂⟩ :
      ∃ s₁, Step s₀ l₁ s₁ ∧
        Execution s₁ (mid ++ l₂ :: post) s := by
    cases hRest with
    | cons h1 h2 => exact ⟨_, h1, h2⟩
  obtain ⟨s₂, hMid, hRest₃⟩ := execution_append_split hRest₂
  obtain ⟨s₃, hStep₂, -⟩ :
      ∃ s₃, Step s₂ l₂ s₃ ∧ Execution s₃ post s := by
    cases hRest₃ with
    | cons h1 h2 => exact ⟨_, h1, h2⟩
  have hND0 : NodupKeys s₀.content :=
    execution_nodupKeys hPre hNodup
  have hPreFull : Execution (initialState init) (pre ++ [l₁])
      s₁ :=
    execution_append hPre (Execution.cons hStep₁ Execution.nil)
  have hND2 : NodupKeys s₂.content :=
    execution_nodupKeys (execution_append hPreFull hMid) hNodup
  obtain ⟨hVal₁, ⟨m₁, hHold₁⟩⟩ :=
    read_step_value hStep₁ hR1 hND0
  have hVal₂ : contentLookup s₂.content k = some v₂ :=
    (read_step_value hStep₂ hR2 hND2).1
  have hC₁ : contentLookup s₁.content k = some v₁ := by
    rw [step_content_eq_of_reads hStep₁ hR1]
    exact hVal₁
  obtain ⟨info₂, hTx₂, hAct₂⟩ := active_of_step_reads hStep₂ hR2
  have hLen1 : ((pre ++ [l₁]) ++ mid).length =
      pre.length + mid.length + 1 := by
    have e1 : ((pre ++ [l₁]) ++ mid).length = (pre ++ [l₁]).length + mid.length := List.length_append
    have e2 : (pre ++ [l₁]).length = pre.length + [l₁].length := List.length_append
    have e3 : [l₁].length = 1 := rfl
    omega
  have hLenTr : (pre ++ l₁ :: (mid ++ l₂ :: post)).length =
      pre.length + mid.length + post.length + 2 := by
    have e1 : (pre ++ l₁ :: (mid ++ l₂ :: post)).length = pre.length + (l₁ :: (mid ++ l₂ :: post)).length := List.length_append
    have e2 : (l₁ :: (mid ++ l₂ :: post)).length = (mid ++ l₂ :: post).length + 1 := List.length_cons
    have e3 : (mid ++ l₂ :: post).length = mid.length + (l₂ :: post).length := List.length_append
    have e4 : (l₂ :: post).length = post.length + 1 := List.length_cons
    omega
  have hNoEnd : ∀ l ∈ mid, ¬ labelEndsTx tx l :=
    tx_not_ended_of_active hPreFull hMid ⟨info₂, hTx₂, hAct₂⟩
      (by omega)
  have hStab : contentLookup s₂.content k =
      contentLookup s₁.content k :=
    read_stability_of_writeSetHeld hMid ⟨m₁, hHold₁⟩ hNoEnd
      hNoOwn (conflictFree_of_execution hPreFull)
      (writeSetHeld_of_execution hPreFull
        (writeSetHeld_initial init))
  rw [hStab, hC₁] at hVal₂
  simpa using hVal₂

end JomoDB.Proofs

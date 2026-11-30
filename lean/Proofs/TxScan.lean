/-
Stage 4 — Tx discipline audit, item 3: `Tx.scanRange`
(TODO-PROOF.md, Stage 4).

This module proves the model-level half of the scan audit:

  * `mem_scanEntries`: the membership characterisation of the
    model's scan result (`Model.scanEntries` is a filter over
    the content with the `[start, end_)` range test, empty
    bounds unbounded — decision D6).
  * `scanOk_locks_all_returned`: a successful scan step locks
    (Shared, or the Exclusive it already held) EVERY key it
    returns.
  * `scanOk_locks_only_returned`: a successful scan step
    changes NO lock entry for any key it does not return.
    This is the machine-checked phantom boundary at the lock
    level: a key absent from the content (not yet inserted)
    is not among the returned entries, so the scan takes no
    lock on it, and a later insert of it conflicts with
    nothing.
  * `scanDenied_post`: a denied step's post-state is exactly
    the abort procedure's state (`abortState`).

The code-level half of the audit (the correspondence of
`Tx.scanRange` / `Tree.scanRangeVisit` to the model's
`scanOk` / `scanDenied` steps) is by inspection of
`JomoDB/Tx.lean` and `JomoDB/Tree.lean`; see TODO-PROOF.md,
Stage 4 item 3.
-/
import Proofs.Model
import Proofs.LockManager

namespace JomoDB.Proofs

open JomoDB
open JomoDB.Proofs.Model

-- ------------------------------------------------------------------
-- 1. Membership characterisation of `scanEntries`.
-- ------------------------------------------------------------------

/-- Membership in the model's scan result is membership in the
content plus the `[start, end_)` range test, with an empty
bound unbounded on its side (D6). -/
theorem mem_scanEntries {c : Content} {start end_ : Key}
    {e : Key × Value} :
    e ∈ Model.scanEntries c start end_ ↔
      e ∈ c ∧ (start.isEmpty ∨ compareBytes start e.1 ≤ 0) ∧
        (end_.isEmpty ∨ compareBytes e.1 end_ < 0) := by
  unfold Model.scanEntries
  rw [List.mem_filter]
  constructor
  · rintro ⟨hc, h⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ⟨hc, h.1, h.2⟩
  · rintro ⟨hc, h1, h2⟩
    refine ⟨hc, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨h1, h2⟩

-- ------------------------------------------------------------------
-- Fold lemmas for the scan's lock fold.
--
-- The `scanOk` post-state's lock table is
-- `(scanEntries …).foldl (fun ls e => lockAcquire ls tx e.1
-- .Shared) s.locks`.  All acquires in the fold are Shared
-- acquires by the scanner itself.
-- ------------------------------------------------------------------

/-- A Shared acquire by `tx` on `k` leaves `tx` holding `k`:
Shared if it was not (or already Shared-) holding it, and the
pre-existing Exclusive entry is never downgraded. -/
theorem lockAcquire_shared_holds_self (locks : LockTable)
    (tx : TxId) (k : Key) :
    (tx, .Shared) ∈ holders (lockAcquire locks tx k .Shared) k ∨
      (tx, .Exclusive) ∈ holders (lockAcquire locks tx k .Shared) k := by
  rw [lockAcquire_holders_self]
  unfold listAcquire
  by_cases hself : (holders locks k).any (fun p => p.1 == tx) = true
  · rw [if_pos hself, map_updEntry_shared]
    obtain ⟨⟨a, m⟩, hp, hpf⟩ := List.any_eq_true.mp hself
    have hptx : a = tx := by simpa using hpf
    subst hptx
    cases m with
    | Shared => exact Or.inl hp
    | Exclusive => exact Or.inr hp
  · rw [if_neg hself]
    exact Or.inl (List.mem_append_right _ (by simp))

/-- A Shared acquire by `tx` (on any key) preserves `tx`'s
existing holding of any key, with the mode unchanged: at the
acquired key the Shared update is the identity on holder
entries (`updEntry_shared`), at other keys nothing changes. -/
theorem lockAcquire_shared_preserves {locks : LockTable}
    {tx : TxId} {k k' : Key} {m : LockMode}
    (h : (tx, m) ∈ holders locks k) :
    (tx, m) ∈ holders (lockAcquire locks tx k' .Shared) k := by
  by_cases hk : (k == k') = true
  · have hkk : k = k' := by simpa using hk
    subst hkk
    rw [lockAcquire_holders_self]
    unfold listAcquire
    by_cases hself : (holders locks k).any (fun p => p.1 == tx) = true
    · rw [if_pos hself, map_updEntry_shared]; exact h
    · rw [if_neg hself]
      exact List.mem_append_left _ h
  · have hkf : (k == k') = false := by
      cases e : (k == k') with
      | true => exact absurd e hk
      | false => rfl
    rw [lockAcquire_holders_other hkf]; exact h

/-- Disjunctive form of preservation, for the scan fold: if
`tx` holds `k` in either mode, it still holds `k` in the same
alternative after a Shared acquire on any key. -/
theorem lockAcquire_shared_preserves_or {locks : LockTable}
    {tx : TxId} {k k' : Key}
    (h : (tx, .Shared) ∈ holders locks k ∨
      (tx, .Exclusive) ∈ holders locks k) :
    (tx, .Shared) ∈ holders (lockAcquire locks tx k' .Shared) k ∨
      (tx, .Exclusive) ∈ holders (lockAcquire locks tx k' .Shared) k := by
  rcases h with h | h
  · exact Or.inl (lockAcquire_shared_preserves h)
  · exact Or.inr (lockAcquire_shared_preserves h)

/-- Folding Shared acquires over a list preserves an existing
holding of any key. -/
theorem foldl_lockAcquire_preserves {tx : TxId} {k : Key}
    (l : List (Key × Value)) (locks : LockTable)
    (h : (tx, .Shared) ∈ holders locks k ∨
      (tx, .Exclusive) ∈ holders locks k) :
    (tx, .Shared) ∈
        holders (l.foldl (fun ls e => lockAcquire ls tx e.1 .Shared)
          locks) k ∨
      (tx, .Exclusive) ∈
        holders (l.foldl (fun ls e => lockAcquire ls tx e.1 .Shared)
          locks) k := by
  induction l generalizing locks with
  | nil => exact h
  | cons e l ih =>
    simp only [List.foldl_cons]
    exact ih _ (lockAcquire_shared_preserves_or h)

/-- Folding Shared acquires over a list makes the scanner hold
every listed key. -/
theorem foldl_lockAcquire_holds (tx : TxId)
    (l : List (Key × Value)) (locks : LockTable) :
    ∀ e ∈ l,
      (tx, .Shared) ∈
          holders (l.foldl (fun ls e => lockAcquire ls tx e.1 .Shared)
            locks) e.1 ∨
        (tx, .Exclusive) ∈
          holders (l.foldl (fun ls e => lockAcquire ls tx e.1 .Shared)
            locks) e.1 := by
  induction l generalizing locks with
  | nil => intro e he; simp at he
  | cons a0 l ih =>
    intro e he
    simp only [List.foldl_cons]
    rw [List.mem_cons] at he
    rcases he with rfl | he
    · -- First acquire `a0.1`, then the rest of the fold
      -- preserves the holding.
      exact foldl_lockAcquire_preserves l _
        (lockAcquire_shared_holds_self locks tx e.1)
    · exact ih _ e he

/-- Folding Shared acquires over a list touches no key that is
not listed: the holder list of an unlisted key is unchanged.
This is the lock-level phantom boundary. -/
theorem foldl_lockAcquire_other (tx : TxId)
    (l : List (Key × Value)) (locks : LockTable) {k : Key}
    (hk : k ∉ l.map Prod.fst) :
    holders (l.foldl (fun ls e => lockAcquire ls tx e.1 .Shared)
      locks) k = holders locks k := by
  induction l generalizing locks with
  | nil => rfl
  | cons a0 l ih =>
    simp only [List.foldl_cons, List.map_cons, List.mem_cons] at *
    have hk0 : k ≠ a0.1 := by
      intro hkc
      exact hk (Or.inl (by rw [hkc]))
    have hkl : k ∉ l.map Prod.fst := fun h => hk (Or.inr h)
    rw [ih _ hkl]
    have hkf : (k == a0.1) = false := by simp [hk0]
    exact lockAcquire_holders_other hkf

-- ------------------------------------------------------------------
-- 2. A successful scan locks every returned key.
-- ------------------------------------------------------------------

/-- After a `Step.scanOk` step, every returned key is locked
by the scanner (Shared, or the Exclusive it already held —
a Shared acquire never downgrades). The step here is stated
through the `Step` relation itself: inversion leaves only
the `scanOk` constructor, whose post-state lock table is the
fold of `lockAcquire` over the returned entries. -/
theorem scanOk_locks_all_returned {s s' : State} {tx : TxId}
    {start end_ : Key}
    (h : Step s (.scan tx start end_
      (Model.scanEntries s.content start end_)) s') :
    ∀ e ∈ Model.scanEntries s.content start end_,
      (tx, .Shared) ∈ Model.holders s'.locks e.1 ∨
        (tx, .Exclusive) ∈ Model.holders s'.locks e.1 := by
  cases h
  exact foldl_lockAcquire_holds tx _ _

-- ------------------------------------------------------------------
-- 3. A successful scan locks ONLY returned keys (phantom
-- boundary).
-- ------------------------------------------------------------------

/-- After a `Step.scanOk` step, the lock entry of any key NOT
among the returned entries' keys is exactly what it was
before the step: the scan takes no lock on keys it does not
return — in particular not on keys absent from the content
(not yet inserted), which is exactly where phantoms enter. -/
theorem scanOk_locks_only_returned {s s' : State} {tx : TxId}
    {start end_ : Key}
    (h : Step s (.scan tx start end_
      (Model.scanEntries s.content start end_)) s') {k : Key}
    (hk : k ∉ (Model.scanEntries s.content start end_).map Prod.fst) :
    s'.locks k = s.locks k := by
  cases h
  show holders
      ((Model.scanEntries s.content start end_).foldl
        (fun ls e => lockAcquire ls tx e.1 .Shared) s.locks) k =
    holders s.locks k
  exact foldl_lockAcquire_other tx _ _ hk

-- ------------------------------------------------------------------
-- 4. A denied scan's post-state is the abort state.
-- ------------------------------------------------------------------

/-- Inversion on a denied step (the label `Step.scanDenied`
produces): whatever denied constructor derived it — `scanDenied`
included — the post-state is exactly `abortState s tx info`,
for the `info` the pre-state records for `tx`. Definitional
in the sense that every denied constructor's target is that
term; the proof is case analysis on the derivation plus the
uniqueness of `info` from `s.txs tx`. -/
theorem scanDenied_post {s s' : State} {tx : TxId} {info : TxInfo}
    (hTx : s.txs tx = some info)
    (h : Step s (.denied tx) s') :
    s' = Model.abortState s tx info := by
  cases h with
  | getDenied hTx' _ _ =>
    have : info = ‹TxInfo› := by
      have h2 : s.txs tx = some ‹TxInfo› := hTx'
      rw [hTx] at h2
      exact Option.some.inj h2
    subst this; rfl
  | putDenied hTx' _ _ =>
    have h2 : s.txs tx = some ‹TxInfo› := hTx'
    rw [hTx] at h2
    have : info = ‹TxInfo› := Option.some.inj h2
    subst this; rfl
  | deleteDenied hTx' _ _ =>
    have h2 : s.txs tx = some ‹TxInfo› := hTx'
    rw [hTx] at h2
    have : info = ‹TxInfo› := Option.some.inj h2
    subst this; rfl
  | scanDenied hTx' _ _ =>
    have h2 : s.txs tx = some ‹TxInfo› := hTx'
    rw [hTx] at h2
    have : info = ‹TxInfo› := Option.some.inj h2
    subst this; rfl

end JomoDB.Proofs

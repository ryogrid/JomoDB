/-
Round 7 (Stage 5) — segment-level lookup facts assembled from
`Proofs/RecoveryFacts.lean`.

Two groups of results:

* The committed-state fold over a whole record list
  (`committedStateFrom`) is characterized per key: either the
  key's value is the after-image of its LAST committed Update
  in the list, or no committed Update touches it and the value
  is the base content's value.

* The first-before collection (`firstBefores`) is
  characterized per entry: an entry `(k, b)` collected under
  the side condition that no committed Update of `k` occurs in
  the segment comes from the FIRST Update of `k` in the
  segment, that Update is a loser (its writer is not committed
  in the whole prefix), and `b` is its before-image.
  Contrapositively, a key absent from the collection has no
  Update at all in the segment once committed Updates are
  excluded.
-/
import Proofs.Model
import Proofs.RecoveryFacts

namespace JomoDB.Proofs.SegmentFacts

open JomoDB
open JomoDB.Proofs.Model
open JomoDB.Proofs.RecoveryFacts

-- ------------------------------------------------------------------
-- Section 1: the committed-state fold, per key.
-- ------------------------------------------------------------------

/-- If some record of `recs` is a committed Update of `k`,
then `k`'s value in the committed state is the after-image
of the LAST such record: the list splits as `pre ++ r :: suf`
with `r` a committed Update of `k`, no committed Update of
`k` in `suf`, and the lookup equal to `r.after`. -/
theorem committedStateFrom_lookup_last (base : Content)
    (recs : List LogRecord) (k : Key)
    (h : ∃ r ∈ recs, committedUpdateFor recs r k) :
    ∃ pre r suf, recs = pre ++ r :: suf ∧
      committedUpdateFor recs r k ∧
      (∀ r' ∈ suf, ¬ committedUpdateFor recs r' k) ∧
      contentLookup (committedStateFrom base recs) k = r.after := by
  obtain ⟨pre, r, suf, hseg, hc, hsuf⟩ :=
    exists_last_committedUpdateFor recs k recs h
  refine ⟨pre, r, suf, hseg, hc, hsuf, ?_⟩
  have heq : committedStateFrom base recs =
      (pre ++ r :: suf).foldl (applyCommitted recs) base := by
    show recs.foldl (applyCommitted recs) base = _
    rw [hseg]
  rw [heq]
  exact lookup_foldl_applyCommitted_last recs k pre suf r base hc hsuf

/-- If no record of `recs` is a committed Update of `k`, the
committed-state fold leaves `k`'s value at its base value. -/
theorem committedStateFrom_lookup_of_none (base : Content)
    (recs : List LogRecord) (k : Key)
    (h : ∀ r ∈ recs, ¬ committedUpdateFor recs r k) :
    contentLookup (committedStateFrom base recs) k =
      contentLookup base k := by
  unfold committedStateFrom
  exact lookup_foldl_applyCommitted_of_none recs k recs base h

/-- The disjunctive combination: for every key, the committed
state either takes the last-committed form or the base form. -/
theorem committedStateFrom_lookup_cases (base : Content)
    (recs : List LogRecord) (k : Key) :
    (∃ pre r suf, recs = pre ++ r :: suf ∧
      committedUpdateFor recs r k ∧
      (∀ r' ∈ suf, ¬ committedUpdateFor recs r' k) ∧
      contentLookup (committedStateFrom base recs) k = r.after) ∨
    contentLookup (committedStateFrom base recs) k =
      contentLookup base k := by
  by_cases hex : ∃ r ∈ recs, committedUpdateFor recs r k
  · exact Or.inl (committedStateFrom_lookup_last base recs k hex)
  · refine Or.inr (committedStateFrom_lookup_of_none base recs k ?_)
    intro r hr hcuf
    exact hex ⟨r, hr, hcuf⟩

-- ------------------------------------------------------------------
-- Section 2: auxiliary facts about the first-before fold.
-- ------------------------------------------------------------------

/-- The first-before step only appends, never removes: an
entry already in the accumulator survives the whole fold. -/
theorem mem_foldl_firstBeforeStep_of_mem (recs : List LogRecord) :
    ∀ (seg : List LogRecord) (acc : List (Key × Option Value))
      (x : Key × Option Value),
      x ∈ acc → x ∈ seg.foldl (firstBeforeStep recs) acc := by
  intro seg
  induction seg with
  | nil =>
    intro acc x h
    exact h
  | cons r rs ih =>
    intro acc x h
    simp only [List.foldl_cons]
    apply ih
    by_cases hc : (r.type == .Update && !committedIn recs r.txId &&
        !(acc.any (fun e => e.1 == r.key))) = true
    · rw [firstBeforeStep_of_loser_new recs acc r hc]
      exact List.mem_append.mpr (Or.inl h)
    · rw [firstBeforeStep_of_not recs acc r hc]
      exact h

/-- Entries of a list whose key list is `Nodup` are determined
by their key: two entries with the same key coincide in their
value component. -/
theorem eq_of_mem_of_mem_of_nodup_map_fst
    {L : List (Key × Option Value)} {k : Key}
    {b b' : Option Value}
    (hnd : (L.map Prod.fst).Nodup)
    (h1 : (k, b) ∈ L) (h2 : (k, b') ∈ L) : b = b' := by
  induction L with
  | nil => simp at h1
  | cons e es ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnotin, hndes⟩ := hnd
    cases List.mem_cons.mp h1 with
    | inl he1 =>
      cases List.mem_cons.mp h2 with
      | inl he2 =>
        have hb : b = e.2 := congrArg Prod.snd he1
        have hb' : b' = e.2 := congrArg Prod.snd he2
        rw [hb, hb']
      | inr h2' =>
        exfalso
        have hk : e.1 = k := congrArg Prod.fst he1.symm
        have hmem : k ∈ es.map Prod.fst :=
          List.mem_map.mpr ⟨(k, b'), h2', rfl⟩
        rw [← hk] at hmem
        exact hnotin hmem
    | inr h1' =>
      cases List.mem_cons.mp h2 with
      | inl he2 =>
        exfalso
        have hk : e.1 = k := congrArg Prod.fst he2.symm
        have hmem : k ∈ es.map Prod.fst :=
          List.mem_map.mpr ⟨(k, b), h1', rfl⟩
        rw [← hk] at hmem
        exact hnotin hmem
      | inr h2' => exact ih hndes h1' h2'

/-- The generalized form of `firstBefores_first_update`, by
induction over the segment with the accumulator generalized:
a collected entry for `k` — under the hypothesis that no
record of the segment is a committed Update of `k` — comes
from the first Update of `k` in the segment, which is a loser
Update whose before-image is the collected value. -/
theorem firstBeforesFrom_first_update (recs : List LogRecord) :
    ∀ (seg : List LogRecord) (acc : List (Key × Option Value))
      (k : Key) (b : Option Value),
      (acc.map Prod.fst).Nodup →
      k ∉ acc.map Prod.fst →
      (k, b) ∈ seg.foldl (firstBeforeStep recs) acc →
      (∀ r ∈ seg, ¬ committedUpdateFor recs r k) →
      ∃ pre r suf, seg = pre ++ r :: suf ∧
        r.type = .Update ∧ committedIn recs r.txId = false ∧
        r.key = k ∧ r.before = b ∧
        (∀ r' ∈ pre, r'.type ≠ .Update ∨ r'.key ≠ k) := by
  intro seg
  induction seg with
  | nil =>
    intro acc k b _hnd hknot hmem _hnone
    simp only [List.foldl_nil] at hmem
    exact absurd (List.mem_map.mpr ⟨(k, b), hmem, rfl⟩) hknot
  | cons r₀ rs ih =>
    intro acc k b hnd hknot hmem hnone
    simp only [List.foldl_cons] at hmem
    have hnone_rs : ∀ r ∈ rs, ¬ committedUpdateFor recs r k :=
      fun r hr => hnone r (List.mem_cons_of_mem r₀ hr)
    by_cases hc : (r₀.type == .Update && !committedIn recs r₀.txId &&
        !(acc.any (fun e => e.1 == r₀.key))) = true
    · -- The step for `r₀` fires: the accumulator grows by
      -- `(r₀.key, r₀.before)`.
      have hstep : firstBeforeStep recs acc r₀ =
          acc ++ [(r₀.key, r₀.before)] :=
        firstBeforeStep_of_loser_new recs acc r₀ hc
      rw [hstep] at hmem
      have hnd' : ((acc ++ [(r₀.key, r₀.before)]).map Prod.fst).Nodup := by
        have h1 := nodup_firstBeforesFrom recs [r₀] acc hnd
        simp only [List.foldl_cons, List.foldl_nil] at h1
        rw [hstep] at h1
        exact h1
      by_cases hkk : r₀.key = k
      · -- `r₀` itself is the first Update of `k`: both the
        -- appended entry and `(k, b)` survive to the final
        -- fold, whose keys are `Nodup`, so they coincide.
        subst hkk
        have ht : r₀.type = .Update := by
          have hcc := hc
          rw [Bool.and_eq_true, Bool.and_eq_true] at hcc
          exact beq_iff_eq.mp hcc.1.1
        have hcomm : committedIn recs r₀.txId = false := by
          have hcc := hc
          rw [Bool.and_eq_true, Bool.and_eq_true] at hcc
          have h1 := hcc.1.2
          cases hcc2 : committedIn recs r₀.txId with
          | false => rfl
          | true =>
            rw [hcc2] at h1
            simp at h1
        have hmem_before : (r₀.key, r₀.before) ∈
            rs.foldl (firstBeforeStep recs) (acc ++ [(r₀.key, r₀.before)]) :=
          mem_foldl_firstBeforeStep_of_mem recs rs _ _
            (List.mem_append.mpr (Or.inr (List.mem_singleton_self _)))
        have hndfin := nodup_firstBeforesFrom recs rs _ hnd'
        have hbeq : b = r₀.before :=
          eq_of_mem_of_mem_of_nodup_map_fst hndfin hmem hmem_before
        exact ⟨[], r₀, rs, rfl, ht, hcomm, rfl, hbeq.symm,
          fun r' hr' => by simp at hr'⟩
      · -- `r₀` writes a different key: recurse, with `r₀`
        -- becoming the head of the witness prefix.
        have hknot' : k ∉ (acc ++ [(r₀.key, r₀.before)]).map Prod.fst := by
          rw [List.map_append]
          simp only [List.map_cons, List.map_nil]
          intro hmemk
          cases List.mem_append.mp hmemk with
          | inl hacc => exact hknot hacc
          | inr hsingle =>
            rw [List.mem_singleton] at hsingle
            exact hkk hsingle.symm
        obtain ⟨pre, r, suf, hseg, ht, hcomm, hk, hb, hpre⟩ :=
          ih _ k b hnd' hknot' hmem hnone_rs
        refine ⟨r₀ :: pre, r, suf, ?_, ht, hcomm, hk, hb, ?_⟩
        · simp only [hseg, List.cons_append]
        · intro r' hr'
          cases List.mem_cons.mp hr' with
          | inl he =>
            subst he
            exact Or.inr hkk
          | inr hmempre => exact hpre r' hmempre
    · -- The step for `r₀` does not fire: recurse with the
      -- accumulator unchanged; `r₀` cannot be an Update of
      -- `k`, or the step would have fired.
      have hstep : firstBeforeStep recs acc r₀ = acc :=
        firstBeforeStep_of_not recs acc r₀ hc
      rw [hstep] at hmem
      obtain ⟨pre, r, suf, hseg, ht, hcomm, hk, hb, hpre⟩ :=
        ih acc k b hnd hknot hmem hnone_rs
      have hr₀ : r₀.type ≠ .Update ∨ r₀.key ≠ k := by
        by_cases htU : r₀.type = .Update
        · refine Or.inr ?_
          intro hkU
          -- `r₀` is an Update of `k`; the no-committed
          -- hypothesis forces its writer to be uncommitted,
          -- and `k ∉ acc` keys forces the `any` check to
          -- fail, so the step would have fired —
          -- contradiction.
          have hcomm : committedIn recs r₀.txId = false := by
            cases hcc2 : committedIn recs r₀.txId with
            | false => rfl
            | true =>
              exfalso
              exact hnone r₀ List.mem_cons_self
                ⟨htU, hcc2, hkU⟩
          have haf : acc.any (fun e => e.1 == r₀.key) = false := by
            cases hany : acc.any (fun e => e.1 == r₀.key) with
            | false => rfl
            | true =>
              exfalso
              obtain ⟨e, heacc, he1⟩ := List.any_eq_true.mp hany
              have hmemk : k ∈ acc.map Prod.fst := by
                apply List.mem_map.mpr ⟨e, heacc, ?_⟩
                rw [beq_iff_eq.mp he1, hkU]
              exact hknot hmemk
          have hfire : (r₀.type == .Update &&
              !committedIn recs r₀.txId &&
              !(acc.any (fun e => e.1 == r₀.key))) = true := by
            rw [Bool.and_eq_true, Bool.and_eq_true]
            refine ⟨⟨beq_iff_eq.mpr htU, ?_⟩, ?_⟩
            · simp [hcomm]
            · simp [haf]
          exact absurd hfire hc
        · exact Or.inl htU
      refine ⟨r₀ :: pre, r, suf, ?_, ht, hcomm, hk, hb, ?_⟩
      · simp only [hseg, List.cons_append]
      · intro r' hr'
        cases List.mem_cons.mp hr' with
        | inl he =>
          subst he
          exact hr₀
        | inr hmempre => exact hpre r' hmempre

-- ------------------------------------------------------------------
-- Section 3: the first-before collection, per key.
-- ------------------------------------------------------------------

/-- MAIN: an entry `(k, b)` of `firstBefores recs seg`, under
the hypothesis that no record of `seg` is a committed Update
of `k`, comes from the FIRST Update of `k` in `seg`: the
segment splits as `pre ++ r :: suf` where `r` is a loser
Update of `k` with `r.before = b`, and no record of `pre` is
an Update of `k` at all. -/
theorem firstBefores_first_update (recs seg : List LogRecord)
    (k : Key) (b : Option Value)
    (hmem : (k, b) ∈ firstBefores recs seg)
    (hnone : ∀ r ∈ seg, ¬ committedUpdateFor recs r k) :
    ∃ pre r suf, seg = pre ++ r :: suf ∧
      r.type = .Update ∧ committedIn recs r.txId = false ∧
      r.key = k ∧ r.before = b ∧
      (∀ r' ∈ pre, r'.type ≠ .Update ∨ r'.key ≠ k) :=
  firstBeforesFrom_first_update recs seg [] k b (by simp) (by simp)
    hmem hnone

/-- If `k` is not among the collected keys of
`firstBefores recs seg` and no record of `seg` is a committed
Update of `k`, then no record of `seg` is an Update of `k`
at all: a loser Update of `k` would have been collected
(`mem_firstBefores_keys`), and a committed one is excluded
by hypothesis. -/
theorem firstBefores_no_update_of_not_mem (recs seg : List LogRecord)
    (k : Key)
    (hnot : k ∉ (firstBefores recs seg).map Prod.fst)
    (hnone : ∀ r ∈ seg, ¬ committedUpdateFor recs r k) :
    ∀ r ∈ seg, r.type ≠ .Update ∨ r.key ≠ k := by
  intro r hr
  by_cases htU : r.type = .Update
  · refine Or.inr ?_
    intro hkU
    have hcomm : committedIn recs r.txId = false := by
      cases hcc2 : committedIn recs r.txId with
      | false => rfl
      | true =>
        exfalso
        exact hnone r hr ⟨htU, hcc2, hkU⟩
    have hmem : k ∈ (firstBefores recs seg).map Prod.fst :=
      (mem_firstBefores_keys recs seg k).mpr ⟨r, hr, htU, hcomm, hkU⟩
    exact absurd hmem hnot
  · exact Or.inl htU

end JomoDB.Proofs.SegmentFacts

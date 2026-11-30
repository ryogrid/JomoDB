import Proofs.TreeInv
import Proofs.TreeCorrect
import Proofs.CompareOrder

namespace JomoDB.Proofs

open JomoDB

/-!
# `Tree.leafLowerBound`: the pure binary-search characterization

This module discharges the pure (non-IO) half of Cluster D item 1
(`leafLowerBound_eq`, `TODO-PROOF.md`): the slot `Tree.get`'s
in-page step obtains from `Tree.leafLowerBound img key` is the first
slot of the sorted leaf key sequence whose key is not strictly below
`key` (i.e. `KeyLe key keyᵢ`), or `cellCount img` when no slot is.

The only hypothesis is `LeafSorted img`; no page-layout invariant
(`CellInv`), buffer-pool state, or IO execution is involved.

What is proved here is the *loop* characterization only.  The
IO-level refinement (buffer pool, the guard-held page image, the use
of the slot inside `Tree.get`) remains Cluster D / Stage 5-6 work;
see the closing section.
-/

-- ------------------------------------------------------------------
-- § Key-order facts at the `KeyLt` / `KeyLe` level
-- ------------------------------------------------------------------

/-- Strict key order is transitive. -/
theorem keyLt_trans {a b c : ByteArray} (h1 : KeyLt a b) (h2 : KeyLt b c) :
    KeyLt a c := by
  rw [keyLt_compareLinOrder] at h1 h2 ⊢
  exact compareLinOrder.lt_trans h1 h2

/-- Non-strict key order is transitive. -/
theorem keyLe_trans {a b c : ByteArray} (h1 : KeyLe a b) (h2 : KeyLe b c) :
    KeyLe a c := by
  rw [keyLe_compareLinOrder] at h1 h2 ⊢
  exact compareLinOrder.le_trans h1 h2

/-- Strict order implies non-strict order. -/
theorem keyLe_of_keyLt {a b : ByteArray} (h : KeyLt a b) : KeyLe a b := by
  rw [keyLt_compareLinOrder] at h
  rw [keyLe_compareLinOrder]
  exact compareLinOrder.le_of_lt h

/-- A key is not strictly below itself. -/
theorem keyLt_irrefl (a : ByteArray) : ¬ KeyLt a a := by
  rw [keyLt_compareLinOrder]
  exact compareLinOrder.lt_irrefl a

/-- `KeyLt a b` and `KeyLe b a` are incompatible. -/
theorem keyLt_not_keyLe_rev {a b : ByteArray} (h : KeyLt a b) : ¬ KeyLe b a := by
  rw [keyLt_compareLinOrder] at h
  rw [keyLe_compareLinOrder]
  exact compareLinOrder.not_le_of_lt h

/-- Failure of strict order gives the opposite non-strict order. -/
theorem keyLe_of_not_keyLt {a b : ByteArray} (h : ¬ KeyLt a b) : KeyLe b a := by
  rw [keyLe_compareLinOrder]
  exact compareLinOrder.le_of_not_lt (fun hlt => h ((keyLt_compareLinOrder a b).mpr hlt))

/-- `KeyLe a b` is "not `b < a`". -/
theorem keyLe_iff_not_keyLt (a b : ByteArray) : KeyLe a b ↔ ¬ KeyLt b a := by
  rw [keyLe_compareLinOrder, keyLt_compareLinOrder]
  constructor
  · intro hle hlt
    exact (compareLinOrder.lt_iff.mp hlt).2 hle
  · intro h
    exact compareLinOrder.le_of_not_lt h

/-- `compareBytes a a = 0`. -/
theorem compareBytes_self (a : ByteArray) : compareBytes a a = 0 := by
  rw [compareBytes_eq_lexCmp, lexCmp_self]

/-- `compareBytes a b = 0` forces equality of the keys. -/
theorem key_eq_of_compareBytes_eq_zero {a b : ByteArray}
    (h : compareBytes a b = 0) : a = b := by
  apply cmpLe_antisymm
  · omega
  · have hswap : compareBytes b a = -(compareBytes a b) := by
      rw [compareBytes_eq_lexCmp b a, compareBytes_eq_lexCmp a b, lexCmp_swap]
    rw [hswap, h]
    omega

-- ------------------------------------------------------------------
-- § Slot keys, sortedness as an index condition, and uniqueness
-- ------------------------------------------------------------------

/-- The key of slot `i` of a leaf page image. -/
abbrev leafKey (img : ByteArray) (i : Nat) : ByteArray :=
  (TreePage.leafCell img i).key

/-- The value of slot `i` of a leaf page image. -/
abbrev leafVal (img : ByteArray) (i : Nat) : ByteArray :=
  (TreePage.leafCell img i).value

/-- The `i`-th entry of `leafSeq` is the pair of the `i`-th leaf cell's
key and value. -/
theorem leafSeq_getElem (img : ByteArray) {i : Nat}
    (h : i < (leafSeq img).length) :
    (leafSeq img)[i] = (leafKey img i, leafVal img i) := by
  have h2 : i < TreePage.cellCount img := by simpa [leafSeq] using h
  have hseq : (leafSeq img)[i]? = some (leafKey img i, leafVal img i) := by
    unfold leafSeq leafKey leafVal
    rw [List.getElem?_map]
    rw [List.getElem?_range h2]
    rfl
  exact (List.getElem?_eq_some_iff.mp hseq).2

/-- The `i`-th key of `leafKeys` is the `i`-th leaf cell's key. -/
theorem leafKeys_getElem (img : ByteArray) {i : Nat}
    (h : i < (leafKeys img).length) :
    (leafKeys img)[i] = leafKey img i := by
  have h2 : i < (leafSeq img).length := by simpa [leafKeys] using h
  have hseq : (leafKeys img)[i]? = some (leafKey img i) := by
    unfold leafKeys leafKey
    rw [List.getElem?_map]
    rw [List.getElem?_eq_getElem h2, leafSeq_getElem img h2]
    rfl
  exact (List.getElem?_eq_some_iff.mp hseq).2

/-- `LeafSorted` as the index-wise strict order of leaf keys. -/
theorem sortedIdx_of_leafSorted (img : ByteArray) (hsorted : LeafSorted img) :
    ∀ i j, i < j → j < TreePage.cellCount img →
      KeyLt (leafKey img i) (leafKey img j) := by
  intro i j hij hj
  have hlenj : j < (leafKeys img).length := by
    rw [leafKeys_length]; exact hj
  have hleni : i < (leafKeys img).length := Nat.lt_trans hij hlenj
  have hp := (List.pairwise_iff_getElem.mp
    (show (leafKeys img).Pairwise KeyLt from hsorted)) i j hleni hlenj hij
  rwa [leafKeys_getElem img hleni, leafKeys_getElem img hlenj] at hp

/-- A list strictly ordered by `KeyLt` has no duplicate keys. -/
theorem nodup_of_pairwise_keyLt : ∀ l : List ByteArray,
    l.Pairwise KeyLt → l.Nodup
  | [], _ => by simp
  | _ :: t, h => by
    rw [List.pairwise_cons] at h
    exact List.nodup_cons.mpr
      ⟨fun ha => keyLt_irrefl _ (h.1 _ ha), nodup_of_pairwise_keyLt t h.2⟩

theorem leafKeys_nodup (img : ByteArray) (hsorted : LeafSorted img) :
    (leafKeys img).Nodup :=
  nodup_of_pairwise_keyLt _ (show (leafKeys img).Pairwise KeyLt from hsorted)

/-- `i` is the first leaf slot whose key is not strictly below `key`
(or the cell count when no slot is): every earlier key is strictly
below `key`, and every slot from `i` on is at or above `key`.  The
index bound is part of the predicate so that it has a unique
witness. -/
def IsLowerBoundSlot (img key : ByteArray) (i : Nat) : Prop :=
  i ≤ TreePage.cellCount img ∧
  (∀ j, j < i → KeyLt (leafKey img j) key) ∧
  (∀ j, i ≤ j → j < TreePage.cellCount img → KeyLe key (leafKey img j))

/-- The first-not-less slot is unique (no sortedness needed). -/
theorem isLowerBoundSlot_unique {img key : ByteArray} {i j : Nat}
    (hi : IsLowerBoundSlot img key i) (hj : IsLowerBoundSlot img key j) :
    i = j := by
  obtain ⟨hic, hib, hia⟩ := hi
  obtain ⟨hjc, hjb, hja⟩ := hj
  by_cases hlt : i < j
  · have hic' : i < TreePage.cellCount img := Nat.lt_of_lt_of_le hlt hjc
    exact absurd (hia i (Nat.le_refl _) hic') (keyLt_not_keyLe_rev (hjb i hlt))
  · have hle : j ≤ i := Nat.le_of_not_lt hlt
    by_cases heq : j = i
    · exact heq.symm
    · have hji : j < i := Nat.lt_of_le_of_ne hle heq
      have hjc' : j < TreePage.cellCount img := Nat.lt_of_lt_of_le hji hic
      exact absurd (hja j (Nat.le_refl _) hjc') (keyLt_not_keyLe_rev (hib j hji))

-- ------------------------------------------------------------------
-- § The loop, generalized to an arbitrary initial `(lo, hi)`
-- ------------------------------------------------------------------

/-- `Tree.leafLowerBound`'s loop, generalized to an arbitrary initial
interval.  The executable definition is a literal copy of the
`while` in `Tree.leafLowerBound`; the initial state `(0, cellCount)`
is the implementation's. -/
def lbFrom (img key : ByteArray) (lo0 hi0 : Nat) : Nat := Id.run do
  let mut lo := lo0
  let mut hi := hi0
  while lo < hi do
    let mid := lo + (hi - lo) / 2
    if compareBytes (TreePage.leafCell img mid).key key < 0 then
      lo := mid + 1
    else
      hi := mid
  return lo

/-- The loop body as a named function (the compiler-generated body
of `lbFrom`'s `while`, see `lbFrom_eq_forIn`). -/
def lbBody (img key : ByteArray) :
    Unit → Nat × Nat → Id (ForInStep (Nat × Nat)) :=
  fun _ s =>
    let lo := s.1
    let hi := s.2
    if lo < hi then
      let mid := lo + (hi - lo) / 2
      if compareBytes (TreePage.leafCell img mid).key key < 0 then
        pure (ForInStep.yield (mid + 1, hi))
      else
        pure (ForInStep.yield (lo, mid))
    else pure (ForInStep.done (lo, hi))

/-- `lbFrom` is the result component of the `Lean.Loop.forIn` the
`while` elaborates to. -/
theorem lbFrom_eq_forIn (img key : ByteArray) (lo hi : Nat) :
    lbFrom img key lo hi =
      (Lean.Loop.forIn (m := Id) (β := Nat × Nat) Lean.Loop.mk (lo, hi)
        (lbBody img key)).1 := by
  unfold lbFrom lbBody
  simp only [Id.run]
  rfl

/-- One-step unfolding of the loop (the toolchain's `while` route,
`Lean.Loop.forIn_eq_of_monadTail`). -/
theorem lbFrom_unfold (img key : ByteArray) (lo hi : Nat) :
    lbFrom img key lo hi =
      (if _h : lo < hi then
        if compareBytes (leafKey img (lo + (hi - lo) / 2)) key < 0 then
          lbFrom img key (lo + (hi - lo) / 2 + 1) hi
        else
          lbFrom img key lo (lo + (hi - lo) / 2)
      else lo) := by
  rw [lbFrom_eq_forIn]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp only [lbBody]
  split <;> rename_i h
  · split <;> rename_i hc
    · simp
      rw [lbFrom_eq_forIn]
    · simp
      rw [lbFrom_eq_forIn]
  · rfl

/-- The implementation's entry point is the loop started at
`(0, cellCount img)`. -/
theorem leafLowerBound_eq_lbFrom (img key : ByteArray) :
    Tree.leafLowerBound img key = lbFrom img key 0 (TreePage.cellCount img) := rfl

-- ------------------------------------------------------------------
-- § Loop invariant: the returned slot is the first not-less slot
-- ------------------------------------------------------------------

/-- `mid = lo + (hi - lo) / 2` lies strictly below `hi`. -/
theorem mid_lt (lo hi : Nat) (h : lo < hi) :
    lo + (hi - lo) / 2 < hi := by
  have hd : (hi - lo) / 2 ≤ hi - lo := Nat.div_le_self _ _
  omega

/-- **Binary-search invariant.**  Starting from an interval `[lo, hi]`
whose earlier keys are all strictly below `key` (`hlo`) and whose
keys from `hi` on are all at or above `key` (`hhi`), the loop returns
the first not-less slot, and stays inside `[lo, hi]`. -/
theorem lbFrom_spec (img key : ByteArray) (hsorted : LeafSorted img) :
    ∀ (N lo hi : Nat), hi - lo = N → lo ≤ hi →
      hi ≤ TreePage.cellCount img →
      (∀ j, j < lo → KeyLt (leafKey img j) key) →
      (∀ j, hi ≤ j → j < TreePage.cellCount img → KeyLe key (leafKey img j)) →
      lo ≤ lbFrom img key lo hi ∧
      lbFrom img key lo hi ≤ hi ∧
      IsLowerBoundSlot img key (lbFrom img key lo hi) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro lo hi hN hle hhi hlo hhi_inv
    have hsorted := sortedIdx_of_leafSorted img hsorted
    rw [lbFrom_unfold]
    by_cases hlt : lo < hi
    · rw [dite_eq_left hlt]
      by_cases hcmp : compareBytes (leafKey img (lo + (hi - lo) / 2)) key < 0
      · rw [ite_eq_left hcmp]
        generalize hmid : lo + (hi - lo) / 2 = mid
        have hmid_lt : mid < hi := by
          rw [← hmid]; exact mid_lt lo hi hlt
        have hmid_count : mid < TreePage.cellCount img :=
          Nat.lt_of_lt_of_le hmid_lt hhi
        have hmid_le_hi : mid + 1 ≤ hi := by omega
        -- the `lo`-invariant for the next state
        have hlo' : ∀ j, j < mid + 1 → KeyLt (leafKey img j) key := by
          intro j hj
          by_cases hjlo : j < lo
          · exact hlo j hjlo
          · have hloj : lo ≤ j := Nat.le_of_not_lt hjlo
            by_cases hje : j = mid
            · subst j
              simpa [KeyLt, ← hmid] using hcmp
            · have hjm : j < mid := by omega
              have hs : KeyLt (leafKey img j) (leafKey img mid) :=
                hsorted j mid hjm hmid_count
              exact keyLt_trans hs (by simpa [KeyLt, ← hmid] using hcmp)
        have hNA : hi - (mid + 1) < N := by
          rw [← hN]
          exact Nat.sub_lt_sub_left (by omega) (by omega)
        have ihA := ih (hi - (mid + 1)) hNA (mid + 1) hi rfl hmid_le_hi hhi
          hlo' hhi_inv
        obtain ⟨h1, h2, h3⟩ := ihA
        exact ⟨by omega, h2, h3⟩
      · rw [ite_eq_right hcmp]
        generalize hmid : lo + (hi - lo) / 2 = mid
        have hmid_lt : mid < hi := by
          rw [← hmid]; exact mid_lt lo hi hlt
        have hmid_count : mid < TreePage.cellCount img :=
          Nat.lt_of_lt_of_le hmid_lt hhi
        have hle_mid : KeyLe key (leafKey img mid) := by
          have h : ¬ KeyLt (leafKey img mid) key := by
            simpa [KeyLt, ← hmid] using hcmp
          exact keyLe_of_not_keyLt h
        -- the `hi`-invariant for the next state
        have hhi' : ∀ j, mid ≤ j → j < TreePage.cellCount img →
            KeyLe key (leafKey img j) := by
          intro j hmj hjcount
          by_cases hje : j = mid
          · subst j
            exact hle_mid
          · by_cases hjhi : hi ≤ j
            · exact hhi_inv j hjhi hjcount
            · have hjm : mid < j := by omega
              have hs : KeyLt (leafKey img mid) (leafKey img j) :=
                hsorted mid j hjm hjcount
              exact keyLe_trans hle_mid (keyLe_of_keyLt hs)
        have hNB : mid - lo < N := by
          rw [← hN]
          exact Nat.sub_lt_sub_right (by omega) hmid_lt
        have ihB := ih (mid - lo) hNB lo mid rfl (by omega) (Nat.le_trans (Nat.le_of_lt hmid_lt) hhi)
          hlo hhi'
        obtain ⟨h1, h2, h3⟩ := ihB
        exact ⟨h1, by omega, h3⟩
    · rw [dite_eq_right hlt]
      have hhi_le_lo : hi ≤ lo := Nat.le_of_not_lt hlt
      have hEq : lo = hi := Nat.le_antisymm hle hhi_le_lo
      refine ⟨(Nat.le_refl _), hle, ?_, hlo, ?_⟩
      · omega
      · intro j hj hjcount
        exact hhi_inv j (by omega) hjcount

/-- **Cluster D item 1, pure form.**  Under `LeafSorted img`,
`Tree.leafLowerBound img key` is the first not-less slot of the
leaf's key sequence. -/
theorem leafLowerBound_eq (img key : ByteArray) (hsorted : LeafSorted img) :
    IsLowerBoundSlot img key (Tree.leafLowerBound img key) := by
  rw [leafLowerBound_eq_lbFrom]
  have h := lbFrom_spec img key hsorted (TreePage.cellCount img) 0
    (TreePage.cellCount img) rfl (Nat.zero_le _) (Nat.le_refl _)
    (by intro j hj; exact absurd hj (Nat.not_lt_zero j))
    (by intro j hj hjcount; exact absurd hjcount (Nat.not_lt_of_le hj))
  exact h.2.2

/-- The slot is unique. -/
theorem leafLowerBound_unique (img key : ByteArray) (hsorted : LeafSorted img)
    {i : Nat} (h : IsLowerBoundSlot img key i) :
    i = Tree.leafLowerBound img key :=
  isLowerBoundSlot_unique h (leafLowerBound_eq img key hsorted)

/-- In particular the slot is within the cell count. -/
theorem leafLowerBound_le_cellCount (img key : ByteArray)
    (hsorted : LeafSorted img) :
    Tree.leafLowerBound img key ≤ TreePage.cellCount img :=
  (leafLowerBound_eq img key hsorted).1

/-- Every slot before the located slot has a key strictly below `key`. -/
theorem leafLowerBound_before (img key : ByteArray) (hsorted : LeafSorted img)
    {j : Nat} (hj : j < Tree.leafLowerBound img key) :
    KeyLt (leafKey img j) key :=
  (leafLowerBound_eq img key hsorted).2.1 j hj

/-- The located slot's key is not below `key`. -/
theorem leafLowerBound_keyLe (img key : ByteArray) (hsorted : LeafSorted img)
    (hcell : Tree.leafLowerBound img key < TreePage.cellCount img) :
    KeyLe key (leafKey img (Tree.leafLowerBound img key)) :=
  (leafLowerBound_eq img key hsorted).2.2 _ (Nat.le_refl _) hcell

/-- Every slot at or above `key` is at or after the located slot: the
located slot is the *first* not-less one. -/
theorem leafLowerBound_le_of_keyLe (img key : ByteArray) (hsorted : LeafSorted img)
    {j : Nat} (hle : KeyLe key (leafKey img j)) :
    Tree.leafLowerBound img key ≤ j := by
  by_cases h : Tree.leafLowerBound img key ≤ j
  · exact h
  · have hlt : j < Tree.leafLowerBound img key := Nat.lt_of_not_le h
    exact absurd hle
      (keyLt_not_keyLe_rev (leafLowerBound_before img key hsorted hlt))

/-- If no slot's key is at or above `key`, the located slot is
`cellCount img`. -/
theorem leafLowerBound_eq_cellCount_of_none (img key : ByteArray)
    (hsorted : LeafSorted img)
    (hnone : ∀ j, j < TreePage.cellCount img → ¬ KeyLe key (leafKey img j)) :
    Tree.leafLowerBound img key = TreePage.cellCount img := by
  have hle := leafLowerBound_le_cellCount img key hsorted
  by_cases hlt : Tree.leafLowerBound img key < TreePage.cellCount img
  · exact absurd (leafLowerBound_keyLe img key hsorted hlt) (hnone _ hlt)
  · exact Nat.le_antisymm hle (Nat.le_of_not_lt hlt)

/-- The characterization spelled with "not strictly below": the
located slot is within the page, every earlier key is `< key`, and
no slot from the located one on has a key `< key`. -/
theorem leafLowerBound_first_not_less (img key : ByteArray)
    (hsorted : LeafSorted img) :
    Tree.leafLowerBound img key ≤ TreePage.cellCount img ∧
    (∀ j, j < Tree.leafLowerBound img key → KeyLt (leafKey img j) key) ∧
    (∀ j, Tree.leafLowerBound img key ≤ j →
      j < TreePage.cellCount img → ¬ KeyLt (leafKey img j) key) := by
  have h := leafLowerBound_eq img key hsorted
  refine ⟨h.1, h.2.1, ?_⟩
  intro j hj hjcount
  exact (keyLe_iff_not_keyLt key (leafKey img j)).mp (h.2.2 j hj hjcount)

-- ------------------------------------------------------------------
-- § The slot's equality test is exactly the model lookup
-- ------------------------------------------------------------------

/-- At the first-not-less slot, the implementation's `compareBytes … == 0`
test matches the finite-map model: the test succeeds exactly when
`findVal` on the leaf's cell sequence returns that slot's value. -/
theorem findVal_at_slot (img key : ByteArray) (hsorted : LeafSorted img)
    {i : Nat} (hcell : i < TreePage.cellCount img)
    (hspec : IsLowerBoundSlot img key i) :
    ((compareBytes (leafKey img i) key == 0) = true ↔
      findVal (leafSeq img) key = some (leafVal img i)) := by
  obtain ⟨_, hbefore, hafter⟩ := hspec
  have hki : KeyLe key (leafKey img i) := hafter i (Nat.le_refl _) hcell
  have huniq : (leafKeys img).Nodup := leafKeys_nodup img hsorted
  have hlen : i < (leafSeq img).length := by
    rw [leafSeq_length]; exact hcell
  constructor
  · intro hbeq
    have hz : compareBytes (leafKey img i) key = 0 := beq_iff_eq.mp hbeq
    have hkey : leafKey img i = key := key_eq_of_compareBytes_eq_zero hz
    have hmem : (key, leafVal img i) ∈ leafSeq img := by
      have hget : (leafSeq img)[i] = (key, leafVal img i) := by
        rw [leafSeq_getElem img hlen, hkey]
      exact hget ▸ List.getElem_mem hlen
    exact (pageFind_iff img huniq (k := key) (v := leafVal img i)).mpr hmem
  · intro hfv
    have hmem : (key, leafVal img i) ∈ leafSeq img :=
      (pageFind_iff img huniq (k := key) (v := leafVal img i)).mp hfv
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
    have hjcount : j < TreePage.cellCount img := by
      rw [← leafSeq_length]; exact hj
    have hpair : (leafKey img j, leafVal img j) = (key, leafVal img i) := by
      rw [← leafSeq_getElem img hj]
      exact hget
    have hkj : leafKey img j = key := (Prod.mk.injEq _ _ _ _).mp hpair |>.1
    have hji : ¬ j < i := by
      intro hji
      have hlt := hbefore j hji
      rw [hkj] at hlt
      exact keyLt_irrefl key hlt
    have hij : i ≤ j := Nat.le_of_not_lt hji
    have hnotij : ¬ i < j := by
      intro hlt
      have hs : KeyLt (leafKey img i) (leafKey img j) :=
        sortedIdx_of_leafSorted img hsorted i j hlt hjcount
      rw [hkj] at hs
      exact keyLt_not_keyLe_rev hs hki
    have hieq : i = j := Nat.le_antisymm hij (Nat.le_of_not_lt hnotij)
    have hkey : leafKey img i = key := by
      rw [hieq]; exact hkj
    have hz : compareBytes (leafKey img i) key = 0 := by
      rw [hkey, compareBytes_self]
    exact beq_iff_eq.mpr hz

/-- **Cluster D item 2 (pure corollary).**  When the located slot is a
real cell, the `== 0` test on its key is equivalent to the model
lookup returning that cell's value. -/
theorem leafLowerBound_findVal (img key : ByteArray) (hsorted : LeafSorted img)
    (hcell : Tree.leafLowerBound img key < TreePage.cellCount img) :
    ((compareBytes (leafKey img (Tree.leafLowerBound img key)) key == 0) = true ↔
      findVal (leafSeq img) key =
        some (leafVal img (Tree.leafLowerBound img key))) :=
  findVal_at_slot img key hsorted hcell (leafLowerBound_eq img key hsorted)

-- ------------------------------------------------------------------
-- § Scope
-- ------------------------------------------------------------------
--
-- This file is the *pure loop characterization* only.  It says
-- nothing about the buffer pool, the guard-held page image, or the
-- IO execution of `Tree.get`; those remain Cluster D / Stage 5-6
-- refinement obligations (see `TODO-PROOF.md`, Cluster D).  In
-- particular `findVal_at_slot` is stated over the executable
-- `compareBytes … == 0` test and the executable `findVal` on
-- `leafSeq`, both pure functions of the page image.

end JomoDB.Proofs

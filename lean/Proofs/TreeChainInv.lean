import Proofs.TreePreserve
import Proofs.KeyOrder

namespace JomoDB.Proofs

/-!
# The DFS leaf chain is sorted (Round 5, wave 2)

Target theorem: `treeInv_leafChain_chainInv` — over a tree
satisfying `TreeInv` (with the Round 5 field `i2_sep_range`),
the DFS leaf chain satisfies `ChainInv`, i.e. its flattening
is strictly `Pairwise` by key.

In Round 4 this statement was FALSIFIED over the old
predicate: root `Q` with separator `[3]`, internal children
`P` (separator `[95]`) and `R` (separator `[10]`) — `P`'s
separator `[95]` lies outside `P`'s routed range
`[none, [3])`, and the DFS leaf chain `[[90], [], [5], []]`
is unsorted.  The new field `i2_sep_range` excludes exactly
that witness: every separator key of a reachable internal
page lies in the page's own routed range, so
`KeyLt [95] [3]` would be required and is false.

## Route

The proof is a strengthened induction over the fuelled DFS
(`AbsTree.dfsLeaves`), from an arbitrary `InTree` node `u`
with routed bounds `(lu, hu)`:

* (a) the flattening of `u`'s DFS leaf sequences is
  `KeyLt`-pairwise, and
* (b) every key in that flattening lies in `InRange · lu hu`.

The leaf case is `LeafSorted` (a) and `i2_range` (b).  In
the internal case, the flattening is the concatenation over
the children `c₀ … c_{n-1}`; assembly is by
`List.pairwise_flatten` and `List.pairwise_flatMap`, the
per-child facts are the induction hypothesis at the child's
routed bounds, and the cross-child separation for `i < j`
chains

  `x < sep_{i+1} ≤ sep_j ≤ y`

where `x < sep_{i+1}` is child `i`'s upper bound, `sep_j ≤ y`
is child `j`'s lower bound, and `sep_{i+1} ≤ sep_j` is the
page's separator sortedness (`SepSorted`, from
`h.local_inv`).  Part (b) at `u` uses `i2_sep_range` at `u`:
a separator `sep_m` of `u` lies in `[lu, hu)`, which is
exactly what transports a child's range containment to
`u`'s range.  This is the step the Round 4 counterexample
breaks without `i2_sep_range`.

Fuel adequacy: `leafChain` uses fuel
`(level of root).toNat`; a child's level is one less than
its parent's (by `i4_levels`: level + depth is constant
along `InTree`), so the predecessor fuel is adequate for
every child — the same argument `dfsLeaves_sound` uses.

## Instantiation note

`ChainInv` is stated over TreeCorrect's abstract `LinOrder`
package, taken as an instance argument.  There is no global
`LinOrder ByteArray` instance in the development
(`compareLinOrder` is a plain definition), so the target
theorem is stated with the instance made explicit:
`@ChainInv ByteArray ByteArray compareLinOrder t.leafChain`.
At this instance `<ₒ` is `KeyLt` up to definitional equality
(`keyLt_compareLinOrder` is `Iff.rfl`), and all order facts
below are the `LinOrder` facts of `compareLinOrder`
transported along that definitional equality.
-/

-- ------------------------------------------------------------------
-- Order facts for `KeyLt` / `KeyLe`, from `compareLinOrder`
-- ------------------------------------------------------------------

theorem keyLt_trans {a b c : ByteArray} (h1 : KeyLt a b)
    (h2 : KeyLt b c) : KeyLt a c :=
  LinOrder.lt_trans compareLinOrder h1 h2

theorem keyLe_trans {a b c : ByteArray} (h1 : KeyLe a b)
    (h2 : KeyLe b c) : KeyLe a c :=
  compareLinOrder.le_trans h1 h2

theorem keyLt_of_lt_of_le {a b c : ByteArray} (h1 : KeyLt a b)
    (h2 : KeyLe b c) : KeyLt a c :=
  LinOrder.lt_of_lt_of_le compareLinOrder h1 h2

theorem keyLt_of_le_of_lt {a b c : ByteArray} (h1 : KeyLe a b)
    (h2 : KeyLt b c) : KeyLt a c :=
  LinOrder.lt_of_le_of_lt compareLinOrder h1 h2

theorem keyLe_of_lt {a b : ByteArray} (h : KeyLt a b) :
    KeyLe a b :=
  LinOrder.le_of_lt compareLinOrder h

theorem keyLe_refl (a : ByteArray) : KeyLe a a :=
  compareLinOrder.le_refl a

-- ------------------------------------------------------------------
-- Separator keys from `SepSorted`: slot-indexed form
--
-- `sepKeys img` is the separator key sequence (slots `1 …`);
-- slot `i ≥ 1` sits at index `i - 1` of that sequence.
-- ------------------------------------------------------------------

theorem sepKeys_length (img : ByteArray) :
    (sepKeys img).length = TreePage.cellCount img - 1 := by
  simp [sepKeys, sepSeq]

theorem sepKeys_getElem (img : ByteArray) {i : Nat}
    (hi : i < TreePage.cellCount img) (hi1 : 1 ≤ i) :
    (sepKeys img)[i - 1]'(by rw [sepKeys_length]; omega) =
      (TreePage.internalCell img i).key := by
  unfold sepKeys sepSeq
  simp only [List.getElem_map, List.getElem_range']
  rw [show 1 + 1 * (i - 1) = i by omega]

/-- Separator keys are strictly increasing in slot order:
the slot form of `SepSorted`. -/
theorem keyLt_sep_of_lt {img : ByteArray} (hs : SepSorted img)
    {i j : Nat} (hi1 : 1 ≤ i) (hij : i < j)
    (hj : j < TreePage.cellCount img) :
    KeyLt (TreePage.internalCell img i).key
      (TreePage.internalCell img j).key := by
  have h := (List.pairwise_iff_getElem.mp hs) (i - 1) (j - 1)
    (by rw [sepKeys_length]; omega)
    (by rw [sepKeys_length]; omega) (by omega)
  rwa [sepKeys_getElem img hj (by omega),
    sepKeys_getElem img (by omega) hi1] at h

/-- The non-strict form of `keyLt_sep_of_lt`. -/
theorem keyLe_sep_of_le {img : ByteArray} (hs : SepSorted img)
    {i j : Nat} (hi1 : 1 ≤ i) (hij : i ≤ j)
    (hj : j < TreePage.cellCount img) :
    KeyLe (TreePage.internalCell img i).key
      (TreePage.internalCell img j).key := by
  by_cases h : i = j
  · subst h; exact keyLe_refl _
  · exact keyLe_of_lt (keyLt_sep_of_lt hs hi1 (by omega) hj)

-- ------------------------------------------------------------------
-- The leaf case of the strengthened statement
-- ------------------------------------------------------------------

/-- A single leaf page, viewed as a one-page DFS result:
its cell sequence is pairwise sorted (its `LeafSorted`),
and every key lies in its routed range (`i2_range`). -/
theorem leafSeq_chainInv_range (t : AbsTree) (h : TreeInv t)
    {u : PageId} {lu hu : Option ByteArray} {du : Nat}
    (hIn : InTree t u lu hu du)
    (htype : TreePage.type (t.imgOf u) = PageType.leaf) :
    (leafSeq (t.imgOf u)).Pairwise (fun a b => KeyLt a.1 b.1) ∧
    ∀ e ∈ leafSeq (t.imgOf u), InRange e.1 lu hu := by
  refine ⟨?_, ?_⟩
  · have hsorted := (h.local_inv u lu hu du hIn).2.2.1 htype
    have h2 : (leafKeys (t.imgOf u)).Pairwise KeyLt := hsorted
    unfold leafKeys at h2
    exact List.pairwise_map.mp h2
  · intro e he
    have hmem : e.1 ∈ leafKeys (t.imgOf u) := by
      unfold leafKeys
      exact List.mem_map_of_mem he
    exact h.i2_range u lu hu du hIn htype e.1 hmem

-- ------------------------------------------------------------------
-- The strengthened DFS statement
-- ------------------------------------------------------------------

/-- Strengthened statement, by induction on the DFS fuel:
from any `InTree` node `u` at bounds `(lu, hu)`, with fuel
at least `u`'s level, the DFS leaf sequences below `u`
flatten to a `KeyLt`-pairwise list (a), and every key in
the flattening lies in `InRange · lu hu` (b). -/
theorem dfsLeaves_chainInv_range (t : AbsTree) (h : TreeInv t) :
    ∀ (fuel : Nat) {u : PageId} {lu hu : Option ByteArray}
      {du : Nat}, InTree t u lu hu du →
      (TreePage.level (t.imgOf u)).toNat ≤ fuel →
      ((t.dfsLeaves fuel u).map
        (fun id => leafSeq (t.imgOf id))).flatten.Pairwise
        (fun a b => KeyLt a.1 b.1) ∧
      ∀ e ∈ ((t.dfsLeaves fuel u).map
        (fun id => leafSeq (t.imgOf id))).flatten,
        InRange e.1 lu hu := by
  intro fuel
  induction fuel with
  | zero =>
    intro u lu hu du hIn hfuel
    -- Fuel 0 forces `level u = 0`, hence `u` is a leaf.
    have htype : TreePage.type (t.imgOf u) = PageType.leaf := by
      cases hty : TreePage.type (t.imgOf u) with
      | leaf => rfl
      | internal =>
        have hpos : 0 < (TreePage.level (t.imgOf u)).toNat :=
          (h.local_inv u lu hu du hIn).2.1.2 hty
        omega
    rw [AbsTree.dfsLeaves_zero]
    simpa using leafSeq_chainInv_range t h hIn htype
  | succ f ih =>
    intro u lu hu du hIn hfuel
    by_cases htype : TreePage.type (t.imgOf u) = PageType.leaf
    · rw [AbsTree.dfsLeaves_succ, if_pos htype]
      simpa using leafSeq_chainInv_range t h hIn htype
    · have htypei : TreePage.type (t.imgOf u) =
          PageType.internal := by
        cases hty : TreePage.type (t.imgOf u) with
        | leaf => exact absurd hty htype
        | internal => rfl
      -- Child derivations, fuel adequacy, and the IH at each
      -- child, all uniform in the child slot `i`.
      have hchildIn : ∀ i, i < TreePage.cellCount (t.imgOf u) →
          InTree t ((TreePage.internalCell (t.imgOf u) i).child)
            (if i = 0 then lu
             else some (TreePage.internalCell (t.imgOf u) i).key)
            (if i + 1 < TreePage.cellCount (t.imgOf u) then
               some (TreePage.internalCell (t.imgOf u) (i + 1)).key
             else hu)
            (du + 1) :=
        fun i hi => InTree.child hIn htypei hi
      have hchildFuel : ∀ i, i < TreePage.cellCount (t.imgOf u) →
          (TreePage.level
            (t.imgOf ((TreePage.internalCell (t.imgOf u) i).child))).toNat
            ≤ f := by
        intro i hi
        have e1 := h.i4_levels u lu hu du hIn
        have e2 := h.i4_levels _ _ _ _ (hchildIn i hi)
        omega
      have hIH : ∀ i, i < TreePage.cellCount (t.imgOf u) →
          ((t.dfsLeaves f
              ((TreePage.internalCell (t.imgOf u) i).child)).map
            (fun id => leafSeq (t.imgOf id))).flatten.Pairwise
            (fun a b => KeyLt a.1 b.1) ∧
          ∀ e ∈ ((t.dfsLeaves f
              ((TreePage.internalCell (t.imgOf u) i).child)).map
            (fun id => leafSeq (t.imgOf id))).flatten,
            InRange e.1
              (if i = 0 then lu
               else some (TreePage.internalCell (t.imgOf u) i).key)
              (if i + 1 < TreePage.cellCount (t.imgOf u) then
                 some (TreePage.internalCell (t.imgOf u) (i + 1)).key
               else hu) :=
        fun i hi => ih (hchildIn i hi) (hchildFuel i hi)
      have hsepSorted : SepSorted (t.imgOf u) :=
        (h.local_inv u lu hu du hIn).2.2.2 htypei
      have hnotleaf : ¬ TreePage.type (t.imgOf u) =
          PageType.leaf := htype
      refine ⟨?_, ?_⟩
      · -- (a) Pairwise: assemble over the children.
        rw [AbsTree.dfsLeaves_succ, if_neg hnotleaf,
          List.map_flatMap]
        apply List.pairwise_flatten.mpr
        refine ⟨?_, ?_⟩
        · intro l hl
          obtain ⟨i, hi, hil⟩ := List.mem_flatMap.mp hl
          have hi' : i < TreePage.cellCount (t.imgOf u) :=
            List.mem_range.mp hi
          exact (List.pairwise_flatten.mp (hIH i hi').1).1 l hil
        · -- Cross-leaf order inside the flatMap list of
          -- children: `List.pairwise_flatMap` reduces this to
          -- each child's own cross-leaf order plus the
          -- separation of distinct children in slot order.
          rw [List.pairwise_flatMap]
          refine ⟨?_, ?_⟩
          · intro i hi
            have hi' : i < TreePage.cellCount (t.imgOf u) :=
              List.mem_range.mp hi
            exact (List.pairwise_flatten.mp (hIH i hi').1).2
          · rw [List.pairwise_iff_getElem]
            intro p q hp hq hpq
            simp only [List.length_range] at hp hq
            simp only [List.getElem_range]
            intro l₁ hl₁ l₂ hl₂ x hx y hy
            have hxf : x ∈ ((t.dfsLeaves f
                ((TreePage.internalCell (t.imgOf u) p).child)).map
                (fun id => leafSeq (t.imgOf id))).flatten :=
              List.mem_flatten.mpr ⟨l₁, hl₁, hx⟩
            have hyf : y ∈ ((t.dfsLeaves f
                ((TreePage.internalCell (t.imgOf u) q).child)).map
                (fun id => leafSeq (t.imgOf id))).flatten :=
              List.mem_flatten.mpr ⟨l₂, hl₂, hy⟩
            have hIx := (hIH p (by omega)).2 x hxf
            have hIy := (hIH q hq).2 y hyf
            -- `x < sep_{p+1}`: child `p`'s routed high bound,
            -- present since `p + 1 ≤ q < cellCount`.
            have hp1 : p + 1 < TreePage.cellCount (t.imgOf u) := by
              omega
            rw [if_pos hp1] at hIx
            -- `sep_q ≤ y`: child `q`'s routed low bound,
            -- present since `q > p ≥ 0`.
            rw [if_neg (by omega : ¬ q = 0)] at hIy
            -- `sep_{p+1} ≤ sep_q`: separator sortedness at `u`.
            have hsepLe : KeyLe
                (TreePage.internalCell (t.imgOf u) (p + 1)).key
                (TreePage.internalCell (t.imgOf u) q).key :=
              keyLe_sep_of_le hsepSorted (by omega) (by omega) hq
            exact keyLt_of_lt_of_le
              (keyLt_of_lt_of_le hIx.2 hsepLe) hIy.1
      · -- (b) Range: a key below child `i` lies in `u`'s
        -- range; the separator endpoints are transported by
        -- `i2_sep_range` at `u`.
        intro e he
        rw [AbsTree.dfsLeaves_succ, if_neg hnotleaf,
          List.map_flatMap] at he
        obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
        obtain ⟨i, hi, hil⟩ := List.mem_flatMap.mp hl
        have hi' : i < TreePage.cellCount (t.imgOf u) :=
          List.mem_range.mp hi
        have hef : e ∈ ((t.dfsLeaves f
            ((TreePage.internalCell (t.imgOf u) i).child)).map
            (fun id => leafSeq (t.imgOf id))).flatten :=
          List.mem_flatten.mpr ⟨l, hil, hel⟩
        have hIe := (hIH i hi').2 e hef
        have hlow : (match lu with
            | some l => KeyLe l e.1
            | none => True) := by
          cases lu with
          | none => trivial
          | some l =>
            by_cases hi0 : i = 0
            · subst hi0
              rw [if_pos rfl] at hIe
              exact hIe.1
            · have hsep := h.i2_sep_range u (some l) hu du hIn
                htypei i (by omega) hi'
              rw [if_neg hi0] at hIe
              exact keyLe_trans hsep.1 hIe.1
        have hhigh : (match hu with
            | some hh => KeyLt e.1 hh
            | none => True) := by
          cases hu with
          | none => trivial
          | some hh =>
            by_cases hlast : i + 1 < TreePage.cellCount (t.imgOf u)
            · have hsep := h.i2_sep_range u lu (some hh) du hIn
                htypei (i + 1) (by omega) hlast
              rw [if_pos hlast] at hIe
              exact keyLt_trans hIe.2 hsep.2
            · rw [if_neg hlast] at hIe
              exact hIe.2
        exact ⟨hlow, hhigh⟩

-- ------------------------------------------------------------------
-- The target theorem
-- ------------------------------------------------------------------

/-- **The DFS leaf chain of a `TreeInv` tree is a `ChainInv`
chain** — the statement falsified over the Round 4 predicate
and proved here over the corrected one (`i2_sep_range`).
Stated at the concrete `compareLinOrder` instance (see the
module header's instantiation note): `ChainInv`'s `<ₒ` at
this instance is `KeyLt` definitionally, so the conclusion
is exactly the pairwise statement of
`dfsLeaves_chainInv_range` at the root, whose bounds are
`none, none` and whose fuel is the root's level — the fuel
`AbsTree.leafChain` uses. -/
theorem treeInv_leafChain_chainInv (t : AbsTree)
    (h : TreeInv t) :
    @ChainInv ByteArray ByteArray compareLinOrder t.leafChain := by
  unfold ChainInv AbsTree.leafChain
  exact (dfsLeaves_chainInv_range t h
    (TreePage.level (t.imgOf t.root)).toNat InTree.root
    (Nat.le_refl _)).1

end JomoDB.Proofs

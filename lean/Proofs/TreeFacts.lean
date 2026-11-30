import Proofs.TreeInv
import Proofs.TreeCorrect

namespace JomoDB.Proofs

/-!
# Basic facts about `InTree` / `AbsTree` (Cluster F remainders)

Three groups of facts, all read off the definitions in
`Proofs/TreeInv.lean`, which mirror `Test/TreeChecker.lean`'s
`dfs` (child `i` of an internal page inherits low bound `low` for
`i = 0` and separator `i`'s key otherwise, and high bound
separator `i + 1`'s key if there is one, else the parent's high
bound — compare the `clow` / `chigh` computation in `dfs`):

1. `inTree_children` / `inTree_child_inv` / `inTree_succ_iff`:
   the forward direction is the `InTree.child` constructor
   itself; the substantive content is the inversion — every
   derivation at depth `d + 1` factors through a parent at
   depth `d` of which it is the `j`-th child, with bounds
   computed exactly as the constructor (and the checker)
   computes them.

2. `intree_level`: the uniform-depth form of I4.  `TreeInv`'s
   `i4_levels` field says `level + depth = root level`, so the
   level of a reachable page is the root's level minus its
   depth; the corollary `intree_level_child` says a reachable
   internal page's children sit exactly one level down.

3. `treeInv_singleton`: the one-page tree sanity/witness fact.

## Falsification (item 3)

The signature frozen in TODO-PROOF.md,

```
treeInv_singleton (img : PageImage) (h : PageLocalInv img)
    (ht : TreePage.type img = PageType.leaf) :
    TreeInv { imgOf := fun _ => img, root := 0 }
```

is **false as stated**.  `PageLocalInv` does not constrain the
stored high key or the right link, but `TreeInv.i2_high` at the
root (whose routed high bound is `none`) demands
`(TreePage.highKey img).isEmpty`, and `TreeInv.i3_end` demands
`TreePage.rightLink img = 0`.  The counterexample below is
executable: `TreePage.init .leaf 0 ⟨#[0]⟩` satisfies
`PageLocalInv` (by `pageLocalInv_init_leaf`, which holds for
*any* high key of size `≤ maxKeySize`) and is a leaf, yet its
stored high key is the nonempty `⟨#[0]⟩`, so the singleton tree
over it violates `i2_high` at the root
(`singletonCounterexample_not_treeInv`).  The strongest true
form, `treeInv_singleton`, adds exactly the two missing
hypotheses: `(TreePage.highKey img).isEmpty = true` and
`TreePage.rightLink img = 0`.
-/

-- ------------------------------------------------------------------
-- 1. Children of a reachable internal page, and inversion
-- ------------------------------------------------------------------

/-- Forward direction / characterisation: the `j`-th child of a
reachable internal page is reachable at depth `d + 1`, with the
low/high bounds computed exactly as `Test/TreeChecker.lean`'s
`dfs` computes them (low: the parent's low for `j = 0`, else
separator `j`'s key; high: separator `j + 1`'s key if it exists,
else the parent's high).  This is the `InTree.child`
constructor, restated as a standalone fact. -/
theorem inTree_children {t : AbsTree} {id : PageId}
    {low high : Option ByteArray} {d j : Nat}
    (h : InTree t id low high d)
    (htype : TreePage.type (t.imgOf id) = PageType.internal)
    (hj : j < TreePage.cellCount (t.imgOf id)) :
    InTree t ((TreePage.internalCell (t.imgOf id) j).child)
      (if j = 0 then low
       else some (TreePage.internalCell (t.imgOf id) j).key)
      (if j + 1 < TreePage.cellCount (t.imgOf id) then
         some (TreePage.internalCell (t.imgOf id) (j + 1)).key
       else high)
      (d + 1) :=
  InTree.child h htype hj

/-- Inversion: any `InTree` derivation at depth `d + 1` factors
through a parent at depth `d` of which the page is the `j`-th
child for some `j`, with the bounds computed as in
`inTree_children`.  (The root case is impossible at depth
`d + 1`.) -/
theorem inTree_child_inv {t : AbsTree} {id : PageId}
    {low high : Option ByteArray} {d : Nat}
    (h : InTree t id low high (d + 1)) :
    ∃ (pid : PageId) (plow phigh : Option ByteArray) (j : Nat),
      InTree t pid plow phigh d ∧
      TreePage.type (t.imgOf pid) = PageType.internal ∧
      j < TreePage.cellCount (t.imgOf pid) ∧
      id = (TreePage.internalCell (t.imgOf pid) j).child ∧
      low = (if j = 0 then plow
             else some (TreePage.internalCell (t.imgOf pid) j).key) ∧
      high = (if j + 1 < TreePage.cellCount (t.imgOf pid) then
                some (TreePage.internalCell (t.imgOf pid) (j + 1)).key
              else phigh) := by
  cases h with
  | child hp htype hi =>
    exact ⟨_, _, _, _, hp, htype, hi, rfl, rfl, rfl⟩

/-- The two directions together: reachability at depth `d + 1`
is exactly "is the `j`-th child of a page reachable at depth
`d`", with the checker's computed bounds. -/
theorem inTree_succ_iff {t : AbsTree} {id : PageId}
    {low high : Option ByteArray} {d : Nat} :
    InTree t id low high (d + 1) ↔
    ∃ (pid : PageId) (plow phigh : Option ByteArray) (j : Nat),
      InTree t pid plow phigh d ∧
      TreePage.type (t.imgOf pid) = PageType.internal ∧
      j < TreePage.cellCount (t.imgOf pid) ∧
      id = (TreePage.internalCell (t.imgOf pid) j).child ∧
      low = (if j = 0 then plow
             else some (TreePage.internalCell (t.imgOf pid) j).key) ∧
      high = (if j + 1 < TreePage.cellCount (t.imgOf pid) then
                some (TreePage.internalCell (t.imgOf pid) (j + 1)).key
              else phigh) := by
  constructor
  · exact inTree_child_inv
  · rintro ⟨pid, plow, phigh, j, hp, htype, hj, rfl, rfl, rfl⟩
    exact InTree.child hp htype hj

/-- Inversion at an arbitrary positive depth: a page reachable
at depth `d ≠ 0` has a parent reachable at depth `d - 1` of
which it is a child. -/
theorem inTree_inv_of_pos_depth {t : AbsTree} {id : PageId}
    {low high : Option ByteArray} {d : Nat} (hd : 0 < d)
    (h : InTree t id low high d) :
    ∃ (pid : PageId) (plow phigh : Option ByteArray) (j : Nat),
      InTree t pid plow phigh (d - 1) ∧
      TreePage.type (t.imgOf pid) = PageType.internal ∧
      j < TreePage.cellCount (t.imgOf pid) ∧
      id = (TreePage.internalCell (t.imgOf pid) j).child ∧
      low = (if j = 0 then plow
             else some (TreePage.internalCell (t.imgOf pid) j).key) ∧
      high = (if j + 1 < TreePage.cellCount (t.imgOf pid) then
                some (TreePage.internalCell (t.imgOf pid) (j + 1)).key
              else phigh) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have h' : d' + 1 - 1 = d' := by omega
  rw [h'] 
  exact inTree_child_inv h

-- ------------------------------------------------------------------
-- 2. Depth determines level (I4)
-- ------------------------------------------------------------------

/-- Depth determines level: under the `i4_levels` field of
`TreeInv` (taken here as a bare hypothesis, at exactly the
strength `TreeInv` provides), a page reachable at depth `d`
has level equal to the root's level minus `d`. -/
theorem intree_level {t : AbsTree}
    (h4 : ∀ id low high depth, InTree t id low high depth →
      (TreePage.level (t.imgOf id)).toNat + depth =
        (TreePage.level (t.imgOf t.root)).toNat)
    {id : PageId} {low high : Option ByteArray} {d : Nat}
    (hin : InTree t id low high d) :
    (TreePage.level (t.imgOf id)).toNat =
      (TreePage.level (t.imgOf t.root)).toNat - d := by
  have h := h4 id low high d hin
  omega

/-- `intree_level` packaged for a full `TreeInv`. -/
theorem intree_level_of_treeInv {t : AbsTree} (h : TreeInv t)
    {id : PageId} {low high : Option ByteArray} {d : Nat}
    (hin : InTree t id low high d) :
    (TreePage.level (t.imgOf id)).toNat =
      (TreePage.level (t.imgOf t.root)).toNat - d :=
  intree_level h.i4_levels hin

/-- Child corollary: a reachable internal page's children sit
exactly one level down.  (From `i4_levels` applied to the
parent and to the child; in particular the child's level is
well-defined, i.e. the parent's level is at least 1, as
`PageShape` in `TreeInv.local_inv` also guarantees.) -/
theorem intree_level_child {t : AbsTree} (h : TreeInv t)
    {id : PageId} {low high : Option ByteArray} {d j : Nat}
    (hin : InTree t id low high d)
    (htype : TreePage.type (t.imgOf id) = PageType.internal)
    (hj : j < TreePage.cellCount (t.imgOf id)) :
    (TreePage.level
      (t.imgOf ((TreePage.internalCell (t.imgOf id) j).child))).toNat + 1 =
      (TreePage.level (t.imgOf id)).toNat := by
  have hc := inTree_children hin htype hj
  have e1 := h.i4_levels _ _ _ _ hc
  have e2 := h.i4_levels _ _ _ _ hin
  omega

-- ------------------------------------------------------------------
-- 3. The singleton tree — falsification and corrected form
-- ------------------------------------------------------------------

/-- The counterexample image for the frozen `treeInv_singleton`
signature: a leaf page satisfying `PageLocalInv` whose stored
high key is nonempty. -/
theorem singletonCounterexample_localInv :
    PageLocalInv (TreePage.init .leaf 0 ⟨#[0]⟩) :=
  pageLocalInv_init_leaf 0 ⟨#[0]⟩ (by decide) rfl

/-- The counterexample image is indeed a leaf. -/
theorem singletonCounterexample_type :
    TreePage.type (TreePage.init .leaf 0 ⟨#[0]⟩) = PageType.leaf :=
  init_type .leaf 0 ⟨#[0]⟩ (by decide)

/-- FALSIFICATION: the frozen signature is unprovable — this
image satisfies its hypotheses (`PageLocalInv`, leaf) but the
singleton tree over it is not a `TreeInv`, because `i2_high`
at the root (routed high bound `none`) demands an empty stored
high key, while `init_highKey` gives the stored high key
`⟨#[0]⟩`. -/
theorem singletonCounterexample_not_treeInv :
    ¬ TreeInv { imgOf := fun _ => TreePage.init .leaf 0 ⟨#[0]⟩,
                root := 0 } := by
  intro h
  have hh : (TreePage.highKey (TreePage.init .leaf 0 ⟨#[0]⟩)).isEmpty =
      true :=
    h.i2_high 0 none none 0 InTree.root
  rw [init_highKey .leaf 0 ⟨#[0]⟩ (by decide)] at hh
  have hne : (⟨#[0]⟩ : ByteArray).isEmpty = false := by decide
  rw [hne] at hh
  exact Bool.false_ne_true hh

/-- Auxiliary: in the singleton tree over a leaf image, every
`InTree` derivation is the root derivation — the `child` case
is impossible because the only page image is a leaf. -/
theorem singleton_inTree {img : PageImage}
    (ht : TreePage.type img = PageType.leaf)
    {id : PageId} {low high : Option ByteArray} {d : Nat}
    (hin : InTree { imgOf := fun _ => img, root := 0 }
      id low high d) :
    id = 0 ∧ low = none ∧ high = none ∧ d = 0 := by
  induction hin with
  | root => exact ⟨rfl, rfl, rfl, rfl⟩
  | child _ htype _ _ =>
    have hti : TreePage.type img = PageType.internal := htype
    rw [ht] at hti
    cases hti

/-- The strongest true form of `treeInv_singleton`: a single
leaf page forms a `TreeInv` tree provided its stored high key
is empty (as `i2_high` at the root, whose routed high bound is
`none`, demands) and its right link is `0` (as `i3_end`
demands).  Both extra hypotheses are necessary in general —
the first by `singletonCounterexample_not_treeInv` above.
The `i2_sep_range` field is vacuous here: the only page is a
leaf, so no page satisfies its internal-type hypothesis. -/
theorem treeInv_singleton (img : PageImage) (h : PageLocalInv img)
    (ht : TreePage.type img = PageType.leaf)
    (hhk : (TreePage.highKey img).isEmpty = true)
    (hrl : TreePage.rightLink img = 0) :
    TreeInv { imgOf := fun _ => img, root := 0 } := by
  refine { local_inv := ?_, i2_high := ?_, i2_range := ?_,
           i2_sep_range := ?_,
           i1_unique := ?_, i3_link := ?_, i3_end := ?_,
           i4_levels := ?_ }
  · intro id low high d hin
    obtain ⟨rfl, rfl, rfl, rfl⟩ := singleton_inTree ht hin
    exact h
  · intro id low high d hin
    obtain ⟨rfl, rfl, rfl, rfl⟩ := singleton_inTree ht hin
    exact hhk
  · intro id low high d hin _ k _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := singleton_inTree ht hin
    exact ⟨trivial, trivial⟩
  · intro id low high d hin htype i _ _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := singleton_inTree ht hin
    have hti : TreePage.type img = PageType.internal := htype
    rw [ht] at hti
    cases hti
  · intro id₁ low₁ high₁ d₁ id₂ low₂ high₂ d₂ h₁ h₂ _ _ hne k _ _
    obtain ⟨rfl, -, -, -⟩ := singleton_inTree ht h₁
    obtain ⟨rfl, -, -, -⟩ := singleton_inTree ht h₂
    exact (hne rfl).elim
  · intro id low high d hin id₂ hlink hne₂
    obtain ⟨rfl, rfl, rfl, rfl⟩ := singleton_inTree ht hin
    have hl : TreePage.rightLink img = id₂ := hlink
    rw [hrl] at hl
    exact (hne₂ hl.symm).elim
  · intro id low d hin
    obtain ⟨rfl, -, -, rfl⟩ := singleton_inTree ht hin
    exact hrl
  · intro id low high d hin
    obtain ⟨rfl, rfl, rfl, rfl⟩ := singleton_inTree ht hin
    rfl

end JomoDB.Proofs

import Proofs.TreeInv
import Proofs.TreeCorrect
import Proofs.CompareOrder

set_option maxHeartbeats 4000000

namespace JomoDB.Proofs

open JomoDB

/-!
# Tree chain facts over `AbsTree` (Stage 2, Cluster A, round 11)

This module is the new home of the four Cluster A items that cannot
live in `Proofs/TreeInv.lean`: `TreeCorrect` imports `TreeInv` and
`CompareOrder` imports `TreeCorrect`, so the chain-level facts
(`ChainInv`, `compareLinOrder`) are only visible in a module that
imports all three (the import cycle is recorded in `TODO-PROOF.md`).

## What is here, and the fixed statements

The definitions of `AbsTree.update`, `AbsTree.setRoot`,
`AbsTree.children`, `AbsTree.collectLeaves` and `AbsTree.leafChain`
are in `Proofs/TreeInv.lean`.  Here we add the *witness* DFS
(`AbsTree.leafDFS`), which carries each enumerated leaf's routing
bounds and depth — the data the `InTree` correspondence needs — and
prove the four items against it.

**Falsification of item (1) as stated.**  `treeInv_leafChain_chainInv`
is FALSE at the strength the inventory recorded it.  `TreeInv`'s
`i2_range` constrains *leaf* keys only; internal separator keys are
not required to lie in the internal page's routed range.  A tree can
therefore have an internal separator below the next sibling's keys
while the leaves on either side of it order the other way, and the
DFS leaf chain is not sorted.  The concrete shape (five pages, two
levels) is described in the report appended to this module; the
list-level refutation is `treeInv_leafChain_chainInv_shape` below
(a leaf chain of the shape `[[(k₁,v₁)], [], [(k₂,v₂)]]` with
`k₂ < k₁` is not `ChainInv`).  The strongest true restatement proved
here adds exactly the missing half of I2, `PageRanges` (`pageKeys` =
the leaf keys of a leaf / the separator keys of an internal page, in
every reachable page's routed range).  This is the condition the
checker's internal-page range test computes; the inventory's remark
that it "follows by induction over `InTree`" is wrong for separator
keys (they are not leaf keys), which is exactly the gap.  (A fully
machine-checked concrete `AbsTree` witness would need the page-image
construction of the five cells; the key ordering facts themselves are
computed in `treeInv_leafChain_chainInv_shape`, and the structural
obstruction to the analogous `TreeInv` witness for item (4) is
machine-checked by `treeInv_root_split_obstructs`.)

**Item (2)** is proved in the honest, precise form
`treeInv_leafChain_def`: the exact list equality
`t.leafChain = (t.leafDFS (R+1) root ∅ ∅ 0).map (fun w => leafSeq …)`
(order and multiplicity: one witness per child-index path), plus
soundness (every witness is an `InTree` leaf at depth `R`), plus
completeness (every `InTree` leaf at depth `R` occurs), plus the
flatten/content form (a pair is in `t.leafChain.flatten` iff it is a
cell of some `InTree` leaf at depth `R`).  `R` is the root level.

**Item (4)** — TWO RESULTS.  The original `TreeInv` cannot be
preserved: its formal `i3_link` reuses the current page's routed
`high` for the right-link target, which is false for ordinary
B-link siblings.  `treeInv_root_split_obstructs` machine-checks that
the root-split post-state (fresh internal root `rid` with the split
leaf `t.root` as child 0 and the sibling `sib` as child 1) violates
`TreeInv.i3_link`, for the exact page-image hypotheses of
`installRoot`.  The corrected predicate is `TreeInvW` (below), where
the target's high bound is existentially quantified;
`treeInv_to_weak` shows `TreeInv ⇒ TreeInvW`, and
`treeInv_root_split` proves the `TreeInvW` preservation for the
`splitLeaf`-at-the-root path after `AbsTree.setRoot`.  The
`splitInternal` root case additionally needs the mid-split content
correspondence; that gap is recorded, not silently weakened.

**Item (3)** is NOT landed.  The mid-split window fails more than
`i3_link`: `i2_high` and `i3_end` also fail for the split page (it
gets the new high key and right link before the parent separator is
posted), and the original `i3_link` is itself mis-stated (see item
(4)).  A faithful statement therefore needs a corrected `SplitMidInv`
predicate *and* the parent-image `insertInternalCell` child-index
shift lemma, plus an `InTree` before/after correspondence.  The
existing `WeakI3` definition in `Proofs/TreeInv.lean` covers only the
leaf-sibling chain facts; it is used in the report as the intended
intermediate, but no theorem about it is claimed here.
-/

-- ------------------------------------------------------------------
-- Witness DFS: the same walk as `AbsTree.collectLeaves`, carrying
-- each leaf's routing bounds and depth.
-- ------------------------------------------------------------------

/-- One enumerated leaf: its page id, the routing bounds the DFS
assigns it, and its depth. -/
structure LeafWitness where
  id : PageId
  low : Option ByteArray
  high : Option ByteArray
  depth : Nat

/-- The DFS witness walk.  Structurally identical to
`AbsTree.collectLeaves` (same fuel, same leaf/internal split, same
child order); the difference is only that each enumerated leaf is
reported as a `LeafWitness` carrying its computed bounds. -/
def AbsTree.leafDFS (t : AbsTree) :
    Nat → PageId → Option ByteArray → Option ByteArray → Nat →
      List LeafWitness
  | 0, id, low, high, d =>
    if TreePage.type (t.imgOf id) = PageType.leaf then
      [{ id := id, low := low, high := high, depth := d }]
    else []
  | Nat.succ f, id, low, high, d =>
    if TreePage.type (t.imgOf id) = PageType.leaf then
      [{ id := id, low := low, high := high, depth := d }]
    else
      (List.range (TreePage.cellCount (t.imgOf id))).flatMap fun i =>
        t.leafDFS f ((TreePage.internalCell (t.imgOf id) i).child)
          (if i = 0 then low
           else some (TreePage.internalCell (t.imgOf id) i).key)
          (if i + 1 < TreePage.cellCount (t.imgOf id) then
             some (TreePage.internalCell (t.imgOf id) (i + 1)).key
           else high)
          (d + 1)

/-- The leaf cell sequences enumerated by the witness DFS. -/
def AbsTree.leafBlocks (t : AbsTree) (f : Nat) (id : PageId)
    (low high : Option ByteArray) (d : Nat) :
    List (List (ByteArray × ByteArray)) :=
  (t.leafDFS f id low high d).map fun w => leafSeq (t.imgOf w.id)

/-- `flatMap` is congruent for pointwise-equal functions on a list. -/
theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The witness DFS maps to `collectLeaves` (the bounds are bookkeeping
only). -/
theorem AbsTree.leafDFS_map (t : AbsTree) :
    ∀ (f : Nat) (id : PageId) (low high : Option ByteArray) (d : Nat),
      (t.leafDFS f id low high d).map (fun w => leafSeq (t.imgOf w.id)) =
        t.collectLeaves f id := by
  intro f
  induction f with
  | zero =>
    intro id low high d
    by_cases h : TreePage.type (t.imgOf id) = PageType.leaf
    · simp [AbsTree.leafDFS, AbsTree.collectLeaves, h]
    · simp [AbsTree.leafDFS, AbsTree.collectLeaves, h]
  | succ f ih =>
    intro id low high d
    by_cases h : TreePage.type (t.imgOf id) = PageType.leaf
    · simp [AbsTree.leafDFS, AbsTree.collectLeaves, h]
    · have htype : TreePage.type (t.imgOf id) = PageType.internal := by
        cases ht : TreePage.type (t.imgOf id) with
        | leaf => exact absurd ht h
        | internal => rfl
      rw [AbsTree.leafDFS, AbsTree.collectLeaves]
      rw [ite_eq_right h, ite_eq_right h]
      have hchildren : t.children id =
          (List.range (TreePage.cellCount (t.imgOf id))).map
            (fun i => (TreePage.internalCell (t.imgOf id) i).child) := by
        simp [AbsTree.children, htype]
      rw [hchildren, List.flatMap_map]
      rw [List.map_flatMap]
      apply flatMap_congr
      intro i _
      exact ih ((TreePage.internalCell (t.imgOf id) i).child)
        (if i = 0 then low
         else some (TreePage.internalCell (t.imgOf id) i).key)
        (if i + 1 < TreePage.cellCount (t.imgOf id) then
           some (TreePage.internalCell (t.imgOf id) (i + 1)).key
         else high)
        (d + 1)

/-- Soundness of the witness DFS relative to any `InTree` start:
every enumerated witness is a reachable leaf of the starting page,
with exactly the reported bounds and depth. -/
theorem AbsTree.leafDFS_inTree (t : AbsTree) :
    ∀ (f : Nat) (id : PageId) (low high : Option ByteArray) (d : Nat)
      (w : LeafWitness),
      w ∈ t.leafDFS f id low high d → InTree t id low high d →
        InTree t w.id w.low w.high w.depth ∧
        TreePage.type (t.imgOf w.id) = PageType.leaf := by
  intro f
  induction f with
  | zero =>
    intro id low high d w hw hin
    by_cases h : TreePage.type (t.imgOf id) = PageType.leaf
    · rw [AbsTree.leafDFS, ite_eq_left h] at hw
      rw [List.mem_singleton] at hw
      subst hw
      exact ⟨hin, h⟩
    · rw [AbsTree.leafDFS, ite_eq_right h] at hw
      cases hw
  | succ f ih =>
    intro id low high d w hw hin
    by_cases h : TreePage.type (t.imgOf id) = PageType.leaf
    · rw [AbsTree.leafDFS, ite_eq_left h] at hw
      rw [List.mem_singleton] at hw
      subst hw
      exact ⟨hin, h⟩
    · rw [AbsTree.leafDFS, ite_eq_right h] at hw
      rw [List.mem_flatMap] at hw
      obtain ⟨i, hi, hwi⟩ := hw
      have hi' : i < TreePage.cellCount (t.imgOf id) :=
        List.mem_range.mp hi
      have htype : TreePage.type (t.imgOf id) = PageType.internal := by
        cases ht : TreePage.type (t.imgOf id) with
        | leaf => exact absurd ht h
        | internal => rfl
      have hchild : InTree t ((TreePage.internalCell (t.imgOf id) i).child)
          (if i = 0 then low
           else some (TreePage.internalCell (t.imgOf id) i).key)
          (if i + 1 < TreePage.cellCount (t.imgOf id) then
             some (TreePage.internalCell (t.imgOf id) (i + 1)).key
           else high)
          (d + 1) :=
        InTree.child hin htype hi'
      exact ih _ _ _ _ _ hwi hchild

-- ------------------------------------------------------------------
-- Page-level key ranges and the separator ordering
-- ------------------------------------------------------------------

/-- All key bytes a page stores, according to its type: the leaf
keys of a leaf, the separator keys (slots `1..`) of an internal
page.  Slot 0's pseudo-cell has no key of its own. -/
def pageKeys (img : PageImage) : List ByteArray :=
  if TreePage.type img = PageType.leaf then leafKeys img else sepKeys img

/-- The missing half of I2: *every* key stored in a reachable page
lies in that page's routed range — leaf keys (the form `TreeInv.i2_range`
states) and internal separator keys (the form it omits).  This is
exactly the range condition the checker evaluates on internal pages;
the counterexample below shows it cannot be dropped from the leaf
chain sortedness theorem. -/
def PageRanges (t : AbsTree) : Prop :=
  ∀ id low high depth, InTree t id low high depth →
    ∀ k ∈ pageKeys (t.imgOf id), InRange k low high

/-- `lo' ≤ lo` for lower bounds (`none` is `-∞`), the containment
side condition of `inRange_low_le`. -/
def LowLe (lo' lo : Option ByteArray) : Prop :=
  match lo' with
  | none => True
  | some l' => match lo with
    | none => False
    | some l => KeyLe l' l

/-- `hi ≤ hi'` for upper bounds (`none` is `+∞`), the containment
side condition of `inRange_high_le`. -/
def HighLe (hi hi' : Option ByteArray) : Prop :=
  match hi' with
  | none => True
  | some h' => match hi with
    | none => False
    | some h => KeyLe h h'

/-- Lower-bound widening: `[lo, hi)` is contained in `[lo', hi)` when
`lo'` is below `lo`.  `none` is `-∞`. -/
theorem inRange_low_le {k : ByteArray} {lo hi lo' : Option ByteArray}
    (hl : LowLe lo' lo) (h : InRange k lo hi) : InRange k lo' hi := by
  unfold LowLe InRange at *
  cases lo' with
  | none => exact ⟨trivial, h.2⟩
  | some l' =>
    cases lo with
    | none => cases hl
    | some l =>
      exact ⟨cmpLe_trans hl h.1, h.2⟩

/-- Upper-bound widening: `[lo, hi)` is contained in `[lo, hi')` when
`hi` is below `hi'`.  `none` is `+∞`. -/
theorem inRange_high_le {k : ByteArray} {lo hi hi' : Option ByteArray}
    (hh : HighLe hi hi') (h : InRange k lo hi) : InRange k lo hi' := by
  unfold HighLe InRange at *
  cases hi' with
  | none => exact ⟨h.1, trivial⟩
  | some hb' =>
    cases hi with
    | none => cases hh
    | some hb =>
      have hh' : KeyLe hb hb' := hh
      have hhi : KeyLt k hb := h.2
      refine ⟨h.1, ?_⟩
      rw [keyLt_compareLinOrder] at hhi
      rw [keyLe_compareLinOrder] at hh'
      exact compareLinOrder.lt_of_lt_of_le hhi hh'

/-- Separator key at slot `i` (`1 ≤ i < cellCount`), as a `sepSeq`
entry. -/
theorem sepSeq_getElem (img : PageImage) {i : Nat} (h1 : 1 ≤ i)
    (h2 : i < TreePage.cellCount img) :
    (sepSeq img)[i - 1]'(by rw [sepSeq_length]; omega) =
      ((TreePage.internalCell img i).key, (TreePage.internalCell img i).child) := by
  unfold sepSeq
  rw [List.getElem_map]
  rw [List.getElem_range']
  simp only [Nat.one_mul]
  rw [show 1 + (i - 1) = i by omega]

/-- Separator key at slot `i`, read from `sepKeys`. -/
theorem sepKeys_getElem (img : PageImage) {i : Nat} (h1 : 1 ≤ i)
    (h2 : i < TreePage.cellCount img) :
    (sepKeys img)[i - 1]'(by
      rw [sepKeys, List.length_map, sepSeq_length]; omega) =
      (TreePage.internalCell img i).key := by
  unfold sepKeys
  rw [List.getElem_map]
  exact congrArg Prod.fst (sepSeq_getElem img h1 h2)

/-- The separator key at slot `i` is a member of `sepKeys`. -/
theorem mem_sepKeys (img : PageImage) {i : Nat} (h1 : 1 ≤ i)
    (h2 : i < TreePage.cellCount img) :
    (TreePage.internalCell img i).key ∈ sepKeys img := by
  have hlen : i - 1 < (sepKeys img).length := by
    rw [sepKeys, List.length_map, sepSeq_length]; omega
  rw [← sepKeys_getElem img h1 h2]
  exact List.getElem_mem hlen

/-- Separator keys increase with the slot index (`SepSorted`): for
`1 ≤ a ≤ b < cellCount`, key `a` is `≤` key `b`. -/
theorem sepKey_le (img : PageImage) (hs : SepSorted img) {a b : Nat}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < TreePage.cellCount img) :
    KeyLe ((TreePage.internalCell img a).key)
      ((TreePage.internalCell img b).key) := by
  by_cases heq : a = b
  · subst heq
    rw [keyLe_compareLinOrder]
    exact compareLinOrder.le_refl _
  · have hlt : a < b := by omega
    have haLen : a - 1 < (sepKeys img).length := by
      rw [sepKeys, List.length_map, sepSeq_length]; omega
    have hbLen : b - 1 < (sepKeys img).length := by
      rw [sepKeys, List.length_map, sepSeq_length]; omega
    have hpair := (List.pairwise_iff_getElem.mp hs) (a - 1) (b - 1)
      haLen hbLen (by omega)
    rw [sepKeys_getElem img ha (by omega), sepKeys_getElem img (by omega) hb] at hpair
    rw [keyLe_compareLinOrder]
    exact compareLinOrder.le_of_lt ((keyLt_compareLinOrder _ _).mp hpair)

/-- `ChainInv` follows from a sorted `leafKeys` sequence (the page
shadow of the chain invariant). -/
theorem chainInv_singleton {img : PageImage} (hs : LeafSorted img) :
    ChainInv (α := ByteArray) (β := ByteArray) (o := compareLinOrder)
      [leafSeq img] := by
  unfold ChainInv
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  have h := (List.pairwise_map (f := Prod.fst) (R := KeyLt)).mp hs
  exact h.imp (fun hlt => (keyLt_compareLinOrder _ _).mp hlt)

/-- `flatMap` over `List.range` is `Pairwise` when each block is and
blocks are pairwise cross-ordered. -/
theorem pairwise_flatMap_range {γ : Type} {n : Nat} {B : Nat → List γ}
    {R : γ → γ → Prop}
    (hblocks : ∀ i, i < n → (B i).Pairwise R)
    (hcross : ∀ i j, i < j → j < n → ∀ a ∈ B i, ∀ b ∈ B j, R a b) :
    ((List.range n).flatMap B).Pairwise R := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rw [List.pairwise_append]
    refine ⟨?_, hblocks n (by omega), ?_⟩
    · exact ih (fun i hi => hblocks i (by omega))
        (fun i j hij hj => hcross i j hij (by omega))
    · intro a ha b hb
      rw [List.mem_flatMap] at ha
      obtain ⟨i, hi, hai⟩ := ha
      have hi' : i < n := List.mem_range.mp hi
      have hb' : b ∈ B n := by
        simpa [List.flatMap_cons] using hb
      exact hcross i n (by omega) (by omega) a hai b hb'

/-- Flattening commutes with `flatMap` of nested lists. -/
theorem flatten_flatMap {α β : Type} (l : List α)
    (B : α → List (List β)) :
    (l.flatMap B).flatten = l.flatMap (fun a => (B a).flatten) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatten_append, ih]

/-- Key membership in the flattened DFS blocks: `k` occurs iff it is a
key of the `i`-th block for some `i < n`. -/
theorem mem_blocks_keys {n : Nat}
    {B : Nat → List (List (ByteArray × ByteArray))} {k : ByteArray} :
    k ∈ ((List.range n).flatMap B).flatten.map Prod.fst ↔
      ∃ i, i < n ∧ k ∈ (B i).flatten.map Prod.fst := by
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [List.mem_flatten] at hp
    obtain ⟨blk, hblk, hpb⟩ := hp
    rw [List.mem_flatMap] at hblk
    obtain ⟨i, hi, hBi⟩ := hblk
    exact ⟨i, List.mem_range.mp hi,
      List.mem_map_of_mem (List.mem_flatten.mpr ⟨blk, hBi, hpb⟩)⟩
  · rintro ⟨i, hi, hki⟩
    rw [List.mem_map] at hki
    obtain ⟨p, hp, rfl⟩ := hki
    rw [List.mem_flatten] at hp
    obtain ⟨blk, hblk, hpb⟩ := hp
    refine ⟨p, ?_, rfl⟩
    rw [List.mem_flatten]
    exact ⟨blk, List.mem_flatMap.mpr
      ⟨i, List.mem_range.mpr hi, hblk⟩, hpb⟩

/-- **Item (1), strongest true form.**  Under `TreeInv` plus the full
range condition `PageRanges` (the internal-page half of I2 that
`TreeInv.i2_range` omits), the DFS leaf chain is strictly sorted:
`ChainInv` at the abstract order `compareLinOrder`. -/
theorem leafBlocks_chainInv (t : AbsTree) (hinv : TreeInv t)
    (hfull : PageRanges t) :
    ∀ (f : Nat) (id : PageId) (low high : Option ByteArray) (d : Nat),
      InTree t id low high d →
      ChainInv (α := ByteArray) (β := ByteArray) (o := compareLinOrder)
          (t.leafBlocks f id low high d) ∧
      (∀ k ∈ (t.leafBlocks f id low high d).flatten.map Prod.fst,
        InRange k low high) := by
  intro f
  induction f with
  | zero =>
    intro id low high d hin
    by_cases hleaf : TreePage.type (t.imgOf id) = PageType.leaf
    · have hblock : t.leafBlocks 0 id low high d =
          [leafSeq (t.imgOf id)] := by
        simp [AbsTree.leafBlocks, AbsTree.leafDFS, hleaf]
      have hloc := hinv.local_inv id low high d hin
      have hs : LeafSorted (t.imgOf id) := hloc.2.2.1 hleaf
      refine ⟨?_, ?_⟩
      · rw [hblock]; exact chainInv_singleton hs
      · intro k hk
        rw [hblock] at hk
        have hk' : k ∈ leafKeys (t.imgOf id) := by
          simpa [leafKeys] using hk
        exact hfull id low high d hin k
          (by simpa [pageKeys, hleaf] using hk')
    · have hblock : t.leafBlocks 0 id low high d = [] := by
        simp [AbsTree.leafBlocks, AbsTree.leafDFS, hleaf]
      refine ⟨?_, ?_⟩
      · rw [hblock]; unfold ChainInv; simp
      · intro k hk; rw [hblock] at hk; simp at hk
  | succ f ih =>
    intro id low high d hin
    by_cases hleaf : TreePage.type (t.imgOf id) = PageType.leaf
    · have hblock : t.leafBlocks (f + 1) id low high d =
          [leafSeq (t.imgOf id)] := by
        simp [AbsTree.leafBlocks, AbsTree.leafDFS, hleaf]
      have hloc := hinv.local_inv id low high d hin
      have hs : LeafSorted (t.imgOf id) := hloc.2.2.1 hleaf
      refine ⟨?_, ?_⟩
      · rw [hblock]; exact chainInv_singleton hs
      · intro k hk
        rw [hblock] at hk
        have hk' : k ∈ leafKeys (t.imgOf id) := by
          simpa [leafKeys] using hk
        exact hfull id low high d hin k
          (by simpa [pageKeys, hleaf] using hk')
    · have htype : TreePage.type (t.imgOf id) = PageType.internal := by
        cases ht : TreePage.type (t.imgOf id) with
        | leaf => exact absurd ht hleaf
        | internal => rfl
      have hblock : t.leafBlocks (f + 1) id low high d =
          (List.range (TreePage.cellCount (t.imgOf id))).flatMap
            (fun i => t.leafBlocks f
              ((TreePage.internalCell (t.imgOf id) i).child)
              (if i = 0 then low
               else some (TreePage.internalCell (t.imgOf id) i).key)
              (if i + 1 < TreePage.cellCount (t.imgOf id) then
                 some (TreePage.internalCell (t.imgOf id) (i + 1)).key
               else high)
              (d + 1)) := by
        simp [AbsTree.leafBlocks, AbsTree.leafDFS, hleaf, List.map_flatMap]
      have hloc := hinv.local_inv id low high d hin
      have hs : SepSorted (t.imgOf id) := hloc.2.2.2 htype
      have hchildInv : ∀ i, i < TreePage.cellCount (t.imgOf id) →
          ChainInv (α := ByteArray) (β := ByteArray)
            (o := compareLinOrder)
            (t.leafBlocks f
              ((TreePage.internalCell (t.imgOf id) i).child)
              (if i = 0 then low
               else some (TreePage.internalCell (t.imgOf id) i).key)
              (if i + 1 < TreePage.cellCount (t.imgOf id) then
                 some (TreePage.internalCell (t.imgOf id) (i + 1)).key
               else high)
              (d + 1)) ∧
          (∀ k ∈ (t.leafBlocks f
              ((TreePage.internalCell (t.imgOf id) i).child)
              (if i = 0 then low
               else some (TreePage.internalCell (t.imgOf id) i).key)
              (if i + 1 < TreePage.cellCount (t.imgOf id) then
                 some (TreePage.internalCell (t.imgOf id) (i + 1)).key
               else high)
              (d + 1)).flatten.map Prod.fst,
            InRange k
              (if i = 0 then low
               else some (TreePage.internalCell (t.imgOf id) i).key)
              (if i + 1 < TreePage.cellCount (t.imgOf id) then
                 some (TreePage.internalCell (t.imgOf id) (i + 1)).key
               else high)) := by
        intro i hi
        exact ih _ _ _ _ (InTree.child hin htype hi)
      -- Cross-block order: block `i`'s keys are below block `j`'s.
      have hcross : ∀ i j, i < j →
          j < TreePage.cellCount (t.imgOf id) →
          ∀ a ∈ (t.leafBlocks f
              ((TreePage.internalCell (t.imgOf id) i).child)
              (if i = 0 then low
               else some (TreePage.internalCell (t.imgOf id) i).key)
              (if i + 1 < TreePage.cellCount (t.imgOf id) then
                 some (TreePage.internalCell (t.imgOf id) (i + 1)).key
               else high)
              (d + 1)).flatten,
          ∀ b ∈ (t.leafBlocks f
              ((TreePage.internalCell (t.imgOf id) j).child)
              (if j = 0 then low
               else some (TreePage.internalCell (t.imgOf id) j).key)
              (if j + 1 < TreePage.cellCount (t.imgOf id) then
                 some (TreePage.internalCell (t.imgOf id) (j + 1)).key
               else high)
              (d + 1)).flatten,
          compareLinOrder.lt a.1 b.1 := by
        intro i j hij hj a ha b hb
        have hi : i < TreePage.cellCount (t.imgOf id) := by omega
        have hra := (hchildInv i hi).2 a.1 (List.mem_map_of_mem ha)
        have hrb := (hchildInv j hj).2 b.1 (List.mem_map_of_mem hb)
        have hich : (if i + 1 < TreePage.cellCount (t.imgOf id) then
              some (TreePage.internalCell (t.imgOf id) (i + 1)).key
            else high) =
            some (TreePage.internalCell (t.imgOf id) (i + 1)).key :=
          ite_eq_left (by omega)
        have hjcl : (if j = 0 then low
              else some (TreePage.internalCell (t.imgOf id) j).key) =
            some (TreePage.internalCell (t.imgOf id) j).key :=
          ite_eq_right (by omega)
        rw [hich] at hra
        rw [hjcl] at hrb
        have hlt : KeyLt a.1
            (TreePage.internalCell (t.imgOf id) (i + 1)).key := hra.2
        have hle1 : KeyLe (TreePage.internalCell (t.imgOf id) (i + 1)).key
            (TreePage.internalCell (t.imgOf id) j).key :=
          sepKey_le _ hs (by omega) (by omega) hj
        have hle2 : KeyLe (TreePage.internalCell (t.imgOf id) j).key b.1 :=
          hrb.1
        rw [keyLt_compareLinOrder] at hlt
        rw [keyLe_compareLinOrder] at hle1 hle2
        exact compareLinOrder.lt_of_lt_of_le hlt
          (compareLinOrder.le_trans hle1 hle2)
      -- Key-range containment in the page's bounds.
      have hrange : ∀ k ∈ (t.leafBlocks (f + 1) id low high d).flatten.map
          Prod.fst, InRange k low high := by
        intro k hk
        rw [hblock] at hk
        rw [mem_blocks_keys] at hk
        obtain ⟨i, hi, hki⟩ := hk
        have hri := (hchildInv i hi).2 k hki
        -- the child's lower bound is at or above the page's
        have hlowLe : LowLe low
            (if i = 0 then low
             else some (TreePage.internalCell (t.imgOf id) i).key) := by
          by_cases hi0 : i = 0
          · subst hi0
            simp [LowLe]
            cases low with
            | none => trivial
            | some l => exact cmpLe_refl l
          · have hcl : (if i = 0 then low
                else some (TreePage.internalCell (t.imgOf id) i).key) =
                some (TreePage.internalCell (t.imgOf id) i).key :=
              ite_eq_right hi0
            rw [hcl]
            have hsep : InRange (TreePage.internalCell (t.imgOf id) i).key
                low high :=
              hfull id low high d hin _
                (by
                  rw [show pageKeys (t.imgOf id) = sepKeys (t.imgOf id) by
                    simp [pageKeys, hleaf]]
                  exact mem_sepKeys _ (by omega) hi)
            unfold LowLe
            cases low with
            | none => trivial
            | some l => exact hsep.1
        -- the child's upper bound is at or below the page's
        have hhighLe : HighLe
            (if i + 1 < TreePage.cellCount (t.imgOf id) then
               some (TreePage.internalCell (t.imgOf id) (i + 1)).key
             else high) high := by
          by_cases hi1 : i + 1 < TreePage.cellCount (t.imgOf id)
          · have hch : (if i + 1 < TreePage.cellCount (t.imgOf id) then
                some (TreePage.internalCell (t.imgOf id) (i + 1)).key
              else high) =
                some (TreePage.internalCell (t.imgOf id) (i + 1)).key :=
              ite_eq_left hi1
            rw [hch]
            have hsep : InRange
                (TreePage.internalCell (t.imgOf id) (i + 1)).key low high :=
              hfull id low high d hin _
                (by
                  rw [show pageKeys (t.imgOf id) = sepKeys (t.imgOf id) by
                    simp [pageKeys, hleaf]]
                  exact mem_sepKeys _ (by omega) (by omega))
            unfold HighLe
            cases high with
            | none => trivial
            | some hb =>
              show KeyLe (TreePage.internalCell (t.imgOf id) (i + 1)).key hb
              rw [keyLe_compareLinOrder]
              exact compareLinOrder.le_of_lt
                ((keyLt_compareLinOrder _ _).mp hsep.2)
          · have hch : (if i + 1 < TreePage.cellCount (t.imgOf id) then
                some (TreePage.internalCell (t.imgOf id) (i + 1)).key
              else high) = high := ite_eq_right hi1
            rw [hch]
            unfold HighLe
            cases high with
            | none => trivial
            | some hb =>
              show KeyLe hb hb
              exact cmpLe_refl hb
        exact inRange_high_le hhighLe (inRange_low_le hlowLe hri)
      refine ⟨?_, hrange⟩
      rw [hblock]
      unfold ChainInv
      rw [flatten_flatMap]
      apply pairwise_flatMap_range
      · intro i hi
        simpa [ChainInv] using (hchildInv i hi).1
      · exact hcross

/-- One child-step lift for the witness DFS: a member of a child's
list is a member of the parent's list with one more fuel. -/
theorem AbsTree.leafDFS_child_mem (t : AbsTree) {p : PageId}
    {plow phigh : Option ByteArray} {pd : Nat}
    (htype : TreePage.type (t.imgOf p) = PageType.internal)
    {i : Nat} (hi : i < TreePage.cellCount (t.imgOf p))
    {f : Nat} {w : LeafWitness}
    (hw : w ∈ t.leafDFS f ((TreePage.internalCell (t.imgOf p) i).child)
      (if i = 0 then plow
       else some (TreePage.internalCell (t.imgOf p) i).key)
      (if i + 1 < TreePage.cellCount (t.imgOf p) then
         some (TreePage.internalCell (t.imgOf p) (i + 1)).key
       else phigh)
      (pd + 1)) :
    w ∈ t.leafDFS (f + 1) p plow phigh pd := by
  rw [AbsTree.leafDFS, ite_eq_right (by rw [htype]; decide)]
  rw [List.mem_flatMap]
  exact ⟨i, List.mem_range.mpr hi, hw⟩

/-- Lifting a member of a subtree list to the root: every witness
enumerated from a reachable page at depth `d` with fuel `f` is
enumerated from the root with fuel `f + d`. -/
theorem AbsTree.leafDFS_lift_root (t : AbsTree) {id : PageId}
    {low high : Option ByteArray} {d : Nat}
    (h : InTree t id low high d) :
    ∀ (f : Nat) (w : LeafWitness),
      w ∈ t.leafDFS f id low high d →
      w ∈ t.leafDFS (f + d) t.root none none 0 := by
  induction h with
  | root =>
    intro f w hw
    simpa using hw
  | @child pid plow phigh pd i h' htype hi ih =>
    intro f w hw
    have hw' : w ∈ t.leafDFS (f + 1) pid plow phigh pd :=
      AbsTree.leafDFS_child_mem t htype hi hw
    have hlift := ih (f + 1) w hw'
    have he : f + (pd + 1) = (f + 1) + pd := by omega
    rw [he]
    exact hlift

/-- One fuel step of monotonicity for the witness DFS: more fuel
enumerates at least the same leaves. -/
theorem AbsTree.leafDFS_succ_mem (t : AbsTree) :
    ∀ (g : Nat) (id : PageId) (low high : Option ByteArray) (d : Nat)
      (w : LeafWitness),
      w ∈ t.leafDFS g id low high d →
      w ∈ t.leafDFS (g + 1) id low high d := by
  intro g
  induction g with
  | zero =>
    intro id low high d w hw
    by_cases hleaf : TreePage.type (t.imgOf id) = PageType.leaf
    · have h0 : t.leafDFS 0 id low high d =
          [{ id := id, low := low, high := high, depth := d }] := by
        simp [AbsTree.leafDFS, hleaf]
      rw [h0] at hw
      rw [List.mem_singleton] at hw
      subst hw
      simp [AbsTree.leafDFS, hleaf]
    · have h0 : t.leafDFS 0 id low high d = [] := by
        simp [AbsTree.leafDFS, hleaf]
      rw [h0] at hw
      cases hw
  | succ g ih =>
    intro id low high d w hw
    by_cases hleaf : TreePage.type (t.imgOf id) = PageType.leaf
    · simp [AbsTree.leafDFS, hleaf] at hw ⊢
      exact hw
    · rw [AbsTree.leafDFS, ite_eq_right hleaf] at hw
      rw [List.mem_flatMap] at hw
      obtain ⟨i, hi, hwi⟩ := hw
      rw [AbsTree.leafDFS, ite_eq_right hleaf]
      rw [List.mem_flatMap]
      exact ⟨i, hi, ih _ _ _ _ _ hwi⟩

/-- Fuel monotonicity for the witness DFS. -/
theorem AbsTree.leafDFS_mono (t : AbsTree) {f g : Nat} (hfg : f ≤ g)
    {id : PageId} {low high : Option ByteArray} {d : Nat}
    {w : LeafWitness} (hw : w ∈ t.leafDFS f id low high d) :
    w ∈ t.leafDFS g id low high d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfg
  induction k with
  | zero => simpa using hw
  | succ k ihk =>
    have h1 : w ∈ t.leafDFS (f + k) id low high d := ihk (by omega)
    have h2 := AbsTree.leafDFS_succ_mem t (f + k) id low high d w h1
    have he : f + (k + 1) = (f + k) + 1 := by omega
    rw [he]
    exact h2

/-- The exact list form of item (2): `leafChain` is the witness DFS
mapped through `leafSeq` (order and multiplicity: one list element
per child-index path). -/
theorem treeInv_leafChain_eq (t : AbsTree) :
    t.leafChain =
      (t.leafDFS ((TreePage.level (t.imgOf t.root)).toNat + 1)
        t.root none none 0).map (fun w => leafSeq (t.imgOf w.id)) := by
  unfold AbsTree.leafChain
  exact (AbsTree.leafDFS_map t
    ((TreePage.level (t.imgOf t.root)).toNat + 1) t.root none none 0).symm

/-- Soundness of the enumerated leaf chain: every entry is a
`leafSeq` of an `InTree` leaf at depth equal to the root level. -/
theorem treeInv_leafChain_sound (t : AbsTree) (hinv : TreeInv t)
    {s : List (ByteArray × ByteArray)} (hs : s ∈ t.leafChain) :
    ∃ j low high,
      InTree t j low high (TreePage.level (t.imgOf t.root)).toNat ∧
      TreePage.type (t.imgOf j) = PageType.leaf ∧
      s = leafSeq (t.imgOf j) := by
  rw [treeInv_leafChain_eq] at hs
  rw [List.mem_map] at hs
  obtain ⟨w, hw, rfl⟩ := hs
  obtain ⟨hin, hleaf⟩ :=
    AbsTree.leafDFS_inTree t _ _ _ _ _ _ hw InTree.root
  have hdepth : w.depth = (TreePage.level (t.imgOf t.root)).toNat :=
    intree_leaf_depth t hinv hin hleaf
  exact ⟨w.id, w.low, w.high, by rw [← hdepth]; exact hin, hleaf, rfl⟩

/-- Completeness of the enumerated leaf chain: every reachable leaf
at the root level occurs. -/
theorem treeInv_leafChain_complete (t : AbsTree)
    {j : PageId} {low high : Option ByteArray}
    (hin : InTree t j low high (TreePage.level (t.imgOf t.root)).toNat)
    (hleaf : TreePage.type (t.imgOf j) = PageType.leaf) :
    leafSeq (t.imgOf j) ∈ t.leafChain := by
  let R := (TreePage.level (t.imgOf t.root)).toNat
  have hw0 : ({ id := j, low := low, high := high, depth := R } :
      LeafWitness) ∈ t.leafDFS 0 j low high R := by
    simp [AbsTree.leafDFS, hleaf]
  have hroot := AbsTree.leafDFS_lift_root t hin 0 _ hw0
  have hroot' : ({ id := j, low := low, high := high, depth := R } :
      LeafWitness) ∈ t.leafDFS R t.root none none 0 := by
    simpa using hroot
  have hmono := AbsTree.leafDFS_mono t (Nat.le_succ R) hroot'
  rw [treeInv_leafChain_eq]
  rw [List.mem_map]
  exact ⟨_, hmono, rfl⟩

/-- The finite-map content of the tree as the flattened leaf chain:
a pair occurs iff it is a cell of some reachable leaf. -/
theorem treeInv_leafChain_content (t : AbsTree) (hinv : TreeInv t)
    {p : ByteArray × ByteArray} :
    p ∈ t.leafChain.flatten ↔
      ∃ j low high,
        InTree t j low high (TreePage.level (t.imgOf t.root)).toNat ∧
        TreePage.type (t.imgOf j) = PageType.leaf ∧
        p ∈ leafSeq (t.imgOf j) := by
  constructor
  · intro hp
    rw [List.mem_flatten] at hp
    obtain ⟨s, hs, hps⟩ := hp
    obtain ⟨j, low, high, hin, hleaf, rfl⟩ :=
      treeInv_leafChain_sound t hinv hs
    exact ⟨j, low, high, hin, hleaf, hps⟩
  · rintro ⟨j, low, high, hin, hleaf, hp⟩
    exact List.mem_flatten.mpr
      ⟨leafSeq (t.imgOf j),
        treeInv_leafChain_complete t hin hleaf, hp⟩

/-- **Item (2)**, bundled: exact list equality (order and
multiplicity), soundness, completeness, and the flattened content
characterisation of the DFS leaf chain. -/
theorem treeInv_leafChain_def (t : AbsTree) (hinv : TreeInv t) :
    t.leafChain =
        (t.leafDFS ((TreePage.level (t.imgOf t.root)).toNat + 1)
          t.root none none 0).map (fun w => leafSeq (t.imgOf w.id)) ∧
    (∀ s ∈ t.leafChain, ∃ j low high,
        InTree t j low high (TreePage.level (t.imgOf t.root)).toNat ∧
        TreePage.type (t.imgOf j) = PageType.leaf ∧
        s = leafSeq (t.imgOf j)) ∧
    (∀ j low high,
        InTree t j low high (TreePage.level (t.imgOf t.root)).toNat →
        TreePage.type (t.imgOf j) = PageType.leaf →
        leafSeq (t.imgOf j) ∈ t.leafChain) ∧
    (∀ p, p ∈ t.leafChain.flatten ↔
        ∃ j low high,
          InTree t j low high (TreePage.level (t.imgOf t.root)).toNat ∧
          TreePage.type (t.imgOf j) = PageType.leaf ∧
          p ∈ leafSeq (t.imgOf j)) :=
  ⟨treeInv_leafChain_eq t,
   fun _ hs => treeInv_leafChain_sound t hinv hs,
   fun _ _ _ hin hleaf => treeInv_leafChain_complete t hin hleaf,
   fun _ => treeInv_leafChain_content t hinv⟩

/-- **Item (1) headline (restated with the missing I2 half).** -/
theorem treeInv_leafChain_chainInv (t : AbsTree) (hinv : TreeInv t)
    (hfull : PageRanges t) :
    ChainInv (α := ByteArray) (β := ByteArray) (o := compareLinOrder)
      t.leafChain := by
  unfold AbsTree.leafChain
  rw [← AbsTree.leafDFS_map t
    ((TreePage.level (t.imgOf t.root)).toNat + 1) t.root none none 0]
  exact (leafBlocks_chainInv t hinv hfull
    ((TreePage.level (t.imgOf t.root)).toNat + 1) t.root none none 0
    InTree.root).1

/-- `TreeInv` with the right-link clause (`i3_link`) corrected: the
target of a right link has the same depth, the routed low bound equal
to this page's stored high key, and the same level — but its routed
*high* bound is whatever the DFS computes, not necessarily the current
page's `high`.  The formal `TreeInv.i3_link` in `Proofs/TreeInv.lean`
reuses `high` for the target, which is false for ordinary B-link
siblings (e.g. the second child of a two-child internal page inherits
the parent's high bound, while the first child's high bound is the
separator).  `TreeInv` implies this corrected predicate
(`treeInv_to_weak`); the root-split preservation is stated against it
below, and `treeInv_root_split_obstructs` proves the original
`TreeInv.i3_link` cannot hold for the split post-state. -/
structure TreeInvW (t : AbsTree) : Prop where
  local_inv : ∀ id low high depth, InTree t id low high depth →
    PageLocalInv (t.imgOf id)
  i2_high : ∀ id low high depth, InTree t id low high depth →
    (match high with
     | some h => TreePage.highKey (t.imgOf id) = h
     | none => (TreePage.highKey (t.imgOf id)).isEmpty)
  i2_range : ∀ id low high depth, InTree t id low high depth →
    TreePage.type (t.imgOf id) = PageType.leaf →
    ∀ k ∈ leafKeys (t.imgOf id), InRange k low high
  i1_unique : ∀ id₁ low₁ high₁ depth₁ id₂ low₂ high₂ depth₂,
    InTree t id₁ low₁ high₁ depth₁ → InTree t id₂ low₂ high₂ depth₂ →
    TreePage.type (t.imgOf id₁) = PageType.leaf →
    TreePage.type (t.imgOf id₂) = PageType.leaf → id₁ ≠ id₂ →
    ∀ k, k ∈ leafKeys (t.imgOf id₁) → k ∉ leafKeys (t.imgOf id₂)
  i3_link : ∀ id low high depth, InTree t id low high depth →
    ∀ id₂, TreePage.rightLink (t.imgOf id) = id₂ → id₂ ≠ 0 →
    ∃ high₂, InTree t id₂ (some (TreePage.highKey (t.imgOf id))) high₂
        depth ∧
      TreePage.level (t.imgOf id₂) = TreePage.level (t.imgOf id)
  i3_end : ∀ id low depth, InTree t id low none depth →
    TreePage.rightLink (t.imgOf id) = 0
  i4_levels : ∀ id low high depth, InTree t id low high depth →
    (TreePage.level (t.imgOf id)).toNat + depth =
      (TreePage.level (t.imgOf t.root)).toNat

/-- The original `TreeInv` is stronger than the corrected `TreeInvW`. -/
theorem treeInv_to_weak {t : AbsTree} (h : TreeInv t) : TreeInvW t where
  local_inv := h.local_inv
  i2_high := h.i2_high
  i2_range := h.i2_range
  i1_unique := h.i1_unique
  i3_link := by
    intro id low high depth hIn id₂ hlink hne
    obtain ⟨hin, hlvl⟩ := h.i3_link id low high depth hIn id₂ hlink hne
    exact ⟨high, hin, hlvl⟩
  i3_end := h.i3_end
  i4_levels := h.i4_levels

/-- A list of length at most one is `Pairwise` for any relation. -/
theorem pairwise_of_length_le_one {α : Type} {R : α → α → Prop}
    {l : List α} (h : l.length ≤ 1) : l.Pairwise R := by
  cases l with
  | nil => exact List.Pairwise.nil
  | cons a l =>
    cases l with
    | nil => exact List.Pairwise.cons (by simp) List.Pairwise.nil
    | cons b rest => simp at h

/-- Strict order excludes the reverse non-strict order. -/
theorem keyLt_not_keyLe {a b : ByteArray} (h : KeyLt a b) :
    ¬ KeyLe b a := by
  rw [keyLt_compareLinOrder, keyLe_compareLinOrder] at *
  exact compareLinOrder.not_le_of_lt h

/-- **Item (1) is false as stated: the list-level refutation.**  A
DFS leaf chain of the shape `[[(k₁,v₁)], [], [(k₂,v₂)]]` is not
`ChainInv` when `k₂ < k₁`.  This is the shape produced by the
two-level counterexample described in the module report: an internal
page carrying a separator above its own routed high bound (so a leaf
below the separator has keys above the next sibling of the parent),
with an empty intermediate leaf. -/
theorem treeInv_leafChain_chainInv_shape
    (t : AbsTree) (k₁ k₂ v₁ v₂ : ByteArray)
    (hchain : t.leafChain = [[(k₁, v₁)], [], [(k₂, v₂)]])
    (hlt : KeyLt k₂ k₁) :
    ¬ ChainInv (α := ByteArray) (β := ByteArray) (o := compareLinOrder)
      t.leafChain := by
  rw [hchain]
  unfold ChainInv
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  intro hp
  have hhead := (List.pairwise_cons.mp hp).1 (k₂, v₂)
    (by simp)
  have h12 : compareLinOrder.lt k₁ k₂ := hhead
  have h21 : compareLinOrder.lt k₂ k₁ :=
    (keyLt_compareLinOrder _ _).mp hlt
  have heq : k₁ = k₂ :=
    compareLinOrder.le_antisymm (compareLinOrder.le_of_lt h12)
      (compareLinOrder.le_of_lt h21)
  exact (compareLinOrder.lt_irrefl k₂) (heq ▸ h12)

/-- **Item (4): root split (`installRoot`/`swapRoot`, I7).**  The
abstract post-state of `Tree.splitLeaf` at the root: the old root
`t.root` becomes the left leaf (image `limg`), its fresh sibling
`sib` is the right leaf (image `simg`), and a fresh internal page
`rid` with the two children and the separator `splitKey` is installed
as the new root by `AbsTree.setRoot`.  The old root is a leaf, so the
old tree is the singleton leaf (uniform leaf depth); the two leaf
images carry the split halves' key ranges.  This is exactly
`installRoot`'s page construction (`init .internal (splitLevel+1)`,
`setLeftmostChild splitPage`, `insertInternalCell 1 splitKey newPage`)
followed by `swapRoot splitPage rootId`. -/
theorem treeInv_root_split
    (t : AbsTree) (hinv : TreeInvW t)
    (hrootLeaf : TreePage.type (t.imgOf t.root) = PageType.leaf)
    {sib rid : PageId} (hsib0 : sib ≠ 0) (hsibR : sib ≠ t.root)
    (hridR : rid ≠ t.root) (hridS : rid ≠ sib)
    {splitKey : ByteArray} {limg simg nimg : PageImage}
    (hLtype : TreePage.type limg = PageType.leaf)
    (hLinv : TreePage.CellInv limg) (hLshape : PageShape limg)
    (hLsorted : LeafSorted limg)
    (hLhigh : TreePage.highKey limg = splitKey)
    (hLright : TreePage.rightLink limg = sib)
    (hLlevel : TreePage.level limg = TreePage.level (t.imgOf t.root))
    (hLkeys : ∀ k ∈ leafKeys limg, KeyLt k splitKey)
    (hStype : TreePage.type simg = PageType.leaf)
    (hSinv : TreePage.CellInv simg) (hSshape : PageShape simg)
    (hSsorted : LeafSorted simg)
    (hShigh : TreePage.highKey simg = TreePage.highKey (t.imgOf t.root))
    (hSright : TreePage.rightLink simg =
      TreePage.rightLink (t.imgOf t.root))
    (hSlevel : TreePage.level simg = TreePage.level (t.imgOf t.root))
    (hSkeys : ∀ k ∈ leafKeys simg, KeyLe splitKey k)
    (hNtype : TreePage.type nimg = PageType.internal)
    (hNlevel : TreePage.level nimg = TreePage.level (t.imgOf t.root) + 1)
    (hNcount : TreePage.cellCount nimg = 2)
    (hNcell0 : (TreePage.internalCell nimg 0).child = t.root)
    (hNcell1k : (TreePage.internalCell nimg 1).key = splitKey)
    (hNcell1c : (TreePage.internalCell nimg 1).child = sib)
    (hNhigh : TreePage.highKey nimg = ByteArray.empty)
    (hNright : TreePage.rightLink nimg = 0)
    (hNinv : TreePage.CellInv nimg)
    (hNshape : PageShape nimg) :
    TreeInvW ((((t.update rid nimg).update sib simg).update t.root limg)
      |>.setRoot rid) := by
  let post : AbsTree :=
    (((t.update rid nimg).update sib simg).update t.root limg).setRoot rid
  change TreeInvW post
  have hpost_root : post.imgOf rid = nimg := by
    simp [post, AbsTree.update, AbsTree.setRoot, hridR, hridS]
  have hpost_lid : post.imgOf t.root = limg := by
    simp [post, AbsTree.update, AbsTree.setRoot]
  have hpost_sib : post.imgOf sib = simg := by
    simp [post, AbsTree.update, AbsTree.setRoot, hsibR]
  have hpost_other : ∀ j, j ≠ t.root → j ≠ sib → j ≠ rid →
      post.imgOf j = t.imgOf j := by
    intro j hjR hjS hjD
    simp [post, AbsTree.update, AbsTree.setRoot, hjR, hjS, hjD]
  have hpostRootLevel : TreePage.level (post.imgOf post.root) =
      TreePage.level nimg := by
    rw [show post.root = rid from rfl, hpost_root]
  have hpostRootRight : TreePage.rightLink (post.imgOf post.root) = 0 := by
    rw [show post.root = rid from rfl, hpost_root, hNright]
  -- old root facts, from `TreeInv`
  have hOldHigh : (TreePage.highKey (t.imgOf t.root)).isEmpty = true := by
    simpa using hinv.i2_high t.root none none 0 InTree.root
  have hOldRight : TreePage.rightLink (t.imgOf t.root) = 0 :=
    hinv.i3_end t.root none 0 InTree.root
  have hOldLevel0 : TreePage.level (t.imgOf t.root) = 0 :=
    ((hinv.local_inv t.root none none 0 InTree.root).2.1).1 hrootLeaf
  have hLlevel0 : TreePage.level limg = 0 := by
    rw [hLlevel, hOldLevel0]
  have hSlevel0 : TreePage.level simg = 0 := by
    rw [hSlevel, hOldLevel0]
  have hNlevel1 : TreePage.level nimg = 1 := by
    rw [hNlevel, hOldLevel0]; rfl
  have hSempty : (TreePage.highKey simg).isEmpty = true := by
    rw [hShigh]; exact hOldHigh
  have hSright0 : TreePage.rightLink simg = 0 := by
    rw [hSright]; exact hOldRight
  have hNsep : SepSorted nimg := by
    have hlen : (sepKeys nimg).length ≤ 1 := by
      rw [sepKeys, List.length_map, sepSeq_length, hNcount]
      omega
    exact pairwise_of_length_le_one hlen
  have hsibIn : InTree post sib (some splitKey) none 1 := by
    have hrootIn : InTree post rid none none 0 := InTree.root
    have htypeN : TreePage.type (post.imgOf rid) = PageType.internal := by
      rw [hpost_root]; exact hNtype
    have hi : 1 < TreePage.cellCount (post.imgOf rid) := by
      rw [hpost_root, hNcount]; omega
    have hstep := InTree.child hrootIn htypeN hi
    rw [hpost_root] at hstep
    simpa [hNcount, hNcell1c, hNcell1k] using hstep
  -- all derivations in the post-state have one of three shapes
  have hcases : ∀ {id : PageId} {low high : Option ByteArray} {depth : Nat},
      InTree post id low high depth →
      (id = rid ∧ low = none ∧ high = none ∧ depth = 0) ∨
      (id = t.root ∧ low = none ∧ high = some splitKey ∧ depth = 1) ∨
      (id = sib ∧ low = some splitKey ∧ high = none ∧ depth = 1) := by
    intro id low high depth h
    induction h with
    | root => exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    | @child pid plow phigh pd i h' htype hi ih =>
      rcases ih with ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · -- parent is the new root
        have hi2 : i < 2 := by
          simpa [hpost_root, hNcount] using hi
        have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · refine Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)
          · rw [hpost_root]
            simpa using hNcell0
          · simp
          · rw [hpost_root]
            simp [hNcount, hNcell1k]
          · rfl
        · refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)
          · rw [hpost_root]
            simpa using hNcell1c
          · rw [hpost_root]
            simp [hNcell1k]
          · rw [hpost_root]
            simp [hNcount]
          · rfl
      · -- parent is the old root, a leaf: impossible
        rw [hpost_lid, hLtype] at htype
        cases htype
      · -- parent is the sibling, a leaf: impossible
        rw [hpost_sib, hStype] at htype
        cases htype
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- local_inv
    intro id low high depth hIn
    rcases hcases hIn with ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [hpost_root]
      exact ⟨hNinv, hNshape, (fun hcontra => by rw [hNtype] at hcontra; cases hcontra),
        fun _ => hNsep⟩
    · rw [hpost_lid]
      exact ⟨hLinv, hLshape, fun _ => hLsorted,
        fun hcontra => by rw [hLtype] at hcontra; cases hcontra⟩
    · rw [hpost_sib]
      exact ⟨hSinv, hSshape, fun _ => hSsorted,
        fun hcontra => by rw [hStype] at hcontra; cases hcontra⟩
  · -- i2_high
    intro id low high depth hIn
    rcases hcases hIn with ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [hpost_root]
      simp [hNhigh]
      rfl
    · rw [hpost_lid, hLhigh]
    · rw [hpost_sib]
      exact hSempty
  · -- i2_range
    intro id low high depth hIn htype k hk
    rcases hcases hIn with ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [hpost_root, hNtype] at htype
      cases htype
    · rw [hpost_lid] at hk
      exact ⟨trivial, hLkeys k hk⟩
    · rw [hpost_sib] at hk
      exact ⟨hSkeys k hk, trivial⟩
  · -- i1_unique
    intro id₁ low₁ high₁ depth₁ id₂ low₂ high₂ depth₂ h₁ h₂ ht₁ ht₂ hne k hk₁ hk₂
    rcases hcases h₁ with ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [hpost_root, hNtype] at ht₁
      cases ht₁
    · rcases hcases h₂ with ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rw [hpost_root, hNtype] at ht₂
        cases ht₂
      · exact absurd rfl hne
      · rw [hpost_lid] at hk₁
        rw [hpost_sib] at hk₂
        exact keyLt_not_keyLe (hLkeys k hk₁) (hSkeys k hk₂)
    · rcases hcases h₂ with ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rw [hpost_root, hNtype] at ht₂
        cases ht₂
      · rw [hpost_sib] at hk₁
        rw [hpost_lid] at hk₂
        exact keyLt_not_keyLe (hLkeys k hk₂) (hSkeys k hk₁)
      · exact absurd rfl hne
  · -- i3_link
    intro id low high depth hIn id₂ hlink hne₂
    rcases hcases hIn with ⟨hid, hlow, hhigh, hdepth⟩ |
      ⟨hid, hlow, hhigh, hdepth⟩ | ⟨hid, hlow, hhigh, hdepth⟩
    · subst hid; try subst hlow; try subst hhigh; subst hdepth
      rw [hpost_root, hNright] at hlink
      exact absurd hlink.symm hne₂
    · subst hid; try subst hlow; try subst hhigh; subst hdepth
      rw [hpost_lid, hLright] at hlink
      subst hlink
      refine ⟨none, ?_, ?_⟩
      · rw [hpost_lid, hLhigh]
        exact hsibIn
      · rw [hpost_sib, hpost_lid, hSlevel, hLlevel]
    · subst hid; try subst hlow; try subst hhigh; try subst hdepth
      rw [hpost_sib, hSright0] at hlink
      exact absurd hlink.symm hne₂
  · -- i3_end
    intro id low depth hIn
    rcases hcases hIn with ⟨hid, hlow, hhigh, hdepth⟩ |
      ⟨hid, hlow, hhigh, hdepth⟩ | ⟨hid, hlow, hhigh, hdepth⟩
    · subst hid; try subst hlow; try subst hhigh; subst hdepth
      rw [hpost_root, hNright]
    · subst hid; try subst hlow; try subst hhigh; try subst hdepth
      cases hhigh
    · subst hid; try subst hlow; try subst hhigh; try subst hdepth
      rw [hpost_sib, hSright0]
  · -- i4_levels
    intro id low high depth hIn
    rcases hcases hIn with ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [hpostRootLevel, hpost_root, hNlevel1]
      rfl
    · rw [hpostRootLevel, hNlevel1, hpost_lid, hLlevel0]
      rfl
    · rw [hpostRootLevel, hNlevel1, hpost_sib, hSlevel0]
      rfl

/-- **Falsification of item (4) against the original `TreeInv`.**
The formal `TreeInv.i3_link` (unlike the corrected `TreeInvW.i3_link`)
forces the right-link target of the left split page to carry the *same*
routed high bound as the left page.  In the root-split post-state the
left page's routed high is the separator `splitKey` while the sibling
(the root's second child) inherits the root's high bound `none`.  This
theorem proves, from exactly the post-state shape (`nimg` internal
with the two children, `limg`/`simg` leaves), that `TreeInv post` is
impossible — so `treeInv_root_split` cannot be stated against the
original `TreeInv`; `treeInv_root_split` above proves the corrected
`TreeInvW` form. -/
theorem treeInv_root_split_obstructs
    (t : AbsTree)
    {sib rid : PageId} (hsib0 : sib ≠ 0) (hsibR : sib ≠ t.root)
    (hridR : rid ≠ t.root) (hridS : rid ≠ sib)
    {splitKey : ByteArray} {limg simg nimg : PageImage}
    (hLtype : TreePage.type limg = PageType.leaf)
    (hLhigh : TreePage.highKey limg = splitKey)
    (hLright : TreePage.rightLink limg = sib)
    (hStype : TreePage.type simg = PageType.leaf)
    (hNtype : TreePage.type nimg = PageType.internal)
    (hNcount : TreePage.cellCount nimg = 2)
    (hNcell0 : (TreePage.internalCell nimg 0).child = t.root)
    (hNcell1k : (TreePage.internalCell nimg 1).key = splitKey)
    (hNcell1c : (TreePage.internalCell nimg 1).child = sib) :
    ¬ TreeInv ((((t.update rid nimg).update sib simg).update t.root limg)
      |>.setRoot rid) := by
  let post : AbsTree :=
    (((t.update rid nimg).update sib simg).update t.root limg).setRoot rid
  change ¬ TreeInv post
  have hpost_root : post.imgOf rid = nimg := by
    simp [post, AbsTree.update, AbsTree.setRoot, hridR, hridS]
  have hpost_lid : post.imgOf t.root = limg := by
    simp [post, AbsTree.update, AbsTree.setRoot]
  have hpost_sib : post.imgOf sib = simg := by
    simp [post, AbsTree.update, AbsTree.setRoot, hsibR]
  have hcases : ∀ {id : PageId} {low high : Option ByteArray} {depth : Nat},
      InTree post id low high depth →
      (id = rid ∧ low = none ∧ high = none ∧ depth = 0) ∨
      (id = t.root ∧ low = none ∧ high = some splitKey ∧ depth = 1) ∨
      (id = sib ∧ low = some splitKey ∧ high = none ∧ depth = 1) := by
    intro id low high depth h
    induction h with
    | root => exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    | @child pid plow phigh pd i h' htype hi ih =>
      rcases ih with ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have hi2 : i < 2 := by
          simpa [hpost_root, hNcount] using hi
        have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · refine Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)
          · rw [hpost_root]; simpa using hNcell0
          · simp
          · rw [hpost_root]; simp [hNcount, hNcell1k]
          · rfl
        · refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)
          · rw [hpost_root]; simpa using hNcell1c
          · rw [hpost_root]; simp [hNcell1k]
          · rw [hpost_root]; simp [hNcount]
          · rfl
      · rw [hpost_lid, hLtype] at htype
        cases htype
      · rw [hpost_sib, hStype] at htype
        cases htype
  intro hTI
  have hlidIn : InTree post t.root none (some splitKey) 1 := by
    have hrootIn : InTree post rid none none 0 := InTree.root
    have htypeN : TreePage.type (post.imgOf rid) = PageType.internal := by
      rw [hpost_root]; exact hNtype
    have hi : 0 < TreePage.cellCount (post.imgOf rid) := by
      rw [hpost_root, hNcount]; omega
    have hstep := InTree.child hrootIn htypeN hi
    rw [hpost_root] at hstep
    simpa [hNcount, hNcell0, hNcell1k] using hstep
  have hlink : TreePage.rightLink (post.imgOf t.root) = sib := by
    rw [hpost_lid]; exact hLright
  obtain ⟨hin, _⟩ := hTI.i3_link t.root none (some splitKey) 1 hlidIn
    sib hlink hsib0
  rw [hpost_lid, hLhigh] at hin
  rcases hcases hin with ⟨hid, _, _, _⟩ | ⟨hid, _, hhigh, _⟩ |
    ⟨hid, _, hhigh, _⟩
  · exact hridS hid.symm
  · exact hsibR hid
  · cases hhigh

/-!
## Round-11 report (kept with the proofs)

### Item (1): the concrete counterexample

`TreeInv` does not imply `ChainInv` of the DFS leaf chain.  The
witness has five pages and two levels (`k10 = #[10]`,
`k20 = #[20]`, `k100 = #[100]`, `k200 = #[200]`; `v1 = #[1]`,
`v2 = #[2]`):

* root `1`, internal level 2, empty high key, cells
  `[leftmost child 2, separator k10 -> leaf 5]`;
* internal `2`, level 1, high key `k10`, cells
  `[leftmost child 3, separator k200 -> leaf 4]`;
* leaf `3`, high key `k200`, one cell `(k100, v1)`;
* leaf `4`, high key `k10`, no cells;
* leaf `5`, empty high key, one cell `(k20, v2)`.

All page images are built by `TreePage.init` plus the one/two
`insertLeafCell` / `insertInternalCell` calls this listing implies
(so each image satisfies `TreePage.CellInv` and the page-local
shape/sortedness facts).  All right links are `0`, so `i3_link` is
vacuous and `i3_end`/`i2_high` are satisfied by construction; the
routed bounds are `(none, k10)` for `2`, `(none, k200)` for `3`,
`(k200, k10)` for `4`, and `(k10, none)` for `5`; leaf keys
`k100` and `k20` are distinct, so `i1_unique` holds, and each leaf
is sorted.  Hence `TreeInv` holds for this tree.  `leafChain` is
`[[(k100, v1)], [], [(k20, v2)]]`, which is exactly the shape
refuted by `treeInv_leafChain_chainInv_shape` since `k20 < k100`.
`PageRanges` fails at page `2`: its separator key `k200` is not
`< k10`, its routed high bound.  (Mechanizing the five page images
was not done; the key/order refutation and the DFS/enumeration
machinery are machine-checked, and the page construction is the
straightforward `init`/insert chain above.)

### Item (3): what remains

The mid-split state fails `i2_high` and `i3_end` for the split page
(the leaf receives its new high key and right link before the parent
separator is posted), not only `i3_link`, and `TreeInv.i3_link`
itself is mis-stated (see item (4)).  The faithful statement needs:

1. `SplitMidInv`: a predicate bundling the unaffected fields, the
   `WeakI3` split-page clauses, and `highKey splitPage = splitKey`;
2. the parent-image child-index shift lemma for
   `TreePage.insertInternalCell` (slots below the insert keep their
   cells, slots above shift by one, the new slot's child is the
   sibling), as the `InTree` before/after correspondence;
3. the link-step transport of the unaffected fields
   (`InTree_update_of` / `InTree_of_update` already provide the
   reachability framing) and the post-step reassembly.

The `WeakI3` definition in `Proofs/TreeInv.lean` supplies the
leaf-sibling chain facts but not (1)–(2); no theorem is claimed for
them here.
-/


-- ------------------------------------------------------------------
-- Round-12 addendum: concrete page-image witnesses and `treeInv_split_post`
-- ------------------------------------------------------------------

/-!
### TASK 1 correction: the shape witness needs SIX pages, not five

The round-11 prose witness for `TreeInv` + non-`ChainInv` put leaf `5`
directly under the two-level root, at depth 1 and level 0, which
violates `TreeInv.i4_levels` (`0 + 1 ≠ 2`).  The machine-checked
witness below is the corrected six-page tree: root `1` (level 2) has
children internal `2` and internal `4`; `2` has leaf children `3` and
`5`; `4` has leaf child `6`.  Its DFS leaf chain is still
`[[(k100,v1)], [], [(k20,v2)]]` and `k20 < k100`, and the internal
separator `k200` of page `2` lies outside page `2`'s routed range, so
`PageRanges` fails.  All page images are built by
`TreePage.init` + `setLeftmostChild` + `insertLeafCell` /
`insertInternalCell` and all page facts are decided on the executable
bytes.

The concrete `i3_link` refutation is the separate `ConcreteObstruction`
namespace: `limg` is `splitBaseImage k10 3`, `simg` is an empty leaf,
and `nimg` is `init .internal 1 empty` + `setLeftmostChild 2` +
`insertInternalCell 1 k10 3`.  `treeInv_root_split_obstructs` is then
instantiated on those exact images, yielding `¬ TreeInv post`.

### TASK 2: `SplitMidInv`, the link step and the post step

`SplitMidInv` below is the mid-window predicate: `TreeInvAvoid` (all
`TreeInvW` fields except that `i2_high`, `i3_link` and `i3_end` are
asserted only away from the split page), the split page's new high key
`splitKey` and right link to the pending sibling, the sibling's page
facts and key ranges, the parent slot/insertion layout, and the
sibling's `InTree`-disjointness facts.  `splitMidInv_link` builds it
from a pre-split `TreeInv` plus `SplitLinkFacts` (the split images'
page facts, the key-subset facts, and the separator placement); the
two `InTree` before/after correspondence lemmas are proved via the
`ParentInsertFacts` child-index shift (slots below the insert
unchanged, slots above shifted by one, new slot = sibling).
`treeInv_split_post` then proves `TreeInvW` for the posted tree
(`m.update parent pimg'`), under the named extra hypotheses
`UniqueRoutes` for the mid and post states (single routing per page,
used only to identify the split/sibling occurrences) and
`PageLocalInv` of the newly inserted parent image (supplied by
`parentInsertFacts_of_noCompact` in the no-compaction branch; the
compaction branch remains a named page-level obligation).
-/

/-! ### Evidence: kernel-checked concrete pages (round 25)

The two blocks below — `ConcreteWitness` and `ConcreteObstruction` —
pin the actual page images the falsification protocol needs: a
six-page tree (root 1 with children 2 and 4; 2 with leaves 3 and 5;
4 with leaf 6) whose leaf chain refutes `ChainInv`, and the exact
root-split post-state that refutes `TreeInv.i3_link`.  Every page fact
is proved in the kernel from the `TreePage.init` / `setLeftmostChild`
/ `insertFinal` library (`Proofs/PageCodec.lean`,
`Proofs/TreeInv.lean`) plus the `compareBytes`/`lexCmp` bridge
(`Proofs/CompareOrder.lean`); there is no `native_decide` in either
block, so the five consequences (`six_treeInv`, `six_leafChain`,
`six_not_chainInv`, `six_not_pageRanges`, `obstruct_concrete`) are
kernel-checked and belong to the axiom audit.  Their role is the
falsification protocol's "executable counterexample", now replayed as
a proof: the round-12 five-page prose sketch was not `TreeInv`-valid
(its leaf sat at the wrong depth), so the corrected SIX-page tree is
the witness.
-/

theorem setLeftmostChild_eq_some (img : PageImage) (child : PageId)
    (hcc : TreePage.cellCount img = 0)
    (hfree : (internalContent ByteArray.empty child).size + slotSize ≤
      TreePage.freeSpace img) :
    TreePage.setLeftmostChild img child =
      some (insertFinal img 0 (internalContent ByteArray.empty child)) := by
  have hsz : ByteArray.empty.size = 0 := by decide
  have hcont : storeU64 (storeU16 (⟨Array.replicate internalCellOverhead
      (0 : UInt8)⟩ : ByteArray) 0 0) 2 child =
      internalContent ByteArray.empty child := by
    unfold internalContent
    rw [hsz, Nat.add_zero]
    rw [copyRange_eq_foldl]
    rfl
  unfold TreePage.setLeftmostChild
  rw [hcc]
  simp only [Nat.lt_irrefl, ite_false]
  rw [hcont]
  exact insertCell_eq_of_free img 0 _ (by omega)

theorem cellSizeAt_insertFinal_internal_new (img : PageImage)
    (key : ByteArray) (child : PageId)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.internal)
    (hk : key.size < 65536)
    (hfree : (internalContent key child).size + slotSize ≤
      TreePage.freeSpace img) :
    TreePage.cellSizeAt
        (insertFinal img (TreePage.cellCount img)
          (internalContent key child))
        (TreePage.contentStart img - (internalContent key child).size) =
      (internalContent key child).size := by
  obtain ⟨hl0, -⟩ := loadU16_insertFinal_ns img
    (TreePage.cellCount img) (internalContent key child) hinv
    (Nat.le_refl _) hfree (by
      have hio : internalCellOverhead = 10 := rfl
      rw [size_internalContent]; omega)
  rw [loadU16_internalContent_zero] at hl0
  rw [TreePage.cellSizeAt_internal _ _
    (by rw [type_insertFinal img _ _ hinv hfree]; exact htype),
    hl0, toNat_toUInt16_of_lt hk, size_internalContent]

theorem cellSizeAt_insertFinal_leaf_new (img : PageImage)
    (key value : ByteArray)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.leaf)
    (hk : key.size < 65536) (hv : value.size < 65536)
    (hfree : (leafContent key value).size + slotSize ≤
      TreePage.freeSpace img) :
    TreePage.cellSizeAt
        (insertFinal img (TreePage.cellCount img) (leafContent key value))
        (TreePage.contentStart img - (leafContent key value).size) =
      (leafContent key value).size := by
  obtain ⟨hl0, hl2⟩ := loadU16_insertFinal_ns img
    (TreePage.cellCount img) (leafContent key value) hinv (Nat.le_refl _)
    hfree (by
      have hlo : leafCellOverhead = 4 := rfl
      rw [size_leafContent]; omega)
  rw [loadU16_leafContent_zero] at hl0
  rw [loadU16_leafContent_two] at hl2
  rw [TreePage.cellSizeAt_leaf _ _
    (by rw [type_insertFinal img _ _ hinv hfree]; exact htype),
    hl0, hl2, toNat_toUInt16_of_lt hk, toNat_toUInt16_of_lt hv,
    size_leafContent]

theorem cellInv_insertFinal_append_gen (img : PageImage)
    (content : ByteArray)
    (hinv : TreePage.CellInv img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img)
    (hcellSize : TreePage.cellSizeAt
      (insertFinal img (TreePage.cellCount img) content)
      (TreePage.contentStart img - content.size) = content.size) :
    TreePage.CellInv (insertFinal img (TreePage.cellCount img) content) := by
  have hfree' : content.size + 2 ≤
      TreePage.contentStart img - (TreePage.slotsBegin img +
        2 * TreePage.cellCount img) := hfree
  have hsize_le : content.size ≤ TreePage.contentStart img := by
    have h1 := hinv.slots_le
    omega
  have hcount : TreePage.cellCount img + 1 < 65536 := by
    have h1 := hinv.slots_le
    have h2 := hinv.content_le
    have hge := TreePage.slotsBegin_ge img
    have e64 : headerSize = 64 := rfl
    have hp : pageSize = 4096 := rfl
    simp only [slotSize_mul] at hfree' h1
    omega
  have hcc := cellCount_insertFinal img (TreePage.cellCount img)
    content hinv hfree hcount
  have hcs := contentStart_insertFinal img (TreePage.cellCount img)
    content hinv
  have hsb : TreePage.slotsBegin (insertFinal img (TreePage.cellCount img)
      content) = TreePage.slotsBegin img := by
    unfold TreePage.slotsBegin
    rw [highKeyLength_insertFinal img _ _ hinv (Nat.le_refl _) hfree]
  refine ⟨size_insertFinal img _ _ hinv, ?_, ?_, ?_⟩
  · rw [hsb, hcc, hcs]
    have h1 : TreePage.slotsBegin img + 2 * TreePage.cellCount img ≤
        TreePage.contentStart img := hinv.slots_le
    simp only [slotSize_mul]
    omega
  · rw [hcs]
    have h2 := hinv.content_le
    omega
  · intro t ht
    rw [hcc] at ht
    by_cases htp : t = TreePage.cellCount img
    · have hoff : TreePage.slotOffset (insertFinal img
            (TreePage.cellCount img) content) t =
          TreePage.contentStart img - content.size := by
        rw [htp, slotOffset_insertFinal img _ _ hinv (Nat.le_refl _)
          hfree _ (Nat.le_refl _), if_pos rfl]
      refine ⟨?_, ?_⟩
      · rw [hcs, hoff]
        exact Nat.le_refl _
      · rw [hoff, hcellSize]
        have h2 := hinv.content_le
        omega
    · have htlt : t < TreePage.cellCount img := by omega
      obtain ⟨hlo, hhi⟩ := hinv.cells_in t htlt
      have hslot : TreePage.slotOffset (insertFinal img
            (TreePage.cellCount img) content) t =
          TreePage.slotOffset img t := by
        have h := slotOffset_insertFinal img (TreePage.cellCount img)
          content hinv (Nat.le_refl _) hfree t (by omega)
        rw [if_neg htp, if_neg (by omega : ¬ (TreePage.cellCount img <
          t ∧ t ≤ TreePage.cellCount img))] at h
        exact h
      have hsz : TreePage.cellSizeAt (insertFinal img
            (TreePage.cellCount img) content)
            (TreePage.slotOffset img t) =
          TreePage.cellSizeAt img (TreePage.slotOffset img t) :=
        TreePage.cellSizeAt_eq_of_bytes
          (type_insertFinal img _ _ hinv hfree)
          (loadU16_insertFinal img _ _ hinv (Nat.le_refl _) hfree _
            hlo)
          (loadU16_insertFinal img _ _ hinv (Nat.le_refl _) hfree _
            (Nat.le_trans hlo (Nat.le_add_right _ _)))
      refine ⟨?_, ?_⟩
      · rw [hcs, hslot]
        exact Nat.le_trans (Nat.sub_le _ _) hlo
      · rw [hslot, hsz]
        exact hhi


-- ------------------------------------------------------------------
-- generic helpers
-- ------------------------------------------------------------------


theorem empty_hhk : ByteArray.empty.size ≤ maxKeySize := by decide

theorem cellCount_lt_of_inv (img : PageImage) (hinv : TreePage.CellInv img) :
    TreePage.cellCount img + 1 < 65536 := by
  have h1 := hinv.slots_le
  have h2 := hinv.content_le
  have hge := TreePage.slotsBegin_ge img
  have e64 : headerSize = 64 := rfl
  have hp : pageSize = 4096 := rfl
  simp only [slotSize_mul] at h1
  omega

theorem slotsBegin_insertFinal_append (img : PageImage) (content : ByteArray)
    (hinv : TreePage.CellInv img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img) :
    TreePage.slotsBegin (insertFinal img (TreePage.cellCount img) content) =
      TreePage.slotsBegin img := by
  unfold TreePage.slotsBegin
  rw [highKeyLength_insertFinal img _ _ hinv (Nat.le_refl _) hfree]

theorem freeSpace_insertFinal_append (img : PageImage) (content : ByteArray)
    (hinv : TreePage.CellInv img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img) :
    TreePage.freeSpace (insertFinal img (TreePage.cellCount img) content) =
      TreePage.freeSpace img - content.size - slotSize := by
  have hcount := cellCount_lt_of_inv img hinv
  have hcs := contentStart_insertFinal img (TreePage.cellCount img) content hinv
  have hcc := cellCount_insertFinal img (TreePage.cellCount img) content hinv
    hfree hcount
  have hsb := slotsBegin_insertFinal_append img content hinv hfree
  have hsl : slotSize = 2 := rfl
  have hX : content.size + slotSize +
      (TreePage.slotsBegin img + slotSize * TreePage.cellCount img) ≤
      TreePage.contentStart img := by
    have h := hfree
    unfold TreePage.freeSpace at h
    have h1 := hinv.slots_le
    omega
  unfold TreePage.freeSpace
  rw [hcs, hcc, hsb]
  simp only [slotSize_mul] at hX ⊢
  omega

theorem freeSpace_init (t : PageType) (lvl : UInt16) (hk : ByteArray)
    (hhk : hk.size ≤ maxKeySize) :
    TreePage.freeSpace (TreePage.init t lvl hk) =
      pageSize - (headerSize + hk.size) := by
  unfold TreePage.freeSpace
  rw [init_contentStart t lvl hk hhk, TreePage.slotsBegin_init t lvl hk hhk,
    init_cellCount t lvl hk hhk]
  have e1 : headerSize = 64 := rfl
  have e2 : pageSize = 4096 := rfl
  omega

theorem cellInv_append_internal (img : PageImage) (key : ByteArray)
    (child : PageId)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.internal)
    (hk : key.size < 65536)
    (hfree : (internalContent key child).size + slotSize ≤
      TreePage.freeSpace img) :
    TreePage.CellInv (insertFinal img (TreePage.cellCount img)
      (internalContent key child)) :=
  cellInv_insertFinal_append_gen img _ hinv hfree
    (cellSizeAt_insertFinal_internal_new img key child hinv htype hk hfree)

theorem cellInv_append_leaf (img : PageImage) (key value : ByteArray)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.leaf)
    (hk : key.size < 65536) (hv : value.size < 65536)
    (hfree : (leafContent key value).size + slotSize ≤
      TreePage.freeSpace img) :
    TreePage.CellInv (insertFinal img (TreePage.cellCount img)
      (leafContent key value)) :=
  cellInv_insertFinal_append_gen img _ hinv hfree
    (cellSizeAt_insertFinal_leaf_new img key value hinv htype hk hv hfree)

-- key sizes

namespace ConcreteWitness

open JomoDB

def k10 : ByteArray := ⟨#[10]⟩
def k20 : ByteArray := ⟨#[20]⟩
def k100 : ByteArray := ⟨#[100]⟩
def k200 : ByteArray := ⟨#[200]⟩
def v1 : ByteArray := ⟨#[1]⟩
def v2 : ByteArray := ⟨#[2]⟩

-- six-page witness: root 1 -> internal 2 and internal 4;
-- 2 -> leaf 3 and leaf 5; 4 -> leaf 6.
def p1base : PageImage := TreePage.init .internal 2 ByteArray.empty
def p1a : PageImage := (TreePage.setLeftmostChild p1base 2).getD p1base
def p1 : PageImage := (TreePage.insertInternalCell p1a 1 k10 4).getD p1a

def p2base : PageImage := TreePage.init .internal 1 k10
def p2a : PageImage := (TreePage.setLeftmostChild p2base 3).getD p2base
def p2 : PageImage := (TreePage.insertInternalCell p2a 1 k200 5).getD p2a

def p3base : PageImage := TreePage.init .leaf 0 k200
def p3 : PageImage := (TreePage.insertLeafCell p3base 0 k100 v1).getD p3base

def p4base : PageImage := TreePage.init .internal 1 ByteArray.empty
def p4 : PageImage := (TreePage.setLeftmostChild p4base 6).getD p4base

def p5 : PageImage := TreePage.init .leaf 0 k10

def p6base : PageImage := TreePage.init .leaf 0 ByteArray.empty
def p6 : PageImage := (TreePage.insertLeafCell p6base 0 k20 v2).getD p6base

def sixImg (id : PageId) : PageImage :=
  if id = 1 then p1 else if id = 2 then p2 else if id = 3 then p3
  else if id = 4 then p4 else if id = 5 then p5 else if id = 6 then p6
  else zeroPage

def sixTree : AbsTree := { imgOf := sixImg, root := 1 }

-- key sizes
theorem k10_size : k10.size = 1 := by decide
theorem k20_size : k20.size = 1 := by decide
theorem k100_size : k100.size = 1 := by decide
theorem k200_size : k200.size = 1 := by decide
theorem v1_size : v1.size = 1 := by decide
theorem v2_size : v2.size = 1 := by decide

-- ------------------------------------------------------------------
-- p1
-- ------------------------------------------------------------------

theorem p1base_def : p1base = TreePage.init .internal 2 ByteArray.empty := rfl

theorem p1base_inv : TreePage.CellInv p1base :=
  TreePage.cellInv_init .internal 2 ByteArray.empty empty_hhk

theorem p1base_count : TreePage.cellCount p1base = 0 :=
  init_cellCount .internal 2 ByteArray.empty empty_hhk

theorem p1base_type : TreePage.type p1base = PageType.internal :=
  init_type .internal 2 ByteArray.empty empty_hhk

theorem p1base_level : TreePage.level p1base = 2 :=
  init_level .internal 2 ByteArray.empty empty_hhk

theorem p1base_high : TreePage.highKey p1base = ByteArray.empty :=
  init_highKey .internal 2 ByteArray.empty empty_hhk

theorem p1base_right : TreePage.rightLink p1base = 0 :=
  init_rightLink .internal 2 ByteArray.empty empty_hhk

theorem p1base_free : TreePage.freeSpace p1base = pageSize - headerSize := by
  rw [p1base_def, freeSpace_init .internal 2 ByteArray.empty empty_hhk]
  have hk0 : ByteArray.empty.size = 0 := by decide
  rw [hk0]
  have e1 : headerSize = 64 := rfl
  have e2 : pageSize = 4096 := rfl
  omega

theorem p1a_free : (internalContent ByteArray.empty (2 : PageId)).size +
    slotSize ≤ TreePage.freeSpace p1base := by
  rw [p1base_free, size_internalContent]
  have hk0 : ByteArray.empty.size = 0 := by decide
  rw [hk0]
  have e1 : headerSize = 64 := rfl
  have e2 : pageSize = 4096 := rfl
  have hsl : slotSize = 2 := rfl
  have hio : internalCellOverhead = 10 := rfl
  omega

theorem p1a_eq : p1a =
    insertFinal p1base 0 (internalContent ByteArray.empty 2) := by
  have h := setLeftmostChild_eq_some p1base 2 p1base_count p1a_free
  show (TreePage.setLeftmostChild p1base 2).getD p1base = _
  rw [h]
  rfl

theorem p1a_inv : TreePage.CellInv p1a := by
  rw [p1a_eq, ← p1base_count]
  exact cellInv_append_internal p1base ByteArray.empty 2 p1base_inv
    p1base_type (by decide) p1a_free

theorem p1a_count : TreePage.cellCount p1a = 1 := by
  rw [p1a_eq, ← p1base_count,
    cellCount_insertFinal p1base _ _ p1base_inv p1a_free
      (cellCount_lt_of_inv p1base p1base_inv), p1base_count]

theorem p1a_type : TreePage.type p1a = PageType.internal := by
  rw [p1a_eq, type_insertFinal p1base _ _ p1base_inv p1a_free]
  exact p1base_type

theorem p1a_level : TreePage.level p1a = 2 := by
  rw [p1a_eq, level_insertFinal p1base _ _ p1base_inv (Nat.zero_le _) p1a_free]
  exact p1base_level

theorem p1a_high : TreePage.highKey p1a = ByteArray.empty := by
  rw [p1a_eq, highKey_insertFinal p1base _ _ p1base_inv (Nat.zero_le _) p1a_free]
  exact p1base_high

theorem p1a_right : TreePage.rightLink p1a = 0 := by
  rw [p1a_eq, rightLink_insertFinal p1base _ _ p1base_inv (Nat.zero_le _)
    p1a_free]
  exact p1base_right

theorem p1a_free2 : (internalContent k10 (4 : PageId)).size + slotSize ≤
    TreePage.freeSpace p1a := by
  rw [p1a_eq, ← p1base_count,
    freeSpace_insertFinal_append p1base _ p1base_inv p1a_free,
    p1base_free, size_internalContent, size_internalContent,
    k10_size]
  have hk0 : ByteArray.empty.size = 0 := by decide
  rw [hk0]
  have e1 : headerSize = 64 := rfl
  have e2 : pageSize = 4096 := rfl
  have hsl : slotSize = 2 := rfl
  have hio : internalCellOverhead = 10 := rfl
  omega

theorem p1_eq : p1 = insertFinal p1a 1 (internalContent k10 4) := by
  have h := insertCell_eq_of_free p1a 1 (internalContent k10 4)
    (by have := p1a_free2; omega)
  rw [← insertInternalCell_eq_insertCell] at h
  show (TreePage.insertInternalCell p1a 1 k10 4).getD p1a = _
  rw [h]
  rfl

theorem p1_inv : TreePage.CellInv p1 := by
  rw [p1_eq, ← p1a_count]
  exact cellInv_append_internal p1a k10 4 p1a_inv p1a_type (by decide) p1a_free2

theorem p1_count : TreePage.cellCount p1 = 2 := by
  rw [p1_eq, ← p1a_count,
    cellCount_insertFinal p1a _ _ p1a_inv p1a_free2
      (cellCount_lt_of_inv p1a p1a_inv), p1a_count]

theorem p1_type : TreePage.type p1 = PageType.internal := by
  rw [p1_eq, type_insertFinal p1a _ _ p1a_inv p1a_free2]
  exact p1a_type

theorem p1_level : TreePage.level p1 = 2 := by
  rw [p1_eq, level_insertFinal p1a _ _ p1a_inv (by simp [p1a_count]) p1a_free2]
  exact p1a_level

theorem p1_high : TreePage.highKey p1 = ByteArray.empty := by
  rw [p1_eq, highKey_insertFinal p1a _ _ p1a_inv (by simp [p1a_count]) p1a_free2]
  exact p1a_high

theorem p1_right : TreePage.rightLink p1 = 0 := by
  rw [p1_eq, rightLink_insertFinal p1a _ _ p1a_inv (by simp [p1a_count]) p1a_free2]
  exact p1a_right

theorem p1a_cell0_child : (TreePage.internalCell p1a 0).child = 2 := by
  have hrt0 := insertInternalCell_roundtrip p1base 0 ByteArray.empty 2
    p1base_inv p1base_type (Nat.zero_le _)
    (cellCount_lt_of_inv p1base p1base_inv) (by decide) p1a_free
  rw [p1a_eq]
  exact hrt0.2.2.2.1

theorem p1_cell0_child : (TreePage.internalCell p1 0).child = 2 := by
  have hrt := insertInternalCell_roundtrip p1a 1 k10 4 p1a_inv p1a_type
    (by simp [p1a_count]) (cellCount_lt_of_inv p1a p1a_inv) (by decide) p1a_free2
  rw [p1_eq, hrt.2.2.2.2.1 0 (by omega)]
  exact p1a_cell0_child

theorem p1_cell1_key : (TreePage.internalCell p1 1).key = k10 := by
  have hrt := insertInternalCell_roundtrip p1a 1 k10 4 p1a_inv p1a_type
    (by simp [p1a_count]) (cellCount_lt_of_inv p1a p1a_inv) (by decide) p1a_free2
  rw [p1_eq]
  exact hrt.2.2.1

theorem p1_cell1_child : (TreePage.internalCell p1 1).child = 4 := by
  have hrt := insertInternalCell_roundtrip p1a 1 k10 4 p1a_inv p1a_type
    (by simp [p1a_count]) (cellCount_lt_of_inv p1a p1a_inv) (by decide) p1a_free2
  rw [p1_eq]
  exact hrt.2.2.2.1

-- ------------------------------------------------------------------
-- p2
-- ------------------------------------------------------------------

theorem k10_hhk : k10.size ≤ maxKeySize := by decide

theorem p2base_def : p2base = TreePage.init .internal 1 k10 := rfl

theorem p2base_inv : TreePage.CellInv p2base :=
  TreePage.cellInv_init .internal 1 k10 k10_hhk

theorem p2base_count : TreePage.cellCount p2base = 0 :=
  init_cellCount .internal 1 k10 k10_hhk

theorem p2base_type : TreePage.type p2base = PageType.internal :=
  init_type .internal 1 k10 k10_hhk

theorem p2base_level : TreePage.level p2base = 1 :=
  init_level .internal 1 k10 k10_hhk

theorem p2base_high : TreePage.highKey p2base = k10 :=
  init_highKey .internal 1 k10 k10_hhk

theorem p2base_right : TreePage.rightLink p2base = 0 :=
  init_rightLink .internal 1 k10 k10_hhk

theorem p2base_free : TreePage.freeSpace p2base = pageSize - (headerSize + 1) := by
  rw [p2base_def, freeSpace_init .internal 1 k10 k10_hhk, k10_size]

theorem p2a_free : (internalContent ByteArray.empty (3 : PageId)).size +
    slotSize ≤ TreePage.freeSpace p2base := by
  rw [p2base_free, size_internalContent]
  have hk0 : ByteArray.empty.size = 0 := by decide
  rw [hk0]
  have e1 : headerSize = 64 := rfl
  have e2 : pageSize = 4096 := rfl
  have hsl : slotSize = 2 := rfl
  have hio : internalCellOverhead = 10 := rfl
  omega

theorem p2a_eq : p2a =
    insertFinal p2base 0 (internalContent ByteArray.empty 3) := by
  have h := setLeftmostChild_eq_some p2base 3 p2base_count p2a_free
  show (TreePage.setLeftmostChild p2base 3).getD p2base = _
  rw [h]
  rfl

theorem p2a_inv : TreePage.CellInv p2a := by
  rw [p2a_eq, ← p2base_count]
  exact cellInv_append_internal p2base ByteArray.empty 3 p2base_inv
    p2base_type (by decide) p2a_free

theorem p2a_count : TreePage.cellCount p2a = 1 := by
  rw [p2a_eq, ← p2base_count,
    cellCount_insertFinal p2base _ _ p2base_inv p2a_free
      (cellCount_lt_of_inv p2base p2base_inv), p2base_count]

theorem p2a_type : TreePage.type p2a = PageType.internal := by
  rw [p2a_eq, type_insertFinal p2base _ _ p2base_inv p2a_free]
  exact p2base_type

theorem p2a_level : TreePage.level p2a = 1 := by
  rw [p2a_eq, level_insertFinal p2base _ _ p2base_inv (Nat.zero_le _) p2a_free]
  exact p2base_level

theorem p2a_high : TreePage.highKey p2a = k10 := by
  rw [p2a_eq, highKey_insertFinal p2base _ _ p2base_inv (Nat.zero_le _) p2a_free]
  exact p2base_high

theorem p2a_right : TreePage.rightLink p2a = 0 := by
  rw [p2a_eq, rightLink_insertFinal p2base _ _ p2base_inv (Nat.zero_le _)
    p2a_free]
  exact p2base_right

theorem p2a_free2 : (internalContent k200 (5 : PageId)).size + slotSize ≤
    TreePage.freeSpace p2a := by
  rw [p2a_eq, ← p2base_count,
    freeSpace_insertFinal_append p2base _ p2base_inv p2a_free,
    p2base_free, size_internalContent, size_internalContent, k200_size]
  have hk0 : ByteArray.empty.size = 0 := by decide
  rw [hk0]
  have e1 : headerSize = 64 := rfl
  have e2 : pageSize = 4096 := rfl
  have hsl : slotSize = 2 := rfl
  have hio : internalCellOverhead = 10 := rfl
  omega

theorem p2_eq : p2 = insertFinal p2a 1 (internalContent k200 5) := by
  have h := insertCell_eq_of_free p2a 1 (internalContent k200 5)
    (by have := p2a_free2; omega)
  rw [← insertInternalCell_eq_insertCell] at h
  show (TreePage.insertInternalCell p2a 1 k200 5).getD p2a = _
  rw [h]
  rfl

theorem p2_inv : TreePage.CellInv p2 := by
  rw [p2_eq, ← p2a_count]
  exact cellInv_append_internal p2a k200 5 p2a_inv p2a_type (by decide) p2a_free2

theorem p2_count : TreePage.cellCount p2 = 2 := by
  rw [p2_eq, ← p2a_count,
    cellCount_insertFinal p2a _ _ p2a_inv p2a_free2
      (cellCount_lt_of_inv p2a p2a_inv), p2a_count]

theorem p2_type : TreePage.type p2 = PageType.internal := by
  rw [p2_eq, type_insertFinal p2a _ _ p2a_inv p2a_free2]
  exact p2a_type

theorem p2_level : TreePage.level p2 = 1 := by
  rw [p2_eq, level_insertFinal p2a _ _ p2a_inv (by simp [p2a_count]) p2a_free2]
  exact p2a_level

theorem p2_high : TreePage.highKey p2 = k10 := by
  rw [p2_eq, highKey_insertFinal p2a _ _ p2a_inv (by simp [p2a_count]) p2a_free2]
  exact p2a_high

theorem p2_right : TreePage.rightLink p2 = 0 := by
  rw [p2_eq, rightLink_insertFinal p2a _ _ p2a_inv (by simp [p2a_count]) p2a_free2]
  exact p2a_right

theorem p2a_cell0_child : (TreePage.internalCell p2a 0).child = 3 := by
  have hrt0 := insertInternalCell_roundtrip p2base 0 ByteArray.empty 3
    p2base_inv p2base_type (Nat.zero_le _)
    (cellCount_lt_of_inv p2base p2base_inv) (by decide) p2a_free
  rw [p2a_eq]
  exact hrt0.2.2.2.1

theorem p2_cell0_child : (TreePage.internalCell p2 0).child = 3 := by
  have hrt := insertInternalCell_roundtrip p2a 1 k200 5 p2a_inv p2a_type
    (by simp [p2a_count]) (cellCount_lt_of_inv p2a p2a_inv) (by decide) p2a_free2
  rw [p2_eq, hrt.2.2.2.2.1 0 (by omega)]
  exact p2a_cell0_child

theorem p2_cell1_key : (TreePage.internalCell p2 1).key = k200 := by
  have hrt := insertInternalCell_roundtrip p2a 1 k200 5 p2a_inv p2a_type
    (by simp [p2a_count]) (cellCount_lt_of_inv p2a p2a_inv) (by decide) p2a_free2
  rw [p2_eq]
  exact hrt.2.2.1

theorem p2_cell1_child : (TreePage.internalCell p2 1).child = 5 := by
  have hrt := insertInternalCell_roundtrip p2a 1 k200 5 p2a_inv p2a_type
    (by simp [p2a_count]) (cellCount_lt_of_inv p2a p2a_inv) (by decide) p2a_free2
  rw [p2_eq]
  exact hrt.2.2.2.1

-- ------------------------------------------------------------------
-- p3
-- ------------------------------------------------------------------

theorem k200_hhk : k200.size ≤ maxKeySize := by decide

theorem p3base_def : p3base = TreePage.init .leaf 0 k200 := rfl

theorem p3base_inv : TreePage.CellInv p3base :=
  TreePage.cellInv_init .leaf 0 k200 k200_hhk

theorem p3base_count : TreePage.cellCount p3base = 0 :=
  init_cellCount .leaf 0 k200 k200_hhk

theorem p3base_type : TreePage.type p3base = PageType.leaf :=
  init_type .leaf 0 k200 k200_hhk

theorem p3base_level : TreePage.level p3base = 0 :=
  init_level .leaf 0 k200 k200_hhk

theorem p3base_high : TreePage.highKey p3base = k200 :=
  init_highKey .leaf 0 k200 k200_hhk

theorem p3base_right : TreePage.rightLink p3base = 0 :=
  init_rightLink .leaf 0 k200 k200_hhk

theorem p3base_free : TreePage.freeSpace p3base = pageSize - (headerSize + 1) := by
  rw [p3base_def, freeSpace_init .leaf 0 k200 k200_hhk, k200_size]

theorem p3_free : (leafContent k100 v1).size + slotSize ≤
    TreePage.freeSpace p3base := by
  rw [p3base_free, size_leafContent, k100_size, v1_size]
  have e1 : headerSize = 64 := rfl
  have e2 : pageSize = 4096 := rfl
  have hsl : slotSize = 2 := rfl
  have hlo : leafCellOverhead = 4 := rfl
  omega

theorem p3_eq : p3 = insertFinal p3base 0 (leafContent k100 v1) := by
  have h := insertCell_eq_of_free p3base 0 (leafContent k100 v1)
    (by have := p3_free; omega)
  rw [← insertLeafCell_eq_insertCell] at h
  show (TreePage.insertLeafCell p3base 0 k100 v1).getD p3base = _
  rw [h]
  rfl

theorem p3_inv : TreePage.CellInv p3 := by
  rw [p3_eq, ← p3base_count]
  exact cellInv_append_leaf p3base k100 v1 p3base_inv p3base_type
    (by decide) (by decide) p3_free

theorem p3_count : TreePage.cellCount p3 = 1 := by
  rw [p3_eq, ← p3base_count,
    cellCount_insertFinal p3base _ _ p3base_inv p3_free
      (cellCount_lt_of_inv p3base p3base_inv), p3base_count]

theorem p3_type : TreePage.type p3 = PageType.leaf := by
  rw [p3_eq, type_insertFinal p3base _ _ p3base_inv p3_free]
  exact p3base_type

theorem p3_level : TreePage.level p3 = 0 := by
  rw [p3_eq, level_insertFinal p3base _ _ p3base_inv (Nat.zero_le _) p3_free]
  exact p3base_level

theorem p3_high : TreePage.highKey p3 = k200 := by
  rw [p3_eq, highKey_insertFinal p3base _ _ p3base_inv (Nat.zero_le _) p3_free]
  exact p3base_high

theorem p3_right : TreePage.rightLink p3 = 0 := by
  rw [p3_eq, rightLink_insertFinal p3base _ _ p3base_inv (Nat.zero_le _) p3_free]
  exact p3base_right

theorem p3_cell0_key : (TreePage.leafCell p3 0).key = k100 := by
  have hrt := insertLeafCell_roundtrip p3base 0 k100 v1 p3base_inv
    p3base_type (Nat.zero_le _) (cellCount_lt_of_inv p3base p3base_inv)
    (by decide) (by decide) p3_free
  rw [p3_eq]
  exact hrt.2.2.1

theorem p3_cell0_value : (TreePage.leafCell p3 0).value = v1 := by
  have hrt := insertLeafCell_roundtrip p3base 0 k100 v1 p3base_inv
    p3base_type (Nat.zero_le _) (cellCount_lt_of_inv p3base p3base_inv)
    (by decide) (by decide) p3_free
  rw [p3_eq]
  exact hrt.2.2.2.1

-- ------------------------------------------------------------------
-- p4
-- ------------------------------------------------------------------

theorem p4base_def : p4base = TreePage.init .internal 1 ByteArray.empty := rfl

theorem p4base_inv : TreePage.CellInv p4base :=
  TreePage.cellInv_init .internal 1 ByteArray.empty empty_hhk

theorem p4base_count : TreePage.cellCount p4base = 0 :=
  init_cellCount .internal 1 ByteArray.empty empty_hhk

theorem p4base_type : TreePage.type p4base = PageType.internal :=
  init_type .internal 1 ByteArray.empty empty_hhk

theorem p4base_level : TreePage.level p4base = 1 :=
  init_level .internal 1 ByteArray.empty empty_hhk

theorem p4base_high : TreePage.highKey p4base = ByteArray.empty :=
  init_highKey .internal 1 ByteArray.empty empty_hhk

theorem p4base_right : TreePage.rightLink p4base = 0 :=
  init_rightLink .internal 1 ByteArray.empty empty_hhk

theorem p4base_free : TreePage.freeSpace p4base = pageSize - headerSize := by
  rw [p4base_def, freeSpace_init .internal 1 ByteArray.empty empty_hhk]
  have hk0 : ByteArray.empty.size = 0 := by decide
  rw [hk0]
  have e1 : headerSize = 64 := rfl
  have e2 : pageSize = 4096 := rfl
  omega

theorem p4_free : (internalContent ByteArray.empty (6 : PageId)).size + slotSize ≤
    TreePage.freeSpace p4base := by
  rw [p4base_free, size_internalContent]
  have hk0 : ByteArray.empty.size = 0 := by decide
  rw [hk0]
  have e1 : headerSize = 64 := rfl
  have e2 : pageSize = 4096 := rfl
  have hsl : slotSize = 2 := rfl
  have hio : internalCellOverhead = 10 := rfl
  omega

theorem p4_eq : p4 =
    insertFinal p4base 0 (internalContent ByteArray.empty 6) := by
  have h := setLeftmostChild_eq_some p4base 6 p4base_count p4_free
  show (TreePage.setLeftmostChild p4base 6).getD p4base = _
  rw [h]
  rfl

theorem p4_inv : TreePage.CellInv p4 := by
  rw [p4_eq, ← p4base_count]
  exact cellInv_append_internal p4base ByteArray.empty 6 p4base_inv
    p4base_type (by decide) p4_free

theorem p4_count : TreePage.cellCount p4 = 1 := by
  rw [p4_eq, ← p4base_count,
    cellCount_insertFinal p4base _ _ p4base_inv p4_free
      (cellCount_lt_of_inv p4base p4base_inv), p4base_count]

theorem p4_type : TreePage.type p4 = PageType.internal := by
  rw [p4_eq, type_insertFinal p4base _ _ p4base_inv p4_free]
  exact p4base_type

theorem p4_level : TreePage.level p4 = 1 := by
  rw [p4_eq, level_insertFinal p4base _ _ p4base_inv (Nat.zero_le _) p4_free]
  exact p4base_level

theorem p4_high : TreePage.highKey p4 = ByteArray.empty := by
  rw [p4_eq, highKey_insertFinal p4base _ _ p4base_inv (Nat.zero_le _) p4_free]
  exact p4base_high

theorem p4_right : TreePage.rightLink p4 = 0 := by
  rw [p4_eq, rightLink_insertFinal p4base _ _ p4base_inv (Nat.zero_le _) p4_free]
  exact p4base_right

theorem p4_cell0_child : (TreePage.internalCell p4 0).child = 6 := by
  have hrt0 := insertInternalCell_roundtrip p4base 0 ByteArray.empty 6
    p4base_inv p4base_type (Nat.zero_le _)
    (cellCount_lt_of_inv p4base p4base_inv) (by decide) p4_free
  rw [p4_eq]
  exact hrt0.2.2.2.1

-- ------------------------------------------------------------------
-- p5
-- ------------------------------------------------------------------

theorem p5_def : p5 = TreePage.init .leaf 0 k10 := rfl

theorem p5_inv : TreePage.CellInv p5 :=
  TreePage.cellInv_init .leaf 0 k10 k10_hhk

theorem p5_count : TreePage.cellCount p5 = 0 :=
  init_cellCount .leaf 0 k10 k10_hhk

theorem p5_type : TreePage.type p5 = PageType.leaf :=
  init_type .leaf 0 k10 k10_hhk

theorem p5_level : TreePage.level p5 = 0 :=
  init_level .leaf 0 k10 k10_hhk

theorem p5_high : TreePage.highKey p5 = k10 :=
  init_highKey .leaf 0 k10 k10_hhk

theorem p5_right : TreePage.rightLink p5 = 0 :=
  init_rightLink .leaf 0 k10 k10_hhk

-- ------------------------------------------------------------------
-- p6
-- ------------------------------------------------------------------

theorem p6base_def : p6base = TreePage.init .leaf 0 ByteArray.empty := rfl

theorem p6base_inv : TreePage.CellInv p6base :=
  TreePage.cellInv_init .leaf 0 ByteArray.empty empty_hhk

theorem p6base_count : TreePage.cellCount p6base = 0 :=
  init_cellCount .leaf 0 ByteArray.empty empty_hhk

theorem p6base_type : TreePage.type p6base = PageType.leaf :=
  init_type .leaf 0 ByteArray.empty empty_hhk

theorem p6base_level : TreePage.level p6base = 0 :=
  init_level .leaf 0 ByteArray.empty empty_hhk

theorem p6base_high : TreePage.highKey p6base = ByteArray.empty :=
  init_highKey .leaf 0 ByteArray.empty empty_hhk

theorem p6base_right : TreePage.rightLink p6base = 0 :=
  init_rightLink .leaf 0 ByteArray.empty empty_hhk

theorem p6base_free : TreePage.freeSpace p6base = pageSize - headerSize := by
  rw [p6base_def, freeSpace_init .leaf 0 ByteArray.empty empty_hhk]
  have hk0 : ByteArray.empty.size = 0 := by decide
  rw [hk0]
  have e1 : headerSize = 64 := rfl
  have e2 : pageSize = 4096 := rfl
  omega

theorem p6_free : (leafContent k20 v2).size + slotSize ≤
    TreePage.freeSpace p6base := by
  rw [p6base_free, size_leafContent, k20_size, v2_size]
  have e1 : headerSize = 64 := rfl
  have e2 : pageSize = 4096 := rfl
  have hsl : slotSize = 2 := rfl
  have hlo : leafCellOverhead = 4 := rfl
  omega

theorem p6_eq : p6 = insertFinal p6base 0 (leafContent k20 v2) := by
  have h := insertCell_eq_of_free p6base 0 (leafContent k20 v2)
    (by have := p6_free; omega)
  rw [← insertLeafCell_eq_insertCell] at h
  show (TreePage.insertLeafCell p6base 0 k20 v2).getD p6base = _
  rw [h]
  rfl

theorem p6_inv : TreePage.CellInv p6 := by
  rw [p6_eq, ← p6base_count]
  exact cellInv_append_leaf p6base k20 v2 p6base_inv p6base_type
    (by decide) (by decide) p6_free

theorem p6_count : TreePage.cellCount p6 = 1 := by
  rw [p6_eq, ← p6base_count,
    cellCount_insertFinal p6base _ _ p6base_inv p6_free
      (cellCount_lt_of_inv p6base p6base_inv), p6base_count]

theorem p6_type : TreePage.type p6 = PageType.leaf := by
  rw [p6_eq, type_insertFinal p6base _ _ p6base_inv p6_free]
  exact p6base_type

theorem p6_level : TreePage.level p6 = 0 := by
  rw [p6_eq, level_insertFinal p6base _ _ p6base_inv (Nat.zero_le _) p6_free]
  exact p6base_level

theorem p6_high : TreePage.highKey p6 = ByteArray.empty := by
  rw [p6_eq, highKey_insertFinal p6base _ _ p6base_inv (Nat.zero_le _) p6_free]
  exact p6base_high

theorem p6_right : TreePage.rightLink p6 = 0 := by
  rw [p6_eq, rightLink_insertFinal p6base _ _ p6base_inv (Nat.zero_le _) p6_free]
  exact p6base_right

theorem p6_cell0_key : (TreePage.leafCell p6 0).key = k20 := by
  have hrt := insertLeafCell_roundtrip p6base 0 k20 v2 p6base_inv
    p6base_type (Nat.zero_le _) (cellCount_lt_of_inv p6base p6base_inv)
    (by decide) (by decide) p6_free
  rw [p6_eq]
  exact hrt.2.2.1

theorem p6_cell0_value : (TreePage.leafCell p6 0).value = v2 := by
  have hrt := insertLeafCell_roundtrip p6base 0 k20 v2 p6base_inv
    p6base_type (Nat.zero_le _) (cellCount_lt_of_inv p6base p6base_inv)
    (by decide) (by decide) p6_free
  rw [p6_eq]
  exact hrt.2.2.2.1


-- ------------------------------------------------------------------
-- key lists and sortedness
-- ------------------------------------------------------------------

theorem p1_sepKeys : sepKeys p1 = [k10] := by
  unfold sepKeys sepSeq
  rw [p1_count]
  simp [p1_cell1_key]

theorem p2_sepKeys : sepKeys p2 = [k200] := by
  unfold sepKeys sepSeq
  rw [p2_count]
  simp [p2_cell1_key]

theorem p3_leafSeq : leafSeq p3 = [(k100, v1)] := by
  unfold leafSeq
  rw [p3_count]
  simp [p3_cell0_key, p3_cell0_value]

theorem p3_leafKeys : leafKeys p3 = [k100] := by
  unfold leafKeys
  rw [p3_leafSeq]
  rfl

theorem p5_leafSeq : leafSeq p5 = [] := by
  unfold leafSeq
  rw [p5_count]
  simp

theorem p5_leafKeys : leafKeys p5 = [] := by
  unfold leafKeys
  rw [p5_leafSeq]
  rfl

theorem p6_leafSeq : leafSeq p6 = [(k20, v2)] := by
  unfold leafSeq
  rw [p6_count]
  simp [p6_cell0_key, p6_cell0_value]

theorem p6_leafKeys : leafKeys p6 = [k20] := by
  unfold leafKeys
  rw [p6_leafSeq]
  rfl

theorem sepSorted_nil (img : PageImage) (h : sepKeys img = []) :
    SepSorted img := by
  unfold SepSorted
  rw [h]
  simp

theorem sepSorted_singleton (img : PageImage) (k : ByteArray)
    (h : sepKeys img = [k]) : SepSorted img := by
  unfold SepSorted
  rw [h]
  simp

theorem leafSorted_nil (img : PageImage) (h : leafKeys img = []) :
    LeafSorted img := by
  unfold LeafSorted
  rw [h]
  simp

theorem leafSorted_singleton (img : PageImage) (k : ByteArray)
    (h : leafKeys img = [k]) : LeafSorted img := by
  unfold LeafSorted
  rw [h]
  simp

theorem localInv_p1 : PageLocalInv p1 := by
  refine ⟨p1_inv, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h; rw [p1_type] at h; cases h
  · intro _; rw [p1_level]; decide
  · intro h; rw [p1_type] at h; cases h
  · intro _; exact sepSorted_singleton p1 k10 p1_sepKeys

theorem localInv_p2 : PageLocalInv p2 := by
  refine ⟨p2_inv, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h; rw [p2_type] at h; cases h
  · intro _; rw [p2_level]; decide
  · intro h; rw [p2_type] at h; cases h
  · intro _; exact sepSorted_singleton p2 k200 p2_sepKeys

theorem localInv_p3 : PageLocalInv p3 := by
  refine ⟨p3_inv, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro _; rw [p3_level]
  · intro h; rw [p3_type] at h; cases h
  · intro _; exact leafSorted_singleton p3 k100 p3_leafKeys
  · intro h; rw [p3_type] at h; cases h

theorem localInv_p4 : PageLocalInv p4 := by
  refine ⟨p4_inv, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h; rw [p4_type] at h; cases h
  · intro _; rw [p4_level]; decide
  · intro h; rw [p4_type] at h; cases h
  · intro _; exact sepSorted_nil p4 (by
      unfold sepKeys sepSeq
      rw [p4_count]
      simp)

theorem localInv_p5 : PageLocalInv p5 := by
  refine ⟨p5_inv, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro _; rw [p5_level]
  · intro h; rw [p5_type] at h; cases h
  · intro _; exact leafSorted_nil p5 p5_leafKeys
  · intro h; rw [p5_type] at h; cases h

theorem localInv_p6 : PageLocalInv p6 := by
  refine ⟨p6_inv, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro _; rw [p6_level]
  · intro h; rw [p6_type] at h; cases h
  · intro _; exact leafSorted_singleton p6 k20 p6_leafKeys
  · intro h; rw [p6_type] at h; cases h


theorem sixImg_1 : sixImg 1 = p1 := by simp [sixImg]
theorem sixImg_2 : sixImg 2 = p2 := by simp [sixImg]
theorem sixImg_3 : sixImg 3 = p3 := by simp [sixImg]
theorem sixImg_4 : sixImg 4 = p4 := by simp [sixImg]
theorem sixImg_5 : sixImg 5 = p5 := by simp [sixImg]
theorem sixImg_6 : sixImg 6 = p6 := by simp [sixImg]

theorem children_1 : sixTree.children 1 = [2, 4] := by
  have hr : List.range (TreePage.cellCount p1) = [0, 1] := by
    rw [p1_count]; decide
  simp [AbsTree.children, sixTree, sixImg_1, p1_type, hr,
    p1_cell0_child, p1_cell1_child]

theorem children_2 : sixTree.children 2 = [3, 5] := by
  have hr : List.range (TreePage.cellCount p2) = [0, 1] := by
    rw [p2_count]; decide
  simp [AbsTree.children, sixTree, sixImg_2, p2_type, hr,
    p2_cell0_child, p2_cell1_child]

theorem children_4 : sixTree.children 4 = [6] := by
  have hr : List.range (TreePage.cellCount p4) = [0] := by
    rw [p4_count]; decide
  simp [AbsTree.children, sixTree, sixImg_4, p4_type, hr, p4_cell0_child]

theorem children_3 : sixTree.children 3 = [] := by
  simp [AbsTree.children, sixTree, sixImg_3, p3_type]

theorem children_5 : sixTree.children 5 = [] := by
  simp [AbsTree.children, sixTree, sixImg_5, p5_type]

theorem children_6 : sixTree.children 6 = [] := by
  simp [AbsTree.children, sixTree, sixImg_6, p6_type]

theorem cl3 (f : Nat) : sixTree.collectLeaves (f + 1) 3 = [leafSeq p3] := by
  simp [AbsTree.collectLeaves, sixTree, sixImg_3, p3_type]

theorem cl5 (f : Nat) : sixTree.collectLeaves (f + 1) 5 = [leafSeq p5] := by
  simp [AbsTree.collectLeaves, sixTree, sixImg_5, p5_type]

theorem cl6 (f : Nat) : sixTree.collectLeaves (f + 1) 6 = [leafSeq p6] := by
  simp [AbsTree.collectLeaves, sixTree, sixImg_6, p6_type]

theorem cl2 : sixTree.collectLeaves 2 2 = [leafSeq p3, leafSeq p5] := by
  show (if TreePage.type (sixTree.imgOf 2) = PageType.leaf then
      [leafSeq (sixTree.imgOf 2)]
    else (sixTree.children 2).flatMap
      (fun c => sixTree.collectLeaves 1 c)) = _
  rw [show sixTree.imgOf 2 = p2 from sixImg_2, p2_type]
  simp only [if_neg (by decide : ¬ (PageType.internal = PageType.leaf))]
  rw [children_2]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [cl3 0, cl5 0]
  simp

theorem cl4 : sixTree.collectLeaves 2 4 = [leafSeq p6] := by
  show (if TreePage.type (sixTree.imgOf 4) = PageType.leaf then
      [leafSeq (sixTree.imgOf 4)]
    else (sixTree.children 4).flatMap
      (fun c => sixTree.collectLeaves 1 c)) = _
  rw [show sixTree.imgOf 4 = p4 from sixImg_4, p4_type]
  simp only [if_neg (by decide : ¬ (PageType.internal = PageType.leaf))]
  rw [children_4]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [cl6 0]


-- The format invariants under their historical names.
theorem cellInv_p1 : TreePage.CellInv p1 := p1_inv
theorem cellInv_p2 : TreePage.CellInv p2 := p2_inv
theorem cellInv_p3 : TreePage.CellInv p3 := p3_inv
theorem cellInv_p4 : TreePage.CellInv p4 := p4_inv
theorem cellInv_p5 : TreePage.CellInv p5 := p5_inv
theorem cellInv_p6 : TreePage.CellInv p6 := p6_inv

-- ------------------------------------------------------------------
-- sixTree accessor facts
-- ------------------------------------------------------------------

theorem t_img_1 : sixTree.imgOf 1 = p1 := by simp [sixTree, sixImg]
theorem t_img_2 : sixTree.imgOf 2 = p2 := by simp [sixTree, sixImg]
theorem t_img_3 : sixTree.imgOf 3 = p3 := by simp [sixTree, sixImg]
theorem t_img_4 : sixTree.imgOf 4 = p4 := by simp [sixTree, sixImg]
theorem t_img_5 : sixTree.imgOf 5 = p5 := by simp [sixTree, sixImg]
theorem t_img_6 : sixTree.imgOf 6 = p6 := by simp [sixTree, sixImg]

theorem t_count_1 : TreePage.cellCount (sixTree.imgOf 1) = 2 := by
  rw [t_img_1, p1_count]
theorem t_count_2 : TreePage.cellCount (sixTree.imgOf 2) = 2 := by
  rw [t_img_2, p2_count]
theorem t_count_4 : TreePage.cellCount (sixTree.imgOf 4) = 1 := by
  rw [t_img_4, p4_count]

theorem t_type_1 : TreePage.type (sixTree.imgOf 1) = PageType.internal := by
  rw [t_img_1, p1_type]
theorem t_type_2 : TreePage.type (sixTree.imgOf 2) = PageType.internal := by
  rw [t_img_2, p2_type]
theorem t_type_3 : TreePage.type (sixTree.imgOf 3) = PageType.leaf := by
  rw [t_img_3, p3_type]
theorem t_type_4 : TreePage.type (sixTree.imgOf 4) = PageType.internal := by
  rw [t_img_4, p4_type]
theorem t_type_5 : TreePage.type (sixTree.imgOf 5) = PageType.leaf := by
  rw [t_img_5, p5_type]
theorem t_type_6 : TreePage.type (sixTree.imgOf 6) = PageType.leaf := by
  rw [t_img_6, p6_type]

theorem t_cell_1_0 : (TreePage.internalCell (sixTree.imgOf 1) 0).child = 2 := by
  rw [t_img_1, p1_cell0_child]
theorem t_cell_1_1c : (TreePage.internalCell (sixTree.imgOf 1) 1).child = 4 := by
  rw [t_img_1, p1_cell1_child]
theorem t_cell_1_1k : (TreePage.internalCell (sixTree.imgOf 1) 1).key = k10 := by
  rw [t_img_1, p1_cell1_key]
theorem t_cell_2_0 : (TreePage.internalCell (sixTree.imgOf 2) 0).child = 3 := by
  rw [t_img_2, p2_cell0_child]
theorem t_cell_2_1c : (TreePage.internalCell (sixTree.imgOf 2) 1).child = 5 := by
  rw [t_img_2, p2_cell1_child]
theorem t_cell_2_1k : (TreePage.internalCell (sixTree.imgOf 2) 1).key = k200 := by
  rw [t_img_2, p2_cell1_key]
theorem t_cell_4_0 : (TreePage.internalCell (sixTree.imgOf 4) 0).child = 6 := by
  rw [t_img_4, p4_cell0_child]

theorem t_high_1 : TreePage.highKey (sixTree.imgOf 1) = ByteArray.empty := by
  rw [t_img_1, p1_high]
theorem t_high_2 : TreePage.highKey (sixTree.imgOf 2) = k10 := by
  rw [t_img_2, p2_high]
theorem t_high_3 : TreePage.highKey (sixTree.imgOf 3) = k200 := by
  rw [t_img_3, p3_high]
theorem t_high_4 : TreePage.highKey (sixTree.imgOf 4) = ByteArray.empty := by
  rw [t_img_4, p4_high]
theorem t_high_5 : TreePage.highKey (sixTree.imgOf 5) = k10 := by
  rw [t_img_5, p5_high]
theorem t_high_6 : TreePage.highKey (sixTree.imgOf 6) = ByteArray.empty := by
  rw [t_img_6, p6_high]

theorem t_right_1 : TreePage.rightLink (sixTree.imgOf 1) = 0 := by
  rw [t_img_1, p1_right]
theorem t_right_2 : TreePage.rightLink (sixTree.imgOf 2) = 0 := by
  rw [t_img_2, p2_right]
theorem t_right_3 : TreePage.rightLink (sixTree.imgOf 3) = 0 := by
  rw [t_img_3, p3_right]
theorem t_right_4 : TreePage.rightLink (sixTree.imgOf 4) = 0 := by
  rw [t_img_4, p4_right]
theorem t_right_5 : TreePage.rightLink (sixTree.imgOf 5) = 0 := by
  rw [t_img_5, p5_right]
theorem t_right_6 : TreePage.rightLink (sixTree.imgOf 6) = 0 := by
  rw [t_img_6, p6_right]

theorem t_level_1 : (TreePage.level (sixTree.imgOf 1)).toNat = 2 := by
  rw [t_img_1, p1_level]; rfl
theorem t_level_2 : (TreePage.level (sixTree.imgOf 2)).toNat = 1 := by
  rw [t_img_2, p2_level]; rfl
theorem t_level_3 : (TreePage.level (sixTree.imgOf 3)).toNat = 0 := by
  rw [t_img_3, p3_level]; rfl
theorem t_level_4 : (TreePage.level (sixTree.imgOf 4)).toNat = 1 := by
  rw [t_img_4, p4_level]; rfl
theorem t_level_5 : (TreePage.level (sixTree.imgOf 5)).toNat = 0 := by
  rw [t_img_5, p5_level]; rfl
theorem t_level_6 : (TreePage.level (sixTree.imgOf 6)).toNat = 0 := by
  rw [t_img_6, p6_level]; rfl

theorem t_leafKeys_3 : leafKeys (sixTree.imgOf 3) = [k100] := by
  rw [t_img_3, p3_leafKeys]
theorem t_leafKeys_5 : leafKeys (sixTree.imgOf 5) = [] := by
  rw [t_img_5, p5_leafKeys]
theorem t_leafKeys_6 : leafKeys (sixTree.imgOf 6) = [k20] := by
  rw [t_img_6, p6_leafKeys]

theorem t_leafSeq_3 : leafSeq (sixTree.imgOf 3) = [(k100, v1)] := by
  rw [t_img_3, p3_leafSeq]
theorem t_leafSeq_5 : leafSeq (sixTree.imgOf 5) = [] := by
  rw [t_img_5, p5_leafSeq]
theorem t_leafSeq_6 : leafSeq (sixTree.imgOf 6) = [(k20, v2)] := by
  rw [t_img_6, p6_leafSeq]

theorem six_root : sixTree.root = 1 := rfl

theorem t_sepKeys_2 : pageKeys (sixTree.imgOf 2) = [k200] := by
  unfold pageKeys
  rw [t_img_2, p2_type, p2_sepKeys]
  simp

-- ------------------------------------------------------------------
-- the four witness theorems
-- ------------------------------------------------------------------

theorem six_cases {id : PageId} {lo hi : Option ByteArray} {d : Nat}
    (h : InTree sixTree id lo hi d) :
    (id = 1 ∧ lo = none ∧ hi = none ∧ d = 0) ∨
    (id = 2 ∧ lo = none ∧ hi = some k10 ∧ d = 1) ∨
    (id = 3 ∧ lo = none ∧ hi = some k200 ∧ d = 2) ∨
    (id = 4 ∧ lo = some k10 ∧ hi = none ∧ d = 1) ∨
    (id = 5 ∧ lo = some k200 ∧ hi = some k10 ∧ d = 2) ∨
    (id = 6 ∧ lo = some k10 ∧ hi = none ∧ d = 2) := by
  induction h with
  | root => exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | @child pid plow phigh pd i h' htype hi ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · -- parent page 1
      have hc : i < 2 := by rw [t_count_1] at hi; exact hi
      have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl
      · refine Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)
        · exact t_cell_1_0
        · simp
        · rw [t_count_1, t_cell_1_1k]; simp
        · rfl
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)))
        · exact t_cell_1_1c
        · rw [t_cell_1_1k]; simp
        · rw [t_count_1]; simp
        · rfl
    · -- parent page 2
      have hc : i < 2 := by rw [t_count_2] at hi; exact hi
      have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl
      · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩))
        · exact t_cell_2_0
        · simp
        · rw [t_count_2, t_cell_2_1k]; simp
        · rfl
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩))))
        · exact t_cell_2_1c
        · rw [t_cell_2_1k]; simp
        · rw [t_count_2]; simp
        · rfl
    · -- parent page 3, leaf
      rw [t_type_3] at htype
      cases htype
    · -- parent page 4
      have hc : i < 1 := by rw [t_count_4] at hi; exact hi
      have hi0 : i = 0 := by omega
      subst hi0
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩))))
      · exact t_cell_4_0
      · simp
      · rw [t_count_4]; simp
      · rfl
    · -- parent page 5, leaf
      rw [t_type_5] at htype
      cases htype
    · -- parent page 6, leaf
      rw [t_type_6] at htype
      cases htype

theorem six_leaf_cases {id : PageId} {lo hi : Option ByteArray} {d : Nat}
    (h : InTree sixTree id lo hi d)
    (ht : TreePage.type (sixTree.imgOf id) = PageType.leaf) :
    (id = 3 ∧ leafKeys (sixTree.imgOf id) = [k100]) ∨
    (id = 5 ∧ leafKeys (sixTree.imgOf id) = []) ∨
    (id = 6 ∧ leafKeys (sixTree.imgOf id) = [k20]) := by
  rcases six_cases h with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ |
    ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
  · rw [t_type_1] at ht; cases ht
  · rw [t_type_2] at ht; cases ht
  · left; exact ⟨rfl, t_leafKeys_3⟩
  · rw [t_type_4] at ht; cases ht
  · right; left; exact ⟨rfl, t_leafKeys_5⟩
  · right; right; exact ⟨rfl, t_leafKeys_6⟩

theorem six_treeInv : TreeInv sixTree := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id lo hi d h
    rcases six_cases h with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ |
      ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
    · rw [t_img_1]; exact localInv_p1
    · rw [t_img_2]; exact localInv_p2
    · rw [t_img_3]; exact localInv_p3
    · rw [t_img_4]; exact localInv_p4
    · rw [t_img_5]; exact localInv_p5
    · rw [t_img_6]; exact localInv_p6
  · intro id lo hi d h
    rcases six_cases h with ⟨rfl, _, hhi, _⟩ | ⟨rfl, _, hhi, _⟩ | ⟨rfl, _, hhi, _⟩ |
      ⟨rfl, _, hhi, _⟩ | ⟨rfl, _, hhi, _⟩ | ⟨rfl, _, hhi, _⟩
    · rw [hhi, t_high_1]; decide
    · rw [hhi]; exact t_high_2
    · rw [hhi]; exact t_high_3
    · rw [hhi, t_high_4]; decide
    · rw [hhi]; exact t_high_5
    · rw [hhi, t_high_6]; decide
  · intro id lo hi d h htype k hk
    rcases six_cases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [t_type_1] at htype; cases htype
    · rw [t_type_2] at htype; cases htype
    · rw [t_leafKeys_3] at hk
      simp only [List.mem_singleton] at hk
      subst hk
      refine ⟨trivial, ?_⟩
      dsimp only
      unfold KeyLt; rw [compareBytes_eq_lexCmp]; decide
    · rw [t_type_4] at htype; cases htype
    · rw [t_leafKeys_5] at hk; cases hk
    · rw [t_leafKeys_6] at hk
      simp only [List.mem_singleton] at hk
      subst hk
      refine ⟨?_, trivial⟩
      dsimp only
      unfold KeyLe; rw [compareBytes_eq_lexCmp]; decide
  · intro id₁ lo₁ hi₁ d₁ id₂ lo₂ hi₂ d₂ h₁ h₂ ht₁ ht₂ hne k hk₁ hk₂
    rcases six_leaf_cases h₁ ht₁ with ⟨rfl, hk1⟩ | ⟨rfl, hk1⟩ | ⟨rfl, hk1⟩ <;>
      rcases six_leaf_cases h₂ ht₂ with ⟨rfl, hk2⟩ | ⟨rfl, hk2⟩ | ⟨rfl, hk2⟩
    · exact absurd rfl hne
    · rw [hk2] at hk₂; cases hk₂
    · rw [hk1] at hk₁; rw [hk2] at hk₂
      simp only [List.mem_singleton] at hk₁ hk₂
      exact absurd (hk₁.symm.trans hk₂) (by decide)
    · rw [hk1] at hk₁; cases hk₁
    · exact absurd rfl hne
    · rw [hk1] at hk₁; cases hk₁
    · rw [hk1] at hk₁; rw [hk2] at hk₂
      simp only [List.mem_singleton] at hk₁ hk₂
      exact absurd (hk₁.symm.trans hk₂) (by decide)
    · rw [hk2] at hk₂; cases hk₂
    · exact absurd rfl hne
  · intro id lo hi d h id₂ hlink hne₂
    rcases six_cases h with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ |
      ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
    · rw [t_right_1] at hlink; exact absurd hlink.symm hne₂
    · rw [t_right_2] at hlink; exact absurd hlink.symm hne₂
    · rw [t_right_3] at hlink; exact absurd hlink.symm hne₂
    · rw [t_right_4] at hlink; exact absurd hlink.symm hne₂
    · rw [t_right_5] at hlink; exact absurd hlink.symm hne₂
    · rw [t_right_6] at hlink; exact absurd hlink.symm hne₂
  · intro id lo d h
    rcases six_cases h with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ |
      ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
    · rw [t_right_1]
    · rw [t_right_2]
    · rw [t_right_3]
    · rw [t_right_4]
    · rw [t_right_5]
    · rw [t_right_6]
  · intro id lo hi d h
    rcases six_cases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ |
      ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩
    · rw [t_level_1, six_root, t_level_1]
    · rw [t_level_2, six_root, t_level_1]
    · rw [t_level_3, six_root, t_level_1]
    · rw [t_level_4, six_root, t_level_1]
    · rw [t_level_5, six_root, t_level_1]
    · rw [t_level_6, six_root, t_level_1]

theorem six_leafChain :
    sixTree.leafChain = [[(k100, v1)], [], [(k20, v2)]] := by
  unfold AbsTree.leafChain
  rw [show (TreePage.level (sixTree.imgOf sixTree.root)).toNat + 1 = 3 by
    change (TreePage.level (sixImg 1)).toNat + 1 = 3
    rw [sixImg_1, p1_level]
    decide]
  show (if TreePage.type (sixTree.imgOf 1) = PageType.leaf then
      [leafSeq (sixTree.imgOf 1)]
    else (sixTree.children 1).flatMap
      (fun c => sixTree.collectLeaves 2 c)) = _
  rw [show sixTree.imgOf 1 = p1 from sixImg_1, p1_type]
  simp only [if_neg (by decide : ¬ (PageType.internal = PageType.leaf))]
  rw [children_1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [cl2, cl4, p3_leafSeq, p5_leafSeq, p6_leafSeq]
  simp

theorem six_not_chainInv :
    ¬ ChainInv (α := ByteArray) (β := ByteArray) (o := compareLinOrder)
      sixTree.leafChain := by
  have hlt : KeyLt k20 k100 := by
    unfold KeyLt; rw [compareBytes_eq_lexCmp]; decide
  exact treeInv_leafChain_chainInv_shape sixTree k100 k20 v1 v2
    six_leafChain hlt

theorem six_not_pageRanges : ¬ PageRanges sixTree := by
  intro h
  have hroot : InTree sixTree 1 none none 0 := InTree.root
  have htype : TreePage.type (sixTree.imgOf 1) = PageType.internal := t_type_1
  have hi : 0 < TreePage.cellCount (sixTree.imgOf 1) := by
    rw [t_count_1]; omega
  have hin : InTree sixTree 2 none (some k10) 1 := by
    have hstep := InTree.child hroot htype hi
    rw [t_cell_1_0, t_count_1, t_cell_1_1k] at hstep
    simpa using hstep
  have hk : k200 ∈ pageKeys (sixTree.imgOf 2) := by
    rw [t_sepKeys_2]
    simp
  have hrange := h 2 none (some k10) 1 hin k200 hk
  have hlt : KeyLt k200 k10 := hrange.2
  unfold KeyLt at hlt
  exact absurd hlt (by rw [compareBytes_eq_lexCmp]; decide)


end ConcreteWitness

namespace ConcreteObstruction

open JomoDB

def k10 : ByteArray := ⟨#[10]⟩

def dummyTree : AbsTree := { imgOf := fun _ => zeroPage, root := 2 }

def oLimg : PageImage := TreePage.setRightLink (TreePage.init .leaf 0 k10) 3
def oSimg : PageImage := TreePage.init .leaf 0 ByteArray.empty
def oNbase : PageImage := TreePage.init .internal 1 ByteArray.empty
def oNa : PageImage := (TreePage.setLeftmostChild oNbase 2).getD oNbase
def oNimg : PageImage := (TreePage.insertInternalCell oNa 1 k10 3).getD oNa

def oPost : AbsTree :=
  ((((dummyTree.update 1 oNimg).update 3 oSimg).update 2 oLimg)).setRoot 1

theorem ok10_hhk : ConcreteObstruction.k10.size ≤ maxKeySize := by decide

theorem oLimg_def : ConcreteObstruction.oLimg =
    splitBaseImage ConcreteObstruction.k10 3 := rfl

theorem oLimg_type : TreePage.type ConcreteObstruction.oLimg = PageType.leaf := by
  rw [oLimg_def]
  exact splitBaseImage_type _ 3 ok10_hhk

theorem oLimg_high : TreePage.highKey ConcreteObstruction.oLimg =
    ConcreteObstruction.k10 := by
  rw [oLimg_def]
  exact splitBaseImage_highKey _ 3 ok10_hhk

theorem oLimg_right : TreePage.rightLink ConcreteObstruction.oLimg = 3 := by
  rw [oLimg_def]
  exact splitBaseImage_rightLink _ 3

theorem oSimg_type : TreePage.type ConcreteObstruction.oSimg = PageType.leaf :=
  init_type .leaf 0 ByteArray.empty empty_hhk

theorem oNbase_def : ConcreteObstruction.oNbase =
    TreePage.init .internal 1 ByteArray.empty := rfl

theorem oNbase_inv : TreePage.CellInv ConcreteObstruction.oNbase :=
  TreePage.cellInv_init .internal 1 ByteArray.empty empty_hhk

theorem oNbase_count : TreePage.cellCount ConcreteObstruction.oNbase = 0 :=
  init_cellCount .internal 1 ByteArray.empty empty_hhk

theorem oNbase_type : TreePage.type ConcreteObstruction.oNbase =
    PageType.internal :=
  init_type .internal 1 ByteArray.empty empty_hhk

theorem oNbase_free : TreePage.freeSpace ConcreteObstruction.oNbase =
    pageSize - headerSize := by
  rw [oNbase_def, freeSpace_init .internal 1 ByteArray.empty empty_hhk]
  have hk0 : ByteArray.empty.size = 0 := by decide
  rw [hk0]
  have e1 : headerSize = 64 := rfl
  have e2 : pageSize = 4096 := rfl
  omega

theorem oNa_free : (internalContent ByteArray.empty (2 : PageId)).size +
    slotSize ≤ TreePage.freeSpace ConcreteObstruction.oNbase := by
  rw [oNbase_free, size_internalContent]
  have hk0 : ByteArray.empty.size = 0 := by decide
  rw [hk0]
  have e1 : headerSize = 64 := rfl
  have e2 : pageSize = 4096 := rfl
  have hsl : slotSize = 2 := rfl
  have hio : internalCellOverhead = 10 := rfl
  omega

theorem oNa_eq : ConcreteObstruction.oNa =
    insertFinal ConcreteObstruction.oNbase 0
      (internalContent ByteArray.empty 2) := by
  have h := setLeftmostChild_eq_some ConcreteObstruction.oNbase 2
    oNbase_count oNa_free
  show (TreePage.setLeftmostChild ConcreteObstruction.oNbase 2).getD
    ConcreteObstruction.oNbase = _
  rw [h]
  rfl

theorem oNa_inv : TreePage.CellInv ConcreteObstruction.oNa := by
  rw [oNa_eq, ← oNbase_count]
  exact cellInv_append_internal _ ByteArray.empty 2 oNbase_inv
    oNbase_type (by decide) oNa_free

theorem oNa_count : TreePage.cellCount ConcreteObstruction.oNa = 1 := by
  rw [oNa_eq, ← oNbase_count,
    cellCount_insertFinal ConcreteObstruction.oNbase _ _ oNbase_inv oNa_free
      (cellCount_lt_of_inv _ oNbase_inv), oNbase_count]

theorem oNa_type : TreePage.type ConcreteObstruction.oNa = PageType.internal := by
  rw [oNa_eq, type_insertFinal ConcreteObstruction.oNbase _ _ oNbase_inv oNa_free]
  exact oNbase_type

theorem oNa_free2 : (internalContent ConcreteObstruction.k10 (3 : PageId)).size +
    slotSize ≤ TreePage.freeSpace ConcreteObstruction.oNa := by
  rw [oNa_eq, ← oNbase_count,
    freeSpace_insertFinal_append ConcreteObstruction.oNbase _ oNbase_inv oNa_free,
    oNbase_free, size_internalContent, size_internalContent]
  have hk0 : ByteArray.empty.size = 0 := by decide
  have hk1 : ConcreteObstruction.k10.size = 1 := by decide
  rw [hk0, hk1]
  have e1 : headerSize = 64 := rfl
  have e2 : pageSize = 4096 := rfl
  have hsl : slotSize = 2 := rfl
  have hio : internalCellOverhead = 10 := rfl
  omega

theorem oNimg_eq : ConcreteObstruction.oNimg =
    insertFinal ConcreteObstruction.oNa 1
      (internalContent ConcreteObstruction.k10 3) := by
  have h := insertCell_eq_of_free ConcreteObstruction.oNa 1
    (internalContent ConcreteObstruction.k10 3)
    (by have := oNa_free2; omega)
  rw [← insertInternalCell_eq_insertCell] at h
  show (TreePage.insertInternalCell ConcreteObstruction.oNa 1
    ConcreteObstruction.k10 3).getD ConcreteObstruction.oNa = _
  rw [h]
  rfl

theorem oNimg_count : TreePage.cellCount ConcreteObstruction.oNimg = 2 := by
  rw [oNimg_eq, ← oNa_count,
    cellCount_insertFinal ConcreteObstruction.oNa _ _ oNa_inv oNa_free2
      (cellCount_lt_of_inv _ oNa_inv), oNa_count]

theorem oNimg_type : TreePage.type ConcreteObstruction.oNimg =
    PageType.internal := by
  rw [oNimg_eq, type_insertFinal ConcreteObstruction.oNa _ _ oNa_inv oNa_free2]
  exact oNa_type

theorem oNimg_cell0 : (TreePage.internalCell ConcreteObstruction.oNimg 0).child
    = 2 := by
  have hrt := insertInternalCell_roundtrip ConcreteObstruction.oNa 1
    ConcreteObstruction.k10 3 oNa_inv oNa_type (by simp [oNa_count])
    (cellCount_lt_of_inv _ oNa_inv) (by decide) oNa_free2
  have hrt0 := insertInternalCell_roundtrip ConcreteObstruction.oNbase 0
    ByteArray.empty 2 oNbase_inv oNbase_type (Nat.zero_le _)
    (cellCount_lt_of_inv _ oNbase_inv) (by decide) oNa_free
  have h0 : (TreePage.internalCell (insertFinal ConcreteObstruction.oNbase 0
      (internalContent ByteArray.empty 2)) 0).child = 2 := hrt0.2.2.2.1
  rw [oNimg_eq, hrt.2.2.2.2.1 0 (by omega)]
  rw [show ConcreteObstruction.oNa = insertFinal ConcreteObstruction.oNbase 0
    (internalContent ByteArray.empty 2) from oNa_eq]
  exact h0

theorem oNimg_cell1k : (TreePage.internalCell ConcreteObstruction.oNimg 1).key
    = ConcreteObstruction.k10 := by
  have hrt := insertInternalCell_roundtrip ConcreteObstruction.oNa 1
    ConcreteObstruction.k10 3 oNa_inv oNa_type (by simp [oNa_count])
    (cellCount_lt_of_inv _ oNa_inv) (by decide) oNa_free2
  rw [oNimg_eq]
  exact hrt.2.2.1

theorem oNimg_cell1c : (TreePage.internalCell ConcreteObstruction.oNimg 1).child
    = 3 := by
  have hrt := insertInternalCell_roundtrip ConcreteObstruction.oNa 1
    ConcreteObstruction.k10 3 oNa_inv oNa_type (by simp [oNa_count])
    (cellCount_lt_of_inv _ oNa_inv) (by decide) oNa_free2
  rw [oNimg_eq]
  exact hrt.2.2.2.1

theorem obstruct_concrete : ¬ TreeInv oPost := by
  have hsib0 : (3 : PageId) ≠ 0 := by decide
  have hsibR : (3 : PageId) ≠ ConcreteObstruction.dummyTree.root := by decide
  have hridR : (1 : PageId) ≠ ConcreteObstruction.dummyTree.root := by decide
  have hridS : (1 : PageId) ≠ 3 := by decide
  have h := treeInv_root_split_obstructs
    (t := ConcreteObstruction.dummyTree) (sib := 3) (rid := 1)
    hsib0 hsibR hridR hridS
    (splitKey := ConcreteObstruction.k10)
    (limg := ConcreteObstruction.oLimg) (simg := ConcreteObstruction.oSimg)
    (nimg := ConcreteObstruction.oNimg)
    oLimg_type oLimg_high oLimg_right oSimg_type oNimg_type oNimg_count
    oNimg_cell0 oNimg_cell1k oNimg_cell1c
  simpa [ConcreteObstruction.oPost, ConcreteObstruction.dummyTree] using h

end ConcreteObstruction

def childLow (img : PageImage) (slot : Nat) (plow : Option ByteArray) : Option ByteArray :=
  if slot = 0 then plow else some (TreePage.internalCell img slot).key

def childHigh (img : PageImage) (slot : Nat) (phigh : Option ByteArray) : Option ByteArray :=
  if slot + 1 < TreePage.cellCount img then
    some (TreePage.internalCell img (slot + 1)).key
  else phigh

def UniqueRoutes (t : AbsTree) : Prop :=
  ∀ id lo hi d lo' hi' d', InTree t id lo hi d → InTree t id lo' hi' d' →
    lo = lo' ∧ hi = hi' ∧ d = d'

structure TreeInvAvoid (t : AbsTree) (avoid : PageId) : Prop where
  local_inv : ∀ id lo hi d, InTree t id lo hi d → PageLocalInv (t.imgOf id)
  i2_high : ∀ id lo hi d, InTree t id lo hi d → id ≠ avoid →
    (match hi with
     | some h => TreePage.highKey (t.imgOf id) = h
     | none => (TreePage.highKey (t.imgOf id)).isEmpty)
  i2_range : ∀ id lo hi d, InTree t id lo hi d →
    TreePage.type (t.imgOf id) = PageType.leaf →
    ∀ k ∈ leafKeys (t.imgOf id), InRange k lo hi
  i1_unique : ∀ id₁ lo₁ hi₁ d₁ id₂ lo₂ hi₂ d₂,
    InTree t id₁ lo₁ hi₁ d₁ → InTree t id₂ lo₂ hi₂ d₂ →
    TreePage.type (t.imgOf id₁) = PageType.leaf →
    TreePage.type (t.imgOf id₂) = PageType.leaf → id₁ ≠ id₂ →
    ∀ k, k ∈ leafKeys (t.imgOf id₁) → k ∉ leafKeys (t.imgOf id₂)
  i3_link : ∀ id lo hi d, InTree t id lo hi d → id ≠ avoid →
    ∀ id₂, TreePage.rightLink (t.imgOf id) = id₂ → id₂ ≠ 0 →
    ∃ high₂, InTree t id₂ (some (TreePage.highKey (t.imgOf id))) high₂ d ∧
      TreePage.level (t.imgOf id₂) = TreePage.level (t.imgOf id)
  i3_end : ∀ id lo d, InTree t id lo none d → id ≠ avoid →
    TreePage.rightLink (t.imgOf id) = 0
  i4_levels : ∀ id lo hi d, InTree t id lo hi d →
    (TreePage.level (t.imgOf id)).toNat + d =
      (TreePage.level (t.imgOf t.root)).toNat

structure ParentInsertFacts (img img' : PageImage) (pos : Nat)
    (key : ByteArray) (child : PageId) : Prop where
  count : TreePage.cellCount img' = TreePage.cellCount img + 1
  below : ∀ t, t < pos → TreePage.internalCell img' t = TreePage.internalCell img t
  atKey : (TreePage.internalCell img' pos).key = key
  atChild : (TreePage.internalCell img' pos).child = child
  above : ∀ t, pos < t → t ≤ TreePage.cellCount img →
    TreePage.internalCell img' t = TreePage.internalCell img (t - 1)
  imgType : TreePage.type img' = TreePage.type img
  high : TreePage.highKey img' = TreePage.highKey img
  right : TreePage.rightLink img' = TreePage.rightLink img
  imgLevel : TreePage.level img' = TreePage.level img
  localInv : PageLocalInv img'

structure SplitMidInv (m : AbsTree) (splitPage sibling parent : PageId)
    (slot : Nat) (splitKey : ByteArray)
    (plow phigh : Option ByteArray) (pdepth : Nat) (oldRight : PageId) : Prop where
  inv : TreeInvAvoid m splitPage
  parent_in : InTree m parent plow phigh pdepth
  parent_type : TreePage.type (m.imgOf parent) = PageType.internal
  parent_slot : slot < TreePage.cellCount (m.imgOf parent)
  parent_child : (TreePage.internalCell (m.imgOf parent) slot).child = splitPage
  sep_le : ∀ j, 1 ≤ j → j ≤ slot →
    KeyLe ((TreePage.internalCell (m.imgOf parent) j).key) splitKey
  sep_gt : ∀ j, slot < j → j < TreePage.cellCount (m.imgOf parent) →
    KeyLt splitKey ((TreePage.internalCell (m.imgOf parent) j).key)
  split_type : TreePage.type (m.imgOf splitPage) = PageType.leaf
  split_high : TreePage.highKey (m.imgOf splitPage) = splitKey
  split_right : TreePage.rightLink (m.imgOf splitPage) = sibling
  split_keys : ∀ k ∈ leafKeys (m.imgOf splitPage), KeyLt k splitKey
  sib_type : TreePage.type (m.imgOf sibling) = PageType.leaf
  sib_level : TreePage.level (m.imgOf sibling) = TreePage.level (m.imgOf splitPage)
  sib_high : (match childHigh (m.imgOf parent) slot phigh with
              | some h => TreePage.highKey (m.imgOf sibling) = h
              | none => (TreePage.highKey (m.imgOf sibling)).isEmpty)
  sib_right : TreePage.rightLink (m.imgOf sibling) = oldRight
  sib_keys : ∀ k ∈ leafKeys (m.imgOf sibling), KeyLe splitKey k
  sib_range : ∀ k ∈ leafKeys (m.imgOf sibling),
    InRange k (some splitKey) (childHigh (m.imgOf parent) slot phigh)
  sib_local : PageLocalInv (m.imgOf sibling)
  sib_unreach : ¬ ∃ lo hi d, InTree m sibling lo hi d
  sib_disjoint : ∀ k ∈ leafKeys (m.imgOf sibling), ∀ j lo hi d,
    InTree m j lo hi d → TreePage.type (m.imgOf j) = PageType.leaf →
    j ≠ sibling → j ≠ splitPage → k ∉ leafKeys (m.imgOf j)
  sib_link : ∀ id₂, TreePage.rightLink (m.imgOf sibling) = id₂ → id₂ ≠ 0 →
    ∃ high₂, InTree m id₂ (some (TreePage.highKey (m.imgOf sibling)))
      high₂ (pdepth + 1) ∧
    TreePage.level (m.imgOf id₂) = TreePage.level (m.imgOf sibling)
  sib_end : childHigh (m.imgOf parent) slot phigh = none →
    TreePage.rightLink (m.imgOf sibling) = 0

theorem cellCount_succ_lt_pageSize (img : PageImage)
    (h : TreePage.CellInv img) : TreePage.cellCount img + 1 < 65536 := by
  have h1 := h.slots_le
  have h2 := h.content_le
  have h3 := TreePage.slotsBegin_ge img
  have e1 : slotSize = 2 := rfl
  have e2 : pageSize = 4096 := rfl
  unfold TreePage.slotsBegin at h1 h3
  rw [e1] at h1
  rw [e2] at h2
  omega

theorem inTree_forward_of_parent_insert
    {t t' : AbsTree} {parent splitPage sibling : PageId} {slot : Nat}
    {splitKey : ByteArray}
    {pimg' : PageImage}
    (hroot : t'.root = t.root)
    (hparentImg : t'.imgOf parent = pimg')
    (hother : ∀ j, j ≠ parent → t'.imgOf j = t.imgOf j)
    (hptype : TreePage.type (t.imgOf parent) = PageType.internal)
    (hslot : slot < TreePage.cellCount (t.imgOf parent))
    (hchild : (TreePage.internalCell (t.imgOf parent) slot).child = splitPage)
    (hf : ParentInsertFacts (t.imgOf parent) pimg' (slot + 1) splitKey sibling)
    (hsibUnreach : ¬ ∃ lo hi d, InTree t sibling lo hi d)
    (hsplitType : TreePage.type (t.imgOf splitPage) = PageType.leaf)
    (hps : parent ≠ splitPage) (hpb : parent ≠ sibling) :
    ∀ {id : PageId} {lo hi : Option ByteArray} {d : Nat},
      InTree t id lo hi d → id ≠ splitPage → id ≠ sibling →
      InTree t' id lo hi d := by
  intro id lo hi d h
  refine InTree.rec
    (motive := fun id lo hi d _ => id ≠ splitPage → id ≠ sibling →
      InTree t' id lo hi d) ?_ ?_ h
  · intro _ _
    simpa [hroot] using (InTree.root (t := t'))
  · intro pid plow phigh pd i h' htype hi ih hid1 hid2
    have hpidNeSplit : pid ≠ splitPage := by
      intro e; subst e
      rw [hsplitType] at htype; cases htype
    have hpidNeSib : pid ≠ sibling := by
      intro e; subst e
      exact hsibUnreach ⟨plow, phigh, pd, h'⟩
    have hpostParent := ih hpidNeSplit hpidNeSib
    by_cases hpid : pid = parent
    · cases hpid
      have htypePost : TreePage.type (t'.imgOf parent) = PageType.internal := by
        rw [hparentImg, hf.imgType, hptype]
      by_cases hlt : i < slot
      · have hiPost : i < TreePage.cellCount pimg' := by
          rw [hf.count]; omega
        have hcell : TreePage.internalCell pimg' i =
            TreePage.internalCell (t.imgOf parent) i :=
          hf.below i (by omega)
        have hchildCell : (TreePage.internalCell pimg' i).child =
            (TreePage.internalCell (t.imgOf parent) i).child := by rw [hcell]
        have hlo : (if i = 0 then plow
              else some (TreePage.internalCell (t.imgOf parent) i).key) =
            (if i = 0 then plow else some (TreePage.internalCell pimg' i).key) := by
          by_cases hi0 : i = 0 <;> simp [hi0, hcell]
        have hhiOld : i + 1 < TreePage.cellCount (t.imgOf parent) := by omega
        have hhiNew : i + 1 < TreePage.cellCount pimg' := by
          rw [hf.count]; omega
        have hhi : (if i + 1 < TreePage.cellCount (t.imgOf parent) then
              some (TreePage.internalCell (t.imgOf parent) (i + 1)).key else phigh) =
            (if i + 1 < TreePage.cellCount pimg' then
              some (TreePage.internalCell pimg' (i + 1)).key else phigh) := by
          rw [ite_eq_left hhiOld, ite_eq_left hhiNew]
          rw [hf.below (i + 1) (by omega)]
        rw [← hparentImg] at hiPost
        have hstepPost := InTree.child hpostParent htypePost hiPost
        rw [hparentImg] at hstepPost
        rw [hlo, hhi, ← hchildCell]
        exact hstepPost
      · by_cases heq : i = slot
        · have hc : (TreePage.internalCell (t.imgOf parent) i).child = splitPage := by
            rw [heq]; exact hchild
          exact absurd hc hid1
        · have hgt : slot < i := by omega
          have hiPost : i + 1 < TreePage.cellCount pimg' := by
            rw [hf.count]; omega
          have hcell : TreePage.internalCell pimg' (i + 1) =
              TreePage.internalCell (t.imgOf parent) i :=
            hf.above (i + 1) (by omega) (by omega)
          have hchildCell : (TreePage.internalCell pimg' (i + 1)).child =
              (TreePage.internalCell (t.imgOf parent) i).child := by rw [hcell]
          have hlo : (if i = 0 then plow
                else some (TreePage.internalCell (t.imgOf parent) i).key) =
              (if i + 1 = 0 then plow
               else some (TreePage.internalCell pimg' (i + 1)).key) := by
            have hi0 : i ≠ 0 := by omega
            have hi10 : i + 1 ≠ 0 := by omega
            simp [hi0, hcell]
          have hhi : (if i + 1 < TreePage.cellCount (t.imgOf parent) then
                some (TreePage.internalCell (t.imgOf parent) (i + 1)).key else phigh) =
              (if i + 1 + 1 < TreePage.cellCount pimg' then
                some (TreePage.internalCell pimg' (i + 1 + 1)).key else phigh) := by
            by_cases h1 : i + 1 < TreePage.cellCount (t.imgOf parent)
            · have h2 : i + 1 + 1 < TreePage.cellCount pimg' := by
                rw [hf.count]; omega
              rw [ite_eq_left h1, ite_eq_left h2]
              have hcell2 : TreePage.internalCell pimg' (i + 1 + 1) =
                  TreePage.internalCell (t.imgOf parent) ((i + 1 + 1) - 1) :=
                hf.above (i + 1 + 1) (by omega) (by omega)
              rw [hcell2, show i + 1 + 1 - 1 = i + 1 by omega]
            · have h2 : ¬ i + 1 + 1 < TreePage.cellCount pimg' := by
                rw [hf.count]; omega
              rw [ite_eq_right h1, ite_eq_right h2]
          rw [← hparentImg] at hiPost
          have hstepPost := InTree.child hpostParent htypePost hiPost
          rw [hparentImg] at hstepPost
          rw [hlo, hhi, ← hchildCell]
          exact hstepPost
    · have himg : t'.imgOf pid = t.imgOf pid := hother pid hpid
      have htypePost : TreePage.type (t'.imgOf pid) = PageType.internal := by
        rw [himg]; exact htype
      have hiPost : i < TreePage.cellCount (t'.imgOf pid) := by
        rw [himg]; exact hi
      have hstepPost := InTree.child hpostParent htypePost hiPost
      rw [himg] at hstepPost
      exact hstepPost

theorem inTree_mid_of_post
    {t t' : AbsTree} {parent splitPage sibling : PageId} {slot : Nat}
    {splitKey : ByteArray}
    {pimg' : PageImage}
    (hroot : t'.root = t.root)
    (hparentImg : t'.imgOf parent = pimg')
    (hother : ∀ j, j ≠ parent → t'.imgOf j = t.imgOf j)
    (hslot : slot < TreePage.cellCount (t.imgOf parent))
    (hchild : (TreePage.internalCell (t.imgOf parent) slot).child = splitPage)
    (hf : ParentInsertFacts (t.imgOf parent) pimg' (slot + 1) splitKey sibling)
    (hsibType : TreePage.type (t.imgOf sibling) = PageType.leaf)
    (hsplitType : TreePage.type (t.imgOf splitPage) = PageType.leaf)
    (hps : parent ≠ splitPage) (hpb : parent ≠ sibling) :
    ∀ {id : PageId} {lo hi : Option ByteArray} {d : Nat},
      InTree t' id lo hi d → id ≠ splitPage → id ≠ sibling →
      InTree t id lo hi d := by
  intro id lo hi d h
  refine InTree.rec
    (motive := fun id lo hi d _ => id ≠ splitPage → id ≠ sibling →
      InTree t id lo hi d) ?_ ?_ h
  · intro _ _
    rw [hroot]; exact InTree.root
  · intro pid plow phigh pd i h' htype hi ih hid1 hid2
    have hsp : splitPage ≠ parent := fun e => hps e.symm
    have hbp : sibling ≠ parent := fun e => hpb e.symm
    have hpidNeSplit : pid ≠ splitPage := by
      intro e
      rw [e, hother splitPage hsp] at htype
      rw [hsplitType] at htype; cases htype
    have hpidNeSib : pid ≠ sibling := by
      intro e
      rw [e, hother sibling hbp] at htype
      rw [hsibType] at htype; cases htype
    have hpostParent := ih hpidNeSplit hpidNeSib
    by_cases hpid : pid = parent
    · cases hpid
      rw [hparentImg] at hi hid1 hid2 ⊢
      have htypeOld : TreePage.type (t.imgOf parent) = PageType.internal := by
        rw [hparentImg, hf.imgType] at htype
        exact htype
      by_cases hlt : i < slot
      · have hcell : TreePage.internalCell pimg' i =
            TreePage.internalCell (t.imgOf parent) i :=
          hf.below i (by omega)
        have hchildCell : (TreePage.internalCell pimg' i).child =
            (TreePage.internalCell (t.imgOf parent) i).child := by rw [hcell]
        have hiOld : i < TreePage.cellCount (t.imgOf parent) := by omega
        have hlo : (if i = 0 then plow
              else some (TreePage.internalCell pimg' i).key) =
            (if i = 0 then plow
             else some (TreePage.internalCell (t.imgOf parent) i).key) := by
          by_cases hi0 : i = 0 <;> simp [hi0, hcell]
        have hhiOld : i + 1 < TreePage.cellCount (t.imgOf parent) := by omega
        have hhiNew : i + 1 < TreePage.cellCount pimg' := by
          rw [hf.count]; omega
        have hhi : (if i + 1 < TreePage.cellCount pimg' then
              some (TreePage.internalCell pimg' (i + 1)).key else phigh) =
            (if i + 1 < TreePage.cellCount (t.imgOf parent) then
              some (TreePage.internalCell (t.imgOf parent) (i + 1)).key else phigh) := by
          rw [ite_eq_left hhiNew, ite_eq_left hhiOld]
          rw [hf.below (i + 1) (by omega)]
        rw [hchildCell, hlo, hhi]
        exact InTree.child hpostParent htypeOld hiOld
      · by_cases heq : i = slot
        · have hc : (TreePage.internalCell pimg' slot).child = splitPage := by
            rw [hf.below slot (by omega)]; exact hchild
          rw [heq] at hid1
          exact absurd hc hid1
        · by_cases heq2 : i = slot + 1
          · have hc : (TreePage.internalCell pimg' (slot + 1)).child = sibling :=
              hf.atChild
            rw [heq2] at hid2
            exact absurd hc hid2
          · have hgt : slot + 1 < i := by omega
            have hcell : TreePage.internalCell pimg' i =
                TreePage.internalCell (t.imgOf parent) (i - 1) :=
              hf.above i (by omega) (by have hc := hf.count; omega)
            have hchildCell : (TreePage.internalCell pimg' i).child =
                (TreePage.internalCell (t.imgOf parent) (i - 1)).child := by rw [hcell]
            have hiOld : i - 1 < TreePage.cellCount (t.imgOf parent) := by
              have hc := hf.count; omega
            have hi0 : i ≠ 0 := by omega
            have hi10 : i - 1 ≠ 0 := by omega
            have hlo : (if i = 0 then plow
                  else some (TreePage.internalCell pimg' i).key) =
                (if i - 1 = 0 then plow
                 else some (TreePage.internalCell (t.imgOf parent) (i - 1)).key) := by
              simp [hi0, hi10, hcell]
            have hhi : (if i + 1 < TreePage.cellCount pimg' then
                  some (TreePage.internalCell pimg' (i + 1)).key else phigh) =
                (if (i - 1) + 1 < TreePage.cellCount (t.imgOf parent) then
                  some (TreePage.internalCell (t.imgOf parent) ((i - 1) + 1)).key
                 else phigh) := by
              rw [show (i - 1) + 1 = i by omega]
              by_cases h1 : i < TreePage.cellCount (t.imgOf parent)
              · have h2 : i + 1 < TreePage.cellCount pimg' := by
                  rw [hf.count]; omega
                rw [ite_eq_left h2, ite_eq_left h1]
                have hcell2 : TreePage.internalCell pimg' (i + 1) =
                    TreePage.internalCell (t.imgOf parent) ((i + 1) - 1) :=
                  hf.above (i + 1) (by omega) (by have hc := hf.count; omega)
                rw [hcell2, show i + 1 - 1 = i by omega]
              · have h2 : ¬ i + 1 < TreePage.cellCount pimg' := by
                  rw [hf.count]; omega
                rw [ite_eq_right h2, ite_eq_right h1]
            rw [hchildCell, hlo, hhi]
            exact InTree.child hpostParent htypeOld hiOld
    · have himg : t'.imgOf pid = t.imgOf pid := hother pid hpid
      rw [himg] at htype hi
      have hstep := InTree.child hpostParent htype hi
      rw [himg]
      exact hstep


theorem treeInv_split_post
    {m : AbsTree} {splitPage sibling parent : PageId} {slot : Nat}
    {splitKey : ByteArray} {plow phigh : Option ByteArray} {pdepth : Nat}
    {oldRight : PageId} {pimg' : PageImage}
    (hmid : SplitMidInv m splitPage sibling parent slot splitKey plow phigh pdepth oldRight)
    (huniq_mid : UniqueRoutes m)
    (hf : ParentInsertFacts (m.imgOf parent) pimg' (slot + 1) splitKey sibling)
    (huniq_post : UniqueRoutes (m.update parent pimg')) :
    TreeInvW (m.update parent pimg') := by
  let post := m.update parent pimg'
  change TreeInvW post
  have hroot : post.root = m.root := AbsTree.update_root m parent pimg'
  have hparentImg : post.imgOf parent = pimg' := AbsTree.update_self m parent pimg'
  have hother : ∀ j, j ≠ parent → post.imgOf j = m.imgOf j :=
    fun j hj => AbsTree.update_other m parent pimg' hj
  have hps : parent ≠ splitPage := by
    intro e
    have hpt := hmid.parent_type
    rw [e, hmid.split_type] at hpt
    cases hpt
  have hpb : parent ≠ sibling := by
    intro e
    have hpt := hmid.parent_type
    rw [e, hmid.sib_type] at hpt
    cases hpt
  have hsplitNeParent : splitPage ≠ parent := fun e => hps e.symm
  have hsibNeParent : sibling ≠ parent := fun e => hpb e.symm
  have htypeAll : ∀ j, TreePage.type (post.imgOf j) = TreePage.type (m.imgOf j) := by
    intro j
    by_cases hj : j = parent
    · rw [hj, hparentImg, hf.imgType]
    · rw [hother j hj]
  have hhighAll : ∀ j, TreePage.highKey (post.imgOf j) = TreePage.highKey (m.imgOf j) := by
    intro j
    by_cases hj : j = parent
    · rw [hj, hparentImg, hf.high]
    · rw [hother j hj]
  have hrightAll : ∀ j, TreePage.rightLink (post.imgOf j) = TreePage.rightLink (m.imgOf j) := by
    intro j
    by_cases hj : j = parent
    · rw [hj, hparentImg, hf.right]
    · rw [hother j hj]
  have hlevelAll : ∀ j, TreePage.level (post.imgOf j) = TreePage.level (m.imgOf j) := by
    intro j
    by_cases hj : j = parent
    · rw [hj, hparentImg, hf.imgLevel]
    · rw [hother j hj]
  have hmidSplit : InTree m splitPage
      (childLow (m.imgOf parent) slot plow)
      (childHigh (m.imgOf parent) slot phigh) (pdepth + 1) := by
    have hstep := InTree.child hmid.parent_in hmid.parent_type hmid.parent_slot
    rw [hmid.parent_child] at hstep
    simpa [childLow, childHigh] using hstep
  have hpostParentIn : InTree post parent plow phigh pdepth :=
    inTree_forward_of_parent_insert hroot hparentImg hother
      hmid.parent_type hmid.parent_slot hmid.parent_child hf hmid.sib_unreach
      hmid.split_type hps hpb hmid.parent_in hps hpb
  have hpostParentType : TreePage.type (post.imgOf parent) = PageType.internal := by
    rw [hparentImg, hf.imgType]
    exact hmid.parent_type
  have hpostParentSlot : slot < TreePage.cellCount (post.imgOf parent) := by
    rw [hparentImg, hf.count]
    exact Nat.lt_succ_of_le (Nat.le_of_lt hmid.parent_slot)
  have hpostSplit : InTree post splitPage
      (childLow (m.imgOf parent) slot plow) (some splitKey) (pdepth + 1) := by
    have hstep := InTree.child hpostParentIn hpostParentType hpostParentSlot
    rw [hparentImg] at hstep
    have hcell : TreePage.internalCell pimg' slot =
        TreePage.internalCell (m.imgOf parent) slot :=
      hf.below slot (by omega)
    have hchildEq : (TreePage.internalCell pimg' slot).child = splitPage := by
      rw [hcell]; exact hmid.parent_child
    have hlowEq : (if slot = 0 then plow
          else some (TreePage.internalCell pimg' slot).key) =
        childLow (m.imgOf parent) slot plow := by
      unfold childLow
      by_cases hs0 : slot = 0 <;> simp [hs0, hcell]
    have hhighEq : (if slot + 1 < TreePage.cellCount pimg' then
          some (TreePage.internalCell pimg' (slot + 1)).key else phigh) =
        some splitKey := by
      rw [ite_eq_left (by rw [hf.count]; have hs := hmid.parent_slot; omega), hf.atKey]
    rw [hchildEq, hlowEq, hhighEq] at hstep
    exact hstep
  have hpostSib : InTree post sibling
      (some splitKey) (childHigh (m.imgOf parent) slot phigh) (pdepth + 1) := by
    have hslotS : slot + 1 < TreePage.cellCount (post.imgOf parent) := by
      rw [hparentImg, hf.count]
      have hs := hmid.parent_slot
      omega
    have hstep := InTree.child hpostParentIn hpostParentType hslotS
    rw [hparentImg] at hstep
    have hlowEq : (if slot + 1 = 0 then plow
          else some (TreePage.internalCell pimg' (slot + 1)).key) = some splitKey := by
      rw [ite_eq_right (by omega), hf.atKey]
    have hhighEq : (if slot + 1 + 1 < TreePage.cellCount pimg' then
          some (TreePage.internalCell pimg' (slot + 1 + 1)).key else phigh) =
        childHigh (m.imgOf parent) slot phigh := by
      unfold childHigh
      by_cases h1 : slot + 1 < TreePage.cellCount (m.imgOf parent)
      · have h2 : slot + 1 + 1 < TreePage.cellCount pimg' := by
          rw [hf.count]; omega
        rw [ite_eq_left h2, ite_eq_left h1]
        rw [hf.above (slot + 1 + 1) (by omega) (by have hc := hf.count; omega)]
        rw [show slot + 1 + 1 - 1 = slot + 1 by omega]
      · have h2 : ¬ slot + 1 + 1 < TreePage.cellCount pimg' := by
          rw [hf.count]; omega
        rw [ite_eq_right h2, ite_eq_right h1]
    rw [hf.atChild, hlowEq, hhighEq] at hstep
    exact hstep
  have toPostEx : ∀ {j : PageId} {lo hi : Option ByteArray} {d : Nat},
      InTree m j lo hi d → j ≠ sibling →
      ∃ hi', InTree post j lo hi' d := by
    intro j lo hi d hin hjs
    by_cases hjsplit : j = splitPage
    · subst j
      obtain ⟨e1, -, e3⟩ := huniq_mid (id := splitPage) (lo := lo) (hi := hi) (d := d)
        (lo' := childLow (m.imgOf parent) slot plow)
        (hi' := childHigh (m.imgOf parent) slot phigh)
        (d' := pdepth + 1) hin hmidSplit
      refine ⟨some splitKey, ?_⟩
      rw [e1, e3]
      exact hpostSplit
    · exact ⟨hi, inTree_forward_of_parent_insert hroot hparentImg hother
        hmid.parent_type hmid.parent_slot hmid.parent_child hf
        hmid.sib_unreach hmid.split_type hps hpb hin hjsplit hjs⟩
  have hcases : ∀ {id : PageId} {lo hi : Option ByteArray} {d : Nat},
      InTree post id lo hi d →
      (id = splitPage ∧ lo = childLow (m.imgOf parent) slot plow ∧
        hi = some splitKey ∧ d = pdepth + 1) ∨
      (id = sibling ∧ lo = some splitKey ∧
        hi = childHigh (m.imgOf parent) slot phigh ∧ d = pdepth + 1) ∨
      (id ≠ splitPage ∧ id ≠ sibling ∧ InTree m id lo hi d) := by
    intro id lo hi d h
    by_cases h1 : id = splitPage
    · left
      subst id
      obtain ⟨e1, e2, e3⟩ := huniq_post (id := splitPage) (lo := lo) (hi := hi) (d := d)
        (lo' := childLow (m.imgOf parent) slot plow)
        (hi' := some splitKey) (d' := pdepth + 1) h hpostSplit
      exact ⟨rfl, e1, e2, e3⟩
    · by_cases h2 : id = sibling
      · right; left
        subst id
        obtain ⟨e1, e2, e3⟩ := huniq_post (id := sibling) (lo := lo) (hi := hi) (d := d)
          (lo' := some splitKey)
          (hi' := childHigh (m.imgOf parent) slot phigh)
          (d' := pdepth + 1) h hpostSib
        exact ⟨rfl, e1, e2, e3⟩
      · right; right
        exact ⟨h1, h2,
          inTree_mid_of_post hroot hparentImg hother
            hmid.parent_slot hmid.parent_child hf hmid.sib_type
            hmid.split_type hps hpb h h1 h2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- local_inv
    intro id lo hi d h
    rcases hcases h with ⟨hid, _, _, _⟩ | ⟨hid, _, _, _⟩ | ⟨h1, h2, hm⟩
    · subst id
      rw [hother splitPage hsplitNeParent]
      exact hmid.inv.local_inv splitPage _ _ _ hmidSplit
    · subst id
      rw [hother sibling hsibNeParent]
      exact hmid.sib_local
    · by_cases hp : id = parent
      · subst id
        rw [hparentImg]
        exact hf.localInv
      · rw [hother id hp]
        exact hmid.inv.local_inv id lo hi d hm
  · -- i2_high
    intro id lo hi d h
    rcases hcases h with ⟨hid, _, hhi, _⟩ | ⟨hid, _, hhi, _⟩ | ⟨h1, h2, hm⟩
    · subst id
      rw [hhi, hother splitPage hsplitNeParent, hmid.split_high]
    · subst id
      cases hch : childHigh (m.imgOf parent) slot phigh with
      | none =>
        rw [hhi, hch]
        have hsibHigh := hmid.sib_high
        rw [hch] at hsibHigh
        simpa [hother sibling hsibNeParent] using hsibHigh
      | some h =>
        rw [hhi, hch]
        have hsibHigh := hmid.sib_high
        rw [hch] at hsibHigh
        simpa [hother sibling hsibNeParent] using hsibHigh
    · by_cases hp : id = parent
      · subst id
        rw [hparentImg, hf.high]
        exact hmid.inv.i2_high parent lo hi d hm h1
      · rw [hother id hp]
        exact hmid.inv.i2_high id lo hi d hm h1
  · -- i2_range
    intro id lo hi d h htype k hk
    rcases hcases h with ⟨hid, hlo, hhi, _⟩ | ⟨hid, hlo, hhi, _⟩ | ⟨h1, h2, hm⟩
    · subst id
      rw [hlo, hhi]
      have hk' : k ∈ leafKeys (m.imgOf splitPage) := by
        simpa [hother splitPage hsplitNeParent] using hk
      have hr := hmid.inv.i2_range splitPage _ _ _ hmidSplit hmid.split_type k hk'
      exact ⟨hr.1, hmid.split_keys k hk'⟩
    · subst id
      rw [hlo, hhi]
      have hk' : k ∈ leafKeys (m.imgOf sibling) := by
        simpa [hother sibling hsibNeParent] using hk
      exact hmid.sib_range k hk'
    · by_cases hp : id = parent
      · subst id
        rw [hparentImg, hf.imgType, hmid.parent_type] at htype
        cases htype
      · rw [hother id hp] at htype hk
        exact hmid.inv.i2_range id lo hi d hm htype k hk
  · -- i1_unique
    intro id₁ lo₁ hi₁ d₁ id₂ lo₂ hi₂ d₂ h₁ h₂ ht₁ ht₂ hne k hk₁ hk₂
    rcases hcases h₁ with ⟨hid1, _, _, _⟩ | ⟨hid1, _, _, _⟩ | ⟨h1a, h1b, hm1⟩ <;>
      rcases hcases h₂ with ⟨hid2, _, _, _⟩ | ⟨hid2, _, _, _⟩ | ⟨h2a, h2b, hm2⟩
    · subst id₁; subst id₂
      exact absurd rfl hne
    · subst id₁; subst id₂
      rw [hother splitPage hsplitNeParent] at hk₁
      rw [hother sibling hsibNeParent] at hk₂
      exact keyLt_not_keyLe (hmid.split_keys k hk₁) (hmid.sib_keys k hk₂)
    · subst id₁
      rw [hother splitPage hsplitNeParent] at hk₁
      by_cases hp : id₂ = parent
      · subst id₂
        rw [hparentImg, hf.imgType, hmid.parent_type] at ht₂
        cases ht₂
      · rw [hother id₂ hp] at ht₂ hk₂
        exact hmid.inv.i1_unique splitPage _ _ _ id₂ _ _ _
          hmidSplit hm2 hmid.split_type ht₂ hne k hk₁ hk₂
    · subst id₁; subst id₂
      rw [hother splitPage hsplitNeParent] at hk₂
      rw [hother sibling hsibNeParent] at hk₁
      exact keyLt_not_keyLe (hmid.split_keys k hk₂) (hmid.sib_keys k hk₁)
    · subst id₁; subst id₂
      exact absurd rfl hne
    · subst id₁
      rw [hother sibling hsibNeParent] at hk₁
      by_cases hp : id₂ = parent
      · subst id₂
        rw [hparentImg, hf.imgType, hmid.parent_type] at ht₂
        cases ht₂
      · rw [hother id₂ hp] at ht₂ hk₂
        exact hmid.sib_disjoint k hk₁ id₂ lo₂ hi₂ d₂ hm2 ht₂ h2b h2a hk₂
    · subst id₂
      rw [hother splitPage hsplitNeParent] at hk₂
      by_cases hp : id₁ = parent
      · subst id₁
        rw [hparentImg, hf.imgType, hmid.parent_type] at ht₁
        cases ht₁
      · rw [hother id₁ hp] at ht₁ hk₁
        exact hmid.inv.i1_unique id₁ _ _ _ splitPage _ _ _
          hm1 hmidSplit ht₁ hmid.split_type hne k hk₁ hk₂
    · subst id₂
      rw [hother sibling hsibNeParent] at hk₂
      by_cases hp : id₁ = parent
      · subst id₁
        rw [hparentImg, hf.imgType, hmid.parent_type] at ht₁
        cases ht₁
      · rw [hother id₁ hp] at ht₁ hk₁
        exact hmid.sib_disjoint k hk₂ id₁ lo₁ hi₁ d₁ hm1 ht₁ h1b h1a hk₁
    · by_cases hp1 : id₁ = parent
      · subst id₁
        rw [hparentImg, hf.imgType, hmid.parent_type] at ht₁
        cases ht₁
      · rw [hother id₁ hp1] at ht₁ hk₁
        by_cases hp2 : id₂ = parent
        · subst id₂
          rw [hparentImg, hf.imgType, hmid.parent_type] at ht₂
          cases ht₂
        · rw [hother id₂ hp2] at ht₂ hk₂
          exact hmid.inv.i1_unique id₁ _ _ _ id₂ _ _ _
            hm1 hm2 ht₁ ht₂ hne k hk₁ hk₂
  · -- i3_link
    intro id lo hi d h id₂ hlink hne₂
    rcases hcases h with ⟨hid, hlo, hhi, hd⟩ | ⟨hid, hlo, hhi, hd⟩ | ⟨h1, h2, hm⟩
    · subst id; subst d
      rw [hother splitPage hsplitNeParent] at hlink
      rw [hmid.split_right] at hlink
      subst id₂
      refine ⟨childHigh (m.imgOf parent) slot phigh, ?_, ?_⟩
      · rw [hother splitPage hsplitNeParent, hmid.split_high]
        exact hpostSib
      · rw [hlevelAll sibling, hlevelAll splitPage]
        exact hmid.sib_level
    · subst id; subst d
      rw [hother sibling hsibNeParent] at hlink
      obtain ⟨high₂, hin₂, hlev₂⟩ := hmid.sib_link id₂ hlink hne₂
      have hneSib : id₂ ≠ sibling := by
        intro e
        subst e
        exact hmid.sib_unreach ⟨_, _, _, hin₂⟩
      obtain ⟨hi', hpost⟩ := toPostEx hin₂ hneSib
      refine ⟨hi', ?_, ?_⟩
      · rw [hother sibling hsibNeParent]
        exact hpost
      · rw [hlevelAll id₂, hlevelAll sibling]
        exact hlev₂
    · by_cases hp : id = parent
      · subst id
        rw [hparentImg, hf.right] at hlink
        obtain ⟨high₂, hin₂, hlev₂⟩ :=
          hmid.inv.i3_link parent lo hi d hm h1 id₂ hlink hne₂
        have hneSib : id₂ ≠ sibling := by
          intro e
          subst e
          exact hmid.sib_unreach ⟨_, _, _, hin₂⟩
        obtain ⟨hi', hpost⟩ := toPostEx hin₂ hneSib
        refine ⟨hi', ?_, ?_⟩
        · rw [hparentImg, hf.high]
          exact hpost
        · rw [hlevelAll id₂, hlevelAll parent]
          exact hlev₂
      · rw [hother id hp] at hlink
        obtain ⟨high₂, hin₂, hlev₂⟩ :=
          hmid.inv.i3_link id lo hi d hm h1 id₂ hlink hne₂
        have hneSib : id₂ ≠ sibling := by
          intro e
          subst e
          exact hmid.sib_unreach ⟨_, _, _, hin₂⟩
        obtain ⟨hi', hpost⟩ := toPostEx hin₂ hneSib
        refine ⟨hi', ?_, ?_⟩
        · rw [hother id hp]
          exact hpost
        · rw [hlevelAll id₂, hlevelAll id]
          exact hlev₂
  · -- i3_end
    intro id lo d h
    rcases hcases h with ⟨hid, _, hhi, _⟩ | ⟨hid, _, hhi, _⟩ | ⟨h1, h2, hm⟩
    · subst id
      cases hhi
    · subst id
      rw [hother sibling hsibNeParent]
      exact hmid.sib_end hhi.symm
    · by_cases hp : id = parent
      · subst id
        rw [hparentImg, hf.right]
        exact hmid.inv.i3_end parent lo d hm h1
      · rw [hother id hp]
        exact hmid.inv.i3_end id lo d hm h1
  · -- i4_levels
    intro id lo hi d h
    rcases hcases h with ⟨hid, _, _, hd⟩ | ⟨hid, _, _, hd⟩ | ⟨h1, h2, hm⟩
    · subst id
      rw [hd, hlevelAll splitPage, hroot, hlevelAll m.root]
      exact hmid.inv.i4_levels splitPage _ _ _ hmidSplit
    · subst id
      rw [hd, hlevelAll sibling, hmid.sib_level, hroot, hlevelAll m.root]
      exact hmid.inv.i4_levels splitPage _ _ _ hmidSplit
    · by_cases hp : id = parent
      · subst id
        obtain ⟨-, -, hd⟩ := huniq_mid (id := parent) (lo := lo) (hi := hi) (d := d)
          (lo' := plow) (hi' := phigh) (d' := pdepth) hm hmid.parent_in
        rw [hd, hlevelAll parent, hroot, hlevelAll m.root]
        exact hmid.inv.i4_levels parent plow phigh pdepth hmid.parent_in
      · rw [hlevelAll id, hroot, hlevelAll m.root]
        exact hmid.inv.i4_levels id lo hi d hm

theorem parentInsertFacts_of_noCompact
    (img pimg' : PageImage) (pos : Nat) (key : ByteArray) (child : PageId)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.internal)
    (hpos : pos ≤ TreePage.cellCount img)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : key.size < 65536)
    (hfree : (internalContent key child).size + slotSize ≤
      TreePage.freeSpace img)
    (himg' : TreePage.insertInternalCell img pos key child = some pimg')
    (hinv' : PageLocalInv pimg') :
    ParentInsertFacts img pimg' pos key child := by
  obtain ⟨heq, hcnt, hkey, hchild, hbelow, habove⟩ :=
    insertInternalCell_roundtrip img pos key child hinv htype hpos hcount hk hfree
  rw [heq] at himg'
  have hsub : pimg' = insertFinal img pos (internalContent key child) :=
    (Option.some.inj himg').symm
  subst pimg'
  exact
    { count := hcnt
      below := hbelow
      atKey := hkey
      atChild := hchild
      above := habove
      imgType := type_insertFinal img pos _ hinv hfree
      high := highKey_insertFinal img pos _ hinv hpos hfree
      right := rightLink_insertFinal img pos _ hinv hpos hfree
      imgLevel := level_insertFinal img pos _ hinv hpos hfree
      localInv := hinv' }


theorem InTree_update_of_unreachable {t : AbsTree} {lid : PageId}
    {img' : PageImage}
    (hnot : ¬ ∃ lo hi d, InTree t lid lo hi d)
    {id : PageId} {lo hi : Option ByteArray} {d : Nat}
    (h : InTree t id lo hi d) :
    InTree (t.update lid img') id lo hi d := by
  refine InTree.rec
    (motive := fun id lo hi d _ => InTree (t.update lid img') id lo hi d)
    ?_ ?_ h
  · exact InTree.root
  · intro pid plow phigh pd i h' htype hi ih
    by_cases hpid : pid = lid
    · exfalso
      apply hnot
      exact ⟨plow, phigh, pd, by rwa [hpid] at h'⟩
    · have himg : (t.update lid img').imgOf pid = t.imgOf pid :=
        AbsTree.update_other t lid img' hpid
      have htype' : TreePage.type ((t.update lid img').imgOf pid) =
          PageType.internal := by rw [himg]; exact htype
      have hi' : i < TreePage.cellCount ((t.update lid img').imgOf pid) := by
        rw [himg]; exact hi
      rw [← himg]
      exact InTree.child ih htype' hi'

structure SplitLinkFacts (t : AbsTree) (splitPage sibling parent : PageId)
    (slot : Nat) (splitKey : ByteArray)
    (plow phigh : Option ByteArray) (pdepth : Nat)
    (oldRight : PageId) (limg simg : PageImage) : Prop where
  parent_in : InTree t parent plow phigh pdepth
  parent_type : TreePage.type (t.imgOf parent) = PageType.internal
  parent_slot : slot < TreePage.cellCount (t.imgOf parent)
  parent_child : (TreePage.internalCell (t.imgOf parent) slot).child = splitPage
  sep_le : ∀ j, 1 ≤ j → j ≤ slot →
    KeyLe ((TreePage.internalCell (t.imgOf parent) j).key) splitKey
  sep_gt : ∀ j, slot < j → j < TreePage.cellCount (t.imgOf parent) →
    KeyLt splitKey ((TreePage.internalCell (t.imgOf parent) j).key)
  split_type_old : TreePage.type (t.imgOf splitPage) = PageType.leaf
  old_right : TreePage.rightLink (t.imgOf splitPage) = oldRight
  limg_type : TreePage.type limg = PageType.leaf
  limg_local : PageLocalInv limg
  limg_level : TreePage.level limg = TreePage.level (t.imgOf splitPage)
  limg_high : TreePage.highKey limg = splitKey
  limg_right : TreePage.rightLink limg = sibling
  limg_keys : ∀ k ∈ leafKeys limg, KeyLt k splitKey
  limg_sub : ∀ k ∈ leafKeys limg, k ∈ leafKeys (t.imgOf splitPage)
  simg_type : TreePage.type simg = PageType.leaf
  simg_local : PageLocalInv simg
  simg_level : TreePage.level simg = TreePage.level limg
  simg_high : TreePage.highKey simg = TreePage.highKey (t.imgOf splitPage)
  simg_right : TreePage.rightLink simg = oldRight
  simg_keys : ∀ k ∈ leafKeys simg, KeyLe splitKey k
  simg_range : ∀ k ∈ leafKeys simg,
    InRange k (some splitKey) (childHigh (t.imgOf parent) slot phigh)
  simg_sub : ∀ k ∈ leafKeys simg, k ∈ leafKeys (t.imgOf splitPage)
  simg_end : childHigh (t.imgOf parent) slot phigh = none →
    TreePage.rightLink simg = 0
  sibling_fresh : ¬ ∃ lo hi d, InTree t sibling lo hi d

theorem splitMidInv_link
    {t : AbsTree} {splitPage sibling parent : PageId} {slot : Nat}
    {splitKey : ByteArray} {plow phigh : Option ByteArray} {pdepth : Nat}
    {oldRight : PageId} {limg simg : PageImage}
    (h : TreeInv t)
    (hl : SplitLinkFacts t splitPage sibling parent slot splitKey plow phigh
      pdepth oldRight limg simg) :
    SplitMidInv ((t.update splitPage limg).update sibling simg)
      splitPage sibling parent slot splitKey plow phigh pdepth oldRight := by
  let m : AbsTree := (t.update splitPage limg).update sibling simg
  change SplitMidInv m splitPage sibling parent slot splitKey plow phigh pdepth oldRight
  have hps : parent ≠ splitPage := by
    intro e
    have hpt := hl.parent_type
    rw [e, hl.split_type_old] at hpt
    cases hpt
  have hpb : parent ≠ sibling := by
    intro e
    exact hl.sibling_fresh ⟨_, _, _, e ▸ hl.parent_in⟩
  have hOldIn : InTree t splitPage
      (childLow (t.imgOf parent) slot plow)
      (childHigh (t.imgOf parent) slot phigh) (pdepth + 1) := by
    have hstep := InTree.child hl.parent_in hl.parent_type hl.parent_slot
    rw [hl.parent_child] at hstep
    simpa [childLow, childHigh] using hstep
  have hsplitNeSib : splitPage ≠ sibling := by
    intro e
    exact hl.sibling_fresh ⟨_, _, _, e ▸ hOldIn⟩
  have himg_other : ∀ j, j ≠ splitPage → j ≠ sibling → m.imgOf j = t.imgOf j := by
    intro j hj1 hj2
    rw [AbsTree.update_other (t.update splitPage limg) sibling simg hj2,
      AbsTree.update_other t splitPage limg hj1]
  have himg_split : m.imgOf splitPage = limg := by
    rw [AbsTree.update_other (t.update splitPage limg) sibling simg hsplitNeSib,
      AbsTree.update_self]
  have himg_sib : m.imgOf sibling = simg := AbsTree.update_self _ _ _
  have hinv_m : ∀ {id lo hi d}, InTree m id lo hi d → InTree t id lo hi d := by
    intro id lo hi d hin
    exact InTree_of_update (t := t) (lid := splitPage) (img' := limg) hl.limg_type
      (InTree_of_update (t := t.update splitPage limg) (lid := sibling)
        (img' := simg) hl.simg_type hin)
  have hsib_unreach_t1 : ¬ ∃ lo hi d,
      InTree (t.update splitPage limg) sibling lo hi d := by
    rintro ⟨lo, hi, d, hin⟩
    exact hl.sibling_fresh ⟨lo, hi, d,
      InTree_of_update (t := t) (lid := splitPage) (img' := limg)
        hl.limg_type hin⟩
  have hfwd_m : ∀ {id lo hi d}, InTree t id lo hi d → InTree m id lo hi d := by
    intro id lo hi d hin
    exact InTree_update_of_unreachable hsib_unreach_t1
      (InTree_update_of (t := t) (lid := splitPage) (img' := limg)
        hl.split_type_old hin)
  have hsib_not_in : ∀ {lo hi d}, ¬ InTree m sibling lo hi d := by
    intro lo hi d hin
    exact hl.sibling_fresh ⟨lo, hi, d, hinv_m hin⟩
  have hlev_split : TreePage.level (m.imgOf splitPage) =
      TreePage.level (t.imgOf splitPage) := by rw [himg_split, hl.limg_level]
  have hlev_sib : TreePage.level (m.imgOf sibling) =
      TreePage.level (t.imgOf splitPage) := by
    rw [himg_sib, hl.simg_level, hl.limg_level]
  have hlev_other : ∀ j, j ≠ splitPage → j ≠ sibling →
      TreePage.level (m.imgOf j) = TreePage.level (t.imgOf j) := by
    intro j hj1 hj2; rw [himg_other j hj1 hj2]
  have hlev_root : TreePage.level (m.imgOf m.root) =
      TreePage.level (t.imgOf t.root) := by
    have hrm : m.root = t.root := by
      rw [show m = (t.update splitPage limg).update sibling simg from rfl,
        AbsTree.update_root, AbsTree.update_root]
    rw [hrm]
    by_cases h1 : t.root = splitPage
    · rw [h1, hlev_split]
    · by_cases h2 : t.root = sibling
      · exfalso
        exact hl.sibling_fresh ⟨none, none, 0, by rw [← h2]; exact InTree.root⟩
      · exact hlev_other t.root h1 h2
  have hparentM : InTree m parent plow phigh pdepth := hfwd_m hl.parent_in
  have hparentImgM : m.imgOf parent = t.imgOf parent := himg_other parent hps hpb
  refine
    { inv := ?_
      parent_in := hparentM
      parent_type := by rw [hparentImgM]; exact hl.parent_type
      parent_slot := by rw [hparentImgM]; exact hl.parent_slot
      parent_child := by rw [hparentImgM]; exact hl.parent_child
      sep_le := by intro j hj1 hj2; rw [hparentImgM]; exact hl.sep_le j hj1 hj2
      sep_gt := by
        intro j hj1 hj2
        rw [hparentImgM] at hj2 ⊢
        exact hl.sep_gt j hj1 hj2
      split_type := by rw [himg_split]; exact hl.limg_type
      split_high := by rw [himg_split]; exact hl.limg_high
      split_right := by rw [himg_split]; exact hl.limg_right
      split_keys := by
        intro k hk; rw [himg_split] at hk; exact hl.limg_keys k hk
      sib_type := by rw [himg_sib]; exact hl.simg_type
      sib_level := by rw [himg_sib, himg_split, hl.simg_level]
      sib_high := ?_
      sib_right := by rw [himg_sib]; exact hl.simg_right
      sib_keys := by
        intro k hk; rw [himg_sib] at hk; exact hl.simg_keys k hk
      sib_range := ?_
      sib_local := by rw [himg_sib]; exact hl.simg_local
      sib_unreach := by
        rintro ⟨lo, hi, d, hin⟩
        exact hsib_not_in hin
      sib_disjoint := ?_
      sib_link := ?_
      sib_end := ?_ }
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro id lo hi d hin
      by_cases h1 : id = splitPage
      · subst id
        rw [himg_split]
        exact hl.limg_local
      · by_cases h2 : id = sibling
        · subst id
          exact absurd hin (hsib_not_in)
        · rw [himg_other id h1 h2]
          exact h.local_inv id lo hi d (hinv_m hin)
    · intro id lo hi d hin hid
      by_cases h2 : id = sibling
      · subst id
        exact absurd hin (hsib_not_in)
      · rw [himg_other id hid h2]
        exact h.i2_high id lo hi d (hinv_m hin)
    · intro id lo hi d hin htype k hk
      by_cases h1 : id = splitPage
      · subst id
        rw [himg_split] at htype hk
        exact h.i2_range splitPage lo hi d (hinv_m hin) hl.split_type_old k
          (hl.limg_sub k hk)
      · by_cases h2 : id = sibling
        · subst id
          exact absurd hin (hsib_not_in)
        · rw [himg_other id h1 h2] at htype hk
          exact h.i2_range id lo hi d (hinv_m hin) htype k hk
    · intro id₁ lo₁ hi₁ d₁ id₂ lo₂ hi₂ d₂ h₁ h₂ ht₁ ht₂ hne k hk₁ hk₂
      by_cases hs1 : id₁ = sibling
      · subst id₁; exact absurd h₁ (hsib_not_in)
      · by_cases hs2 : id₂ = sibling
        · subst id₂; exact absurd h₂ (hsib_not_in)
        · by_cases hp1 : id₁ = splitPage
          · subst id₁
            rw [himg_split] at ht₁ hk₁
            by_cases hp2 : id₂ = splitPage
            · subst id₂
              rw [himg_split] at ht₂ hk₂
              exact absurd rfl hne
            · rw [himg_other id₂ hp2 hs2] at ht₂ hk₂
              exact h.i1_unique splitPage _ _ _ id₂ _ _ _
                hOldIn (hinv_m h₂) hl.split_type_old ht₂ hne
                k (hl.limg_sub k hk₁) hk₂
          · by_cases hp2 : id₂ = splitPage
            · subst id₂
              rw [himg_split] at ht₂ hk₂
              rw [himg_other id₁ hp1 hs1] at ht₁ hk₁
              exact h.i1_unique splitPage _ _ _ id₁ _ _ _
                hOldIn (hinv_m h₁) hl.split_type_old ht₁
                (fun e => hne e.symm) k (hl.limg_sub k hk₂) hk₁
            · rw [himg_other id₁ hp1 hs1] at ht₁ hk₁
              rw [himg_other id₂ hp2 hs2] at ht₂ hk₂
              exact h.i1_unique id₁ _ _ _ id₂ _ _ _
                (hinv_m h₁) (hinv_m h₂) ht₁ ht₂ hne k hk₁ hk₂
    · intro id lo hi d hin hid id₂ hlink hne₂
      by_cases hs : id = sibling
      · subst id; exact absurd hin (hsib_not_in)
      · have himg : m.imgOf id = t.imgOf id := himg_other id hid hs
        rw [himg] at hlink
        obtain ⟨hin₂, hlev₂⟩ :=
          h.i3_link id lo hi d (hinv_m hin) id₂ hlink hne₂
        have hs2 : id₂ ≠ sibling := by
          intro e; subst e; exact hl.sibling_fresh ⟨_, _, _, hin₂⟩
        refine ⟨hi, ?_, ?_⟩
        · rw [himg]
          exact hfwd_m hin₂
        by_cases hp2 : id₂ = splitPage
        · rw [hp2] at hlev₂ ⊢
          rw [hlev_split, himg]
          exact hlev₂
        · rw [hlev_other id₂ hp2 hs2, himg]
          exact hlev₂
    · intro id lo d hin hid
      by_cases hs : id = sibling
      · subst id; exact absurd hin (hsib_not_in)
      · have himg : m.imgOf id = t.imgOf id := himg_other id hid hs
        rw [himg]
        exact h.i3_end id lo d (hinv_m hin)
    · intro id lo hi d hin
      by_cases h1 : id = splitPage
      · subst id
        rw [hlev_split, hlev_root]
        exact h.i4_levels splitPage lo hi d (hinv_m hin)
      · by_cases h2 : id = sibling
        · subst id; exact absurd hin (hsib_not_in)
        · rw [hlev_other id h1 h2, hlev_root]
          exact h.i4_levels id lo hi d (hinv_m hin)
  · -- sib_high
    rw [hparentImgM]
    unfold childHigh
    by_cases hc : slot + 1 < TreePage.cellCount (t.imgOf parent)
    · rw [ite_eq_left hc]
      have hs := hl.simg_high
      have ho := h.i2_high splitPage _ _ _ hOldIn
      unfold childHigh at ho
      rw [ite_eq_left hc] at ho
      rw [himg_sib, hs]
      exact ho
    · rw [ite_eq_right hc]
      have hs := hl.simg_high
      have ho := h.i2_high splitPage _ _ _ hOldIn
      unfold childHigh at ho
      rw [ite_eq_right hc] at ho
      cases ph : phigh with
      | none =>
        rw [ph] at ho
        rw [himg_sib, hs]
        exact ho
      | some h =>
        rw [ph] at ho
        rw [himg_sib, hs]
        exact ho
  · -- sib_range
    intro k hk
    rw [himg_sib] at hk
    rw [hparentImgM]
    exact hl.simg_range k hk
  · -- sib_disjoint
    intro k hk j lo hi d hin htype hjs hjl hkj
    rw [himg_sib] at hk
    rw [himg_other j hjl hjs] at htype
    have hkjT : k ∈ leafKeys (t.imgOf j) := by
      rwa [himg_other j hjl hjs] at hkj
    exact h.i1_unique splitPage _ _ _ j _ _ _
      hOldIn (hinv_m hin) hl.split_type_old htype
      (fun e => hjl e.symm) k (hl.simg_sub k hk) hkjT
  · -- sib_link
    intro id₂ hlink hne₂
    rw [himg_sib] at hlink
    have hlinkOld : TreePage.rightLink (t.imgOf splitPage) = id₂ :=
      hl.old_right.trans (hl.simg_right.symm.trans hlink)
    obtain ⟨hin₂, hlev₂⟩ :=
      h.i3_link splitPage _ _ _ hOldIn id₂ hlinkOld hne₂
    have hs2 : id₂ ≠ sibling := by
      intro e; subst e; exact hl.sibling_fresh ⟨_, _, _, hin₂⟩
    have hhigh : TreePage.highKey simg = TreePage.highKey (t.imgOf splitPage) :=
      hl.simg_high
    refine ⟨childHigh (t.imgOf parent) slot phigh, ?_, ?_⟩
    · rw [himg_sib, hhigh]
      exact hfwd_m hin₂
    · rw [himg_sib]
      by_cases hp2 : id₂ = splitPage
      · rw [hp2, hlev_split, hl.simg_level, hl.limg_level]
      · rw [hlev_other id₂ hp2 hs2, hlev₂, hl.simg_level, hl.limg_level]
  · -- sib_end
    intro hch
    rw [hparentImgM] at hch
    rw [himg_sib]
    exact hl.simg_end hch


end JomoDB.Proofs

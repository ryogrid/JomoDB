import Proofs.TreeInv
import Proofs.TreeCorrect
import Proofs.PageCodec
import Proofs.KeyOrder

namespace JomoDB.Proofs

/-!
# Tree-wide invariant preservation over `AbsTree` (Stage 2 remainder, Cluster A)

Assembly of the page-level and chain-level facts of
`Proofs/TreeInv.lean` / `Proofs/TreeCorrect.lean` into whole-tree
preservation statements over `AbsTree` / `TreeInv`.

## Honesty notes (read first)

* `treeInv_leafChain_chainInv` as sketched in the checkpoint
  inventory is **FALSE** for `TreeInv` as defined in
  `Proofs/TreeInv.lean`, and no `LinOrder ByteArray` instance
  exists in this development yet (that is Cluster B's debt), so
  the sketched statement does not even elaborate.  The falsity is
  not an artefact of the missing order theory: `TreeInv.i2_range`
  constrains a leaf's keys only against its *routed* bounds, and
  the routed bounds follow separator keys wherever they lead.
  Nothing in `TreeInv` constrains an internal page's separator
  keys against the page's own routed range when the neighbouring
  subtree is keyless, so a separator can sit outside the range
  while every field of `TreeInv` still holds, and the DFS leaf
  flattening need not be sorted.  A concrete counterexample shape
  (all bounds routed, all fields checkable; documented and
  hand-checked against every `TreeInv` field, not
  machine-built): root `Q` internal level 2 with *internal*
  children `P` and `R` (both level 1); `P` with leaf children
  `d0 = {90}`, `d1 = {}` (empty) and separator `sep^P_1 = [95]`;
  `R` with leaf children `e0 = {5}`, `e1 = {}` (empty) and
  separator `sep^R_1 = [10]`; `Q`'s separator is `sep^Q_1 = [3]`.
  Then `d0`'s routed range is `[none, [95])` (contains 90),
  `d1`'s is `[[95], [3])` (empty, vacuous), `e0`'s is
  `[[3], [10])` (contains 5), and `e1`'s is `[[10], none)`
  (empty, vacuous) — every leaf at depth 2 with level 0, as
  `i4_levels` and `PageShape` require.  The cross-subtree right
  links are `0`; the only right link is `d0 → d1`, and `d1`
  derives at `(some [95], some [3], 2)`, as `i3_link` requires
  for that link.  The leaf chain is `[[90], [], [5], []]`,
  whose flattening `[90, 5]` is not pairwise sorted.  What *is* proved below about the leaf
  chain is in `treeInv_leafChain_def` (the chain is exactly the
  DFS leaves' sequences), `leafChain_leaf_sorted` (each leaf is
  internally sorted), and `keyLt_of_rightLink_step` (the
  consecutive-step order fact along a right link, over an
  explicitly agreed `LinOrder`).  The full chain statement
  was recorded as falsified over the Round 4 predicate, not
  silently weakened.  Resolution (Round 5): Ryo also decided
  (2026-11-30) to add the missing separator-range field
  `i2_sep_range` to `TreeInv`, and the full chain statement
  is now PROVED as `treeInv_leafChain_chainInv` in
  `Proofs/TreeChainInv.lean`, assembled from exactly the
  components above plus the new field.

* `TreeInv.i3_link` was originally stated in a **stronger
  form than the implementation's invariant**: it demanded
  the right-link target be derivable at `(some (highKey
  source), source's high, source's depth)`, i.e. the target
  had to inherit the source's routed *high* bound.  The
  checker (`Test/TreeChecker.lean`) verifies only that the
  right-link chain equals the DFS order and that each page's
  stored high key equals its successor's routed *low* bound.
  Round 4 falsified the strong clause by proof: after any
  split, the split page's routed high becomes the split key
  while its sibling's routed high is the split page's old
  bound, so the demanded derivation does not exist.  Ryo
  decided (2026-11-30) to redefine `i3_link` to the
  checker-faithful existential form — the target derivable
  at `(some (highKey source), high₂, depth)` for some
  `high₂`, at the same level — and Round 5 applied that
  redefinition in `Proofs/TreeInv.lean`.  `TreeInvWeak`
  below, Round 4's weakened copy, is now equal in strength
  to `TreeInv` (`treeInv_weak_iff`), and the Round 4
  falsification `treeInv_root_split_not_strong` is removed
  as obsolete: the falsity was a defect of the old clause,
  not of the implementation's trees.

* The split-posting assembly (item 5) is proved for step (i):
  the linking step of a two-way *leaf* split
  (`Tree.splitLeaf`'s shape) lands in the weakened invariant
  `TreeInvMid` defined below (`treeInv_split_link`).  It takes
  the page-image postconditions of the split (the two halves'
  `leafSeq`s, high keys, right links, `PageLocalInv`) as
  hypotheses: composing `Tree.buildLeafImage`'s loop into
  those postconditions is Cluster C's assembly, not this
  cluster's.  Step (ii) — posting the separator into the
  located parent — is proved at page level
  (`pageLocalInv_insertInternalCell`, with
  `cellInv_insertFinal_internal` and `pairwise_insert_middle`),
  and its tree-level assembly into `TreeInv` is now proved
  as `treeInv_split_post` in `Proofs/TreeSplitPost.lean`
  (Round 5), via the decomposition/forward pair for `InTree`
  under `insertInternalCell` at the parent
  (`inTree_post_decomp` / `inTree_post_fwd`: slot-shifted
  children keep their bounds; `src`'s high becomes the split
  key; the new slot derives `sib` at `(some splitKey, src's
  old high)`), using `TreeInvMid`'s Round 5 fields
  (`i2_sep_range`, `src_key_range`, `sib_link_end`).

* The root-split assembly (item 6) is proved for the case the
  implementation's `installRoot` is reached with a *leaf* root
  (`splitLevel = 0`): `treeInv_root_split` gives
  `TreeInv` of the installed tree (the new root's two
  children are the split leaf and its sibling, both leaves, so
  the new tree's `InTree` is enumerated directly by
  `inTree_rootSplit_decomp`).  The internal-root case (the
  split page's subtree re-bounds along its rightmost spine
  under the new root) is not assembled here.
-/

-- ------------------------------------------------------------------
-- Definitions: point update and the DFS leaf chain
-- ------------------------------------------------------------------

/-- Point update of one page image in the abstract tree. -/
def AbsTree.update (t : AbsTree) (id : PageId) (img : PageImage) :
    AbsTree :=
  { t with imgOf := fun p => if p = id then img else t.imgOf p }

theorem AbsTree.update_imgOf (t : AbsTree) (id : PageId)
    (img : PageImage) (p : PageId) :
    (t.update id img).imgOf p = if p = id then img else t.imgOf p :=
  rfl

theorem AbsTree.update_root (t : AbsTree) (id : PageId)
    (img : PageImage) : (t.update id img).root = t.root := rfl

theorem AbsTree.update_self (t : AbsTree) (id : PageId)
    (img : PageImage) : (t.update id img).imgOf id = img := by
  rw [AbsTree.update_imgOf, if_pos rfl]

theorem AbsTree.update_ne (t : AbsTree) (id : PageId)
    (img : PageImage) {p : PageId} (h : p ≠ id) :
    (t.update id img).imgOf p = t.imgOf p := by
  rw [AbsTree.update_imgOf, if_neg h]

/-- Fuelled DFS leaf list: the leaves reachable from `id`, in
DFS (child-slot) order.  The fuel bounds the descent; a leaf
page — or exhausted fuel — ends the descent at `id` itself.
Under `TreeInv`, the root's level is an adequate fuel for the
whole tree (every leaf sits at depth = root level, by
`TreeInv.i4_levels` and `PageShape`), which is the fuel
`AbsTree.leafChain` uses. -/
def AbsTree.dfsLeaves (t : AbsTree) : Nat → PageId → List PageId
  | 0, id => [id]
  | fuel + 1, id =>
    if TreePage.type (t.imgOf id) = PageType.leaf then [id]
    else (List.range (TreePage.cellCount (t.imgOf id))).flatMap
      (fun i => t.dfsLeaves fuel
        ((TreePage.internalCell (t.imgOf id) i).child))

theorem AbsTree.dfsLeaves_zero (t : AbsTree) (id : PageId) :
    t.dfsLeaves 0 id = [id] := rfl

theorem AbsTree.dfsLeaves_succ (t : AbsTree) (fuel : Nat)
    (id : PageId) :
    t.dfsLeaves (fuel + 1) id =
      if TreePage.type (t.imgOf id) = PageType.leaf then [id]
      else (List.range (TreePage.cellCount (t.imgOf id))).flatMap
        (fun i => t.dfsLeaves fuel
          ((TreePage.internalCell (t.imgOf id) i).child)) := rfl

/-- The leaf-level shadow of an abstract tree: the DFS leaf
list's cell sequences. -/
def AbsTree.leafChain (t : AbsTree) :
    List (List (ByteArray × ByteArray)) :=
  (t.dfsLeaves (TreePage.level (t.imgOf t.root)).toNat t.root).map
    (fun id => leafSeq (t.imgOf id))

-- ------------------------------------------------------------------
-- SubTree: reachability relativised to a subtree root
--
-- `InTree` is reachability from the tree root only.  The DFS
-- characterisation of `leafChain` needs reachability from an
-- arbitrary node; `SubTree t u lu hu du x lx hx dx` is the
-- child-step closure starting at `u` (with `u`'s own routed
-- bounds/depth as the base).  It composes with `InTree`
-- (`subTree_inTree`) and every `InTree` derivation is a
-- `SubTree` derivation from the root (`inTree_subTree`).
-- ------------------------------------------------------------------

inductive SubTree (t : AbsTree) (u : PageId) :
    Option ByteArray → Option ByteArray → Nat →
    PageId → Option ByteArray → Option ByteArray → Nat → Prop where
  | refl {low high d} : SubTree t u low high d u low high d
  | step {low high d p lp hp dp i}
      (h : SubTree t u low high d p lp hp dp)
      (htype : TreePage.type (t.imgOf p) = PageType.internal)
      (hi : i < TreePage.cellCount (t.imgOf p)) :
      SubTree t u low high d
        ((TreePage.internalCell (t.imgOf p) i).child)
        (if i = 0 then lp
         else some (TreePage.internalCell (t.imgOf p) i).key)
        (if i + 1 < TreePage.cellCount (t.imgOf p) then
           some (TreePage.internalCell (t.imgOf p) (i + 1)).key
         else hp)
        (dp + 1)

theorem subTree_inTree {t : AbsTree} {u lo hi du x lx hx dx}
    (hroot : InTree t u lo hi du)
    (h : SubTree t u lo hi du x lx hx dx) : InTree t x lx hx dx := by
  induction h with
  | refl => exact hroot
  | step _ htype hi ih => exact InTree.child ih htype hi

theorem inTree_subTree {t : AbsTree} {x lx hx dx}
    (h : InTree t x lx hx dx) :
    SubTree t t.root none none 0 x lx hx dx := by
  induction h with
  | root => exact SubTree.refl
  | child _ htype hi ih => exact SubTree.step ih htype hi

-- ------------------------------------------------------------------
-- InTree transport under a leaf-page update
--
-- Updating the image of a page that is a *leaf* in both the old
-- and the new tree does not change reachability at all: a leaf
-- has no `InTree` children in either tree, and every other
-- page's image — hence every other child step — is unchanged.
-- This is the workhorse for the erase / no-split-insert
-- assemblies and for the split linking step.
-- ------------------------------------------------------------------

theorem inTree_update_leaf {t : AbsTree} {id : PageId}
    {img : PageImage}
    (htype : TreePage.type (t.imgOf id) = PageType.leaf)
    (htype' : TreePage.type img = PageType.leaf) :
    ∀ {x low high d},
      InTree (t.update id img) x low high d ↔ InTree t x low high d := by
  intro x low high d
  constructor
  · intro h
    induction h with
    | root =>
      rw [AbsTree.update_root] at *
      exact InTree.root
    | @child p lp hp dp i hp' htypep hip ih =>
      by_cases hpid : p = id
      · subst hpid
        rw [AbsTree.update_self] at htypep
        rw [htype'] at htypep
        cases htypep
      · have himg : (t.update id img).imgOf p = t.imgOf p :=
          AbsTree.update_ne t id img hpid
        have htypep' : TreePage.type (t.imgOf p) =
            PageType.internal := by rw [← himg]; exact htypep
        have hip' : i < TreePage.cellCount (t.imgOf p) := by
          rw [← himg]; exact hip
        rw [himg] at ⊢
        exact InTree.child ih htypep' hip'
  · intro h
    induction h with
    | root => exact InTree.root
    | @child p lp hp dp i hp' htypep hip ih =>
      by_cases hpid : p = id
      · subst hpid
        rw [htype] at htypep
        cases htypep
      · have himg : (t.update id img).imgOf p = t.imgOf p :=
          AbsTree.update_ne t id img hpid
        have htypep' : TreePage.type ((t.update id img).imgOf p) =
            PageType.internal := by rw [himg]; exact htypep
        have hip' : i < TreePage.cellCount ((t.update id img).imgOf p) := by
          rw [himg]; exact hip
        rw [← himg] at ⊢
        exact InTree.child ih htypep' hip'

-- ------------------------------------------------------------------
-- Header preservation under `eraseCell` (the `eraseFinal` form)
--
-- `eraseFinal` writes only the cell-count field (offset 4) and
-- slot entries at or above `slotsBegin`; every other header byte
-- — level, right link, high-key length and the high-key bytes —
-- is preserved.  (PageCodec proves the content-region analogue,
-- `getElem!_eraseFinal_content`.)
-- ------------------------------------------------------------------

theorem getElem!_eraseFinal_header (img : PageImage) (pos : Nat)
    (j : Nat) (hj1 : j < TreePage.slotsBegin img)
    (hj2 : j < 4 ∨ 6 ≤ j) :
    (eraseFinal img pos)[j]! = img[j]! := by
  have ecc : offCellCount = 4 := rfl
  unfold eraseFinal
  rw [getElem!_storeU16_ne _ _ _ _ (by omega) (by omega)]
  exact getElem!_eraseShift_out _ _ _ _ _ (Or.inl (by omega))

theorem level_eraseFinal (img : PageImage) (pos : Nat) :
    TreePage.level (eraseFinal img pos) = TreePage.level img := by
  have hge := TreePage.slotsBegin_ge img
  have e64 : headerSize = 64 := rfl
  have e1 : offLevel = 2 := rfl
  unfold TreePage.level
  apply loadU16_congr
  intro j hj1 hj2
  exact getElem!_eraseFinal_header img pos j (by omega) (by omega)

theorem rightLink_eraseFinal (img : PageImage) (pos : Nat) :
    TreePage.rightLink (eraseFinal img pos) =
      TreePage.rightLink img := by
  have hge := TreePage.slotsBegin_ge img
  have e64 : headerSize = 64 := rfl
  have e1 : offRightLink = 16 := rfl
  unfold TreePage.rightLink
  apply loadU64_congr
  intro j hj1 hj2
  exact getElem!_eraseFinal_header img pos j (by omega) (by omega)

theorem highKeyLength_eraseFinal (img : PageImage) (pos : Nat) :
    TreePage.highKeyLength (eraseFinal img pos) =
      TreePage.highKeyLength img := by
  have hge := TreePage.slotsBegin_ge img
  have e64 : headerSize = 64 := rfl
  have e1 : offHighKeyLen = 24 := rfl
  unfold TreePage.highKeyLength
  apply congrArg UInt16.toNat
  apply loadU16_congr
  intro j hj1 hj2
  exact getElem!_eraseFinal_header img pos j (by omega) (by omega)

theorem highKey_eraseFinal (img : PageImage) (pos : Nat)
    (hinv : TreePage.CellInv img) :
    TreePage.highKey (eraseFinal img pos) = TreePage.highKey img := by
  unfold TreePage.highKey
  rw [highKeyLength_eraseFinal]
  have hsb2 : headerSize + TreePage.highKeyLength img ≤ pageSize := by
    have h1 := hinv.slots_le
    have h2 := hinv.content_le
    unfold TreePage.slotsBegin at h1
    omega
  have hb1 : headerSize + TreePage.highKeyLength img ≤
      (eraseFinal img pos).size := by
    rw [size_eraseFinal img pos hinv]
    omega
  have hb2 : headerSize + TreePage.highKeyLength img ≤ img.size := by
    rw [hinv.size_eq]
    omega
  apply extract_eq_of_getElem! hb1 hb2
  intro i hi1 hi2
  have e1 : headerSize = 64 := rfl
  have hsbEq : TreePage.slotsBegin img =
      headerSize + TreePage.highKeyLength img := rfl
  exact getElem!_eraseFinal_header img pos _ (by omega) (by omega)

theorem contentStart_eraseFinal (img : PageImage) (pos : Nat) :
    TreePage.contentStart (eraseFinal img pos) =
      TreePage.contentStart img := by
  have e1 : offCellCount = 4 := rfl
  have e2 : offContentStart = 6 := rfl
  unfold eraseFinal TreePage.contentStart
  rw [loadU16_storeU16_ne _ _ _ _ (by omega)]
  exact TreePage.contentStart_eraseShift (TreePage.cellCount img)
    (TreePage.cellCount img - pos) img pos

theorem slotsBegin_eraseFinal (img : PageImage) (pos : Nat) :
    TreePage.slotsBegin (eraseFinal img pos) =
      TreePage.slotsBegin img := by
  unfold TreePage.slotsBegin
  rw [highKeyLength_eraseFinal]

/-- `CellInv` is preserved by `eraseFinal`: the slot array only
shrinks, the content start is unchanged, and each surviving
cell keeps its old slot offset and cell bytes (the cell at
position `t` of the result is the old cell `t` below `pos` and
the old cell `t + 1` at or above `pos`). -/
theorem cellInv_eraseFinal (img : PageImage) (pos : Nat)
    (hinv : TreePage.CellInv img) (hpos : pos < TreePage.cellCount img) :
    TreePage.CellInv (eraseFinal img pos) where
  size_eq := size_eraseFinal img pos hinv
  slots_le := by
    rw [slotsBegin_eraseFinal, cellCount_eraseFinal img pos hinv,
      contentStart_eraseFinal]
    have h1 := hinv.slots_le
    simp only [slotSize_mul] at h1 ⊢
    omega
  content_le := by
    rw [contentStart_eraseFinal]
    exact hinv.content_le
  cells_in := by
    intro t ht
    rw [cellCount_eraseFinal img pos hinv] at ht
    have hple : pos ≤ TreePage.cellCount img := by omega
    have hslot := slotOffset_eraseFinal img pos hinv hple t
    by_cases hc : pos ≤ t ∧ t + 1 < TreePage.cellCount img
    · rw [if_pos hc] at hslot
      obtain ⟨hlo, hhi⟩ := hinv.cells_in (t + 1) hc.2
      have hsz : TreePage.cellSizeAt (eraseFinal img pos)
            (TreePage.slotOffset img (t + 1)) =
          TreePage.cellSizeAt img (TreePage.slotOffset img (t + 1)) :=
        TreePage.cellSizeAt_eq_of_bytes
          (type_eraseFinal img pos hinv)
          (loadU16_eraseFinal img pos hinv _ hlo)
          (loadU16_eraseFinal img pos hinv _
            (Nat.le_trans hlo (Nat.le_add_right _ _)))
      refine ⟨?_, ?_⟩
      · rw [contentStart_eraseFinal, hslot]
        exact hlo
      · rw [hslot, hsz]
        exact hhi
    · have hlt : t < TreePage.cellCount img := by omega
      have hpos' : t < pos := by omega
      rw [if_neg hc] at hslot
      obtain ⟨hlo, hhi⟩ := hinv.cells_in t hlt
      have hsz : TreePage.cellSizeAt (eraseFinal img pos)
            (TreePage.slotOffset img t) =
          TreePage.cellSizeAt img (TreePage.slotOffset img t) :=
        TreePage.cellSizeAt_eq_of_bytes
          (type_eraseFinal img pos hinv)
          (loadU16_eraseFinal img pos hinv _ hlo)
          (loadU16_eraseFinal img pos hinv _
            (Nat.le_trans hlo (Nat.le_add_right _ _)))
      refine ⟨?_, ?_⟩
      · rw [contentStart_eraseFinal, hslot]
        exact hlo
      · rw [hslot, hsz]
        exact hhi

/- The full page-local invariant is preserved by `eraseCell`:
format invariant by `cellInv_eraseFinal`, shape by type/level
preservation, leaf sortedness by `leafSorted_eraseCell`. -/
set_option maxHeartbeats 1000000 in
theorem pageLocalInv_eraseCell (img : PageImage) (pos : Nat)
    (hpos : pos < TreePage.cellCount img)
    (htype : TreePage.type img = PageType.leaf)
    (h : PageLocalInv img) : PageLocalInv (TreePage.eraseCell img pos) := by
  obtain ⟨hinv, hshape, hleaf, hint⟩ := h
  obtain ⟨heq, -⟩ := eraseCell_roundtrip img pos hinv hpos
  rw [heq]
  refine ⟨cellInv_eraseFinal img pos hinv hpos, ?_, ?_, ?_⟩
  · constructor
    · intro ht
      rw [level_eraseFinal]
      exact hshape.1 (by
        rwa [type_eraseFinal img pos hinv] at ht)
    · intro ht
      rw [level_eraseFinal]
      exact hshape.2 (by
        rwa [type_eraseFinal img pos hinv] at ht)
  · intro ht
    rw [type_eraseFinal img pos hinv] at ht
    have hseq : leafSeq (eraseFinal img pos) =
        (leafSeq img).take pos ++ (leafSeq img).drop (pos + 1) := by
      have h2 : eraseFinal img pos = TreePage.eraseCell img pos :=
        heq.symm
      rw [h2]
      exact (leafSeq_eraseCell img pos hinv hpos).1
    show (leafKeys (eraseFinal img pos)).Pairwise KeyLt
    have hkeys : leafKeys (eraseFinal img pos) =
        (leafKeys img).take pos ++ (leafKeys img).drop (pos + 1) := by
      unfold leafKeys
      rw [hseq]
      simp [List.map_take, List.map_drop, List.map_append]
    rw [hkeys]
    exact pairwise_eraseAt (hleaf ht)
  · intro ht
    rw [type_eraseFinal img pos hinv] at ht
    rw [htype] at ht
    cases ht

-- ------------------------------------------------------------------
-- Item 3: located erase preserves `TreeInv`
-- ------------------------------------------------------------------

/-- The keys of an erased leaf page are a subset of the old
page's keys (the cell sequence is a take/drop of the old one). -/
theorem leafKeys_eraseCell_subset (img : PageImage) (pos : Nat)
    (hinv : TreePage.CellInv img) (hpos : pos < TreePage.cellCount img) :
    ∀ k ∈ leafKeys (TreePage.eraseCell img pos), k ∈ leafKeys img := by
  obtain ⟨hseq, -⟩ := leafSeq_eraseCell img pos hinv hpos
  intro k hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  rw [hseq] at he
  cases List.mem_append.mp he with
  | inl he =>
    exact List.mem_map_of_mem (List.mem_of_mem_take he)
  | inr he =>
    exact List.mem_map_of_mem (List.mem_of_mem_drop he)

theorem update_eraseCell_highKey (t : AbsTree) (id : PageId)
    (pos : Nat) (hinv : TreePage.CellInv (t.imgOf id)) (p : PageId) :
    TreePage.highKey
        ((t.update id (TreePage.eraseCell (t.imgOf id) pos)).imgOf p) =
      TreePage.highKey (t.imgOf p) := by
  by_cases hp : p = id
  · subst hp
    rw [AbsTree.update_self]
    have h1 := highKey_eraseFinal (t.imgOf p) pos hinv
    rwa [← eraseCell_eq] at h1
  · rw [AbsTree.update_ne _ _ _ hp]

theorem update_eraseCell_rightLink (t : AbsTree) (id : PageId)
    (pos : Nat) (p : PageId) :
    TreePage.rightLink
        ((t.update id (TreePage.eraseCell (t.imgOf id) pos)).imgOf p) =
      TreePage.rightLink (t.imgOf p) := by
  by_cases hp : p = id
  · subst hp
    rw [AbsTree.update_self]
    have h1 := rightLink_eraseFinal (t.imgOf p) pos
    rwa [← eraseCell_eq] at h1
  · rw [AbsTree.update_ne _ _ _ hp]

theorem update_eraseCell_level (t : AbsTree) (id : PageId)
    (pos : Nat) (p : PageId) :
    TreePage.level
        ((t.update id (TreePage.eraseCell (t.imgOf id) pos)).imgOf p) =
      TreePage.level (t.imgOf p) := by
  by_cases hp : p = id
  · subst hp
    rw [AbsTree.update_self]
    have h1 := level_eraseFinal (t.imgOf p) pos
    rwa [← eraseCell_eq] at h1
  · rw [AbsTree.update_ne _ _ _ hp]

theorem update_eraseCell_type (t : AbsTree) (id : PageId)
    (pos : Nat) (hinv : TreePage.CellInv (t.imgOf id)) (p : PageId) :
    TreePage.type
        ((t.update id (TreePage.eraseCell (t.imgOf id) pos)).imgOf p) =
      TreePage.type (t.imgOf p) := by
  by_cases hp : p = id
  · subst hp
    rw [AbsTree.update_self]
    have h1 := type_eraseFinal (t.imgOf p) pos hinv
    rwa [← eraseCell_eq] at h1
  · rw [AbsTree.update_ne _ _ _ hp]

/-- **Located erase preserves `TreeInv`.**  The erased page is
the located leaf `id` (reachable with routed bounds
`low`/`high` at `depth`), and `pos` is the erased cell's slot —
exactly the hypotheses under which `Tree.erase`'s page update
runs.  No other side condition is needed: deletion preserves
sortedness unconditionally, the header fields the invariant
reads (high key, right link, level, type) are untouched by
`eraseCell`, reachability is unchanged because a leaf has no
children in either tree, and the erased page's key set only
shrinks (I6: the underfull page stays). -/
theorem treeInv_absErase (t : AbsTree) (h : TreeInv t)
    (id : PageId) (low high : Option ByteArray) (depth : Nat)
    (hleaf : InTree t id low high depth)
    (htype : TreePage.type (t.imgOf id) = PageType.leaf)
    (pos : Nat) (hpos : pos < TreePage.cellCount (t.imgOf id)) :
    TreeInv (t.update id (TreePage.eraseCell (t.imgOf id) pos)) := by
  have hloc := h.local_inv id low high depth hleaf
  have hinv : TreePage.CellInv (t.imgOf id) := hloc.1
  have htype' : TreePage.type (TreePage.eraseCell (t.imgOf id) pos) =
      PageType.leaf := by
    have h1 := type_eraseFinal (t.imgOf id) pos hinv
    rw [← eraseCell_eq] at h1
    rw [h1]
    exact htype
  have htr : ∀ {x low high d},
      InTree (t.update id (TreePage.eraseCell (t.imgOf id) pos)) x low high d ↔
        InTree t x low high d :=
    inTree_update_leaf htype htype'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p lp hp dp hp'
    by_cases hpid : p = id
    · subst hpid
      rw [AbsTree.update_self]
      exact pageLocalInv_eraseCell _ _ hpos htype hloc
    · rw [AbsTree.update_ne _ _ _ hpid]
      exact h.local_inv _ _ _ _ (htr.mp hp')
  · intro p lp hp dp hp'
    have hold := h.i2_high p lp hp dp (htr.mp hp')
    by_cases hpid : p = id
    · subst hpid
      rw [AbsTree.update_self]
      have h1 := highKey_eraseFinal (t.imgOf p) pos hinv
      rw [← eraseCell_eq] at h1
      rw [h1]
      exact hold
    · rw [AbsTree.update_ne _ _ _ hpid]
      exact hold
  · intro p lp hp dp hp' htp k hk
    have hpT := htr.mp hp'
    by_cases hpid : p = id
    · subst hpid
      rw [AbsTree.update_self] at hk
      exact h.i2_range _ _ _ _ hpT htype k
        (leafKeys_eraseCell_subset _ _ hinv hpos k hk)

    · rw [AbsTree.update_ne _ _ _ hpid] at htp hk
      exact h.i2_range _ _ _ _ hpT htp k hk
  · intro p lp hp dp hp' htp i hi1 hi2
    have hpT := htr.mp hp'
    have htT : TreePage.type (t.imgOf p) = PageType.internal := by
      rw [← update_eraseCell_type t id pos hinv p]
      exact htp
    have hne : p ≠ id := by
      intro he
      subst he
      rw [htype] at htT
      cases htT
    have eimg : (t.update id (TreePage.eraseCell (t.imgOf id) pos)).imgOf
        p = t.imgOf p := AbsTree.update_ne _ _ _ hne
    rw [eimg] at hi2
    rw [eimg]
    exact h.i2_sep_range p lp hp dp hpT htT i hi1 hi2
  · intro p₁ l₁ h₁ d₁ p₂ l₂ h₂ d₂ hp₁ hp₂ ht₁ ht₂ hne k hk hk₂
    have hp₁T := htr.mp hp₁
    have hp₂T := htr.mp hp₂
    have ht₁' : TreePage.type (t.imgOf p₁) = PageType.leaf := by
      rw [← update_eraseCell_type t id pos hinv p₁]
      exact ht₁
    have ht₂' : TreePage.type (t.imgOf p₂) = PageType.leaf := by
      rw [← update_eraseCell_type t id pos hinv p₂]
      exact ht₂
    have hk' : k ∈ leafKeys (t.imgOf p₁) := by
      by_cases hpid : p₁ = id
      · subst hpid
        rw [AbsTree.update_self] at hk
        exact leafKeys_eraseCell_subset _ _ hinv hpos k hk
      · rwa [AbsTree.update_ne _ _ _ hpid] at hk
    have hnot := h.i1_unique _ _ _ _ _ _ _ _ hp₁T hp₂T ht₁' ht₂' hne k hk'
    exact hnot (by
      by_cases hpid : p₂ = id
      · subst hpid
        rw [AbsTree.update_self] at hk₂
        exact leafKeys_eraseCell_subset _ _ hinv hpos k hk₂
      · rwa [AbsTree.update_ne _ _ _ hpid] at hk₂)
  · intro p lp hp dp hp' q hq hq0
    have hpT := htr.mp hp'
    rw [update_eraseCell_rightLink t id pos p] at hq
    obtain ⟨h₂, hder, hlev⟩ := h.i3_link p lp hp dp hpT q hq hq0
    refine ⟨h₂, ?_, ?_⟩
    · rw [update_eraseCell_highKey t id pos hinv p]
      exact htr.mpr hder
    · rw [update_eraseCell_level t id pos q,
        update_eraseCell_level t id pos p]
      exact hlev
  · intro p lp dp hp'
    have hpT := htr.mp hp'
    rw [update_eraseCell_rightLink t id pos p]
    exact h.i3_end p lp dp hpT
  · intro p lp hp dp hp'
    have hpT := htr.mp hp'
    have hold := h.i4_levels p lp hp dp hpT
    have e1 := update_eraseCell_level t id pos p
    have e2 : TreePage.level
        ((t.update id (TreePage.eraseCell (t.imgOf id) pos)).imgOf
          (t.update id (TreePage.eraseCell (t.imgOf id) pos)).root) =
        TreePage.level (t.imgOf t.root) := by
      have hr : (t.update id (TreePage.eraseCell (t.imgOf id) pos)).root =
          t.root := rfl
      rw [hr]
      exact update_eraseCell_level t id pos t.root
    rw [e1, e2]
    exact hold

-- ------------------------------------------------------------------
-- Item 4: located no-split insert preserves `TreeInv`
-- ------------------------------------------------------------------

theorem slotsBegin_insertFinal' (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img) :
    TreePage.slotsBegin (insertFinal img pos content) =
      TreePage.slotsBegin img := by
  unfold TreePage.slotsBegin
  rw [highKeyLength_insertFinal img pos content hinv hpos hfree]

/-- The cell size of the newly inserted leaf cell, at its slot
offset in the `insertFinal` image, at an arbitrary insertion
position: exactly the content size.  (The computation inside
`insertLeafCell_roundtrip`, restated for reuse; the append-only
form is `cellSizeAt_insertFinal_new` in TreeCorrectSplit.) -/
theorem cellSizeAt_insertFinal_new' (img : PageImage) (pos : Nat)
    (key value : ByteArray)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.leaf)
    (hpos : pos ≤ TreePage.cellCount img)
    (hk : key.size < 65536) (hv : value.size < 65536)
    (hfree : (leafContent key value).size + slotSize ≤
      TreePage.freeSpace img) :
    TreePage.cellSizeAt (insertFinal img pos (leafContent key value))
        (TreePage.contentStart img - (leafContent key value).size) =
      (leafContent key value).size := by
  obtain ⟨hl0, hl2⟩ := loadU16_insertFinal_ns img pos
    (leafContent key value) hinv hpos hfree (by
      have hlo : leafCellOverhead = 4 := rfl
      rw [size_leafContent]; omega)
  rw [loadU16_leafContent_zero] at hl0
  rw [loadU16_leafContent_two] at hl2
  rw [TreePage.cellSizeAt_leaf _ _
    (by rw [type_insertFinal img pos _ hinv hfree]; exact htype),
    hl0, hl2, toNat_toUInt16_of_lt hk, toNat_toUInt16_of_lt hv,
    size_leafContent]

/- `CellInv` is preserved by an `insertFinal` leaf insertion
at an arbitrary position (the no-compaction branch): the new
cell sits at the new content start with exactly its content
size; every old cell keeps its size, with slot offsets
unshifted below `pos` and shifted by one at or above it. -/
set_option maxHeartbeats 1000000 in
theorem cellInv_insertFinal (img : PageImage) (pos : Nat)
    (key value : ByteArray)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.leaf)
    (hpos : pos ≤ TreePage.cellCount img)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : key.size < 65536) (hv : value.size < 65536)
    (hfree : (leafContent key value).size + slotSize ≤
      TreePage.freeSpace img) :
    TreePage.CellInv (insertFinal img pos (leafContent key value)) := by
  have hfree' : (leafContent key value).size + 2 ≤
      TreePage.contentStart img - (TreePage.slotsBegin img +
        2 * TreePage.cellCount img) := hfree
  have hcc := cellCount_insertFinal img pos (leafContent key value)
    hinv hfree hcount
  have hcs := contentStart_insertFinal img pos (leafContent key value)
    hinv
  refine ⟨size_insertFinal img _ _ hinv, ?_, ?_, ?_⟩
  · rw [slotsBegin_insertFinal' img _ _ hinv hpos hfree, hcc, hcs]
    have h1 : TreePage.slotsBegin img + 2 * TreePage.cellCount img ≤
        TreePage.contentStart img := hinv.slots_le
    simp only [slotSize_mul]
    omega
  · rw [hcs]
    have h2 := hinv.content_le
    omega
  · intro t ht
    rw [hcc] at ht
    have ht' : t ≤ TreePage.cellCount img := by omega
    have hslot := slotOffset_insertFinal img pos (leafContent key value)
      hinv hpos hfree t ht'
    by_cases htp : t = pos
    · rw [htp, if_pos rfl] at hslot
      refine ⟨?_, ?_⟩
      · rw [htp, hcs, hslot]
        exact Nat.le_refl _
      · rw [htp, hslot, cellSizeAt_insertFinal_new' img pos key value
          hinv htype hpos hk hv hfree]
        have h2 := hinv.content_le
        omega
    · by_cases hshift : pos < t ∧ t ≤ TreePage.cellCount img
      · rw [if_neg htp, if_pos hshift] at hslot
        have ht1 : t - 1 < TreePage.cellCount img := by omega
        obtain ⟨hlo, hhi⟩ := hinv.cells_in (t - 1) ht1
        have hsz : TreePage.cellSizeAt (insertFinal img pos
              (leafContent key value)) (TreePage.slotOffset img (t - 1)) =
            TreePage.cellSizeAt img (TreePage.slotOffset img (t - 1)) :=
          TreePage.cellSizeAt_eq_of_bytes
            (type_insertFinal img pos _ hinv hfree)
            (loadU16_insertFinal img pos _ hinv hpos hfree _ hlo)
            (loadU16_insertFinal img pos _ hinv hpos hfree _
              (Nat.le_trans hlo (Nat.le_add_right _ _)))
        refine ⟨?_, ?_⟩
        · rw [hcs, hslot]
          have hle : TreePage.contentStart img -
              (leafContent key value).size ≤ TreePage.contentStart img :=
            Nat.sub_le _ _
          exact Nat.le_trans hle hlo
        · rw [hslot, hsz]
          exact hhi
      · rw [if_neg htp, if_neg hshift] at hslot
        have htlt : t < TreePage.cellCount img := by omega
        obtain ⟨hlo, hhi⟩ := hinv.cells_in t htlt
        have hsz : TreePage.cellSizeAt (insertFinal img pos
              (leafContent key value)) (TreePage.slotOffset img t) =
            TreePage.cellSizeAt img (TreePage.slotOffset img t) :=
          TreePage.cellSizeAt_eq_of_bytes
            (type_insertFinal img pos _ hinv hfree)
            (loadU16_insertFinal img pos _ hinv hpos hfree _ hlo)
            (loadU16_insertFinal img pos _ hinv hpos hfree _
              (Nat.le_trans hlo (Nat.le_add_right _ _)))
        refine ⟨?_, ?_⟩
        · rw [hcs, hslot]
          have hle : TreePage.contentStart img -
              (leafContent key value).size ≤ TreePage.contentStart img :=
            Nat.sub_le _ _
          exact Nat.le_trans hle hlo
        · rw [hslot, hsz]
          exact hhi

/- The full page-local invariant is preserved by a successful
no-compaction `insertLeafCell` at the sorted position: format
invariant by `cellInv_insertFinal`, shape by type/level
preservation, leaf sortedness by `leafSorted_insertLeafCell`
(the neighbour conditions are its hypotheses). -/
set_option maxHeartbeats 1000000 in
theorem pageLocalInv_insertLeafCell (img : PageImage) (pos : Nat)
    (key value : ByteArray)
    (h : PageLocalInv img)
    (htype : TreePage.type img = PageType.leaf)
    (hpos : pos ≤ TreePage.cellCount img)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : key.size < 65536) (hv : value.size < 65536)
    (hfree : (leafContent key value).size + slotSize ≤
      TreePage.freeSpace img)
    (h1 : ∀ y ∈ (leafKeys img).take pos, KeyLt y key)
    (h2 : ∀ y ∈ (leafKeys img).drop pos, KeyLt key y)
    (img' : PageImage)
    (himg' : TreePage.insertLeafCell img pos key value = some img') :
    PageLocalInv img' := by
  obtain ⟨hinv, hshape, hleaf, hint⟩ := h
  have hfin : img' = insertFinal img pos (leafContent key value) := by
    have hr := (insertLeafCell_roundtrip img pos key value hinv htype
      hpos hcount hk hv hfree).1
    rw [hr] at himg'
    exact (Option.some.inj himg').symm
  have htype' : TreePage.type img' = PageType.leaf :=
    (congrArg TreePage.type hfin).trans
      ((type_insertFinal img pos _ hinv hfree).trans htype)
  have hlevel' : TreePage.level img' = TreePage.level img :=
    (congrArg TreePage.level hfin).trans
      (level_insertFinal img pos _ hinv hpos hfree)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg TreePage.CellInv hfin).mpr
      (cellInv_insertFinal img pos key value hinv htype hpos hcount
        hk hv hfree)
  · constructor
    · intro _
      rw [hlevel']
      exact hshape.1 htype
    · intro ht
      rw [htype'] at ht
      cases ht
  · intro _
    exact leafSorted_insertLeafCell img pos key value hinv htype hpos
      hcount hk hv hfree (hleaf htype) h1 h2 img' himg'
  · intro ht
    rw [htype'] at ht
    cases ht

/- Membership in the key sequence after a successful
no-compaction `insertLeafCell`: the key is either the inserted
key or an old key of the page. -/
set_option maxHeartbeats 1000000 in
theorem leafKeys_insertLeafCell_cases (img : PageImage) (pos : Nat)
    (key value : ByteArray)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.leaf)
    (hpos : pos ≤ TreePage.cellCount img)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : key.size < 65536) (hv : value.size < 65536)
    (hfree : (leafContent key value).size + slotSize ≤
      TreePage.freeSpace img)
    (img' : PageImage)
    (himg' : TreePage.insertLeafCell img pos key value = some img') :
    ∀ k ∈ leafKeys img', k = key ∨ k ∈ leafKeys img := by
  obtain ⟨hseq, -⟩ := leafSeq_insertLeafCell img pos key value hinv
    htype hpos hcount hk hv hfree img' himg'
  have hkeys : leafKeys img' = (leafKeys img).take pos ++ key ::
      (leafKeys img).drop pos := by
    unfold leafKeys
    rw [hseq]
    simp [List.map_take, List.map_drop, List.map_append, List.map_cons]
  intro k hk
  rw [hkeys] at hk
  cases List.mem_append.mp hk with
  | inl hk => exact Or.inr (List.mem_of_mem_take hk)
  | inr hk =>
    cases List.mem_cons.mp hk with
    | inl hk => exact Or.inl hk
    | inr hk => exact Or.inr (List.mem_of_mem_drop hk)

/- **Located no-split insert preserves `TreeInv`.**  The
insertion is `Tree.put`'s non-split case: the located leaf
`id`, a successful no-compaction `insertLeafCell` at the
sorted position `pos` (the neighbour conditions `h1`/`h2` are
exactly what `Tree.leafLowerBound`'s result satisfies), the
new key in the leaf's routed range for *every* derivation of
the leaf (routed bounds are derivation-dependent in the
abstract predicate, so the range condition is quantified the
same way `TreeInv` is), and the key absent from every
reachable leaf (what the search establishes before choosing
the insert branch).  Reachability is unchanged (a leaf has no
children in either tree); the header fields the invariant
reads are preserved by `insertFinal`. -/
set_option maxHeartbeats 1000000 in
theorem treeInv_absInsert_noSplit (t : AbsTree) (h : TreeInv t)
    (id : PageId) (low high : Option ByteArray) (depth : Nat)
    (hleaf : InTree t id low high depth)
    (htype : TreePage.type (t.imgOf id) = PageType.leaf)
    (pos : Nat) (key value : ByteArray)
    (hpos : pos ≤ TreePage.cellCount (t.imgOf id))
    (hcount : TreePage.cellCount (t.imgOf id) + 1 < 65536)
    (hksz : key.size < 65536) (hvsz : value.size < 65536)
    (hfree : (leafContent key value).size + slotSize ≤
      TreePage.freeSpace (t.imgOf id))
    (h1 : ∀ y ∈ (leafKeys (t.imgOf id)).take pos, KeyLt y key)
    (h2 : ∀ y ∈ (leafKeys (t.imgOf id)).drop pos, KeyLt key y)
    (hrange : ∀ l hh d, InTree t id l hh d → InRange key l hh)
    (habsent : ∀ p₂ l₂ h₂ d₂, InTree t p₂ l₂ h₂ d₂ →
      TreePage.type (t.imgOf p₂) = PageType.leaf →
      key ∉ leafKeys (t.imgOf p₂))
    (img' : PageImage)
    (himg' : TreePage.insertLeafCell (t.imgOf id) pos key value =
      some img') :
    TreeInv (t.update id img') := by
  have hloc := h.local_inv id low high depth hleaf
  have hinv : TreePage.CellInv (t.imgOf id) := hloc.1
  have hfin : img' = insertFinal (t.imgOf id) pos
      (leafContent key value) := by
    have hr := (insertLeafCell_roundtrip (t.imgOf id) pos key value
      hinv htype hpos hcount hksz hvsz hfree).1
    rw [hr] at himg'
    exact (Option.some.inj himg').symm
  have htype' : TreePage.type img' = PageType.leaf := by
    rw [hfin, type_insertFinal _ _ _ hinv hfree]
    exact htype
  have htr : ∀ {x low high d},
      InTree (t.update id img') x low high d ↔ InTree t x low high d :=
    inTree_update_leaf htype htype'
  have hkey : ∀ p, TreePage.highKey ((t.update id img').imgOf p) =
      TreePage.highKey (t.imgOf p) := by
    intro p
    by_cases hp : p = id
    · subst hp
      rw [AbsTree.update_self, hfin]
      exact highKey_insertFinal _ _ _ hinv hpos hfree
    · rw [AbsTree.update_ne _ _ _ hp]
  have hlink : ∀ p, TreePage.rightLink ((t.update id img').imgOf p) =
      TreePage.rightLink (t.imgOf p) := by
    intro p
    by_cases hp : p = id
    · subst hp
      rw [AbsTree.update_self, hfin]
      exact rightLink_insertFinal _ _ _ hinv hpos hfree
    · rw [AbsTree.update_ne _ _ _ hp]
  have hlvl : ∀ p, TreePage.level ((t.update id img').imgOf p) =
      TreePage.level (t.imgOf p) := by
    intro p
    by_cases hp : p = id
    · subst hp
      rw [AbsTree.update_self, hfin]
      exact level_insertFinal _ _ _ hinv hpos hfree
    · rw [AbsTree.update_ne _ _ _ hp]
  have htypeT : ∀ p, TreePage.type ((t.update id img').imgOf p) =
      TreePage.type (t.imgOf p) := by
    intro p
    by_cases hp : p = id
    · subst hp
      rw [AbsTree.update_self, hfin, type_insertFinal _ _ _ hinv hfree]
    · rw [AbsTree.update_ne _ _ _ hp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p lp hp dp hp'
    by_cases hpid : p = id
    · subst hpid
      rw [AbsTree.update_self]
      exact pageLocalInv_insertLeafCell _ _ _ _ hloc htype hpos hcount
        hksz hvsz hfree h1 h2 _ himg'
    · rw [AbsTree.update_ne _ _ _ hpid]
      exact h.local_inv _ _ _ _ (htr.mp hp')
  · intro p lp hp dp hp'
    have hold := h.i2_high p lp hp dp (htr.mp hp')
    rw [hkey p]
    exact hold
  · intro p lp hp dp hp' htp k hk
    have hpT := htr.mp hp'
    by_cases hpid : p = id
    · subst hpid
      rw [AbsTree.update_self] at hk
      cases leafKeys_insertLeafCell_cases _ _ _ _ hinv htype hpos hcount
          hksz hvsz hfree _ himg' k hk with
      | inl hk => rw [hk]; exact hrange _ _ _ hpT
      | inr hk => exact h.i2_range _ _ _ _ hpT htype k hk
    · rw [AbsTree.update_ne _ _ _ hpid] at htp hk
      exact h.i2_range _ _ _ _ hpT htp k hk
  · intro p lp hp dp hp' htp i hi1 hi2
    have hpT := htr.mp hp'
    have htT : TreePage.type (t.imgOf p) = PageType.internal := by
      rw [← htypeT p]
      exact htp
    have hne : p ≠ id := by
      intro he
      subst he
      rw [htype] at htT
      cases htT
    have eimg : (t.update id img').imgOf p = t.imgOf p :=
      AbsTree.update_ne _ _ _ hne
    rw [eimg] at hi2
    rw [eimg]
    exact h.i2_sep_range p lp hp dp hpT htT i hi1 hi2
  · intro p₁ l₁ h₁ d₁ p₂ l₂ h₂ d₂ hp₁ hp₂ ht₁ ht₂ hne k hk hk₂
    have hp₁T := htr.mp hp₁
    have hp₂T := htr.mp hp₂
    have ht₁' : TreePage.type (t.imgOf p₁) = PageType.leaf := by
      rw [← htypeT p₁]; exact ht₁
    have ht₂' : TreePage.type (t.imgOf p₂) = PageType.leaf := by
      rw [← htypeT p₂]; exact ht₂
    have hA : k ∈ leafKeys (t.imgOf p₁) ∨ (p₁ = id ∧ k = key) := by
      by_cases hpid : p₁ = id
      · subst hpid
        rw [AbsTree.update_self] at hk
        cases leafKeys_insertLeafCell_cases _ _ _ _ hinv htype hpos
            hcount hksz hvsz hfree _ himg' k hk with
        | inl hk => exact Or.inr ⟨rfl, hk⟩
        | inr hk => exact Or.inl hk
      · rw [AbsTree.update_ne _ _ _ hpid] at hk
        exact Or.inl hk
    have hB : k ∈ leafKeys (t.imgOf p₂) ∨ (p₂ = id ∧ k = key) := by
      by_cases hpid : p₂ = id
      · subst hpid
        rw [AbsTree.update_self] at hk₂
        cases leafKeys_insertLeafCell_cases _ _ _ _ hinv htype hpos
            hcount hksz hvsz hfree _ himg' k hk₂ with
        | inl hk => exact Or.inr ⟨rfl, hk⟩
        | inr hk => exact Or.inl hk
      · rw [AbsTree.update_ne _ _ _ hpid] at hk₂
        exact Or.inl hk₂
    cases hA with
    | inl hA =>
      cases hB with
      | inl hB =>
        exact h.i1_unique _ _ _ _ _ _ _ _ hp₁T hp₂T ht₁' ht₂' hne k
          hA hB
      | inr hB =>
        rw [hB.2] at hA
        exact habsent _ _ _ _ hp₁T ht₁' hA
    | inr hA =>
      cases hB with
      | inl hB =>
        rw [hA.2] at hB
        exact habsent _ _ _ _ hp₂T ht₂' hB
      | inr hB =>
        exact absurd (hA.1.trans hB.1.symm) hne
  · intro p lp hp dp hp' q hq hq0
    have hpT := htr.mp hp'
    rw [hlink p] at hq
    obtain ⟨h₂, hder, hlev⟩ := h.i3_link p lp hp dp hpT q hq hq0
    refine ⟨h₂, ?_, ?_⟩
    · rw [hkey p]
      exact htr.mpr hder
    · rw [hlvl q, hlvl p]
      exact hlev
  · intro p lp dp hp'
    have hpT := htr.mp hp'
    rw [hlink p]
    exact h.i3_end p lp dp hpT
  · intro p lp hp dp hp'
    have hpT := htr.mp hp'
    have hold := h.i4_levels p lp hp dp hpT
    have e2 : TreePage.level ((t.update id img').imgOf
        (t.update id img').root) = TreePage.level (t.imgOf t.root) := by
      have hr : (t.update id img').root = t.root := rfl
      rw [hr]
      exact hlvl t.root
    rw [hlvl p, e2]
    exact hold

-- ------------------------------------------------------------------
-- SubTree algebra and the DFS characterisation of `leafChain`
-- (item 2, and the provable components of item 1)
-- ------------------------------------------------------------------

theorem subTree_trans {t : AbsTree} {u lu hu du p lp hp dp x lx hx dx}
    (h1 : SubTree t u lu hu du p lp hp dp)
    (h2 : SubTree t p lp hp dp x lx hx dx) :
    SubTree t u lu hu du x lx hx dx := by
  induction h2 with
  | refl => exact h1
  | step _ htype hi ih => exact SubTree.step ih htype hi

theorem subTree_depth_le {t : AbsTree} {u lu hu du x lx hx dx}
    (h : SubTree t u lu hu du x lx hx dx) : du ≤ dx := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ _ ih => omega

theorem subTree_eq_of_depth {t : AbsTree} {u lu hu du x lx hx dx}
    (h : SubTree t u lu hu du x lx hx dx) (hd : dx = du) :
    x = u ∧ lx = lu ∧ hx = hu := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | @step p lp hp dp i hsub _ _ _ =>
    exact absurd hd (by
      have hle := subTree_depth_le hsub
      omega)

/-- Front-peeling a `SubTree` derivation: if the target is
strictly below the subtree root, the derivation's first step
leaves through some child slot of the root, and the remainder
is a derivation from that child. -/
theorem subTree_step_inv {t : AbsTree} {u lu hu du x lx hx dx}
    (hsub : SubTree t u lu hu du x lx hx dx) (hd : du < dx) :
    ∃ i, ∃ _hi : i < TreePage.cellCount (t.imgOf u),
      ∃ cl ch,
        SubTree t u lu hu du
            ((TreePage.internalCell (t.imgOf u) i).child) cl ch (du + 1) ∧
          SubTree t ((TreePage.internalCell (t.imgOf u) i).child) cl ch
            (du + 1) x lx hx dx ∧
          TreePage.type (t.imgOf u) = PageType.internal := by
  induction hsub with
  | refl => exact absurd hd (Nat.lt_irrefl _)
  | @step p lp hp dp i hsubp htype hi ih =>
    by_cases hdp : dp = du
    · subst hdp
      obtain ⟨rfl, rfl, rfl⟩ := subTree_eq_of_depth hsubp rfl
      exact ⟨i, hi, _, _, SubTree.step SubTree.refl htype hi,
        SubTree.refl, htype⟩
    · have hd' : du < dp := by
        have hle := subTree_depth_le hsubp
        omega
      obtain ⟨j, hj, cl, ch, hstep, hsub', htypeu⟩ := ih hd'
      exact ⟨j, hj, cl, ch, hstep,
        subTree_trans hsub' (SubTree.step SubTree.refl htype hi),
        htypeu⟩

/-- Soundness of the fuelled DFS: every page it lists is a
`SubTree` leaf of the start page (the fuel must cover the
start page's level, which is exactly the fuel `leafChain`
uses at the root). -/
theorem dfsLeaves_sound (t : AbsTree) (h : TreeInv t) :
    ∀ (fuel : Nat) {u lu hu du x}, InTree t u lu hu du →
      (TreePage.level (t.imgOf u)).toNat ≤ fuel →
      x ∈ t.dfsLeaves fuel u →
      ∃ lx hx dx, SubTree t u lu hu du x lx hx dx ∧
        TreePage.type (t.imgOf x) = PageType.leaf := by
  intro fuel
  induction fuel with
  | zero =>
    intro u lu hu du x hIn hfu hx
    have hlvl : (TreePage.level (t.imgOf u)).toNat = 0 := by omega
    rw [AbsTree.dfsLeaves_zero] at hx
    have hxu : x = u := by
      simpa using hx
    rw [hxu]
    refine ⟨lu, hu, du, SubTree.refl, ?_⟩
    have hshape := (h.local_inv u lu hu du hIn).2.1
    cases hty : TreePage.type (t.imgOf u) with
    | leaf => exact rfl
    | internal =>
      have hpos : 0 < (TreePage.level (t.imgOf u)).toNat :=
        hshape.2 hty
      omega
  | succ n ih =>
    intro u lu hu du x hIn hfu hx
    rw [AbsTree.dfsLeaves_succ] at hx
    by_cases hty : TreePage.type (t.imgOf u) = PageType.leaf
    · rw [if_pos hty] at hx
      have hxu : x = u := by simpa using hx
      rw [hxu]
      exact ⟨lu, hu, du, SubTree.refl, hty⟩
    · have htyi : TreePage.type (t.imgOf u) = PageType.internal := by
        have hcases : TreePage.type (t.imgOf u) = PageType.leaf ∨
            TreePage.type (t.imgOf u) = PageType.internal := by
          cases TreePage.type (t.imgOf u) with
          | leaf => exact Or.inl rfl
          | internal => exact Or.inr rfl
        cases hcases with
        | inl hc => exact absurd hc hty
        | inr hc => exact hc
      rw [if_neg hty] at hx
      obtain ⟨i, hi, hx'⟩ := List.mem_flatMap.mp hx
      have hi' : i < TreePage.cellCount (t.imgOf u) :=
        List.mem_range.mp hi
      have hchild := InTree.child hIn htyi hi'
      have hfu' : (TreePage.level
          (t.imgOf ((TreePage.internalCell (t.imgOf u) i).child))).toNat ≤
          n := by
        have e1 := h.i4_levels u lu hu du hIn
        have e2 := h.i4_levels _ _ _ _ hchild
        omega
      obtain ⟨lx, hx₂, dx, hsub, htypex⟩ := ih hchild hfu' hx'
      exact ⟨lx, hx₂, dx,
        subTree_trans (SubTree.step SubTree.refl htyi hi') hsub,
        htypex⟩

/-- Completeness of the fuelled DFS at the canonical fuel
(the start page's level): every `SubTree` leaf occurs in the
list.  Induction on the depth gap, peeling the first step
with `subTree_step_inv`. -/
theorem subTree_dfsLeaves (t : AbsTree) (h : TreeInv t) :
    ∀ (n : Nat) {u lu hu du x lx hx dx}, dx - du ≤ n →
      SubTree t u lu hu du x lx hx dx → InTree t u lu hu du →
      TreePage.type (t.imgOf x) = PageType.leaf →
      x ∈ t.dfsLeaves (TreePage.level (t.imgOf u)).toNat u := by
  intro n
  induction n with
  | zero =>
    intro u lu hu du x lx hx dx hgap hsub hIn htype
    have hle := subTree_depth_le hsub
    obtain ⟨hxu, -, -⟩ := subTree_eq_of_depth hsub (by omega)
    rw [hxu] at htype ⊢
    by_cases hz : (TreePage.level (t.imgOf u)).toNat = 0
    · rw [hz, AbsTree.dfsLeaves_zero]
      exact List.mem_singleton_self _
    · obtain ⟨m, hm⟩ : ∃ m, (TreePage.level (t.imgOf u)).toNat =
          m + 1 := ⟨(TreePage.level (t.imgOf u)).toNat - 1, by omega⟩
      rw [hm, AbsTree.dfsLeaves_succ, if_pos htype]
      exact List.mem_singleton_self _
  | succ n ih =>
    intro u lu hu du x lx hx dx hgap hsub hIn htype
    by_cases hdd : dx = du
    · obtain ⟨hxu, -, -⟩ := subTree_eq_of_depth hsub hdd
      rw [hxu] at htype ⊢
      by_cases hz : (TreePage.level (t.imgOf u)).toNat = 0
      · rw [hz, AbsTree.dfsLeaves_zero]
        exact List.mem_singleton_self _
      · obtain ⟨m, hm⟩ : ∃ m, (TreePage.level (t.imgOf u)).toNat =
            m + 1 := ⟨(TreePage.level (t.imgOf u)).toNat - 1, by omega⟩
        rw [hm, AbsTree.dfsLeaves_succ, if_pos htype]
        exact List.mem_singleton_self _
    · have hd : du < dx := by
        have hle := subTree_depth_le hsub
        omega
      obtain ⟨i, hi, cl, ch, hstep, hsub', htypeu⟩ :=
        subTree_step_inv hsub hd
      have hchild := subTree_inTree hIn hstep
      have hmem : x ∈ t.dfsLeaves
          (TreePage.level
            (t.imgOf ((TreePage.internalCell (t.imgOf u) i).child))).toNat
          ((TreePage.internalCell (t.imgOf u) i).child) :=
        ih (by omega) hsub' hchild htype
      have hlvl1 : 0 < (TreePage.level (t.imgOf u)).toNat :=
        (h.local_inv u lu hu du hIn).2.1.2 htypeu
      have hlvlc : (TreePage.level
          (t.imgOf ((TreePage.internalCell (t.imgOf u) i).child))).toNat =
          (TreePage.level (t.imgOf u)).toNat - 1 := by
        have e1 := h.i4_levels u lu hu du hIn
        have e2 := h.i4_levels _ _ _ _ hchild
        omega
      obtain ⟨m, hm⟩ : ∃ m, (TreePage.level (t.imgOf u)).toNat =
          m + 1 := ⟨(TreePage.level (t.imgOf u)).toNat - 1, by omega⟩
      rw [hm, AbsTree.dfsLeaves_succ,
        if_neg (by
          intro hcon
          rw [hcon] at htypeu
          cases htypeu)]
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_range.mpr hi, ?_⟩
      have hm2 : (TreePage.level (t.imgOf u)).toNat - 1 = m := by omega
      rwa [hlvlc, hm2] at hmem

/-- **Item 2: `leafChain` is exactly the DFS leaf sequence.**
Every element of `t.leafChain` is the cell sequence of an
`InTree` leaf; every `InTree` leaf's cell sequence occurs in
`t.leafChain`; and the flattening is the DFS leaves' sequences
concatenated — the tree's content in DFS order. -/
theorem treeInv_leafChain_def (t : AbsTree) (h : TreeInv t) :
    (∀ s ∈ t.leafChain, ∃ id low high depth,
      InTree t id low high depth ∧
      TreePage.type (t.imgOf id) = PageType.leaf ∧
      s = leafSeq (t.imgOf id)) ∧
    (∀ id low high depth, InTree t id low high depth →
      TreePage.type (t.imgOf id) = PageType.leaf →
      leafSeq (t.imgOf id) ∈ t.leafChain) ∧
    t.leafChain.flatten =
      (t.dfsLeaves (TreePage.level (t.imgOf t.root)).toNat
        t.root).flatMap (fun id => leafSeq (t.imgOf id)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hs
    obtain ⟨lx, hx, dx, hsub, htype⟩ :=
      dfsLeaves_sound t h _ InTree.root (Nat.le_refl _) hid
    exact ⟨id, lx, hx, dx, subTree_inTree InTree.root hsub, htype, rfl⟩
  · intro id low high depth hid htype
    have hsub := inTree_subTree hid
    have hmem := subTree_dfsLeaves t h
      ((TreePage.level (t.imgOf t.root)).toNat) (by
        have e1 := h.i4_levels id low high depth hid
        have e2 := h.i4_levels t.root none none 0 InTree.root
        have hle := subTree_depth_le hsub
        omega) hsub InTree.root htype
    exact List.mem_map_of_mem hmem
  · show ((t.dfsLeaves (TreePage.level (t.imgOf t.root)).toNat
        t.root).map (fun id => leafSeq (t.imgOf id))).flatten = _
    induction (t.dfsLeaves (TreePage.level (t.imgOf t.root)).toNat
      t.root) with
    | nil => rfl
    | cons a l ih => simp [List.flatten_cons, ih]

/-- Item 1, provable component (a): every leaf of the chain is
internally strictly sorted — the page part of `ChainInv`. -/
theorem leafChain_leaf_sorted (t : AbsTree) (h : TreeInv t) :
    ∀ s ∈ t.leafChain, s.Pairwise (fun a b => KeyLt a.1 b.1) := by
  intro s hs
  obtain ⟨id, low, high, depth, hid, htype, rfl⟩ :=
    (treeInv_leafChain_def t h).1 s hs
  have hsorted := (h.local_inv id low high depth hid).2.2.1 htype
  show (leafSeq (t.imgOf id)).Pairwise (fun a b => KeyLt a.1 b.1)
  have h2 : (leafKeys (t.imgOf id)).Pairwise KeyLt := hsorted
  unfold leafKeys at h2
  exact List.pairwise_map.mp h2

/-- Item 1, provable component (b): the right-link step.
Along one right link, every key of the left page is below
every key of its successor — under an explicitly agreed
`LinOrder` for `ByteArray` (the agreement with `KeyLt`/`KeyLe`
is Cluster B's instantiation, carried here as hypotheses).
This is the consecutive-step fact from which a chain
`Pairwise` would be assembled given the DFS-order bound
monotonicity that `TreeInv` does *not* supply (see the module
header's falsification note). -/
theorem keyLt_of_rightLink_step {o : LinOrder ByteArray}
    (hlt : ∀ a b, o.lt a b ↔ KeyLt a b)
    (hle : ∀ a b, o.le a b ↔ KeyLe a b)
    (t : AbsTree) (h : TreeInv t)
    {a la ha da b} (hIna : InTree t a la ha da)
    (hta : TreePage.type (t.imgOf a) = PageType.leaf)
    (hlink : TreePage.rightLink (t.imgOf a) = b) (hb0 : b ≠ 0)
    {x y : ByteArray} (hx : x ∈ leafKeys (t.imgOf a))
    (hy : y ∈ leafKeys (t.imgOf b)) : o.lt x y := by
  obtain ⟨_, hb, hlvl⟩ := h.i3_link a la ha da hIna b hlink hb0
  have htb : TreePage.type (t.imgOf b) = PageType.leaf := by
    cases hc : TreePage.type (t.imgOf b) with
    | leaf => exact rfl
    | internal =>
      have hpos := (h.local_inv b _ _ _ hb).2.1.2 hc
      have h0 : TreePage.level (t.imgOf a) = 0 :=
        (h.local_inv a la ha da hIna).2.1.1 hta
      rw [hlvl, h0] at hpos
      exact absurd hpos (by decide)
  have hyr := h.i2_range b _ _ _ hb htb y hy
  have hle2 : o.le (TreePage.highKey (t.imgOf a)) y :=
    (hle _ _).mpr hyr.1
  have hxr := h.i2_range a la ha da hIna hta x hx
  have hlt2 : o.lt x (TreePage.highKey (t.imgOf a)) := by
    cases hah : ha with
    | none =>
      have hend := h.i3_end a la da (hah ▸ hIna)
      rw [hend] at hlink
      exact absurd hlink.symm hb0
    | some hh =>
      have hhk := h.i2_high a la ha da hIna
      rw [hah] at hhk
      rw [hah] at hxr
      have hlt3 : KeyLt x hh := hxr.2
      rw [← hhk] at hlt3
      exact (hlt _ _).mpr hlt3
  exact o.lt_of_lt_of_le hlt2 hle2

-- ------------------------------------------------------------------
-- Item 5: split posting by re-descent (two-step refinement)
-- ------------------------------------------------------------------

/-- Transport under updating a *fresh* page: if `id` is
unreachable in `t` and the new image is a leaf, reachability
is unchanged (a derivation in the old tree never steps from
`id`, since reaching it is impossible; a derivation in the
new tree never steps from it either, since it is a leaf). -/
theorem inTree_update_fresh {t : AbsTree} {id : PageId}
    {img : PageImage}
    (htype' : TreePage.type img = PageType.leaf)
    (hfresh : ∀ low high d, ¬ InTree t id low high d) :
    ∀ {x low high d},
      InTree (t.update id img) x low high d ↔ InTree t x low high d := by
  intro x low high d
  constructor
  · intro h
    induction h with
    | root => exact InTree.root
    | @child p lp hp dp i hp' htypep hip ih =>
      by_cases hpid : p = id
      · subst hpid
        rw [AbsTree.update_self] at htypep
        rw [htype'] at htypep
        cases htypep
      · have himg : (t.update id img).imgOf p = t.imgOf p :=
          AbsTree.update_ne t id img hpid
        have htypep' : TreePage.type (t.imgOf p) =
            PageType.internal := by rw [← himg]; exact htypep
        have hip' : i < TreePage.cellCount (t.imgOf p) := by
          rw [← himg]; exact hip
        rw [himg] at ⊢
        exact InTree.child ih htypep' hip'
  · intro h
    induction h with
    | root => exact InTree.root
    | @child p lp hp dp i hp' htypep hip ih =>
      by_cases hpid : p = id
      · subst hpid
        exact absurd hp' (hfresh _ _ _)
      · have himg : (t.update id img).imgOf p = t.imgOf p :=
          AbsTree.update_ne t id img hpid
        have htypep' : TreePage.type ((t.update id img).imgOf p) =
            PageType.internal := by rw [himg]; exact htypep
        have hip' : i < TreePage.cellCount ((t.update id img).imgOf p) := by
          rw [himg]; exact hip
        rw [← himg] at ⊢
        exact InTree.child ih htypep' hip'

/-- Generic pairwise take/drop fact (the `KeyLt` instance of
`TreeCorrect.take_lt_drop_of_pairwise`, which is stated there
for a `LinOrder`; the proof needs no order axioms). -/
theorem pairwise_take_lt_drop {R : α → α → Prop} :
    ∀ (l : List α) (pos : Nat), l.Pairwise R →
      ∀ x ∈ l.take pos, ∀ y ∈ l.drop pos, R x y := by
  intro l
  induction l with
  | nil =>
    intro pos _ x hx
    cases pos with
    | zero => cases hx
    | succ p => cases hx
  | cons a l ih =>
    intro pos h
    cases pos with
    | zero =>
      intro x hx
      cases hx
    | succ p =>
      intro x hx y hy
      rw [List.take_succ_cons] at hx
      rw [List.drop_succ_cons] at hy
      have h' := (List.pairwise_cons.mp h).2
      have ha := (List.pairwise_cons.mp h).1
      cases List.mem_cons.mp hx with
      | inl hxa =>
        rw [hxa]
        exact ha y (List.mem_of_mem_drop hy)
      | inr hxr =>
        exact ih p h' x hxr y hy

/-- The weakened intermediate invariant of a leaf split,
between linking the sibling via `rightLink` and posting the
separator into the parent.  It is `TreeInv` over the mid-split
tree with exactly the clauses the mid-split state cannot yet
support, replaced by explicit facts:

* `i2_high` and `i3_end` exempt `src`: its stored high key is
  already the split key while its routed high bound is still
  the old one, and its right link already points at `sib`.
* `i3_link` for `src` is the left disjunct (the target is
  `sib`, not yet DFS-reachable); every other page keeps the
  DFS-successor form.
* `src_range`: `src`'s keys lie in `[low, splitKey)`.
* `i2_sep_range`: `TreeInv`'s separator-range clause, with
  no exemption — the mid tree differs from `t` only at the
  two leaf pages `src`/`sib`, so an internal page's image
  and derivation are unchanged and the clause transports
  from `TreeInv` verbatim.
* `src_key_range`: the split key itself lies in `src`'s
  routed range.  This is *not* recoverable from the other
  clauses when `pos = 0`: then `src`'s retained half is
  empty, so `src_range` is vacuous about `splitKey`, and
  `sib_range` only bounds `sib`'s keys from below by it.
  It is needed downstream (the root-split case reads the
  new root's separator against the root's own range, and
  the general posting step will need it likewise).
* The sibling, not yet reachable, carries its facts
  explicitly: `sib_local`/`sib_type`/`sib_level`/`sib_high`/
  `sib_link` (its page data), `sib_range` (its keys are at or
  above the split key — the equality disjunct is the head key,
  stated without `compareBytes` self-comparison, cf.
  TreeCorrectSplit's honest weakening), `sib_disjoint`
  (its keys are strictly above `src`'s), and `sib_absent`
  (its keys occur in no other reachable leaf).
* `sib_link_end`: sib's end-of-chain fact, needed by the
  posting step's `i3_end` case; it holds because sib
  inherits src's old right link, which the pre-split
  `i3_end` forces to 0 whenever src is rightmost. -/
structure TreeInvMid (t : AbsTree) (src sib : PageId)
    (splitKey : ByteArray) : Prop where
  local_inv : ∀ id low high depth, InTree t id low high depth →
    PageLocalInv (t.imgOf id)
  i2_high : ∀ id low high depth, InTree t id low high depth →
    id ≠ src →
    (match high with
     | some h => TreePage.highKey (t.imgOf id) = h
     | none => (TreePage.highKey (t.imgOf id)).isEmpty)
  src_high : TreePage.highKey (t.imgOf src) = splitKey
  i2_range : ∀ id low high depth, InTree t id low high depth →
    TreePage.type (t.imgOf id) = PageType.leaf → id ≠ src →
    ∀ k ∈ leafKeys (t.imgOf id), InRange k low high
  i2_sep_range : ∀ id low high depth, InTree t id low high depth →
    TreePage.type (t.imgOf id) = PageType.internal →
    ∀ i, 1 ≤ i → i < TreePage.cellCount (t.imgOf id) →
    InRange (TreePage.internalCell (t.imgOf id) i).key low high
  src_range : ∀ low high depth, InTree t src low high depth →
    ∀ k ∈ leafKeys (t.imgOf src), InRange k low (some splitKey)
  src_key_range : ∀ low high depth, InTree t src low high depth →
    InRange splitKey low high
  i1_unique : ∀ id₁ low₁ high₁ depth₁ id₂ low₂ high₂ depth₂,
    InTree t id₁ low₁ high₁ depth₁ → InTree t id₂ low₂ high₂ depth₂ →
    TreePage.type (t.imgOf id₁) = PageType.leaf →
    TreePage.type (t.imgOf id₂) = PageType.leaf → id₁ ≠ id₂ →
    ∀ k, k ∈ leafKeys (t.imgOf id₁) → k ∉ leafKeys (t.imgOf id₂)
  sib_local : PageLocalInv (t.imgOf sib)
  sib_type : TreePage.type (t.imgOf sib) = PageType.leaf
  sib_level : ∀ low high depth, InTree t src low high depth →
    TreePage.level (t.imgOf sib) = TreePage.level (t.imgOf src)
  sib_range : ∀ low high depth, InTree t src low high depth →
    ∀ k ∈ leafKeys (t.imgOf sib),
      (splitKey = k ∨ KeyLt splitKey k) ∧
      (match high with
       | some h => KeyLt k h
       | none => True)
  sib_disjoint : ∀ k ∈ leafKeys (t.imgOf sib),
    ∀ k' ∈ leafKeys (t.imgOf src), KeyLt k' k
  sib_absent : ∀ id₂ low₂ high₂ depth₂,
    InTree t id₂ low₂ high₂ depth₂ →
    TreePage.type (t.imgOf id₂) = PageType.leaf → id₂ ≠ src →
    ∀ k ∈ leafKeys (t.imgOf sib), k ∉ leafKeys (t.imgOf id₂)
  sib_high_end : ∀ low depth, InTree t src low none depth →
    (TreePage.highKey (t.imgOf sib)).isEmpty
  sib_high : ∀ low high depth, InTree t src low high depth →
    (match high with
     | some h => TreePage.highKey (t.imgOf sib) = h
     | none => (TreePage.highKey (t.imgOf sib)).isEmpty)
  sib_i3 : ∀ low high depth, InTree t src low high depth →
    ∀ q, TreePage.rightLink (t.imgOf sib) = q → q ≠ 0 →
    ∃ high₂, InTree t q (some (TreePage.highKey (t.imgOf sib)))
        high₂ depth ∧
      TreePage.level (t.imgOf q) = TreePage.level (t.imgOf sib)
  sib_link_end : ∀ low depth, InTree t src low none depth →
    TreePage.rightLink (t.imgOf sib) = 0
  i3_link : ∀ id low high depth, InTree t id low high depth →
    ∀ id₂, TreePage.rightLink (t.imgOf id) = id₂ → id₂ ≠ 0 →
    (id = src ∧ id₂ = sib) ∨
    (∃ high₂, InTree t id₂ (some (TreePage.highKey (t.imgOf id)))
        high₂ depth ∧
      TreePage.level (t.imgOf id₂) = TreePage.level (t.imgOf id))
  i3_end : ∀ id low depth, InTree t id low none depth → id ≠ src →
    TreePage.rightLink (t.imgOf id) = 0
  i4_levels : ∀ id low high depth, InTree t id low high depth →
    (TreePage.level (t.imgOf id)).toNat + depth =
      (TreePage.level (t.imgOf t.root)).toNat

/-- **Item 5, step (i): the linking step.**  Splitting the
located leaf `src` at `pos` (the page-image facts are the
postconditions of `Tree.splitLeaf`'s image construction,
owed by Cluster C at the code level; here they are
hypotheses) and linking the fresh sibling `sib` through
`src`'s right link takes `TreeInv` to `TreeInvMid`. -/
theorem treeInv_split_link (t : AbsTree) (h : TreeInv t)
    (src : PageId) (low high : Option ByteArray) (depth : Nat)
    (hsrc : InTree t src low high depth)
    (htype : TreePage.type (t.imgOf src) = PageType.leaf)
    (pos : Nat) (hpos : pos < (leafSeq (t.imgOf src)).length)
    (splitKey : ByteArray)
    (hsk : splitKey = ((leafSeq (t.imgOf src))[pos]'hpos).1)
    (sib : PageId) (hfresh : ∀ l hh d, ¬ InTree t sib l hh d)
    (srcImg' sibImg : PageImage)
    (hsrcSeq : leafSeq srcImg' = (leafSeq (t.imgOf src)).take pos)
    (hsibSeq : leafSeq sibImg = (leafSeq (t.imgOf src)).drop pos)
    (hsrcLoc : PageLocalInv srcImg') (hsibLoc : PageLocalInv sibImg)
    (hsrcType : TreePage.type srcImg' = PageType.leaf)
    (hsibType : TreePage.type sibImg = PageType.leaf)
    (hsrcHigh : TreePage.highKey srcImg' = splitKey)
    (hsrcLink : TreePage.rightLink srcImg' = sib)
    (hsibHigh : TreePage.highKey sibImg = TreePage.highKey (t.imgOf src))
    (hsibLink : TreePage.rightLink sibImg =
      TreePage.rightLink (t.imgOf src))
    (hsibLevel : TreePage.level sibImg = TreePage.level (t.imgOf src))
    (hsrcLevel : TreePage.level srcImg' = TreePage.level (t.imgOf src)) :
    TreeInvMid ((t.update src srcImg').update sib sibImg)
      src sib splitKey := by
  have hsibne : sib ≠ src := by
    intro he
    subst he
    exact hfresh _ _ _ hsrc
  have hfresh1 : ∀ l hh d,
      ¬ InTree (t.update src srcImg') sib l hh d :=
    fun l hh d hf => hfresh l hh d
      ((inTree_update_leaf htype hsrcType).mp hf)
  have htr : ∀ {x low high d},
      InTree ((t.update src srcImg').update sib sibImg) x low high d ↔
        InTree t x low high d := by
    intro x low high d
    exact (inTree_update_fresh hsibType hfresh1).trans
      (inTree_update_leaf htype hsrcType)
  have himg : ∀ p, ((t.update src srcImg').update sib sibImg).imgOf p =
      if p = src then srcImg' else if p = sib then sibImg
        else t.imgOf p := by
    intro p
    show (if p = sib then sibImg else
        if p = src then srcImg' else t.imgOf p) =
      if p = src then srcImg' else if p = sib then sibImg
        else t.imgOf p
    by_cases hps : p = src
    · by_cases hpb : p = sib
      · exact absurd (hps.symm.trans hpb) hsibne.symm
      · rw [if_neg hpb, if_pos hps, if_pos hps]
    · by_cases hpb : p = sib
      · rw [if_pos hpb, if_neg hps, if_pos hpb]
      · rw [if_neg hpb, if_neg hps, if_neg hps, if_neg hpb]
  have himgSrc : ((t.update src srcImg').update sib sibImg).imgOf src =
      srcImg' := by rw [himg, if_pos rfl]
  have himgSib : ((t.update src srcImg').update sib sibImg).imgOf sib =
      sibImg := by rw [himg, if_neg hsibne, if_pos rfl]
  have hsorted : (leafKeys (t.imgOf src)).Pairwise KeyLt :=
    (h.local_inv src low high depth hsrc).2.2.1 htype
  have hkeysSrc : leafKeys srcImg' =
      (leafKeys (t.imgOf src)).take pos := by
    show (leafSeq srcImg').map Prod.fst =
      ((leafSeq (t.imgOf src)).map Prod.fst).take pos
    rw [hsrcSeq]
    exact List.map_take
  have hkeysSib : leafKeys sibImg =
      (leafKeys (t.imgOf src)).drop pos := by
    show (leafSeq sibImg).map Prod.fst =
      ((leafSeq (t.imgOf src)).map Prod.fst).drop pos
    rw [hsibSeq, List.map_drop]
  have hdropPair : ((leafKeys (t.imgOf src)).drop pos).Pairwise
      KeyLt :=
    (List.pairwise_append.mp
      (List.take_append_drop pos (leafKeys (t.imgOf src)) ▸
        hsorted)).2.1
  have hdropHd : (leafKeys (t.imgOf src)).drop pos =
      splitKey ::
        ((leafSeq (t.imgOf src)).drop (pos + 1)).map Prod.fst := by
    have h1 : (leafKeys (t.imgOf src)).drop pos =
        ((leafSeq (t.imgOf src)).drop pos).map Prod.fst := by
      show ((leafSeq (t.imgOf src)).map Prod.fst).drop pos = _
      rw [List.map_drop]
    rw [h1, List.drop_eq_getElem_cons hpos, List.map_cons, ← hsk]
  have hskmem : splitKey ∈ (leafKeys (t.imgOf src)).drop pos := by
    rw [hdropHd]
    exact List.mem_cons_self
  have hrootlvl :
      TreePage.level (((t.update src srcImg').update sib sibImg).imgOf
        ((t.update src srcImg').update sib sibImg).root) =
        TreePage.level (t.imgOf t.root) := by
    have hroot : ((t.update src srcImg').update sib sibImg).root =
        t.root := rfl
    rw [hroot]
    by_cases h1 : t.root = src
    · rw [h1, himgSrc, hsrcLevel]
    · by_cases h2 : t.root = sib
      · exfalso
        have hrr : ((t.update src srcImg').update sib sibImg).root =
            sib := hroot.trans h2
        exact hfresh _ _ _ (htr.mp (hrr ▸ InTree.root))
      · have hpp := himg t.root
        rw [if_neg h1, if_neg h2] at hpp
        rw [hpp]
  refine {
    local_inv := ?_, i2_high := ?_, src_high := ?_, i2_range := ?_,
    i2_sep_range := ?_, src_range := ?_, src_key_range := ?_,
    i1_unique := ?_, sib_local := ?_,
    sib_type := ?_, sib_level := ?_, sib_range := ?_,
    sib_disjoint := ?_, sib_absent := ?_, sib_high_end := ?_,
    sib_high := ?_, sib_i3 := ?_, sib_link_end := ?_,
    i3_link := ?_, i3_end := ?_, i4_levels := ?_ }
  · intro p l hh d hp
    have hp0 := htr.mp hp
    by_cases hps : p = src
    · rw [hps, himgSrc]
      exact hsrcLoc
    · by_cases hpb : p = sib
      · subst hpb
        exact (hfresh _ _ _ hp0).elim
      · have hpp := himg p
        rw [if_neg hps, if_neg hpb] at hpp
        rw [hpp]
        exact h.local_inv p l hh d hp0
  · intro p l hh d hp hne
    have hp0 := htr.mp hp
    by_cases hpb : p = sib
    · subst hpb
      exact (hfresh _ _ _ hp0).elim
    · have hpp := himg p
      rw [if_neg hne, if_neg hpb] at hpp
      rw [hpp]
      exact h.i2_high p l hh d hp0
  · rw [himgSrc]
    exact hsrcHigh
  · intro p l hh d hp hty hne k hk
    have hp0 := htr.mp hp
    by_cases hpb : p = sib
    · subst hpb
      exact (hfresh _ _ _ hp0).elim
    · have hpp := himg p
      rw [if_neg hne, if_neg hpb] at hpp
      rw [hpp] at hk hty
      exact h.i2_range p l hh d hp0 hty k hk
  · intro p l hh d hp hty i hi1 hi2
    have hp0 := htr.mp hp
    have hps : p ≠ src := by
      intro he
      subst he
      rw [himgSrc, hsrcType] at hty
      cases hty
    have hpb : p ≠ sib := by
      intro he
      subst he
      rw [himgSib, hsibType] at hty
      cases hty
    have hpp := himg p
    rw [if_neg hps, if_neg hpb] at hpp
    rw [hpp] at hty hi2
    rw [hpp]
    exact h.i2_sep_range p l hh d hp0 hty i hi1 hi2
  · intro l hh d hp k hk
    have hp0 := htr.mp hp
    rw [himgSrc] at hk
    rw [hkeysSrc] at hk
    have hk0 : k ∈ leafKeys (t.imgOf src) := List.mem_of_mem_take hk
    have hrold := h.i2_range src l hh d hp0 htype k hk0
    refine ⟨hrold.1, ?_⟩
    exact pairwise_take_lt_drop (leafKeys (t.imgOf src)) pos
      hsorted k hk splitKey hskmem
  · intro l hh d hp
    have hp0 := htr.mp hp
    exact h.i2_range src l hh d hp0 htype splitKey
      (List.mem_of_mem_drop hskmem)
  · intro p₁ l₁ hh₁ d₁ p₂ l₂ hh₂ d₂ hp₁ hp₂ ht₁ ht₂ hne k hk₁ hk₂
    have hp₁0 := htr.mp hp₁
    have hp₂0 := htr.mp hp₂
    by_cases h1b : p₁ = sib
    · subst h1b
      exact (hfresh _ _ _ hp₁0).elim
    · by_cases h2b : p₂ = sib
      · subst h2b
        exact (hfresh _ _ _ hp₂0).elim
      · by_cases h1s : p₁ = src
        · have hk₁0 : k ∈ leafKeys (t.imgOf src) := by
            have e1 : ((t.update src srcImg').update sib
                sibImg).imgOf p₁ = srcImg' := by
              rw [h1s]
              exact himgSrc
            rw [e1, hkeysSrc] at hk₁
            exact List.mem_of_mem_take hk₁
          have h2s : p₂ ≠ src := fun hh => hne (h1s.trans hh.symm)
          have e2 : ((t.update src srcImg').update sib
              sibImg).imgOf p₂ = t.imgOf p₂ := by
            have hpp := himg p₂
            rwa [if_neg h2s, if_neg h2b] at hpp
          rw [e2] at hk₂ ht₂
          exact h.i1_unique src l₁ hh₁ d₁ p₂ l₂ hh₂ d₂
            (h1s ▸ hp₁0) hp₂0 htype ht₂
            (fun hh => hne (h1s.trans hh)) k hk₁0 hk₂
        · by_cases h2s : p₂ = src
          · have hk₂0 : k ∈ leafKeys (t.imgOf src) := by
              have e2 : ((t.update src srcImg').update sib
                  sibImg).imgOf p₂ = srcImg' := by
                rw [h2s]
                exact himgSrc
              rw [e2, hkeysSrc] at hk₂
              exact List.mem_of_mem_take hk₂
            have e1 : ((t.update src srcImg').update sib
                sibImg).imgOf p₁ = t.imgOf p₁ := by
              have hpp := himg p₁
              rwa [if_neg h1s, if_neg h1b] at hpp
            rw [e1] at hk₁ ht₁
            exact h.i1_unique p₁ l₁ hh₁ d₁ src l₂ hh₂ d₂
              hp₁0 (h2s ▸ hp₂0) ht₁ htype h1s k hk₁ hk₂0
          · have e1 : ((t.update src srcImg').update sib
                sibImg).imgOf p₁ = t.imgOf p₁ := by
              have hpp := himg p₁
              rwa [if_neg h1s, if_neg h1b] at hpp
            have e2 : ((t.update src srcImg').update sib
                sibImg).imgOf p₂ = t.imgOf p₂ := by
              have hpp := himg p₂
              rwa [if_neg h2s, if_neg h2b] at hpp
            rw [e1] at hk₁ ht₁
            rw [e2] at hk₂ ht₂
            exact h.i1_unique p₁ l₁ hh₁ d₁ p₂ l₂ hh₂ d₂ hp₁0 hp₂0
              ht₁ ht₂ hne k hk₁ hk₂
  · rw [himgSib]
    exact hsibLoc
  · rw [himgSib]
    exact hsibType
  · intro l hh d _
    rw [himgSib, himgSrc, hsrcLevel]
    exact hsibLevel
  · intro l hh d hp k hk
    have hp0 := htr.mp hp
    rw [himgSib] at hk
    rw [hkeysSib] at hk
    have hk0 : k ∈ leafKeys (t.imgOf src) := List.mem_of_mem_drop hk
    have hrold := h.i2_range src l hh d hp0 htype k hk0
    refine ⟨?_, hrold.2⟩
    rw [hdropHd] at hk
    cases List.mem_cons.mp hk with
    | inl hks =>
      exact Or.inl hks.symm
    | inr hkr =>
      have hpair' : (splitKey ::
          ((leafSeq (t.imgOf src)).drop (pos + 1)).map
            Prod.fst).Pairwise KeyLt := hdropHd ▸ hdropPair
      exact Or.inr ((List.pairwise_cons.mp hpair').1 k hkr)
  · intro k hk k' hk'
    rw [himgSib] at hk
    rw [hkeysSib] at hk
    rw [himgSrc] at hk'
    rw [hkeysSrc] at hk'
    exact pairwise_take_lt_drop (leafKeys (t.imgOf src)) pos
      hsorted k' hk' k hk
  · intro p₂ l₂ hh₂ d₂ hp₂ ht₂ hne k hk hkmem
    have hp₂0 := htr.mp hp₂
    by_cases h2b : p₂ = sib
    · subst h2b
      exact (hfresh _ _ _ hp₂0).elim
    · rw [himgSib] at hk
      rw [hkeysSib] at hk
      have hk0 : k ∈ leafKeys (t.imgOf src) :=
        List.mem_of_mem_drop hk
      have hpp := himg p₂
      rw [if_neg hne, if_neg h2b] at hpp
      rw [hpp] at ht₂ hkmem
      exact h.i1_unique src low high depth p₂ l₂ hh₂ d₂ hsrc hp₂0
        htype ht₂ (fun hh => hne hh.symm) k hk0 hkmem
  · intro l d hp
    have hp0 := htr.mp hp
    have hold := h.i2_high src l none d hp0
    rw [himgSib, hsibHigh]
    exact hold
  · intro l hh d hp
    have hp0 := htr.mp hp
    have hold := h.i2_high src l hh d hp0
    rw [himgSib, hsibHigh]
    exact hold
  · intro l hh d hp q hlink hq0
    have hp0 := htr.mp hp
    rw [himgSib, hsibLink] at hlink
    obtain ⟨h₂, hder, hlev⟩ := h.i3_link src l hh d hp0 q hlink
      hq0
    have hq2 : InTree ((t.update src srcImg').update sib sibImg) q
        (some (TreePage.highKey
          (((t.update src srcImg').update sib sibImg).imgOf sib)))
        h₂ d := by
      rw [himgSib, hsibHigh]
      exact htr.mpr hder
    refine ⟨h₂, hq2, ?_⟩
    have hlvlq : TreePage.level
        (((t.update src srcImg').update sib sibImg).imgOf q) =
        TreePage.level (t.imgOf q) := by
      by_cases hqs : q = src
      · rw [hqs, himgSrc, hsrcLevel]
      · by_cases hqb : q = sib
        · subst hqb
          exact (hfresh _ _ _ hder).elim
        · have hqq := himg q
          rw [if_neg hqs, if_neg hqb] at hqq
          rw [hqq]
    rw [hlvlq, himgSib, hsibLevel]
    exact hlev
  · intro l d hp
    have hp0 := htr.mp hp
    have hold := h.i3_end src l d hp0
    rw [himgSib, hsibLink]
    exact hold
  · intro p l hh d hp q hlink hq0
    have hp0 := htr.mp hp
    by_cases hps : p = src
    · subst hps
      rw [himgSrc] at hlink
      exact Or.inl ⟨rfl, hlink.symm.trans hsrcLink⟩
    · by_cases hpb : p = sib
      · subst hpb
        exact (hfresh _ _ _ hp0).elim
      · have hpp := himg p
        rw [if_neg hps, if_neg hpb] at hpp
        rw [hpp] at hlink
        obtain ⟨h₂, hder, hlev⟩ := h.i3_link p l hh d hp0 q hlink
          hq0
        have hold' : InTree t q
            (some (TreePage.highKey
              (((t.update src srcImg').update sib sibImg).imgOf p)))
            h₂ d := by
          rw [hpp]
          exact hder
        refine Or.inr ⟨h₂, htr.mpr hold', ?_⟩
        have hlvlq : TreePage.level
            (((t.update src srcImg').update sib sibImg).imgOf q) =
            TreePage.level (t.imgOf q) := by
          by_cases hqs : q = src
          · rw [hqs, himgSrc, hsrcLevel]
          · by_cases hqb : q = sib
            · subst hqb
              exact (hfresh _ _ _ hder).elim
            · have hqq := himg q
              rw [if_neg hqs, if_neg hqb] at hqq
              rw [hqq]
        rw [hlvlq, hpp]
        exact hlev
  · intro p l d hp hne
    have hp0 := htr.mp hp
    by_cases hpb : p = sib
    · subst hpb
      exact (hfresh _ _ _ hp0).elim
    · have hpp := himg p
      rw [if_neg hne, if_neg hpb] at hpp
      rw [hpp]
      exact h.i3_end p l d hp0
  · intro p l hh d hp
    have hp0 := htr.mp hp
    by_cases hps : p = src
    · have e : ((t.update src srcImg').update sib sibImg).imgOf p =
          srcImg' := by
        rw [hps]
        exact himgSrc
      rw [e, hsrcLevel, hrootlvl]
      exact h.i4_levels src l hh d (hps ▸ hp0)
    · by_cases hpb : p = sib
      · subst hpb
        exact (hfresh _ _ _ hp0).elim
      · have hpp := himg p
        rw [if_neg hps, if_neg hpb] at hpp
        rw [hpp, hrootlvl]
        exact h.i4_levels p l hh d hp0

/-- A depth-0 derivation is the root step, with empty
bounds. -/
theorem inTree_depth_zero {t : AbsTree} {x low high}
    (h : InTree t x low high 0) :
    x = t.root ∧ low = none ∧ high = none := by
  cases h with
  | root => exact ⟨rfl, rfl, rfl⟩

/-- **The checker-faithful form of `TreeInv` (Round 4).**
Round 4 introduced this structure as `TreeInv` with exactly
the `i3_link` clause weakened to the checker's content: the
right-link target is derivable at
`(some (highKey source), high₂, depth)` for *some* `high₂`,
at the same depth and level — the target need not inherit
the source's routed *high* bound, which the checker
(`Test/TreeChecker.lean`) never verifies (it checks that
the right-link chain equals the DFS order and that each
page's stored high key equals its successor's routed *low*
bound).  In Round 5, `TreeInv.i3_link` itself was redefined
to this existential form (Ryo's decision, 2026-11-30), so
`TreeInvWeak` is now **equal in strength** to `TreeInv`:
the two structures have identical field types, and
`treeInv_weak_iff` records the equivalence.  The structure
is retained as the named checker-faithful reading from
Round 4; the redefinition absorbed its weakening. -/
structure TreeInvWeak (t : AbsTree) : Prop where
  local_inv : ∀ id low high depth, InTree t id low high depth →
    PageLocalInv (t.imgOf id)
  i2_high : ∀ id low high depth, InTree t id low high depth →
    (match high with
     | some h => TreePage.highKey (t.imgOf id) = h
     | none => (TreePage.highKey (t.imgOf id)).isEmpty)
  i2_range : ∀ id low high depth, InTree t id low high depth →
    TreePage.type (t.imgOf id) = PageType.leaf →
    ∀ k ∈ leafKeys (t.imgOf id), InRange k low high
  i2_sep_range : ∀ id low high depth, InTree t id low high depth →
    TreePage.type (t.imgOf id) = PageType.internal →
    ∀ i, 1 ≤ i → i < TreePage.cellCount (t.imgOf id) →
    InRange (TreePage.internalCell (t.imgOf id) i).key low high
  i1_unique : ∀ id₁ low₁ high₁ depth₁ id₂ low₂ high₂ depth₂,
    InTree t id₁ low₁ high₁ depth₁ → InTree t id₂ low₂ high₂ depth₂ →
    TreePage.type (t.imgOf id₁) = PageType.leaf →
    TreePage.type (t.imgOf id₂) = PageType.leaf → id₁ ≠ id₂ →
    ∀ k, k ∈ leafKeys (t.imgOf id₁) → k ∉ leafKeys (t.imgOf id₂)
  i3_link : ∀ id low high depth, InTree t id low high depth →
    ∀ id₂, TreePage.rightLink (t.imgOf id) = id₂ → id₂ ≠ 0 →
    ∃ high₂, InTree t id₂ (some (TreePage.highKey (t.imgOf id)))
        high₂ depth ∧
      TreePage.level (t.imgOf id₂) = TreePage.level (t.imgOf id)
  i3_end : ∀ id low depth, InTree t id low none depth →
    TreePage.rightLink (t.imgOf id) = 0
  i4_levels : ∀ id low high depth, InTree t id low high depth →
    (TreePage.level (t.imgOf id)).toNat + depth =
      (TreePage.level (t.imgOf t.root)).toNat

/-- `TreeInv` implies its checker-faithful Round 4 copy;
since the Round 5 redefinition the two have identical
field types, so this is a field copy. -/
theorem treeInv_to_weak {t : AbsTree} (h : TreeInv t) :
    TreeInvWeak t where
  local_inv := h.local_inv
  i2_high := h.i2_high
  i2_range := h.i2_range
  i2_sep_range := h.i2_sep_range
  i1_unique := h.i1_unique
  i3_link := h.i3_link
  i3_end := h.i3_end
  i4_levels := h.i4_levels

/-- The converse field copy: after the Round 5
redefinition of `TreeInv.i3_link`, `TreeInvWeak` and
`TreeInv` have identical field types. -/
theorem treeInv_of_weak {t : AbsTree} (h : TreeInvWeak t) :
    TreeInv t where
  local_inv := h.local_inv
  i2_high := h.i2_high
  i2_range := h.i2_range
  i2_sep_range := h.i2_sep_range
  i1_unique := h.i1_unique
  i3_link := h.i3_link
  i3_end := h.i3_end
  i4_levels := h.i4_levels

/-- After the Round 5 redefinition, `TreeInvWeak` is
equal in strength to `TreeInv`. -/
theorem treeInv_weak_iff {t : AbsTree} :
    TreeInvWeak t ↔ TreeInv t :=
  ⟨treeInv_of_weak, treeInv_to_weak⟩

-- ------------------------------------------------------------------
-- Item 6: root split (leaf-root case)
-- ------------------------------------------------------------------

/-- The abstract effect of `Tree.installRoot`: write the
new root image at the fresh page `rootId` and make it the
root. -/
def AbsTree.installRootTree (t : AbsTree) (rootId : PageId)
    (rootImg : PageImage) : AbsTree :=
  { t.update rootId rootImg with root := rootId }

theorem AbsTree.installRootTree_root (t : AbsTree)
    (rootId : PageId) (rootImg : PageImage) :
    (t.installRootTree rootId rootImg).root = rootId := rfl

theorem AbsTree.installRootTree_imgOf_self (t : AbsTree)
    (rootId : PageId) (rootImg : PageImage) :
    (t.installRootTree rootId rootImg).imgOf rootId = rootImg :=
  AbsTree.update_self _ _ _

theorem AbsTree.installRootTree_imgOf_ne (t : AbsTree)
    (rootId : PageId) (rootImg : PageImage) {p : PageId}
    (h : p ≠ rootId) :
    (t.installRootTree rootId rootImg).imgOf p = t.imgOf p :=
  AbsTree.update_ne _ _ _ h

/-- Decomposition of derivations in the root-split tree
`t₂.installRootTree rootId rootImg` whose new root has
exactly the two children `src` (slot 0) and `sib` (slot 1,
separator `splitKey`), where `src` and `sib` are leaves of
the mid-split tree `t₂`: every derivation is the new root,
the `src` step, or the `sib` step. -/
theorem inTree_rootSplit_decomp (t₂ : AbsTree)
    (src sib : PageId) (splitKey : ByteArray)
    (hmid : TreeInvMid t₂ src sib splitKey)
    (hsrcLeaf : TreePage.type (t₂.imgOf src) = PageType.leaf)
    (rootId : PageId) (hneSrc : rootId ≠ src)
    (hneSib : rootId ≠ sib)
    (rootImg : PageImage)
    (hrootCount : TreePage.cellCount rootImg = 2)
    (hcell0 : (TreePage.internalCell rootImg 0).child = src)
    (hcell1 : (TreePage.internalCell rootImg 1).child = sib ∧
      (TreePage.internalCell rootImg 1).key = splitKey) :
    ∀ {x l hh d},
      InTree (t₂.installRootTree rootId rootImg) x l hh d →
      (x = rootId ∧ l = none ∧ hh = none ∧ d = 0) ∨
      (x = src ∧ l = none ∧ hh = some splitKey ∧ d = 1) ∨
      (x = sib ∧ l = some splitKey ∧ hh = none ∧ d = 1) := by
  have hTimgRoot : (t₂.installRootTree rootId rootImg).imgOf
      rootId = rootImg :=
    AbsTree.installRootTree_imgOf_self _ _ _
  have hTimgSrc : (t₂.installRootTree rootId rootImg).imgOf src =
      t₂.imgOf src :=
    AbsTree.installRootTree_imgOf_ne _ _ _ hneSrc.symm
  have hTimgSib : (t₂.installRootTree rootId rootImg).imgOf sib =
      t₂.imgOf sib :=
    AbsTree.installRootTree_imgOf_ne _ _ _ hneSib.symm
  intro x l hh d hx
  induction hx with
  | root =>
    exact Or.inl ⟨AbsTree.installRootTree_root _ _ _, rfl, rfl, rfl⟩
  | @child p lp hp dp i hpc htypep hip ih =>
    rcases ih with ⟨hpId, hlp, hhp, hdp⟩ | ⟨hpId, hlp, hhp, hdp⟩ |
      ⟨hpId, hlp, hhp, hdp⟩
    · -- parent is the new root: i ∈ {0, 1}
      rw [hpId, hTimgRoot, hrootCount] at hip
      have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl
      · refine Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)
        · rw [hpId, hTimgRoot]
          exact hcell0
        · rw [if_pos rfl]
          exact hlp
        · rw [hpId, hTimgRoot, hrootCount,
            if_pos (by decide : (0 : Nat) + 1 < 2)]
          show some (TreePage.internalCell rootImg 1).key =
            some splitKey
          rw [hcell1.2]
        · rw [hdp]
      · refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)
        · rw [hpId, hTimgRoot]
          exact hcell1.1
        · rw [hpId, if_neg (by decide : ¬ ((1 : Nat) = 0)),
            hTimgRoot, hcell1.2]
        · rw [hpId, hTimgRoot, hrootCount,
            if_neg (by decide : ¬ ((1 : Nat) + 1 < 2)), hhp]
        · rw [hdp]
    · -- parent is `src`, a leaf: no child step
      rw [hpId, hTimgSrc, hsrcLeaf] at htypep
      cases htypep
    · -- parent is `sib`, a leaf: no child step
      rw [hpId, hTimgSib, hmid.sib_type] at htypep
      cases htypep

/-- The `src` step of the root-split tree. -/
theorem inTree_rootSplit_src (t₂ : AbsTree)
    (src sib : PageId) (splitKey : ByteArray)
    (rootId : PageId)
    (rootImg : PageImage)
    (hrootType : TreePage.type rootImg = PageType.internal)
    (hrootCount : TreePage.cellCount rootImg = 2)
    (hcell0 : (TreePage.internalCell rootImg 0).child = src)
    (hcell1 : (TreePage.internalCell rootImg 1).key = splitKey) :
    InTree (t₂.installRootTree rootId rootImg)
      src none (some splitKey) 1 := by
  have hTimgRoot : (t₂.installRootTree rootId rootImg).imgOf
      rootId = rootImg :=
    AbsTree.installRootTree_imgOf_self _ _ _
  have hrootIn : InTree (t₂.installRootTree rootId rootImg)
      rootId none none 0 := by
    have hr := InTree.root (t := t₂.installRootTree rootId rootImg)
    rwa [AbsTree.installRootTree_root] at hr
  have hc := InTree.child hrootIn
    (show TreePage.type ((t₂.installRootTree rootId
        rootImg).imgOf rootId) = PageType.internal by
      rw [hTimgRoot]; exact hrootType)
    (show (0 : Nat) < TreePage.cellCount
        ((t₂.installRootTree rootId rootImg).imgOf rootId) by
      rw [hTimgRoot, hrootCount]; omega)
  have e1 : (TreePage.internalCell
      ((t₂.installRootTree rootId rootImg).imgOf rootId)
      0).child = src := by
    rw [hTimgRoot]
    exact hcell0
  have e2 : (if (0 : Nat) = 0 then none else
      some (TreePage.internalCell
        ((t₂.installRootTree rootId rootImg).imgOf rootId)
        0).key) = none := if_pos rfl
  have e3 : (if 0 + 1 < TreePage.cellCount
        ((t₂.installRootTree rootId rootImg).imgOf rootId) then
      some (TreePage.internalCell
        ((t₂.installRootTree rootId rootImg).imgOf rootId)
        (0 + 1)).key
      else none) = some splitKey := by
    rw [hTimgRoot, hrootCount,
      if_pos (by decide : (0 : Nat) + 1 < 2)]
    show some (TreePage.internalCell rootImg 1).key = some splitKey
    rw [hcell1]
  rw [e1, e2, e3] at hc
  exact hc

/-- The `sib` step of the root-split tree. -/
theorem inTree_rootSplit_sib (t₂ : AbsTree)
    (src sib : PageId) (splitKey : ByteArray)
    (rootId : PageId)
    (rootImg : PageImage)
    (hrootType : TreePage.type rootImg = PageType.internal)
    (hrootCount : TreePage.cellCount rootImg = 2)
    (hcell1 : (TreePage.internalCell rootImg 1).child = sib ∧
      (TreePage.internalCell rootImg 1).key = splitKey) :
    InTree (t₂.installRootTree rootId rootImg)
      sib (some splitKey) none 1 := by
  have hTimgRoot : (t₂.installRootTree rootId rootImg).imgOf
      rootId = rootImg :=
    AbsTree.installRootTree_imgOf_self _ _ _
  have hrootIn : InTree (t₂.installRootTree rootId rootImg)
      rootId none none 0 := by
    have hr := InTree.root (t := t₂.installRootTree rootId rootImg)
    rwa [AbsTree.installRootTree_root] at hr
  have hc := InTree.child hrootIn
    (show TreePage.type ((t₂.installRootTree rootId
        rootImg).imgOf rootId) = PageType.internal by
      rw [hTimgRoot]; exact hrootType)
    (show (1 : Nat) < TreePage.cellCount
        ((t₂.installRootTree rootId rootImg).imgOf rootId) by
      rw [hTimgRoot, hrootCount]; omega)
  have e1 : (TreePage.internalCell
      ((t₂.installRootTree rootId rootImg).imgOf rootId)
      1).child = sib := by
    rw [hTimgRoot]
    exact hcell1.1
  have e2 : (if (1 : Nat) = 0 then none else
      some (TreePage.internalCell
        ((t₂.installRootTree rootId rootImg).imgOf rootId)
        1).key) = some splitKey := by
    rw [if_neg (by decide : ¬ ((1 : Nat) = 0)), hTimgRoot,
      hcell1.2]
  have e3 : (if 1 + 1 < TreePage.cellCount
        ((t₂.installRootTree rootId rootImg).imgOf rootId) then
      some (TreePage.internalCell
        ((t₂.installRootTree rootId rootImg).imgOf rootId)
        (1 + 1)).key
      else none) = none := by
    rw [hTimgRoot, hrootCount,
      if_neg (by decide : ¬ ((1 : Nat) + 1 < 2))]
  rw [e1, e2, e3] at hc
  exact hc

/-- **Item 6: root split, leaf-root case.**  Installing
the new root over the mid-split state preserves `TreeInv`
itself (leaf-root case; under the Round 5 checker-faithful
`i3_link`, the installed tree satisfies the full
invariant).  The page facts about
`rootImg` are `Tree.installRoot`'s postconditions: a
two-cell internal page at level `src.level + 1` whose slot 0
points at `src`, slot 1 at `sib` under the separator
`splitKey`, with empty high key and right link `0`.
The `compareBytes` self-comparison fact needed exactly
where a key must lie in `[splitKey, …)` with `splitKey`
itself a stored key, and where `sib`'s keys must differ
from `src`'s, is Cluster B's `compareBytes_self`
(`Proofs/KeyOrder.lean`). -/
theorem treeInv_root_split (t₂ : AbsTree)
    (src sib : PageId) (splitKey : ByteArray)
    (hmid : TreeInvMid t₂ src sib splitKey)
    (hroot : t₂.root = src)
    (hsrcLeaf : TreePage.type (t₂.imgOf src) = PageType.leaf)
    (hsrcLink : TreePage.rightLink (t₂.imgOf src) = sib)
    (hfreshSib : ∀ l hh d, ¬ InTree t₂ sib l hh d)
    (rootId : PageId)
    (hneSrc : rootId ≠ src) (hneSib : rootId ≠ sib)
    (rootImg : PageImage)
    (hrootLoc : PageLocalInv rootImg)
    (hrootType : TreePage.type rootImg = PageType.internal)
    (hrootLevel : (TreePage.level rootImg).toNat =
      (TreePage.level (t₂.imgOf src)).toNat + 1)
    (hrootCount : TreePage.cellCount rootImg = 2)
    (hcell0 : (TreePage.internalCell rootImg 0).child = src)
    (hcell1 : (TreePage.internalCell rootImg 1).child = sib ∧
      (TreePage.internalCell rootImg 1).key = splitKey)
    (hrootHigh : TreePage.highKey rootImg = ByteArray.empty)
    (hrootLink : TreePage.rightLink rootImg = 0) :
    TreeInv (t₂.installRootTree rootId rootImg) := by
  have hTimgRoot : (t₂.installRootTree rootId rootImg).imgOf
      rootId = rootImg :=
    AbsTree.installRootTree_imgOf_self _ _ _
  have hTimgSrc : (t₂.installRootTree rootId rootImg).imgOf src =
      t₂.imgOf src :=
    AbsTree.installRootTree_imgOf_ne _ _ _ hneSrc.symm
  have hTimgSib : (t₂.installRootTree rootId rootImg).imgOf sib =
      t₂.imgOf sib :=
    AbsTree.installRootTree_imgOf_ne _ _ _ hneSib.symm
  have hsrcT2 : InTree t₂ src none none 0 := hroot ▸ InTree.root
  have hhkSrc : TreePage.highKey
      ((t₂.installRootTree rootId rootImg).imgOf src) =
      splitKey := by
    rw [hTimgSrc]
    exact hmid.src_high
  have hdecomp : ∀ {x l hh d},
      InTree (t₂.installRootTree rootId rootImg) x l hh d →
      (x = rootId ∧ l = none ∧ hh = none ∧ d = 0) ∨
      (x = src ∧ l = none ∧ hh = some splitKey ∧ d = 1) ∨
      (x = sib ∧ l = some splitKey ∧ hh = none ∧ d = 1) :=
    inTree_rootSplit_decomp t₂ src sib splitKey
      hmid hsrcLeaf rootId hneSrc hneSib rootImg hrootCount
      hcell0 hcell1
  have hstepSib := inTree_rootSplit_sib t₂ src sib splitKey
    rootId rootImg hrootType hrootCount hcell1
  refine {
    local_inv := ?_, i2_high := ?_, i2_range := ?_,
    i2_sep_range := ?_,
    i1_unique := ?_, i3_link := ?_, i3_end := ?_,
    i4_levels := ?_ }
  · intro x l hh d hx
    rcases hdecomp hx with ⟨e1, -, -, -⟩ | ⟨e1, -, -, -⟩ |
      ⟨e1, -, -, -⟩
    · rw [e1, hTimgRoot]
      exact hrootLoc
    · rw [e1, hTimgSrc]
      exact hmid.local_inv src none none 0 hsrcT2
    · rw [e1, hTimgSib]
      exact hmid.sib_local
  · intro x l hh d hx
    rcases hdecomp hx with ⟨e1, -, e3, -⟩ | ⟨e1, -, e3, -⟩ |
      ⟨e1, -, e3, -⟩
    · rw [e3]
      show (TreePage.highKey
        ((t₂.installRootTree rootId rootImg).imgOf x)).isEmpty
      rw [e1, hTimgRoot, hrootHigh]
      decide
    · rw [e3]
      show TreePage.highKey
          ((t₂.installRootTree rootId rootImg).imgOf x) =
        splitKey
      rw [e1, hTimgSrc]
      exact hmid.src_high
    · rw [e3]
      show (TreePage.highKey
        ((t₂.installRootTree rootId rootImg).imgOf x)).isEmpty
      rw [e1, hTimgSib]
      exact hmid.sib_high_end none 0 hsrcT2
  · intro x l hh d hx hty k hk
    rcases hdecomp hx with ⟨e1, -, -, -⟩ | ⟨e1, e2, e3, -⟩ |
      ⟨e1, e2, e3, -⟩
    · rw [e1, hTimgRoot, hrootType] at hty
      cases hty
    · rw [e2, e3]
      rw [e1, hTimgSrc] at hk
      exact hmid.src_range none none 0 hsrcT2 k hk
    · rw [e2, e3]
      rw [e1, hTimgSib] at hk
      have hsib := hmid.sib_range none none 0 hsrcT2 k hk
      refine ⟨?_, trivial⟩
      rcases hsib.1 with he | hlt
      · rw [he]
        have hself : compareBytes k k = 0 := compareBytes_self k
        show compareBytes k k ≤ 0
        omega
      · have hlt' : compareBytes splitKey k < 0 := hlt
        show compareBytes splitKey k ≤ 0
        omega
  · intro x l hh d hx hty i hi1 hi2
    rcases hdecomp hx with ⟨e1, e2, e3, -⟩ | ⟨e1, -, -, -⟩ |
      ⟨e1, -, -, -⟩
    · rw [e1, hTimgRoot, hrootCount] at hi2
      have hi : i = 1 := by omega
      subst hi
      rw [e2, e3, e1, hTimgRoot, hcell1.2]
      exact ⟨trivial, trivial⟩
    · rw [e1, hTimgSrc, hsrcLeaf] at hty
      cases hty
    · rw [e1, hTimgSib, hmid.sib_type] at hty
      cases hty
  · intro x₁ l₁ hh₁ d₁ x₂ l₂ hh₂ d₂ hx₁ hx₂ ht₁ ht₂ hne k
      hk₁ hk₂
    rcases hdecomp hx₁ with ⟨e1, -, -, -⟩ | ⟨e1, -, -, -⟩ |
      ⟨e1, -, -, -⟩
    · rw [e1, hTimgRoot, hrootType] at ht₁
      cases ht₁
    · rcases hdecomp hx₂ with ⟨e2, -, -, -⟩ | ⟨e2, -, -, -⟩ |
        ⟨e2, -, -, -⟩
      · rw [e2, hTimgRoot, hrootType] at ht₂
        cases ht₂
      · exact (hne (e1.trans e2.symm)).elim
      · rw [e1, hTimgSrc] at hk₁
        rw [e2, hTimgSib] at hk₂
        have hlt : KeyLt k k := hmid.sib_disjoint k hk₂ k hk₁
        have hlt' : compareBytes k k < 0 := hlt
        rw [compareBytes_self k] at hlt'
        exact absurd hlt' (by omega)
    · rcases hdecomp hx₂ with ⟨e2, -, -, -⟩ | ⟨e2, -, -, -⟩ |
        ⟨e2, -, -, -⟩
      · rw [e2, hTimgRoot, hrootType] at ht₂
        cases ht₂
      · rw [e1, hTimgSib] at hk₁
        rw [e2, hTimgSrc] at hk₂
        have hlt : KeyLt k k := hmid.sib_disjoint k hk₁ k hk₂
        have hlt' : compareBytes k k < 0 := hlt
        rw [compareBytes_self k] at hlt'
        exact absurd hlt' (by omega)
      · exact (hne (e1.trans e2.symm)).elim
  · intro x l hh d hx q hlink hq0
    rcases hdecomp hx with ⟨e1, -, -, -⟩ | ⟨e1, -, -, e4⟩ |
      ⟨e1, -, -, -⟩
    · rw [e1, hTimgRoot, hrootLink] at hlink
      exact (hq0 hlink.symm).elim
    · rw [e1, hTimgSrc] at hlink
      have hq : q = sib := hlink.symm.trans hsrcLink
      subst hq
      rw [e4]
      refine ⟨none, ?_, ?_⟩
      · rw [e1, hhkSrc]
        exact hstepSib
      · rw [hTimgSib, e1, hTimgSrc]
        exact hmid.sib_level none none 0 hsrcT2
    · rw [e1, hTimgSib] at hlink
      obtain ⟨_h₂, hder, _hlev⟩ := hmid.sib_i3 none none 0 hsrcT2 q
        hlink hq0
      have hz := inTree_depth_zero hder
      cases hz.2.1
  · intro x l d hx
    rcases hdecomp hx with ⟨e1, -, -, -⟩ | ⟨e1, -, e3, -⟩ |
      ⟨e1, -, -, -⟩
    · rw [e1, hTimgRoot]
      exact hrootLink
    · cases e3
    · rw [e1, hTimgSib]
      by_cases hq : TreePage.rightLink (t₂.imgOf sib) = 0
      · exact hq
      · obtain ⟨_h₂, hder, _hlev⟩ := hmid.sib_i3 none none 0 hsrcT2 _
          (rfl : TreePage.rightLink (t₂.imgOf sib) =
            TreePage.rightLink (t₂.imgOf sib)) hq
        have hz := inTree_depth_zero hder
        cases hz.2.1
  · intro x l hh d hx
    rcases hdecomp hx with ⟨e1, -, -, e4⟩ | ⟨e1, -, -, e4⟩ |
      ⟨e1, -, -, e4⟩
    · have eL : TreePage.level
          ((t₂.installRootTree rootId rootImg).imgOf x) =
          TreePage.level rootImg := by
        rw [e1]
        exact congrArg TreePage.level hTimgRoot
      have eR : TreePage.level
          ((t₂.installRootTree rootId rootImg).imgOf
            (t₂.installRootTree rootId rootImg).root) =
          TreePage.level rootImg := by
        rw [AbsTree.installRootTree_root]
        exact congrArg TreePage.level hTimgRoot
      simp [e4, eL, eR]
    · rw [e1, e4, hTimgSrc, AbsTree.installRootTree_root,
        hTimgRoot, hrootLevel]
    · rw [e1, e4, hTimgSib, AbsTree.installRootTree_root,
        hTimgRoot, hmid.sib_level none none 0 hsrcT2, hrootLevel]

-- ------------------------------------------------------------------
-- Item 5, step (ii): page-level posting facts
-- ------------------------------------------------------------------

/-- The cell size of the newly inserted internal cell at its
slot offset in the `insertFinal` image, at an arbitrary
position: exactly the content size.  (The computation inside
`insertInternalCell_roundtrip`, restated for reuse.) -/
theorem cellSizeAt_insertFinal_new_internal (img : PageImage)
    (pos : Nat) (key : ByteArray) (child : PageId)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.internal)
    (hpos : pos ≤ TreePage.cellCount img)
    (hk : key.size < 65536)
    (hfree : (internalContent key child).size + slotSize ≤
      TreePage.freeSpace img) :
    TreePage.cellSizeAt
        (insertFinal img pos (internalContent key child))
        (TreePage.contentStart img -
          (internalContent key child).size) =
      (internalContent key child).size := by
  obtain ⟨hl0, -⟩ := loadU16_insertFinal_ns img pos
    (internalContent key child) hinv hpos hfree (by
      have hio : internalCellOverhead = 10 := rfl
      rw [size_internalContent]; omega)
  rw [loadU16_internalContent_zero] at hl0
  rw [TreePage.cellSizeAt_internal _ _
    (by rw [type_insertFinal img pos _ hinv hfree]; exact htype),
    hl0, toNat_toUInt16_of_lt hk, size_internalContent]

/- `CellInv` is preserved by an `insertFinal` internal
insertion at an arbitrary position (the no-compaction
branch); the internal analogue of `cellInv_insertFinal`. -/
set_option maxHeartbeats 1000000 in
theorem cellInv_insertFinal_internal (img : PageImage)
    (pos : Nat) (key : ByteArray) (child : PageId)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.internal)
    (hpos : pos ≤ TreePage.cellCount img)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : key.size < 65536)
    (hfree : (internalContent key child).size + slotSize ≤
      TreePage.freeSpace img) :
    TreePage.CellInv
      (insertFinal img pos (internalContent key child)) := by
  have hfree' : (internalContent key child).size + 2 ≤
      TreePage.contentStart img - (TreePage.slotsBegin img +
        2 * TreePage.cellCount img) := hfree
  have hcc := cellCount_insertFinal img pos
    (internalContent key child) hinv hfree hcount
  have hcs := contentStart_insertFinal img pos
    (internalContent key child) hinv
  refine ⟨size_insertFinal img _ _ hinv, ?_, ?_, ?_⟩
  · rw [slotsBegin_insertFinal' img _ _ hinv hpos hfree, hcc, hcs]
    have h1 : TreePage.slotsBegin img + 2 * TreePage.cellCount img ≤
        TreePage.contentStart img := hinv.slots_le
    simp only [slotSize_mul]
    omega
  · rw [hcs]
    have h2 := hinv.content_le
    omega
  · intro t ht
    rw [hcc] at ht
    have ht' : t ≤ TreePage.cellCount img := by omega
    have hslot := slotOffset_insertFinal img pos
      (internalContent key child) hinv hpos hfree t ht'
    by_cases htp : t = pos
    · rw [htp, if_pos rfl] at hslot
      refine ⟨?_, ?_⟩
      · rw [htp, hcs, hslot]
        exact Nat.le_refl _
      · rw [htp, hslot,
          cellSizeAt_insertFinal_new_internal img pos key child
            hinv htype hpos hk hfree]
        have h2 := hinv.content_le
        omega
    · by_cases hshift : pos < t ∧ t ≤ TreePage.cellCount img
      · rw [if_neg htp, if_pos hshift] at hslot
        have ht1 : t - 1 < TreePage.cellCount img := by omega
        obtain ⟨hlo, hhi⟩ := hinv.cells_in (t - 1) ht1
        have hsz : TreePage.cellSizeAt (insertFinal img pos
              (internalContent key child))
              (TreePage.slotOffset img (t - 1)) =
            TreePage.cellSizeAt img
              (TreePage.slotOffset img (t - 1)) :=
          TreePage.cellSizeAt_eq_of_bytes
            (type_insertFinal img pos _ hinv hfree)
            (loadU16_insertFinal img pos _ hinv hpos hfree _ hlo)
            (loadU16_insertFinal img pos _ hinv hpos hfree _
              (Nat.le_trans hlo (Nat.le_add_right _ _)))
        refine ⟨?_, ?_⟩
        · rw [hcs, hslot]
          have hle : TreePage.contentStart img -
              (internalContent key child).size ≤
              TreePage.contentStart img :=
            Nat.sub_le _ _
          exact Nat.le_trans hle hlo
        · rw [hslot, hsz]
          exact hhi
      · rw [if_neg htp, if_neg hshift] at hslot
        have htlt : t < TreePage.cellCount img := by omega
        obtain ⟨hlo, hhi⟩ := hinv.cells_in t htlt
        have hsz : TreePage.cellSizeAt (insertFinal img pos
              (internalContent key child))
              (TreePage.slotOffset img t) =
            TreePage.cellSizeAt img (TreePage.slotOffset img t) :=
          TreePage.cellSizeAt_eq_of_bytes
            (type_insertFinal img pos _ hinv hfree)
            (loadU16_insertFinal img pos _ hinv hpos hfree _ hlo)
            (loadU16_insertFinal img pos _ hinv hpos hfree _
              (Nat.le_trans hlo (Nat.le_add_right _ _)))
        refine ⟨?_, ?_⟩
        · rw [hcs, hslot]
          have hle : TreePage.contentStart img -
              (internalContent key child).size ≤
              TreePage.contentStart img :=
            Nat.sub_le _ _
          exact Nat.le_trans hle hlo
        · rw [hslot, hsz]
          exact hhi

/-- Pairwise-ness of a list with an element inserted at a
take/drop split, given the neighbour conditions. -/
theorem pairwise_insert_middle {R : α → α → Prop} (l : List α)
    (n : Nat) (x : α) (h : l.Pairwise R)
    (h1 : ∀ y ∈ l.take n, R y x) (h2 : ∀ y ∈ l.drop n, R x y) :
    (l.take n ++ x :: l.drop n).Pairwise R := by
  have hpair := List.pairwise_append.mp
    (List.take_append_drop n l ▸ h)
  refine List.pairwise_append.mpr ⟨hpair.1, ?_, ?_⟩
  · exact List.pairwise_cons.mpr
      ⟨h2, hpair.2.1⟩
  · intro a ha b hb
    cases List.mem_cons.mp hb with
    | inl hbx =>
      rw [hbx] at *
      exact h1 a ha
    | inr hbd =>
      exact pairwise_take_lt_drop l n h a ha b hbd

/- The full page-local invariant is preserved by a
successful no-compaction `insertInternalCell` at slot
`pos ≥ 1`: format invariant by `cellInv_insertFinal_internal`,
shape by type/level preservation, separator sortedness by
`sepSeq_insertInternalCell` and the neighbour conditions. -/
set_option maxHeartbeats 1000000 in
theorem pageLocalInv_insertInternalCell (img : PageImage)
    (pos : Nat) (key : ByteArray) (child : PageId)
    (h : PageLocalInv img)
    (htype : TreePage.type img = PageType.internal)
    (hpos : pos ≤ TreePage.cellCount img) (hpos1 : 1 ≤ pos)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : key.size < 65536)
    (hfree : (internalContent key child).size + slotSize ≤
      TreePage.freeSpace img)
    (h1 : ∀ y ∈ (sepKeys img).take (pos - 1), KeyLt y key)
    (h2 : ∀ y ∈ (sepKeys img).drop (pos - 1), KeyLt key y)
    (img' : PageImage)
    (himg' : TreePage.insertInternalCell img pos key child =
      some img') :
    PageLocalInv img' := by
  obtain ⟨hinv, hshape, hleaf, hint⟩ := h
  have hfin : img' = insertFinal img pos
      (internalContent key child) := by
    have hr := (insertInternalCell_roundtrip img pos key child
      hinv htype hpos hcount hk hfree).1
    rw [hr] at himg'
    exact (Option.some.inj himg').symm
  have htype' : TreePage.type img' = PageType.internal :=
    (congrArg TreePage.type hfin).trans
      ((type_insertFinal img pos _ hinv hfree).trans htype)
  have hlevel' : TreePage.level img' = TreePage.level img :=
    (congrArg TreePage.level hfin).trans
      (level_insertFinal img pos _ hinv hpos hfree)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg TreePage.CellInv hfin).mpr
      (cellInv_insertFinal_internal img pos key child hinv htype
        hpos hcount hk hfree)
  · constructor
    · intro ht
      rw [htype'] at ht
      cases ht
    · intro _
      rw [hlevel']
      exact hshape.2 htype
  · intro ht
    rw [htype'] at ht
    cases ht
  · intro _
    have hseq := (sepSeq_insertInternalCell img pos key child
      hinv htype hpos hpos1 hcount hk hfree img' himg').1
    have hkeys : sepKeys img' =
        (sepKeys img).take (pos - 1) ++ key ::
          (sepKeys img).drop (pos - 1) := by
      show (sepSeq img').map Prod.fst =
        ((sepSeq img).map Prod.fst).take (pos - 1) ++ key ::
          ((sepSeq img).map Prod.fst).drop (pos - 1)
      rw [hseq, List.map_append, List.map_cons, List.map_take,
        List.map_drop]
    show (sepKeys img').Pairwise KeyLt
    rw [hkeys]
    exact pairwise_insert_middle (sepKeys img) (pos - 1) key
      (hint htype) h1 h2

-- ------------------------------------------------------------------
-- Item 6: root split (internal-root case)
--
-- The leaf-root case above (`treeInv_root_split`) enumerates
-- the installed tree's derivations directly, because the two
-- children of the new root are leaves.  When the pre-split
-- root is INTERNAL, the split source `src` and its sibling
-- `sib` carry whole subtrees, and the installed tree's
-- derivations below the new root are exactly the derivations
-- of those subtrees RE-BASED: a node of `src`'s subtree keeps
-- the bounds/depth the `SubTree` relation assigns it when
-- `src` itself is started at `(none, some splitKey)` at
-- depth 1 (its installed bounds), and a node of `sib`'s
-- subtree those assigned when `sib` is started at
-- `(some splitKey, none)` at depth 1.  The re-basing is the
-- substance of the case: along the rightmost spine of `src`'s
-- subtree the routed high bound changes from `none` (in the
-- mid-split tree `t₂`, whose root is still `src`) to
-- `some splitKey`, which is exactly the stored high key those
-- spine pages already carry (pre-split, each was bounded on
-- the right by the separator that became the split key, or by
-- a separator inside its own subtree).  `TreeInvMid` cannot
-- express this: it is leaf-specific (`sib_type` demands a
-- leaf sibling, `src_range`/`sib_range` are leaf-key facts,
-- and its `i2_high` exemption covers `src` alone, not the
-- spine below it).  So the internal case carries its own
-- mid-split bundle, `TreeInvMidInternal` below: every field
-- of `TreeInv` relativised to the re-based subtree predicate
-- `InSplitSubtree`, with the parent-relative components of
-- `TreeInvMid` discharged by the relativisation itself — at
-- the root there is no parent, `src`'s old bounds are
-- `(none, none)`, and the re-based starting bounds
-- `(none, some splitKey)` / `(some splitKey, none)` are
-- precisely the bounds the new root assigns, so no
-- disjunction or exemption form is needed anywhere.
-- ------------------------------------------------------------------

/-- Membership in one of the two re-based subtrees of a root
split: derivations from `src` started at its installed
bounds `(none, some splitKey)` at depth 1, or derivations
from `sib` started at `(some splitKey, none)` at depth 1.
These are exactly the non-root derivations of the installed
tree (see `inTree_rootSplitInternal_decomp`). -/
def InSplitSubtree (t : AbsTree) (src sib : PageId)
    (splitKey : ByteArray) :
    PageId → Option ByteArray → Option ByteArray → Nat → Prop :=
  fun x l hh d =>
    SubTree t src none (some splitKey) 1 x l hh d ∨
    SubTree t sib (some splitKey) none 1 x l hh d

/-- **The mid-split invariant for an internal root split.**
`TreeInv` relativised to `InSplitSubtree`: the state `t`
(rooted at the split source `src`, with the fresh sibling
`sib` linked from `src` but not yet reachable from any
parent) satisfies every `TreeInv` field for the re-based
derivations of the two subtrees.  This is the internal
analogue of `TreeInvMid`; unlike `TreeInvMid` it needs no
exemptions, because the relativised derivations already
carry the installed bounds — in particular `i2_high` holds
for `src` itself (at `some splitKey`, by `SubTree.refl`) and
for every page on its subtree's rightmost spine, whose
stored high key is the key its re-based routed bound names. -/
structure TreeInvMidInternal (t : AbsTree) (src sib : PageId)
    (splitKey : ByteArray) : Prop where
  local_inv : ∀ x l hh d,
    InSplitSubtree t src sib splitKey x l hh d →
    PageLocalInv (t.imgOf x)
  i2_high : ∀ x l hh d,
    InSplitSubtree t src sib splitKey x l hh d →
    (match hh with
     | some h => TreePage.highKey (t.imgOf x) = h
     | none => (TreePage.highKey (t.imgOf x)).isEmpty)
  i2_range : ∀ x l hh d,
    InSplitSubtree t src sib splitKey x l hh d →
    TreePage.type (t.imgOf x) = PageType.leaf →
    ∀ k ∈ leafKeys (t.imgOf x), InRange k l hh
  i2_sep_range : ∀ x l hh d,
    InSplitSubtree t src sib splitKey x l hh d →
    TreePage.type (t.imgOf x) = PageType.internal →
    ∀ i, 1 ≤ i → i < TreePage.cellCount (t.imgOf x) →
    InRange (TreePage.internalCell (t.imgOf x) i).key l hh
  i1_unique : ∀ x₁ l₁ hh₁ d₁ x₂ l₂ hh₂ d₂,
    InSplitSubtree t src sib splitKey x₁ l₁ hh₁ d₁ →
    InSplitSubtree t src sib splitKey x₂ l₂ hh₂ d₂ →
    TreePage.type (t.imgOf x₁) = PageType.leaf →
    TreePage.type (t.imgOf x₂) = PageType.leaf → x₁ ≠ x₂ →
    ∀ k, k ∈ leafKeys (t.imgOf x₁) → k ∉ leafKeys (t.imgOf x₂)
  i3_link : ∀ x l hh d,
    InSplitSubtree t src sib splitKey x l hh d →
    ∀ id₂, TreePage.rightLink (t.imgOf x) = id₂ → id₂ ≠ 0 →
    ∃ high₂, InSplitSubtree t src sib splitKey id₂
        (some (TreePage.highKey (t.imgOf x))) high₂ d ∧
      TreePage.level (t.imgOf id₂) = TreePage.level (t.imgOf x)
  i3_end : ∀ x l d,
    InSplitSubtree t src sib splitKey x l none d →
    TreePage.rightLink (t.imgOf x) = 0
  i4_levels : ∀ x l hh d,
    InSplitSubtree t src sib splitKey x l hh d →
    (TreePage.level (t.imgOf x)).toNat + d =
      (TreePage.level (t.imgOf src)).toNat + 1

/-- `SubTree` derivations transport across `installRootTree`
when no derivation in the family reaches the fresh root id:
every step's parent is itself the target of a prefix
derivation, hence is not `rootId`, hence keeps its image. -/
theorem subTree_installRootTree {t₂ : AbsTree} {u : PageId}
    {lu hu : Option ByteArray} {du : Nat}
    {rootId : PageId} {rootImg : PageImage}
    (hfresh : ∀ {x l hh d},
      SubTree t₂ u lu hu du x l hh d → x ≠ rootId)
    {x lx hx dx} (h : SubTree t₂ u lu hu du x lx hx dx) :
    SubTree (t₂.installRootTree rootId rootImg) u lu hu du
      x lx hx dx := by
  induction h with
  | refl => exact SubTree.refl
  | @step p lp hp dp i hsub htype hi ih =>
    have hpne : p ≠ rootId := hfresh hsub
    have himg : (t₂.installRootTree rootId rootImg).imgOf p =
        t₂.imgOf p :=
      AbsTree.installRootTree_imgOf_ne _ _ _ hpne
    have htype' : TreePage.type
        ((t₂.installRootTree rootId rootImg).imgOf p) =
        PageType.internal := by
      rw [himg]; exact htype
    have hi' : i < TreePage.cellCount
        ((t₂.installRootTree rootId rootImg).imgOf p) := by
      rw [himg]; exact hi
    rw [← himg]
    exact SubTree.step ih htype' hi'

/-- Forward direction of the internal-root characterisation:
every re-based subtree derivation of the mid-split tree is a
derivation of the installed tree, at the same bounds and
depth. -/
theorem inTree_installRootTree_of_inSplitSubtree (t₂ : AbsTree)
    (src sib : PageId) (splitKey : ByteArray)
    (rootId : PageId) (rootImg : PageImage)
    (hfreshr : ∀ l hh d,
      ¬ InSplitSubtree t₂ src sib splitKey rootId l hh d)
    (hrootType : TreePage.type rootImg = PageType.internal)
    (hrootCount : TreePage.cellCount rootImg = 2)
    (hcell0 : (TreePage.internalCell rootImg 0).child = src)
    (hcell1 : (TreePage.internalCell rootImg 1).child = sib ∧
      (TreePage.internalCell rootImg 1).key = splitKey)
    {x l hh d}
    (h : InSplitSubtree t₂ src sib splitKey x l hh d) :
    InTree (t₂.installRootTree rootId rootImg) x l hh d := by
  have hfSrc : ∀ {y ly hy dy},
      SubTree t₂ src none (some splitKey) 1 y ly hy dy →
      y ≠ rootId := by
    intro y ly hy dy hy' he
    subst he
    exact hfreshr ly hy dy (Or.inl hy')
  have hfSib : ∀ {y ly hy dy},
      SubTree t₂ sib (some splitKey) none 1 y ly hy dy →
      y ≠ rootId := by
    intro y ly hy dy hy' he
    subst he
    exact hfreshr ly hy dy (Or.inr hy')
  rcases h with hsub | hsub
  · exact subTree_inTree
      (inTree_rootSplit_src t₂ src sib splitKey rootId rootImg
        hrootType hrootCount hcell0 hcell1.2)
      (subTree_installRootTree hfSrc hsub)
  · exact subTree_inTree
      (inTree_rootSplit_sib t₂ src sib splitKey rootId rootImg
        hrootType hrootCount hcell1)
      (subTree_installRootTree hfSib hsub)

/-- Decomposition of derivations in the internal root-split
tree: every derivation is the new root itself, or a re-based
subtree derivation of the mid-split tree.  The internal
analogue of `inTree_rootSplit_decomp`; there the two
non-root cases were single steps because `src` and `sib`
were leaves, here they are whole `SubTree` families. -/
theorem inTree_rootSplitInternal_decomp (t₂ : AbsTree)
    (src sib : PageId) (splitKey : ByteArray)
    (rootId : PageId) (rootImg : PageImage)
    (hfreshr : ∀ l hh d,
      ¬ InSplitSubtree t₂ src sib splitKey rootId l hh d)
    (hrootCount : TreePage.cellCount rootImg = 2)
    (hcell0 : (TreePage.internalCell rootImg 0).child = src)
    (hcell1 : (TreePage.internalCell rootImg 1).child = sib ∧
      (TreePage.internalCell rootImg 1).key = splitKey) :
    ∀ {x l hh d},
      InTree (t₂.installRootTree rootId rootImg) x l hh d →
      (x = rootId ∧ l = none ∧ hh = none ∧ d = 0) ∨
      InSplitSubtree t₂ src sib splitKey x l hh d := by
  have hTimgRoot : (t₂.installRootTree rootId rootImg).imgOf
      rootId = rootImg :=
    AbsTree.installRootTree_imgOf_self _ _ _
  intro x l hh d hx
  induction hx with
  | root =>
    exact Or.inl ⟨AbsTree.installRootTree_root _ _ _, rfl, rfl, rfl⟩
  | @child p lp hp dp i hpc htypep hip ih =>
    rcases ih with ⟨hpId, hlp, hhp, hdp⟩ | hfam
    · -- parent is the new root: i ∈ {0, 1}
      rw [hpId, hTimgRoot, hrootCount] at hip
      have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl
      · have e1 : (TreePage.internalCell
            ((t₂.installRootTree rootId rootImg).imgOf p)
            0).child = src := by
          rw [hpId, hTimgRoot]; exact hcell0
        have e2 : (if (0 : Nat) = 0 then lp else
            some (TreePage.internalCell
              ((t₂.installRootTree rootId rootImg).imgOf p)
              0).key) = none := by
          rw [if_pos rfl]; exact hlp
        have e3 : (if 0 + 1 < TreePage.cellCount
            ((t₂.installRootTree rootId rootImg).imgOf p) then
            some (TreePage.internalCell
              ((t₂.installRootTree rootId rootImg).imgOf p)
              (0 + 1)).key
            else hp) = some splitKey := by
          rw [hpId, hTimgRoot, hrootCount,
            if_pos (by decide : (0 : Nat) + 1 < 2)]
          show some (TreePage.internalCell rootImg 1).key =
            some splitKey
          rw [hcell1.2]
        have e4 : dp + 1 = 1 := by rw [hdp]
        rw [e1, e2, e3, e4]
        exact Or.inr (Or.inl SubTree.refl)
      · have e1 : (TreePage.internalCell
            ((t₂.installRootTree rootId rootImg).imgOf p)
            1).child = sib := by
          rw [hpId, hTimgRoot]; exact hcell1.1
        have e2 : (if (1 : Nat) = 0 then lp else
            some (TreePage.internalCell
              ((t₂.installRootTree rootId rootImg).imgOf p)
              1).key) = some splitKey := by
          rw [if_neg (by decide : ¬ ((1 : Nat) = 0)), hpId,
            hTimgRoot, hcell1.2]
        have e3 : (if 1 + 1 < TreePage.cellCount
            ((t₂.installRootTree rootId rootImg).imgOf p) then
            some (TreePage.internalCell
              ((t₂.installRootTree rootId rootImg).imgOf p)
              (1 + 1)).key
            else hp) = none := by
          rw [hpId, hTimgRoot, hrootCount,
            if_neg (by decide : ¬ ((1 : Nat) + 1 < 2))]
          exact hhp
        have e4 : dp + 1 = 1 := by rw [hdp]
        rw [e1, e2, e3, e4]
        exact Or.inr (Or.inr SubTree.refl)
    · -- parent is in one of the re-based subtrees: the child
      -- step is a `SubTree` step of the mid-split tree, since
      -- the parent is not the fresh root and keeps its image.
      have hpne : p ≠ rootId := by
        intro he
        rw [he] at hfam
        exact hfreshr lp hp dp hfam
      have himg : (t₂.installRootTree rootId rootImg).imgOf p =
          t₂.imgOf p :=
        AbsTree.installRootTree_imgOf_ne _ _ _ hpne
      rw [himg] at htypep hip ⊢
      rcases hfam with hsub | hsub
      · exact Or.inr (Or.inl (SubTree.step hsub htypep hip))
      · exact Or.inr (Or.inr (SubTree.step hsub htypep hip))

/-- **Item 6: root split, internal-root case.**  Installing
the new root over the mid-split state of an INTERNAL split
preserves `TreeInv` itself.  The hypothesis shape mirrors
`treeInv_root_split` (the leaf-root case): the mid-split
bundle for the split page and its sibling, the split source
still the root of `t₂` (carried inside the bundle's
relativisation: `src`'s re-based derivation starts from
`t₂`'s pages as they stand), the sibling linked from `src`,
freshness of the new root id against every re-based subtree
derivation, and `Tree.installRoot`'s page postconditions for
`rootImg` (two-cell internal page at level `src.level + 1`,
slot 0 at `src`, slot 1 at `sib` under `splitKey`, empty
high key, right link `0`).  The leaf case's `hfreshSib`
(`sib` unreachable in `t₂`) is not needed here and does not
hold in the relativised reading: `sib`'s subtree derivations
are `SubTree` derivations of `t₂`, not `InTree` ones, and
the assembly never asks whether `sib` is `InTree`-reachable
in `t₂`. -/
theorem treeInv_root_split_internal (t₂ : AbsTree)
    (src sib : PageId) (splitKey : ByteArray)
    (hmid : TreeInvMidInternal t₂ src sib splitKey)
    (hroot : t₂.root = src)
    (hsrcInternal :
      TreePage.type (t₂.imgOf src) = PageType.internal)
    (hsrcLink : TreePage.rightLink (t₂.imgOf src) = sib)
    (rootId : PageId)
    (rootImg : PageImage)
    (hfreshr : ∀ l hh d,
      ¬ InSplitSubtree t₂ src sib splitKey rootId l hh d)
    (hrootLoc : PageLocalInv rootImg)
    (hrootType : TreePage.type rootImg = PageType.internal)
    (hrootLevel : (TreePage.level rootImg).toNat =
      (TreePage.level (t₂.imgOf src)).toNat + 1)
    (hrootCount : TreePage.cellCount rootImg = 2)
    (hcell0 : (TreePage.internalCell rootImg 0).child = src)
    (hcell1 : (TreePage.internalCell rootImg 1).child = sib ∧
      (TreePage.internalCell rootImg 1).key = splitKey)
    (hrootHigh : TreePage.highKey rootImg = ByteArray.empty)
    (hrootLink : TreePage.rightLink rootImg = 0) :
    TreeInv (t₂.installRootTree rootId rootImg) := by
  have hTimgRoot : (t₂.installRootTree rootId rootImg).imgOf
      rootId = rootImg :=
    AbsTree.installRootTree_imgOf_self _ _ _
  have hdecomp : ∀ {x l hh d},
      InTree (t₂.installRootTree rootId rootImg) x l hh d →
      (x = rootId ∧ l = none ∧ hh = none ∧ d = 0) ∨
      InSplitSubtree t₂ src sib splitKey x l hh d :=
    inTree_rootSplitInternal_decomp t₂ src sib splitKey
      rootId rootImg hfreshr hrootCount hcell0 hcell1
  have hfwd : ∀ {x l hh d},
      InSplitSubtree t₂ src sib splitKey x l hh d →
      InTree (t₂.installRootTree rootId rootImg) x l hh d :=
    fun h => inTree_installRootTree_of_inSplitSubtree t₂ src
      sib splitKey rootId rootImg hfreshr hrootType hrootCount
      hcell0 hcell1 h
  have himgOf : ∀ {x l hh d},
      InSplitSubtree t₂ src sib splitKey x l hh d →
      (t₂.installRootTree rootId rootImg).imgOf x =
        t₂.imgOf x := by
    intro x l hh d hfam
    apply AbsTree.installRootTree_imgOf_ne
    intro he
    subst he
    exact hfreshr l hh d hfam
  refine {
    local_inv := ?_, i2_high := ?_, i2_range := ?_,
    i2_sep_range := ?_,
    i1_unique := ?_, i3_link := ?_, i3_end := ?_,
    i4_levels := ?_ }
  · intro x l hh d hx
    rcases hdecomp hx with ⟨e1, -, -, -⟩ | hfam
    · rw [e1, hTimgRoot]
      exact hrootLoc
    · rw [himgOf hfam]
      exact hmid.local_inv x l hh d hfam
  · intro x l hh d hx
    rcases hdecomp hx with ⟨e1, -, e3, -⟩ | hfam
    · rw [e3]
      show (TreePage.highKey
        ((t₂.installRootTree rootId rootImg).imgOf x)).isEmpty
      rw [e1, hTimgRoot, hrootHigh]
      decide
    · rw [himgOf hfam]
      exact hmid.i2_high x l hh d hfam
  · intro x l hh d hx hty k hk
    rcases hdecomp hx with ⟨e1, -, -, -⟩ | hfam
    · rw [e1, hTimgRoot, hrootType] at hty
      cases hty
    · rw [himgOf hfam] at hty hk
      exact hmid.i2_range x l hh d hfam hty k hk
  · intro x l hh d hx hty i hi1 hi2
    rcases hdecomp hx with ⟨e1, e2, e3, -⟩ | hfam
    · rw [e1, hTimgRoot] at hty
      have hi : i = 1 := by
        rw [e1, hTimgRoot, hrootCount] at hi2; omega
      subst hi
      rw [e2, e3, e1, hTimgRoot, hcell1.2]
      exact ⟨trivial, trivial⟩
    · rw [himgOf hfam] at hty hi2
      rw [himgOf hfam]
      exact hmid.i2_sep_range x l hh d hfam hty i hi1 hi2
  · intro x₁ l₁ hh₁ d₁ x₂ l₂ hh₂ d₂ hx₁ hx₂ ht₁ ht₂ hne k
      hk₁ hk₂
    rcases hdecomp hx₁ with ⟨e1, -, -, -⟩ | hfam₁
    · rw [e1, hTimgRoot, hrootType] at ht₁
      cases ht₁
    · rcases hdecomp hx₂ with ⟨e2, -, -, -⟩ | hfam₂
      · rw [e2, hTimgRoot, hrootType] at ht₂
        cases ht₂
      · rw [himgOf hfam₁] at ht₁ hk₁
        rw [himgOf hfam₂] at ht₂ hk₂
        exact hmid.i1_unique x₁ l₁ hh₁ d₁ x₂ l₂ hh₂ d₂ hfam₁
          hfam₂ ht₁ ht₂ hne k hk₁ hk₂
  · intro x l hh d hx q hlink hq0
    rcases hdecomp hx with ⟨e1, -, -, -⟩ | hfam
    · rw [e1, hTimgRoot, hrootLink] at hlink
      exact (hq0 hlink.symm).elim
    · rw [himgOf hfam] at hlink
      obtain ⟨h₂, hfam₂, hlev⟩ := hmid.i3_link x l hh d hfam q
        hlink hq0
      refine ⟨h₂, ?_, ?_⟩
      · rw [himgOf hfam]
        exact hfwd hfam₂
      · rw [himgOf hfam₂, himgOf hfam]
        exact hlev
  · intro x l d hx
    rcases hdecomp hx with ⟨e1, -, -, -⟩ | hfam
    · rw [e1, hTimgRoot]
      exact hrootLink
    · rw [himgOf hfam]
      exact hmid.i3_end x l d hfam
  · intro x l hh d hx
    rcases hdecomp hx with ⟨e1, -, -, e4⟩ | hfam
    · have eL : TreePage.level
          ((t₂.installRootTree rootId rootImg).imgOf x) =
          TreePage.level rootImg := by
        rw [e1]
        exact congrArg TreePage.level hTimgRoot
      have eR : TreePage.level
          ((t₂.installRootTree rootId rootImg).imgOf
            (t₂.installRootTree rootId rootImg).root) =
          TreePage.level rootImg := by
        rw [AbsTree.installRootTree_root]
        exact congrArg TreePage.level hTimgRoot
      simp [e4, eL, eR]
    · rw [himgOf hfam, AbsTree.installRootTree_root, hTimgRoot,
        hrootLevel]
      exact hmid.i4_levels x l hh d hfam

end JomoDB.Proofs

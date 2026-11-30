/-
Split page-image composition — Cluster C of Round 3 (Stage 2,
items 5/6).

STATUS AFTER ROUND 4 (2026-11-30): the three headline
ASSEMBLY theorems are now PROVED in this file:

1. `buildLeafImage_eq_buildFinal` / `leafSeq_buildLeafImage` —
   the leaf cell sequence of
   `Tree.buildLeafImage hk r cells begin end_` is exactly the
   slice of `cells` over `[begin, end_)`, under the genuine
   per-step hypotheses the loop needs (`BuildOk` below: at every
   step the current page satisfies `CellInv`, is a leaf, the
   key/value fit the u16 length fields, the count stays below
   65536, and the insertion takes `insertCell`'s no-compaction
   branch — the new cell fits the existing free gap), plus
   `hk.size ≤ maxKeySize` and `begin ≤ end_ ≤ cells.size`.  The
   loop *can* take the compact-first branch or return `none` for
   other inputs (e.g. an oversize cell into a fresh page returns
   `none`: `insertLeafCell_oversize_none` in PageCodec), so the
   unrestricted identity is false and the hypotheses are stated
   exactly as the code dictates, not idealised.  The proof goes
   through the named step function `buildStep` and
   `buildForIn_eq` (induction over the loop's range), bridged to
   the implementation's own lambda by `buildLeafImage_eq_buildStep`
   (the two step functions agree pointwise, by case analysis on
   the insert result, via `forIn_congr_list`).
2. `pageLocalInv_buildLeafImage` (and its `some`-form
   `pageLocalInv_buildLeafImage_some`) — the built page
   satisfies `PageLocalInv` when the slice is strictly sorted by
   `KeyLt`.
3. `splitLeaf_page_postconditions` — the two page images the
   two-way branch of `Tree.splitLeaf` builds (via
   `buildLeafImage`) realise, at the page-image level, the range
   postconditions of `splitLeafSeq_ranges`: left page keys in
   `[low, splitKey)`, right page keys in `[splitKey, oldHigh)`,
   with the high keys and right links exactly as `splitLeaf`
   assigns them.  (`splitLeaf` itself is an IO operation over
   page guards; the statement is over its two pure
   `buildLeafImage` outputs, which are the page images it
   installs with `setBytes`.)  One honest weakening: the right
   page's lower bound is stated as
   `y.1 = splitKey ∨ KeyLt splitKey y.1` rather than
   `KeyLe splitKey y.1`, because `KeyLe k k` is
   `compareBytes k k ≤ 0`, whose proof is the `compareBytes`
   order theory owed by Cluster B; the disjunction is exactly
   what sortedness gives without it.
4. The compact-first round trips
   (`insertLeafCell_roundtrip_compact` /
   `insertInternalCell_roundtrip_compact`) were already proved
   by the compact worker in `Proofs/PageCodec.lean`; they are
   *not* re-proved here.  See the verification note at the end
   of this file's header in the round report: both theorems
   characterise the compact-first branch of `insertCell` as
   `insertFinal` applied to the compacted page, with the same
   read-back / count / preservation clauses as the
   no-compaction round trips, stated against the original page
   via `compact_roundtrip`.

Everything is proved inside this module; no existing module is
modified.  Auxiliary lemmas that arguably belong in the base
(`cellInv_insertFinal_append`, `cellInv_splitBaseImage`) are
proved here, per the cluster's ground rules.
-/
import Proofs.TreeInv
import Proofs.TreeCorrect
import Proofs.PageCodec

namespace JomoDB

namespace Proofs

open JomoDB.TreePage

-- ------------------------------------------------------------------
-- The slice of cells `buildLeafImage` inserts, as a list of pairs
-- ------------------------------------------------------------------

/-- The `(key, value)` pair of a leaf cell datum. -/
def pairOf (c : Tree.LeafData) : ByteArray × ByteArray :=
  (c.key, c.value)

/-- The cell sequence `Tree.buildLeafImage hk r cells begin end_`
inserts, in order: `cells[begin, end_)` as `(key, value)` pairs. -/
def slicePairs (cells : Array Tree.LeafData) (begin end_ : Nat) :
    List (ByteArray × ByteArray) :=
  ((cells.toList.drop begin).take (end_ - begin)).map pairOf

theorem slicePairs_length (cells : Array Tree.LeafData)
    (begin end_ : Nat) (h1 : begin ≤ end_) (h2 : end_ ≤ cells.size) :
    (slicePairs cells begin end_).length = end_ - begin := by
  unfold slicePairs
  rw [List.length_map, List.length_take, List.length_drop,
    Array.length_toList]
  omega

/-- The deterministic iterate of the build loop's successful
no-compaction steps: insert each pair, in order, at the current
end of the page (position = current cell count), where each
insertion is the explicit `insertFinal` form that PageCodec's
`insertLeafCell_roundtrip` identifies. -/
def buildFinal : PageImage → List (ByteArray × ByteArray) → PageImage
  | img, [] => img
  | img, c :: cs =>
    buildFinal (insertFinal img (TreePage.cellCount img)
      (leafContent c.1 c.2)) cs

/-- The per-step hypothesis the build loop needs at one step:
the current page is a `CellInv` leaf, the count and the
key/value sizes fit the u16 fields, and the new cell fits the
existing free gap — i.e. `insertCell` takes its no-compaction
branch at this step.  These are exactly the hypotheses of
`insertLeafCell_roundtrip` at position `cellCount img`. -/
def StepOk (img : PageImage) (c : ByteArray × ByteArray) : Prop :=
  TreePage.CellInv img ∧ TreePage.type img = PageType.leaf ∧
  TreePage.cellCount img + 1 < 65536 ∧ c.1.size < 65536 ∧
  c.2.size < 65536 ∧
  (leafContent c.1 c.2).size + slotSize ≤ TreePage.freeSpace img

/-- `BuildOk img cells`: `StepOk` holds at every step of
building `cells` onto `img`, where the page evolves by the
deterministic `insertFinal` iterate.  This is the precise form
of the inventory's "under the per-step no-overflow hypotheses":
if any step would compact or fail, `BuildOk` does not hold and
the theorems below say nothing (the loop then returns `none`
or takes the compact-first branch, which item 4's PageCodec
theorems characterise step-wise but which the split code's fit
checks are designed to avoid). -/
def BuildOk : PageImage → List (ByteArray × ByteArray) → Prop
  | _, [] => True
  | img, c :: cs =>
    StepOk img c ∧
    BuildOk (insertFinal img (TreePage.cellCount img)
      (leafContent c.1 c.2)) cs

-- ------------------------------------------------------------------
-- Auxiliary: CellInv of the split base image and under insertFinal
-- ------------------------------------------------------------------

theorem contentStart_setRightLink (img : PageImage) (r : PageId) :
    TreePage.contentStart (TreePage.setRightLink img r) =
      TreePage.contentStart img := by
  unfold TreePage.setRightLink TreePage.contentStart
  have e1 : offContentStart = 6 := rfl
  have e2 : offRightLink = 16 := rfl
  exact congrArg UInt16.toNat (loadU16_storeU64_ne _ _ _ _ (by omega))

theorem slotsBegin_setRightLink (img : PageImage) (r : PageId) :
    TreePage.slotsBegin (TreePage.setRightLink img r) =
      TreePage.slotsBegin img := by
  unfold TreePage.slotsBegin
  rw [highKeyLength_setRightLink]

/-- The split base image satisfies `CellInv` (its cell count is
0, so the cell-bounds field is vacuous; the header fields are
`init`'s, untouched by the right-link store at offset 16). -/
theorem cellInv_splitBaseImage (hk : ByteArray) (r : PageId)
    (hhk : hk.size ≤ maxKeySize) :
    TreePage.CellInv (splitBaseImage hk r) where
  size_eq := by
    show (TreePage.setRightLink (TreePage.init .leaf 0 hk) r).size =
      pageSize
    unfold TreePage.setRightLink
    rw [size_storeU64]
    exact TreePage.size_init .leaf 0 hk
  slots_le := by
    show TreePage.slotsBegin (TreePage.setRightLink
        (TreePage.init .leaf 0 hk) r) + slotSize *
        TreePage.cellCount (TreePage.setRightLink
          (TreePage.init .leaf 0 hk) r) ≤
      TreePage.contentStart (TreePage.setRightLink
        (TreePage.init .leaf 0 hk) r)
    rw [slotsBegin_setRightLink, cellCount_setRightLink,
      contentStart_setRightLink, TreePage.slotsBegin_init .leaf 0 hk hhk,
      init_cellCount .leaf 0 hk hhk, init_contentStart .leaf 0 hk hhk]
    have hm : maxKeySize = 1024 := rfl
    have hh : headerSize = 64 := rfl
    have hp : pageSize = 4096 := rfl
    omega
  content_le := by
    show TreePage.contentStart (TreePage.setRightLink
        (TreePage.init .leaf 0 hk) r) ≤ pageSize
    rw [contentStart_setRightLink, init_contentStart .leaf 0 hk hhk]
    exact Nat.le_refl pageSize
  cells_in := by
    intro i hi
    have hi' : i < TreePage.cellCount (TreePage.setRightLink
        (TreePage.init .leaf 0 hk) r) := hi
    rw [cellCount_setRightLink, init_cellCount .leaf 0 hk hhk] at hi'
    omega

/-- `slotsBegin` is preserved by `insertFinal` (it is
`headerSize + highKeyLength`, and the high-key length is). -/
theorem slotsBegin_insertFinal (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img) :
    TreePage.slotsBegin (insertFinal img pos content) =
      TreePage.slotsBegin img := by
  unfold TreePage.slotsBegin
  rw [highKeyLength_insertFinal img pos content hinv hpos hfree]

/-- The cell size of the newly inserted leaf cell, at its slot
offset in the `insertFinal` image: exactly the content size.
(The computation inside `insertLeafCell_roundtrip`, restated
for reuse.) -/
theorem cellSizeAt_insertFinal_new (img : PageImage)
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

/-- `CellInv` is preserved by the build loop's insertion step:
appending a leaf cell (at the current end) in the
no-compaction branch. -/
theorem cellInv_insertFinal_append (img : PageImage)
    (key value : ByteArray)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.leaf)
    (hk : key.size < 65536) (hv : value.size < 65536)
    (hfree : (leafContent key value).size + slotSize ≤
      TreePage.freeSpace img) :
    TreePage.CellInv (insertFinal img (TreePage.cellCount img)
      (leafContent key value)) := by
  have hfree' : (leafContent key value).size + 2 ≤
      TreePage.contentStart img - (TreePage.slotsBegin img +
        2 * TreePage.cellCount img) := hfree
  have hsize_le : (leafContent key value).size ≤
      TreePage.contentStart img := by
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
    (leafContent key value) hinv hfree hcount
  have hcs := contentStart_insertFinal img (TreePage.cellCount img)
    (leafContent key value) hinv
  refine ⟨size_insertFinal img _ _ hinv, ?_, ?_, ?_⟩
  · rw [slotsBegin_insertFinal img _ _ hinv (Nat.le_refl _) hfree, hcc,
      hcs]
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
    · -- the new cell: its offset is the new content start and
      -- its size is the content size
      have hoff : TreePage.slotOffset (insertFinal img
            (TreePage.cellCount img) (leafContent key value)) t =
          TreePage.contentStart img - (leafContent key value).size := by
        rw [htp, slotOffset_insertFinal img _ _ hinv (Nat.le_refl _)
          hfree _ (Nat.le_refl _), if_pos rfl]
      refine ⟨?_, ?_⟩
      · rw [hcs, hoff]
        exact Nat.le_refl _
      · rw [hoff, cellSizeAt_insertFinal_new img key value hinv htype
          hk hv hfree]
        have h2 := hinv.content_le
        omega
    · -- an old cell, unshifted (the insertion is at the end)
      have htlt : t < TreePage.cellCount img := by omega
      obtain ⟨hlo, hhi⟩ := hinv.cells_in t htlt
      have hslot : TreePage.slotOffset (insertFinal img
            (TreePage.cellCount img) (leafContent key value)) t =
          TreePage.slotOffset img t := by
        have h := slotOffset_insertFinal img (TreePage.cellCount img)
          (leafContent key value) hinv (Nat.le_refl _) hfree t (by omega)
        rw [if_neg htp, if_neg (by omega : ¬ (TreePage.cellCount img <
          t ∧ t ≤ TreePage.cellCount img))] at h
        exact h
      have hsz : TreePage.cellSizeAt (insertFinal img
            (TreePage.cellCount img) (leafContent key value))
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
-- Round 4 (Cluster C remainders): the three headline assemblies.
--
-- First the infrastructure the assemblies share: head-peeling of
-- `slicePairs`, and preservation of the page fields / cell
-- sequence under the deterministic `buildFinal` iterate.
-- ------------------------------------------------------------------

/-- Head-peeling of the slice: the first cell `buildLeafImage`
inserts over `[begin, end_)` is `cells[begin]`, and the rest is
the slice over `[begin+1, end_)`. -/
theorem slicePairs_cons (cells : Array Tree.LeafData) (begin end_ : Nat)
    (h1 : begin < end_) (h2 : end_ ≤ cells.size) :
    slicePairs cells begin end_ =
      pairOf cells[begin]! :: slicePairs cells (begin + 1) end_ := by
  have hlen : cells.toList.length = cells.size := Array.length_toList
  have hdrop : cells.toList.drop begin =
      (cells.toList)[begin]' (by omega) :: cells.toList.drop (begin + 1) :=
    List.drop_eq_getElem_cons (by omega)
  have hget : (cells.toList)[begin]' (by omega) = cells[begin]! := by
    rw [Array.getElem_toList, getElem!_pos]
  have hpair : pairOf ((cells.toList)[begin]' (by omega)) =
      pairOf cells[begin]! := by
    rw [hget]
  unfold slicePairs
  rw [hdrop, show end_ - begin = (end_ - (begin + 1)) + 1 from by omega,
    List.take_succ_cons, List.map_cons, hpair]

theorem slicePairs_empty (cells : Array Tree.LeafData) (n : Nat) :
    slicePairs cells n n = [] := by
  unfold slicePairs
  simp only [Nat.sub_self, List.take_zero, List.map_nil]

/-- One step of the `buildFinal` iterate (definitional). -/
theorem buildFinal_cons (img : PageImage) (c : ByteArray × ByteArray)
    (cs : List (ByteArray × ByteArray)) :
    buildFinal img (c :: cs) =
      buildFinal (insertFinal img (TreePage.cellCount img)
        (leafContent c.1 c.2)) cs := by
  rw [buildFinal]

/-- The cell count of the `buildFinal` iterate: one per cell. -/
theorem cellCount_buildFinal :
    ∀ (l : List (ByteArray × ByteArray)) (img : PageImage),
    BuildOk img l →
    TreePage.cellCount (buildFinal img l) =
      TreePage.cellCount img + l.length := by
  intro l
  induction l with
  | nil => intro img _; rfl
  | cons c cs ih =>
    intro img hbuild
    rw [BuildOk] at hbuild
    obtain ⟨hstep, hrest⟩ := hbuild
    have hcc := cellCount_insertFinal img (TreePage.cellCount img)
      (leafContent c.1 c.2) hstep.1 hstep.2.2.2.2.2 hstep.2.2.1
    rw [buildFinal_cons]
    rw [ih _ hrest, hcc, List.length_cons]
    omega

/-- `CellInv` of the `buildFinal` iterate. -/
theorem cellInv_buildFinal :
    ∀ (l : List (ByteArray × ByteArray)) (img : PageImage),
    TreePage.CellInv img → BuildOk img l →
    TreePage.CellInv (buildFinal img l) := by
  intro l
  induction l with
  | nil => intro _ hbase _; exact hbase
  | cons c cs ih =>
    intro img hbase hbuild
    rw [BuildOk] at hbuild
    obtain ⟨hstep, hrest⟩ := hbuild
    rw [buildFinal_cons]
    exact ih _ (cellInv_insertFinal_append img c.1 c.2 hstep.1
      hstep.2.1 hstep.2.2.2.1 hstep.2.2.2.2.1 hstep.2.2.2.2.2) hrest

/-- The type of the `buildFinal` iterate. -/
theorem type_buildFinal :
    ∀ (l : List (ByteArray × ByteArray)) (img : PageImage),
    BuildOk img l →
    TreePage.type (buildFinal img l) = TreePage.type img := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    intro img hbuild
    rw [BuildOk] at hbuild
    obtain ⟨hstep, hrest⟩ := hbuild
    rw [buildFinal_cons]
    rw [ih _ hrest, type_insertFinal img _ _ hstep.1 hstep.2.2.2.2.2]

/-- The level of the `buildFinal` iterate. -/
theorem level_buildFinal :
    ∀ (l : List (ByteArray × ByteArray)) (img : PageImage),
    BuildOk img l →
    TreePage.level (buildFinal img l) = TreePage.level img := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    intro img hbuild
    rw [BuildOk] at hbuild
    obtain ⟨hstep, hrest⟩ := hbuild
    rw [buildFinal_cons]
    rw [ih _ hrest, level_insertFinal img _ _ hstep.1 (Nat.le_refl _)
      hstep.2.2.2.2.2]

/-- The high key of the `buildFinal` iterate. -/
theorem highKey_buildFinal :
    ∀ (l : List (ByteArray × ByteArray)) (img : PageImage),
    BuildOk img l →
    TreePage.highKey (buildFinal img l) = TreePage.highKey img := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    intro img hbuild
    rw [BuildOk] at hbuild
    obtain ⟨hstep, hrest⟩ := hbuild
    rw [buildFinal_cons]
    rw [ih _ hrest, highKey_insertFinal img _ _ hstep.1 (Nat.le_refl _)
      hstep.2.2.2.2.2]

/-- The right link of the `buildFinal` iterate. -/
theorem rightLink_buildFinal :
    ∀ (l : List (ByteArray × ByteArray)) (img : PageImage),
    BuildOk img l →
    TreePage.rightLink (buildFinal img l) = TreePage.rightLink img := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    intro img hbuild
    rw [BuildOk] at hbuild
    obtain ⟨hstep, hrest⟩ := hbuild
    rw [buildFinal_cons]
    rw [ih _ hrest, rightLink_insertFinal img _ _ hstep.1 (Nat.le_refl _)
      hstep.2.2.2.2.2]

/-- The cell sequence of the `buildFinal` iterate: the starting
page's sequence with the built cells appended, in order. -/
theorem leafSeq_buildFinal :
    ∀ (l : List (ByteArray × ByteArray)) (img : PageImage),
    BuildOk img l → leafSeq (buildFinal img l) = leafSeq img ++ l := by
  intro l
  induction l with
  | nil => intro _ _; exact (List.append_nil _).symm
  | cons c cs ih =>
    intro img hbuild
    rw [BuildOk] at hbuild
    obtain ⟨hstep, hrest⟩ := hbuild
    have hrt := (insertLeafCell_roundtrip img (TreePage.cellCount img)
      c.1 c.2 hstep.1 hstep.2.1 (Nat.le_refl _) hstep.2.2.1
      hstep.2.2.2.1 hstep.2.2.2.2.1 hstep.2.2.2.2.2).1
    obtain ⟨hseq, -⟩ := leafSeq_insertLeafCell img
      (TreePage.cellCount img) c.1 c.2 hstep.1 hstep.2.1 (Nat.le_refl _)
      hstep.2.2.1 hstep.2.2.2.1 hstep.2.2.2.2.1 hstep.2.2.2.2.2
      (insertFinal img (TreePage.cellCount img) (leafContent c.1 c.2))
      hrt
    have hpos : (leafSeq img).take (TreePage.cellCount img) =
        leafSeq img := by
      rw [← leafSeq_length]; exact List.take_of_length_le (Nat.le_refl _)
    have hdrop : (leafSeq img).drop (TreePage.cellCount img) = [] := by
      rw [← leafSeq_length]; exact List.drop_of_length_le (Nat.le_refl _)
    rw [hpos, hdrop] at hseq
    rw [buildFinal_cons]
    rw [ih _ hrest, hseq]
    simp [List.append_assoc]

/-- The step function of `Tree.buildLeafImage`'s loop, as a
named definition (extensionally the lambda in `Tree.lean`: on a
failed insert the loop stops with result `none`; on success it
yields the updated page). -/
def buildStep (cells : Array Tree.LeafData) (b : Nat) :
    Nat → (Option (Option PageImage) × PageImage) →
      Id (ForInStep (Option (Option PageImage) × PageImage)) :=
  fun i __s =>
    match TreePage.insertLeafCell __s.2 (i - b) cells[i]!.key
        cells[i]!.value with
    | none => pure (ForInStep.done (some none, __s.2))
    | some im => pure (ForInStep.yield (none, im))

/-- Congruence of `forIn` over a list of indices, for step
functions agreeing pointwise. -/
theorem forIn_congr_list {β : Type} (l : List Nat) (init : β)
    (f g : Nat → β → Id (ForInStep β)) (h : ∀ a b, f a b = g a b) :
    forIn l init f = forIn l init g := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih =>
    rw [List.forIn_cons, List.forIn_cons, h a init]
    cases hg : g a init with
    | done b => rfl
    | yield b => exact ih b

/-- The build loop over `buildStep`: if the loop starts at index
`cur` on a page whose cell count is `cur - b` and the remaining
slice satisfies `BuildOk`, the loop runs to completion and
produces exactly the `buildFinal` iterate.  (Induction on the
number of remaining steps; at each step `insertLeafCell` at
position `i - b = cellCount img` takes its no-compaction branch
by `BuildOk`, via `insertLeafCell_roundtrip`.) -/
theorem buildForIn_eq (cells : Array Tree.LeafData) (b : Nat) :
    ∀ (n cur : Nat) (img : PageImage),
      b ≤ cur → cur + n ≤ cells.size →
      TreePage.cellCount img = cur - b →
      BuildOk img (slicePairs cells cur (cur + n)) →
      Id.run (forIn (List.range' cur n) (none, img) (buildStep cells b)) =
        (none, buildFinal img (slicePairs cells cur (cur + n))) := by
  intro n
  induction n with
  | zero =>
    intro cur img _ _ _ _
    rw [show List.range' cur 0 = [] from rfl, List.forIn_nil]
    rw [show cur + 0 = cur from rfl, slicePairs_empty]
    rfl
  | succ n ih =>
    intro cur img hb hsize hcount hbuild
    have hslice : slicePairs cells cur (cur + (n + 1)) =
        pairOf cells[cur]! :: slicePairs cells (cur + 1) (cur + (n + 1)) :=
      slicePairs_cons cells cur (cur + (n + 1)) (by omega) (by omega)
    rw [hslice] at hbuild
    rw [BuildOk] at hbuild
    obtain ⟨hstep, hrest⟩ := hbuild
    simp only [pairOf] at hstep hrest
    have hins := (insertLeafCell_roundtrip img (TreePage.cellCount img)
      cells[cur]!.key cells[cur]!.value hstep.1 hstep.2.1 (Nat.le_refl _)
      hstep.2.2.1 hstep.2.2.2.1 hstep.2.2.2.2.1 hstep.2.2.2.2.2).1
    have hcc' := cellCount_insertFinal img (TreePage.cellCount img)
      (leafContent cells[cur]!.key cells[cur]!.value) hstep.1
      hstep.2.2.2.2.2 hstep.2.2.1
    have hcc : TreePage.cellCount (insertFinal img (TreePage.cellCount img)
        (leafContent cells[cur]!.key cells[cur]!.value)) = (cur + 1) - b := by
      rw [hcc', hcount]; omega
    have hrest' : BuildOk (insertFinal img (TreePage.cellCount img)
        (leafContent cells[cur]!.key cells[cur]!.value))
        (slicePairs cells (cur + 1) ((cur + 1) + n)) := by
      rw [show (cur + 1) + n = cur + (n + 1) from by omega]; exact hrest
    have hIH := ih (cur + 1) _ (by omega) (by omega) hcc hrest'
    rw [List.range'_succ, List.forIn_cons]
    unfold buildStep
    dsimp only
    rw [← hcount, hins]
    rw [hslice, buildFinal_cons,
      show cur + (n + 1) = cur + 1 + n from by omega]
    exact hIH

/-- Bridge: `Tree.buildLeafImage`'s own loop (whose step
function is the lambda in `Tree.lean`) computes the same result
as the loop over the named `buildStep`.  The two step functions
are not syntactically equal (each `match` elaborates to its own
auxiliary definition), so the bridge goes through
`forIn_congr_list`: the step functions agree pointwise, by
case analysis on the insert result. -/
theorem buildLeafImage_eq_buildStep (hk : ByteArray) (r : PageId)
    (cells : Array Tree.LeafData) (begin end_ : Nat) :
    Tree.buildLeafImage hk r cells begin end_ =
      Id.run (match (Id.run (forIn (List.range' begin (end_ - begin))
          (none, splitBaseImage hk r) (buildStep cells begin))).1 with
        | some x => (pure x : Id (Option PageImage))
        | none => pure (some (Id.run (forIn (List.range' begin
            (end_ - begin)) (none, splitBaseImage hk r)
            (buildStep cells begin))).2)) := by
  unfold Tree.buildLeafImage
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : [begin:end_].size = end_ - begin := by
    simp [Std.Legacy.Range.size]
  rw [hsz, Id.run_bind]
  congr 1
  cases hA : ((forIn (List.range' begin (end_ - begin))
      (none, TreePage.setRightLink (TreePage.init .leaf 0 hk) r) _) :
      Id (Option (Option PageImage) × PageImage)) with
  | mk a1 a2 =>
    have hB : (a1, a2) = (forIn (List.range' begin (end_ - begin))
        (none, splitBaseImage hk r) (buildStep cells begin)).run := by
      rw [← hA]
      exact congrArg Id.run (forIn_congr_list _ _ _ _ (fun i __s => by
        dsimp only [buildStep]
        cases h : TreePage.insertLeafCell __s.2 (i - begin)
            cells[i]!.key cells[i]!.value with
        | none => rfl
        | some im => rfl))
    cases hB' : (forIn (List.range' begin (end_ - begin))
        (none, splitBaseImage hk r) (buildStep cells begin)).run with
    | mk b1 b2 =>
      have hab : (a1, a2) = (b1, b2) := hB.trans hB'
      rw [hab]
      cases b1 with
      | none => rfl
      | some x => rfl

/-- **Assembly 1 (equation form).**  Under `BuildOk` (the
per-step no-compaction hypotheses), `Tree.buildLeafImage`
succeeds and produces exactly the `buildFinal` iterate of the
slice over the split base image. -/
theorem buildLeafImage_eq_buildFinal (hk : ByteArray) (r : PageId)
    (cells : Array Tree.LeafData) (begin end_ : Nat)
    (hhk : hk.size ≤ maxKeySize) (hbe : begin ≤ end_)
    (hes : end_ ≤ cells.size)
    (hbuild : BuildOk (splitBaseImage hk r) (slicePairs cells begin end_)) :
    Tree.buildLeafImage hk r cells begin end_ =
      some (buildFinal (splitBaseImage hk r) (slicePairs cells begin end_)) := by
  have hbe' : begin + (end_ - begin) = end_ := by omega
  have hbuild' : BuildOk (splitBaseImage hk r)
      (slicePairs cells begin (begin + (end_ - begin))) := by
    rw [hbe']; exact hbuild
  have hcount : TreePage.cellCount (splitBaseImage hk r) = begin - begin := by
    rw [Nat.sub_self]; exact splitBaseImage_cellCount hk r hhk
  have hFor := buildForIn_eq cells begin (end_ - begin) begin
    (splitBaseImage hk r) (Nat.le_refl _) (by omega) hcount hbuild'
  rw [buildLeafImage_eq_buildStep, hFor, hbe']
  rfl

/-- The leaf cell sequence of the split base image is empty. -/
theorem leafSeq_splitBaseImage (hk : ByteArray) (r : PageId)
    (hhk : hk.size ≤ maxKeySize) :
    leafSeq (splitBaseImage hk r) = [] := by
  simp [leafSeq, splitBaseImage_cellCount hk r hhk]

/-- **Assembly 1 (`leafSeq_buildLeafImage`).**  The leaf cell
sequence of the page `Tree.buildLeafImage hk r cells begin end_`
builds is exactly `slicePairs cells begin end_`. -/
theorem leafSeq_buildLeafImage (hk : ByteArray) (r : PageId)
    (cells : Array Tree.LeafData) (begin end_ : Nat)
    (hhk : hk.size ≤ maxKeySize) (hbe : begin ≤ end_)
    (hes : end_ ≤ cells.size)
    (hbuild : BuildOk (splitBaseImage hk r) (slicePairs cells begin end_))
    (img' : PageImage)
    (himg' : Tree.buildLeafImage hk r cells begin end_ = some img') :
    leafSeq img' = slicePairs cells begin end_ := by
  rw [buildLeafImage_eq_buildFinal hk r cells begin end_ hhk hbe hes
    hbuild] at himg'
  have himg'' : img' = buildFinal (splitBaseImage hk r)
      (slicePairs cells begin end_) := (Option.some.inj himg').symm
  rw [himg'', leafSeq_buildFinal _ _ hbuild,
    leafSeq_splitBaseImage hk r hhk, List.nil_append]

/-- **Assembly 2 (`pageLocalInv_buildLeafImage`).**  The page
built by the `buildFinal` iterate over the split base image
satisfies `PageLocalInv` when the slice is strictly sorted by
`KeyLt`: `CellInv` is `cellInv_buildFinal` over
`cellInv_splitBaseImage`, the page is a level-0 leaf (so
`PageShape` holds and the internal sortedness clause is
vacuous), and `LeafSorted` is the sortedness of the slice,
transported along `leafSeq_buildFinal`. -/
theorem pageLocalInv_buildLeafImage (hk : ByteArray) (r : PageId)
    (cells : Array Tree.LeafData) (begin end_ : Nat)
    (hhk : hk.size ≤ maxKeySize)
    (hbuild : BuildOk (splitBaseImage hk r) (slicePairs cells begin end_))
    (hsorted : (slicePairs cells begin end_).Pairwise
      (fun a b => KeyLt a.1 b.1)) :
    PageLocalInv (buildFinal (splitBaseImage hk r)
      (slicePairs cells begin end_)) := by
  have htype : TreePage.type (buildFinal (splitBaseImage hk r)
      (slicePairs cells begin end_)) = PageType.leaf := by
    rw [type_buildFinal _ _ hbuild]; exact splitBaseImage_type hk r hhk
  have hlevel : TreePage.level (buildFinal (splitBaseImage hk r)
      (slicePairs cells begin end_)) = 0 := by
    rw [level_buildFinal _ _ hbuild]; exact splitBaseImage_level hk r hhk
  have hseq : leafSeq (buildFinal (splitBaseImage hk r)
      (slicePairs cells begin end_)) = slicePairs cells begin end_ := by
    rw [leafSeq_buildFinal _ _ hbuild, leafSeq_splitBaseImage hk r hhk,
      List.nil_append]
  refine ⟨cellInv_buildFinal _ _ (cellInv_splitBaseImage hk r hhk) hbuild,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · intro _; exact hlevel
  · intro h; rw [htype] at h; cases h
  · intro _
    show (leafKeys _).Pairwise KeyLt
    unfold leafKeys
    rw [hseq]
    exact hsorted.map Prod.fst (fun a b h => h)
  · intro h; rw [htype] at h; cases h

/-- Assembly 2, stated for the page `Tree.buildLeafImage`
actually returns. -/
theorem pageLocalInv_buildLeafImage_some (hk : ByteArray) (r : PageId)
    (cells : Array Tree.LeafData) (begin end_ : Nat)
    (hhk : hk.size ≤ maxKeySize) (hbe : begin ≤ end_)
    (hes : end_ ≤ cells.size)
    (hbuild : BuildOk (splitBaseImage hk r) (slicePairs cells begin end_))
    (hsorted : (slicePairs cells begin end_).Pairwise
      (fun a b => KeyLt a.1 b.1))
    (img' : PageImage)
    (himg' : Tree.buildLeafImage hk r cells begin end_ = some img') :
    PageLocalInv img' := by
  rw [buildLeafImage_eq_buildFinal hk r cells begin end_ hhk hbe hes
    hbuild] at himg'
  have himg'' : img' = buildFinal (splitBaseImage hk r)
      (slicePairs cells begin end_) := (Option.some.inj himg').symm
  rw [himg'']
  exact pageLocalInv_buildLeafImage hk r cells begin end_ hhk hbuild
    hsorted

-- ------------------------------------------------------------------
-- Assembly 3 helpers: slices as take/drop of the full slice, and
-- the pairwise range facts (relation-generic; no order axioms).
-- ------------------------------------------------------------------

theorem slicePairs_full (cells : Array Tree.LeafData) :
    slicePairs cells 0 cells.size = cells.toList.map pairOf := by
  unfold slicePairs
  rw [List.drop_zero, Nat.sub_zero,
    List.take_of_length_le (by rw [Array.length_toList]; omega)]

theorem slicePairs_take_full (cells : Array Tree.LeafData) (p : Nat) :
    slicePairs cells 0 p = (slicePairs cells 0 cells.size).take p := by
  rw [slicePairs_full]
  unfold slicePairs
  simp only [List.drop_zero, Nat.sub_zero, List.map_take]

theorem slicePairs_drop_full (cells : Array Tree.LeafData) (p : Nat) :
    slicePairs cells p cells.size =
      (slicePairs cells 0 cells.size).drop p := by
  rw [slicePairs_full]
  unfold slicePairs
  rw [← List.map_drop]
  congr 1
  exact List.take_of_length_le (by
    rw [List.length_drop, Array.length_toList]; omega)

theorem slicePairs_full_getElem (cells : Array Tree.LeafData) (p : Nat)
    (hp : p < cells.size)
    (h : p < (slicePairs cells 0 cells.size).length) :
    (slicePairs cells 0 cells.size)[p]'h = pairOf cells[p]! := by
  rw [List.getElem_of_eq (slicePairs_full cells) h, List.getElem_map]
  have hget : (cells.toList)[p]'(by
      rw [Array.length_toList]; exact hp) = cells[p]! := by
    rw [Array.getElem_toList, getElem!_pos]
  exact congrArg pairOf hget

/-- Every element of `l.take pos` is `R`-below every element of
`l.drop pos`, for a `Pairwise R` list — relation-generic (the
`KeyLt` instance needs no transitivity). -/
theorem take_lt_drop_of_pairwise' {R : (ByteArray × ByteArray) →
    (ByteArray × ByteArray) → Prop} :
    ∀ (l : List (ByteArray × ByteArray)) (pos : Nat), l.Pairwise R →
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
    | zero => intro x hx; cases hx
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
      | inr hxr => exact ih p h' x hxr y hy

theorem pairwise_take_lt_getElem {R : (ByteArray × ByteArray) →
    (ByteArray × ByteArray) → Prop} (l : List (ByteArray × ByteArray))
    (p : Nat) (h : l.Pairwise R) (hp : p < l.length)
    (x : ByteArray × ByteArray) (hx : x ∈ l.take p) : R x l[p] :=
  take_lt_drop_of_pairwise' l p h x hx _ (by
    rw [List.drop_eq_getElem_cons hp]; exact List.mem_cons_self)

theorem pairwise_getElem_or_lt_drop {R : (ByteArray × ByteArray) →
    (ByteArray × ByteArray) → Prop} (l : List (ByteArray × ByteArray))
    (p : Nat) (h : l.Pairwise R) (hp : p < l.length)
    (y : ByteArray × ByteArray) (hy : y ∈ l.drop p) :
    y = l[p] ∨ R l[p] y := by
  rw [List.drop_eq_getElem_cons hp] at hy
  cases List.mem_cons.mp hy with
  | inl hye => exact Or.inl hye
  | inr hyr =>
    refine Or.inr (take_lt_drop_of_pairwise' l (p + 1) h _ ?_ y hyr)
    rw [List.take_succ_eq_append_getElem hp]
    exact List.mem_append_right _ (by simp)

-- ------------------------------------------------------------------
-- Assembly 3: the two-way split's page postconditions.
-- ------------------------------------------------------------------

/-- **Assembly 3 (`splitLeaf_page_postconditions`).**  The two
page images of `Tree.splitLeaf`'s two-way branch — the right
sibling `buildLeafImage oldHigh oldRight merged p merged.size`
and the retained leaf `buildLeafImage splitKey siblingId merged
0 p`, where `splitKey = merged[p]!.key` — realise
`splitLeafSeq_ranges` at page level:

* their cell sequences are exactly the two slices;
* their high keys and right links are exactly the ones
  `splitLeaf` assigns (left: `splitKey` / `siblingId`; right:
  `oldHigh` / `oldRight`);
* every left key is `< splitKey`; every right key is
  `= splitKey ∨ KeyLt splitKey ·` (the honest weakening: `KeyLe`
  reflexivity is Cluster B's debt);
* the left keys also lie above `low` and the right keys below
  `oldHigh`, under the hypotheses that the merged sequence lay
  in `[low, oldHigh)` (with `oldHigh.isEmpty` read as +∞);
* both pages satisfy `PageLocalInv`.

The hypotheses are exactly the branch's data: `p` is
`chooseLeafSplit`'s split position (`1 ≤ p < merged.size`), the
merged sequence is strictly sorted, and each build satisfies
`BuildOk` (the fit checks of `chooseLeafSplit` are designed to
make the no-compaction steps go through). -/
theorem splitLeaf_page_postconditions (merged : Array Tree.LeafData)
    (p : Nat) (oldHigh : ByteArray) (oldRight siblingId : PageId)
    (low : ByteArray)
    (hp : p < merged.size) (h1p : 1 ≤ p)
    (hhkOld : oldHigh.size ≤ maxKeySize)
    (hhkSplit : (merged[p]!).key.size ≤ maxKeySize)
    (hsorted : (slicePairs merged 0 merged.size).Pairwise
      (fun a b => KeyLt a.1 b.1))
    (hlow : ∀ y ∈ slicePairs merged 0 merged.size,
      y.1 = low ∨ KeyLt low y.1)
    (hhigh : ∀ y ∈ slicePairs merged 0 merged.size,
      KeyLt y.1 oldHigh ∨ oldHigh.isEmpty)
    (hbuildL : BuildOk (splitBaseImage (merged[p]!).key siblingId)
      (slicePairs merged 0 p))
    (hbuildR : BuildOk (splitBaseImage oldHigh oldRight)
      (slicePairs merged p merged.size)) :
    Tree.buildLeafImage oldHigh oldRight merged p merged.size =
        some (buildFinal (splitBaseImage oldHigh oldRight)
          (slicePairs merged p merged.size)) ∧
    Tree.buildLeafImage (merged[p]!).key siblingId merged 0 p =
        some (buildFinal (splitBaseImage (merged[p]!).key siblingId)
          (slicePairs merged 0 p)) ∧
    leafSeq (buildFinal (splitBaseImage (merged[p]!).key siblingId)
        (slicePairs merged 0 p)) = slicePairs merged 0 p ∧
    leafSeq (buildFinal (splitBaseImage oldHigh oldRight)
        (slicePairs merged p merged.size)) =
      slicePairs merged p merged.size ∧
    TreePage.highKey (buildFinal (splitBaseImage (merged[p]!).key
        siblingId) (slicePairs merged 0 p)) = (merged[p]!).key ∧
    TreePage.rightLink (buildFinal (splitBaseImage (merged[p]!).key
        siblingId) (slicePairs merged 0 p)) = siblingId ∧
    TreePage.highKey (buildFinal (splitBaseImage oldHigh oldRight)
        (slicePairs merged p merged.size)) = oldHigh ∧
    TreePage.rightLink (buildFinal (splitBaseImage oldHigh oldRight)
        (slicePairs merged p merged.size)) = oldRight ∧
    (∀ x ∈ leafSeq (buildFinal (splitBaseImage (merged[p]!).key
        siblingId) (slicePairs merged 0 p)),
      KeyLt x.1 (merged[p]!).key) ∧
    (∀ y ∈ leafSeq (buildFinal (splitBaseImage oldHigh oldRight)
        (slicePairs merged p merged.size)),
      y.1 = (merged[p]!).key ∨ KeyLt (merged[p]!).key y.1) ∧
    (∀ x ∈ leafSeq (buildFinal (splitBaseImage (merged[p]!).key
        siblingId) (slicePairs merged 0 p)),
      x.1 = low ∨ KeyLt low x.1) ∧
    (∀ y ∈ leafSeq (buildFinal (splitBaseImage oldHigh oldRight)
        (slicePairs merged p merged.size)),
      KeyLt y.1 oldHigh ∨ oldHigh.isEmpty) ∧
    PageLocalInv (buildFinal (splitBaseImage (merged[p]!).key
        siblingId) (slicePairs merged 0 p)) ∧
    PageLocalInv (buildFinal (splitBaseImage oldHigh oldRight)
        (slicePairs merged p merged.size)) := by
  have hseqL : leafSeq (buildFinal (splitBaseImage (merged[p]!).key
      siblingId) (slicePairs merged 0 p)) = slicePairs merged 0 p := by
    rw [leafSeq_buildFinal _ _ hbuildL,
      leafSeq_splitBaseImage _ _ hhkSplit, List.nil_append]
  have hseqR : leafSeq (buildFinal (splitBaseImage oldHigh oldRight)
      (slicePairs merged p merged.size)) =
      slicePairs merged p merged.size := by
    rw [leafSeq_buildFinal _ _ hbuildR,
      leafSeq_splitBaseImage _ _ hhkOld, List.nil_append]
  have htake : slicePairs merged 0 p =
      (slicePairs merged 0 merged.size).take p := slicePairs_take_full _ _
  have hdrop : slicePairs merged p merged.size =
      (slicePairs merged 0 merged.size).drop p := slicePairs_drop_full _ _
  have hlen : (slicePairs merged 0 merged.size).length = merged.size := by
    rw [slicePairs_length merged 0 merged.size (Nat.zero_le _)
      (Nat.le_refl _)]; omega
  have hgp : ∀ (h : p < (slicePairs merged 0 merged.size).length),
      (slicePairs merged 0 merged.size)[p]'h = pairOf merged[p]! :=
    fun h => slicePairs_full_getElem merged p hp h
  have hsk : ∀ (h : p < (slicePairs merged 0 merged.size).length),
      ((slicePairs merged 0 merged.size)[p]'h).1 = (merged[p]!).key :=
    fun h => by rw [hgp h]; rfl
  refine ⟨buildLeafImage_eq_buildFinal oldHigh oldRight merged p
      merged.size hhkOld (by omega) (Nat.le_refl _) hbuildR,
    buildLeafImage_eq_buildFinal (merged[p]!).key siblingId merged 0 p
      hhkSplit (Nat.zero_le _) (by omega) hbuildL,
    hseqL, hseqR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [highKey_buildFinal _ _ hbuildL]
    exact splitBaseImage_highKey _ _ hhkSplit
  · rw [rightLink_buildFinal _ _ hbuildL]
    exact splitBaseImage_rightLink _ _
  · rw [highKey_buildFinal _ _ hbuildR]
    exact splitBaseImage_highKey _ _ hhkOld
  · rw [rightLink_buildFinal _ _ hbuildR]
    exact splitBaseImage_rightLink _ _
  · intro x hx
    rw [hseqL, htake] at hx
    have h := pairwise_take_lt_getElem (slicePairs merged 0 merged.size)
      p hsorted (by omega) x hx
    rw [hsk (by omega)] at h
    exact h
  · intro y hy
    rw [hseqR, hdrop] at hy
    have h := pairwise_getElem_or_lt_drop
      (slicePairs merged 0 merged.size) p hsorted (by omega) y hy
    cases h with
    | inl hye =>
      refine Or.inl ?_
      rw [hye, hsk (by omega)]
    | inr hlt =>
      exact Or.inr (by rwa [hsk (by omega)] at hlt)
  · intro x hx
    rw [hseqL, htake] at hx
    exact hlow x (List.mem_of_mem_take hx)
  · intro y hy
    rw [hseqR, hdrop] at hy
    exact hhigh y (List.mem_of_mem_drop hy)
  · exact pageLocalInv_buildLeafImage _ _ merged 0 p hhkSplit hbuildL
      (by rw [htake]; exact pairwise_take p hsorted)
  · exact pageLocalInv_buildLeafImage _ _ merged p merged.size hhkOld
      hbuildR (by rw [hdrop]; exact pairwise_drop p hsorted)

end Proofs

end JomoDB

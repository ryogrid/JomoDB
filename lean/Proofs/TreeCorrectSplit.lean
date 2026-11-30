/-
Split page-image composition — Cluster C of Round 3 (Stage 2,
items 5/6).

STATUS AT THE ROUND 3 SNAPSHOT (2026-11-30): this file contains
the INFRASTRUCTURE for the Cluster C obligations listed in the
checkpoint inventory `REMAINING.md` — the `BuildOk`/`StepOk`
step predicates for `Tree.buildLeafImage`'s insertion loop, and
the step lemmas `cellInv_splitBaseImage`,
`cellInv_insertFinal_append`, `slicePairs_length`,
`contentStart_setRightLink`, `slotsBegin_setRightLink`,
`slotsBegin_insertFinal`, `cellSizeAt_insertFinal_new`.  The
three headline ASSEMBLY theorems below were NOT yet proved
when the round was snapshotted; they are recorded as unchecked
items in TODO-PROOF.md (Stage 2, Cluster C remainders) with
the precise statements intended, which are:

1. `leafSeq_buildLeafImage` — the leaf cell sequence of
   `Tree.buildLeafImage hk r cells begin end_` is exactly the
   slice of `cells` over `[begin, end_)`, under the genuine
   per-step hypotheses the loop needs (`BuildOk` below: at every
   step the current page satisfies `CellInv`, is a leaf, the
   key/value fit the u16 length fields, the count stays below
   65536, and the insertion takes `insertCell`'s no-compaction
   branch — the new cell fits the existing free gap).  The loop
   *can* take the compact-first branch or return `none` for
   other inputs (e.g. an oversize cell into a fresh page returns
   `none`: `insertLeafCell_oversize_none` in PageCodec), so the
   unrestricted identity is false and the hypotheses are stated
   exactly as the code dictates, not idealised.
2. `pageLocalInv_buildLeafImage` — the built page satisfies
   `PageLocalInv` when the slice is strictly sorted by `KeyLt`.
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

end Proofs

end JomoDB

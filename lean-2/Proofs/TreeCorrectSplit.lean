/-
Split page-image composition — Cluster C of Round 3 (Stage 2,
items 5/6).

STATUS (2026-11-30): this file contains the INFRASTRUCTURE
for the Cluster C obligations listed in the checkpoint inventory
`REMAINING.md` — the `BuildOk`/`StepOk` step predicates for
`Tree.buildLeafImage`'s insertion loop, and the step lemmas
`cellInv_splitBaseImage`, `cellInv_insertFinal_append`,
`slicePairs_length`, `contentStart_setRightLink`,
`slotsBegin_setRightLink`, `slotsBegin_insertFinal`,
`cellSizeAt_insertFinal_new` — AND the three headline ASSEMBLY
theorems, proved below (`buildFold` loop bridge,
`range_map_eq_slicePairs` slice identity, `buildFold_ok` per-step
induction, `buildLeafImage_some_props` master fact):

1. `leafSeq_buildLeafImage` — the leaf cell sequence of
   `Tree.buildLeafImage hk r cells begin end_`'s output is exactly the
   slice `slicePairs cells begin end_`, under `BuildOk (splitBaseImage
   hk r) (slicePairs cells begin end_)` plus the genuine bounds
   hypotheses `begin ≤ end_` and `end_ ≤ cells.size` (the loop reads
   `cells[i]!`, so the bound is dictated by the code, not idealised;
   without it the identity is false), the base-image size bound
   `hk.size ≤ maxKeySize`, and the `some img` output equation.  The
   unrestricted identity is false, cf.
   `insertLeafCell_oversize_none`.
2. `pageLocalInv_buildLeafImage` — the built page satisfies
   `PageLocalInv` when the slice is strictly sorted by `KeyLt`
   (`((slicePairs cells begin end_).map Prod.fst).Pairwise KeyLt`).
   Sortedness stays concrete (`KeyLt`), NOT the abstract `LinOrder` —
   Cluster B is not yet available.
3. `splitLeaf_page_postconditions` — for the two-way branch (some `p`
   with `1 ≤ p`, `p < merged.size`), with
   `R = buildLeafImage oldHigh oldRight merged p merged.size` and
   `L = buildLeafImage splitKey siblingId merged 0 p` (both `some`),
   the images realise `splitLeafSeq_ranges` (proved at sequence level
   in `Proofs/TreeCorrect.lean`) at page level: left keys in
   `[low, splitKey)`, right keys in `[splitKey, oldHigh)`, high keys
   and right links exactly as `splitLeaf` assigns them.  The right
   page's lower bound is stated disjunctively
   (`y.1 = splitKey ∨ KeyLt splitKey y.1`), NOT as `KeyLe`, since
   `KeyLe` reflexivity is Cluster B's debt.  (`1 ≤ p` records the
   two-way branch's nonemptiness condition; the conclusions are
   universal so it is unused.)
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
-- Cluster C headline assemblies (landed): the `buildLeafImage` loop
-- bridge (`buildFold`, `forIn_buildFold`, `buildLeafImage_eq_buildFold`),
-- the slice-element identity (`slicePairs_get`, `range_map_eq_slicePairs`),
-- the per-step `BuildOk` induction (`buildFold_ok`), the master fact
-- (`buildLeafImage_some_props`), the three headlines
-- (`leafSeq_buildLeafImage`, `pageLocalInv_buildLeafImage`,
-- `splitLeaf_page_postconditions`), and the `KeyLt`-native list lemmas they
-- consume (`take_lt_keyLt`, `drop_head_keyLt`, `slicePairs_take`,
-- `slicePairs_drop`).  See the module header for the exact statements.
-- ------------------------------------------------------------------

def buildFold (cells : Array Tree.LeafData) (b0 : Nat) :
    PageImage → List Nat → (Option (Option PageImage) × PageImage)
  | img, [] => (none, img)
  | img, i :: is =>
    match TreePage.insertLeafCell img (i - b0) cells[i]!.key cells[i]!.value with
    | none => (some none, img)
    | some im => buildFold cells b0 im is

theorem forIn_buildFold (cells : Array Tree.LeafData) (b0 : Nat)
    (is : List Nat) (img : PageImage) :
    forIn is (none, img) (fun i s =>
      match TreePage.insertLeafCell s.2 (i - b0) cells[i]!.key cells[i]!.value with
      | none => (pure (ForInStep.done (some none, s.2)) : Id _)
      | some im => pure (ForInStep.yield (none, im))) =
    pure (buildFold cells b0 img is) := by
  induction is generalizing img with
  | nil => rfl
  | cons i is ih =>
    rw [List.forIn_cons]
    cases h : TreePage.insertLeafCell img (i - b0) cells[i]!.key cells[i]!.value with
    | none => simp only [h, buildFold, pure_bind]
    | some im => simp only [h, buildFold, pure_bind, ih]

theorem range_size_eq (b e : Nat) (h : b ≤ e) :
    [b:e].size = e - b := by
  have : [b:e] = Std.Legacy.Range.mk b e 1 (by omega) := rfl
  rw [this]
  show (e - b + 1 - 1) / 1 = e - b
  omega

theorem buildLeafImage_eq_buildFold (hk : ByteArray) (r : PageId)
    (cells : Array Tree.LeafData) (b e : Nat) (h : b ≤ e) :
    Tree.buildLeafImage hk r cells b e =
      match buildFold cells b (splitBaseImage hk r) (List.range' b (e - b) 1) with
      | (none, img) => some img
      | (some r, _) => r := by
  unfold Tree.buildLeafImage
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsize : [b:e].size = e - b := range_size_eq b e h
  rw [hsize]
  have hfb := forIn_buildFold cells b (List.range' b (e - b) 1) (splitBaseImage hk r)
  unfold JomoDB.Tree.buildLeafImage.match_1 at ⊢
  unfold JomoDB.Proofs.buildFold.match_1 at hfb
  simp only [splitBaseImage] at hfb ⊢
  rw [hfb, pure_bind]
  cases hV : buildFold cells b (TreePage.setRightLink (TreePage.init PageType.leaf 0 hk) r)
      (List.range' b (e - b) 1) with
  | mk fst snd =>
    cases fst with
    | none => rfl
    | some r => rfl

theorem slicePairs_get (cells : Array Tree.LeafData) (b e : Nat)
    (h1 : b ≤ e) (h2 : e ≤ cells.size) (j : Nat) (hj : j < e - b) :
    (slicePairs cells b e)[j]'(by rw [slicePairs_length cells b e h1 h2]; exact hj) =
      (cells[b + j]!.key, cells[b + j]!.value) := by
  have hlen : ((cells.toList.drop b).take (e - b)).length = e - b := by
    rw [List.length_take, List.length_drop, Array.length_toList]; omega
  have h1' : j < ((cells.toList.drop b).take (e - b)).length := by
    rw [hlen]; exact hj
  have h2' : j < (cells.toList.drop b).length := by
    rw [List.length_drop, Array.length_toList]; omega
  have h3 : b + j < cells.toList.length := by
    rw [Array.length_toList]; omega
  have h4 : b + j < cells.size := by omega
  unfold slicePairs
  have h0 : j < ((((cells.toList.drop b).take (e - b)).map pairOf)).length := by
    rw [List.length_map]; exact h1'
  rw [@List.getElem_map _ _ _ _ _ h0, @List.getElem_take _ _ _ _ h1',
    @List.getElem_drop _ _ _ _ h2', @Array.getElem_toList _ _ _ h3]
  unfold pairOf
  rw [getElem!_pos cells (b + j) h4]

theorem range_map_eq_slicePairs_aux (cells : Array Tree.LeafData)
    (k b0 : Nat) (hsize : b0 + k ≤ cells.size) :
    (List.range' b0 k 1).map (fun i => (cells[i]!.key, cells[i]!.value)) =
      slicePairs cells b0 (b0 + k) := by
  induction k generalizing b0 with
  | zero =>
    have har : (b0 + 0) - b0 = 0 := by omega
    unfold slicePairs
    rw [har]
    simp
  | succ k ih =>
    have hbk : b0 + (k + 1) ≤ cells.size := hsize
    have hb2 : b0 < cells.size := by omega
    have hb' : b0 < cells.toList.length := by
      rw [Array.length_toList]; exact hb2
    have hcon : cells.toList.drop b0 =
        cells.toList[b0] :: cells.toList.drop (b0 + 1) :=
      List.drop_eq_getElem_cons hb'
    have har : (b0 + (k + 1)) - b0 = k + 1 := by omega
    have har2 : (b0 + 1 + k) - (b0 + 1) = k := by omega
    rw [List.range'_succ, List.map_cons, ih (b0 + 1) (by omega)]
    unfold slicePairs
    rw [hcon, har, List.take_succ_cons, List.map_cons, har2]
    congr 1
    unfold pairOf
    rw [Array.getElem_toList hb', getElem!_pos cells b0 hb2]

theorem range_map_eq_slicePairs (cells : Array Tree.LeafData) (b e : Nat)
    (h1 : b ≤ e) (h2 : e ≤ cells.size) :
    (List.range' b (e - b) 1).map (fun i => (cells[i]!.key, cells[i]!.value)) =
      slicePairs cells b e := by
  have h := range_map_eq_slicePairs_aux cells (e - b) b (by omega)
  rwa [show b + (e - b) = e by omega] at h


theorem buildFold_ok (cells : Array Tree.LeafData) (b0 : Nat) :
    ∀ (k b : Nat) (img : PageImage) (cs : List (ByteArray × ByteArray)),
    b0 ≤ b →
    cs = (List.range' b k 1).map (fun i => (cells[i]!.key, cells[i]!.value)) →
    TreePage.CellInv img →
    TreePage.type img = PageType.leaf →
    TreePage.cellCount img = b - b0 →
    BuildOk img cs →
    ∃ img', buildFold cells b0 img (List.range' b k 1) = (none, img') ∧
      leafSeq img' = leafSeq img ++ cs ∧
      TreePage.cellCount img' = (b - b0) + cs.length ∧
      TreePage.CellInv img' ∧
      TreePage.type img' = PageType.leaf ∧
      TreePage.highKey img' = TreePage.highKey img ∧
      TreePage.rightLink img' = TreePage.rightLink img ∧
      TreePage.level img' = TreePage.level img := by
  intro k b img cs hbb hcs hinv htype hcc hB
  induction k generalizing b img cs hbb hinv htype hcc hB with
  | zero =>
    have hcs0 : cs = [] := by rw [hcs]; simp
    subst hcs0
    exact ⟨img, rfl, by simp, by omega, hinv, htype, rfl, rfl, rfl⟩
  | succ k ih =>
    have hrange : List.range' b (k + 1) 1 = b :: List.range' (b + 1) k 1 := by
      rw [List.range'_succ]
    have hcs1 : cs = (cells[b]!.key, cells[b]!.value) ::
        (List.range' (b + 1) k 1).map (fun i => (cells[i]!.key, cells[i]!.value)) := by
      rw [hcs, hrange, List.map_cons]
    rw [hcs1] at hB
    obtain ⟨hstep, hBrest⟩ := hB
    obtain ⟨hinvS, htypeS, hcountS, hkS, hvS, hfreeS⟩ := hstep
    have hpos : b - b0 = TreePage.cellCount img := hcc.symm
    have hins : TreePage.insertLeafCell img (b - b0) cells[b]!.key cells[b]!.value =
        some (insertFinal img (TreePage.cellCount img)
          (leafContent cells[b]!.key cells[b]!.value)) := by
      rw [hpos]
      exact (insertLeafCell_roundtrip img (TreePage.cellCount img) cells[b]!.key
        cells[b]!.value hinvS htypeS (Nat.le_refl _)
        hcountS hkS hvS hfreeS).1
    have hins2 : TreePage.insertLeafCell img (TreePage.cellCount img)
        cells[b]!.key cells[b]!.value =
        some (insertFinal img (TreePage.cellCount img)
          (leafContent cells[b]!.key cells[b]!.value)) :=
      (insertLeafCell_roundtrip img (TreePage.cellCount img) cells[b]!.key
        cells[b]!.value hinvS htypeS (Nat.le_refl _)
        hcountS hkS hvS hfreeS).1
    have hfold_step : buildFold cells b0 img (List.range' b (k + 1) 1) =
        buildFold cells b0 (insertFinal img (TreePage.cellCount img)
          (leafContent cells[b]!.key cells[b]!.value))
          (List.range' (b + 1) k 1) := by
      rw [hrange]
      simp only [buildFold, hins]
    have hinv' : TreePage.CellInv (insertFinal img (TreePage.cellCount img)
        (leafContent cells[b]!.key cells[b]!.value)) :=
      cellInv_insertFinal_append img _ _ hinvS htypeS hkS hvS hfreeS
    have htype' : TreePage.type (insertFinal img (TreePage.cellCount img)
        (leafContent cells[b]!.key cells[b]!.value)) = PageType.leaf := by
      rw [type_insertFinal img _ _ hinvS hfreeS]; exact htypeS
    have hcount' : TreePage.cellCount (insertFinal img (TreePage.cellCount img)
        (leafContent cells[b]!.key cells[b]!.value)) = (b + 1) - b0 := by
      rw [cellCount_insertFinal img _ _ hinvS hfreeS hcountS]; omega
    obtain ⟨img', hfold', hseq', hcount'', hinv'', htype'', hhk'', hrl'', hlvl''⟩ :=
      ih (b + 1) _ _ (by omega) rfl hinv' htype' hcount' hBrest
    refine ⟨img', by rw [hfold_step]; exact hfold', ?_, ?_, hinv'',
      htype'', ?_, ?_, ?_⟩
    · have hlim : leafSeq (insertFinal img (TreePage.cellCount img)
          (leafContent cells[b]!.key cells[b]!.value)) =
          leafSeq img ++ [(cells[b]!.key, cells[b]!.value)] := by
        obtain ⟨hseqL, -⟩ := leafSeq_insertLeafCell img (TreePage.cellCount img)
          (cells[b]!.key) (cells[b]!.value) hinvS htypeS
          (Nat.le_refl _) hcountS hkS hvS hfreeS _ hins2
        rw [hseqL, ← leafSeq_length img, List.take_length, List.drop_length]
      rw [hseq', hlim, hcs1, List.append_assoc, List.singleton_append]
    · rw [hcount'', hcs1]
      simp only [List.length_cons]
      omega
    · rw [hhk'', highKey_insertFinal img _ _ hinvS (Nat.le_refl _) hfreeS]
    · rw [hrl'', rightLink_insertFinal img _ _ hinvS (Nat.le_refl _) hfreeS]
    · rw [hlvl'', level_insertFinal img _ _ hinvS (Nat.le_refl _) hfreeS]


theorem buildLeafImage_some_props (hk : ByteArray) (r : PageId)
    (cells : Array Tree.LeafData) (b e : Nat)
    (hhk : hk.size ≤ maxKeySize) (h1 : b ≤ e) (h2 : e ≤ cells.size)
    (hB : BuildOk (splitBaseImage hk r) (slicePairs cells b e))
    (img : PageImage)
    (himg : Tree.buildLeafImage hk r cells b e = some img) :
    leafSeq img = slicePairs cells b e ∧
    TreePage.cellCount img = e - b ∧
    TreePage.type img = PageType.leaf ∧
    TreePage.highKey img = hk ∧
    TreePage.rightLink img = r ∧
    TreePage.level img = 0 ∧
    TreePage.CellInv img := by
  rw [buildLeafImage_eq_buildFold hk r cells b e h1] at himg
  have hcs : slicePairs cells b e = (List.range' b (e - b) 1).map
      (fun i => (cells[i]!.key, cells[i]!.value)) :=
    (range_map_eq_slicePairs cells b e h1 h2).symm
  have hbase_cc : TreePage.cellCount (splitBaseImage hk r) = 0 :=
    splitBaseImage_cellCount hk r hhk
  have hbase_ty : TreePage.type (splitBaseImage hk r) = PageType.leaf :=
    splitBaseImage_type hk r hhk
  have hbase_seq : leafSeq (splitBaseImage hk r) = [] := by
    have hz : (leafSeq (splitBaseImage hk r)).length = 0 := by
      rw [leafSeq_length, hbase_cc]
    exact List.eq_nil_of_length_eq_zero hz
  obtain ⟨img', hfold, hseq, hcount, hinv', htype', hhk', hrl', hlvl'⟩ :=
    buildFold_ok cells b (e - b) b (splitBaseImage hk r) (slicePairs cells b e)
      (Nat.le_refl b) hcs (cellInv_splitBaseImage hk r hhk) hbase_ty
      (by omega) hB
  rw [hfold] at himg
  simp at himg
  subst himg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hseq, hbase_seq, List.nil_append]
  · rw [hcount]
    have hlen : (slicePairs cells b e).length = e - b :=
      slicePairs_length cells b e h1 h2
    omega
  · exact htype'
  · rw [hhk', splitBaseImage_highKey hk r hhk]
  · rw [hrl', splitBaseImage_rightLink]
  · rw [hlvl', splitBaseImage_level hk r hhk]
  · exact hinv'

theorem leafSeq_buildLeafImage (hk : ByteArray) (r : PageId)
    (cells : Array Tree.LeafData) (begin end_ : Nat)
    (hhk : hk.size ≤ maxKeySize)
    (h1 : begin ≤ end_) (h2 : end_ ≤ cells.size)
    (hB : BuildOk (splitBaseImage hk r) (slicePairs cells begin end_))
    (img : PageImage)
    (himg : Tree.buildLeafImage hk r cells begin end_ = some img) :
    leafSeq img = slicePairs cells begin end_ :=
  (buildLeafImage_some_props hk r cells begin end_ hhk h1 h2 hB img himg).1

theorem pageLocalInv_buildLeafImage (hk : ByteArray) (r : PageId)
    (cells : Array Tree.LeafData) (begin end_ : Nat)
    (hhk : hk.size ≤ maxKeySize)
    (h1 : begin ≤ end_) (h2 : end_ ≤ cells.size)
    (hB : BuildOk (splitBaseImage hk r) (slicePairs cells begin end_))
    (hsorted : ((slicePairs cells begin end_).map Prod.fst).Pairwise KeyLt)
    (img : PageImage)
    (himg : Tree.buildLeafImage hk r cells begin end_ = some img) :
    PageLocalInv img := by
  obtain ⟨hseq, -, htype, -, -, hlvl, hinv⟩ :=
    buildLeafImage_some_props hk r cells begin end_ hhk h1 h2 hB img himg
  refine ⟨hinv, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro _
    exact hlvl
  · intro hty
    rw [htype] at hty
    cases hty
  · intro _
    unfold LeafSorted leafKeys
    rw [hseq]
    exact hsorted
  · intro hty
    rw [htype] at hty
    cases hty


theorem take_lt_keyLt :
    ∀ (l : List (ByteArray × ByteArray)) (pos : Nat),
      (l.map Prod.fst).Pairwise KeyLt →
      ∀ x ∈ l.take pos, ∀ y ∈ l.drop pos, KeyLt x.1 y.1 := by
  intro l
  induction l with
  | nil =>
    intro pos h x hx
    cases pos with
    | zero => cases hx
    | succ p => cases hx
  | cons a l ih =>
    intro pos h
    simp only [List.map_cons] at h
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
        exact ha _ (List.mem_map_of_mem (List.mem_of_mem_drop hy))
      | inr hxr =>
        exact ih p h' x hxr y hy

theorem drop_head_keyLt (l : List (ByteArray × ByteArray)) (pos : Nat)
    (hsorted : (l.map Prod.fst).Pairwise KeyLt)
    (hpos : pos < l.length) :
    ∀ y ∈ l.drop pos, y = l[pos]'hpos ∨ KeyLt (l[pos]'hpos).1 y.1 := by
  intro y hy
  cases hdrop : l.drop pos with
  | nil =>
    rw [hdrop] at hy
    cases hy
  | cons e es =>
    rw [hdrop] at hy
    have h4 : l[pos]'hpos = e := by
      have h5 : l.drop pos = l[pos]'hpos :: l.drop (pos + 1) :=
        List.drop_eq_getElem_cons hpos
      rw [hdrop] at h5
      exact (List.cons.inj h5).1.symm
    rw [h4]
    cases List.mem_cons.mp hy with
    | inl hye => exact Or.inl hye
    | inr hyr =>
      refine Or.inr (take_lt_keyLt l (pos + 1) hsorted e ?_ y ?_)
      · rw [← h4, List.take_succ_eq_append_getElem hpos]
        exact List.mem_append_right _ List.mem_cons_self
      · rw [← List.tail_drop, hdrop]
        exact hyr

theorem slicePairs_take (cells : Array Tree.LeafData) (p e : Nat)
    (hp : p ≤ e) :
    (slicePairs cells 0 e).take p = slicePairs cells 0 p := by
  unfold slicePairs
  rw [List.drop_zero, Nat.sub_zero, ← List.map_take, List.take_take,
    Nat.min_eq_left hp, Nat.sub_zero]

theorem slicePairs_drop (cells : Array Tree.LeafData) (p e : Nat) :
    (slicePairs cells 0 e).drop p = slicePairs cells p e := by
  unfold slicePairs
  rw [List.drop_zero, ← List.map_drop, List.drop_take, Nat.sub_zero]


theorem splitLeaf_page_postconditions
    (merged : Array Tree.LeafData) (p : Nat)
    (hp1 : 1 ≤ p) (hpm : p < merged.size)
    (oldHigh : ByteArray) (oldRight : PageId) (siblingId : PageId)
    (hhk_old : oldHigh.size ≤ maxKeySize)
    (splitKey : ByteArray) (hsp : splitKey = merged[p]!.key)
    (hhk_split : splitKey.size ≤ maxKeySize)
    (hBkL : BuildOk (splitBaseImage splitKey siblingId) (slicePairs merged 0 p))
    (hBkR : BuildOk (splitBaseImage oldHigh oldRight)
      (slicePairs merged p merged.size))
    (hsorted : ((slicePairs merged 0 merged.size).map Prod.fst).Pairwise KeyLt)
    (low : ByteArray)
    (hlow : ∀ x ∈ slicePairs merged 0 merged.size,
      x.1 = low ∨ KeyLt low x.1)
    (hhigh : ∀ x ∈ slicePairs merged 0 merged.size,
      oldHigh = ByteArray.empty ∨ KeyLt x.1 oldHigh)
    (L R : PageImage)
    (hL : Tree.buildLeafImage splitKey siblingId merged 0 p = some L)
    (hR : Tree.buildLeafImage oldHigh oldRight merged p merged.size = some R) :
    (∀ x ∈ leafSeq L, (x.1 = low ∨ KeyLt low x.1) ∧ KeyLt x.1 splitKey) ∧
    (∀ y ∈ leafSeq R, (y.1 = splitKey ∨ KeyLt splitKey y.1) ∧
      (oldHigh = ByteArray.empty ∨ KeyLt y.1 oldHigh)) ∧
    TreePage.highKey L = splitKey ∧ TreePage.rightLink L = siblingId ∧
    TreePage.highKey R = oldHigh ∧ TreePage.rightLink R = oldRight := by
  obtain ⟨hseqL, -, -, hhkL, hrlL, -, -⟩ :=
    buildLeafImage_some_props splitKey siblingId merged 0 p hhk_split
      (Nat.zero_le p) (Nat.le_of_lt hpm) hBkL L hL
  obtain ⟨hseqR, -, -, hhkR, hrlR, -, -⟩ :=
    buildLeafImage_some_props oldHigh oldRight merged p merged.size hhk_old
      (Nat.le_of_lt hpm) (Nat.le_refl _) hBkR R hR
  have hSlen : (slicePairs merged 0 merged.size).length = merged.size := by
    have h := slicePairs_length merged 0 merged.size (Nat.zero_le _)
      (Nat.le_refl _)
    simpa using h
  have hpos : p < (slicePairs merged 0 merged.size).length := by
    rw [hSlen]; exact hpm
  have hSp : (slicePairs merged 0 merged.size)[p]'hpos =
      (splitKey, merged[p]!.value) := by
    have hg := slicePairs_get merged 0 merged.size (Nat.zero_le _)
      (Nat.le_refl _) p (by omega)
    rw [Nat.zero_add] at hg
    have hg' : (slicePairs merged 0 merged.size)[p]'hpos =
        (merged[p]!.key, merged[p]!.value) := hg
    rw [hg', hsp]
  have hSL : slicePairs merged 0 p =
      (slicePairs merged 0 merged.size).take p :=
    (slicePairs_take merged p merged.size (Nat.le_of_lt hpm)).symm
  have hSR : slicePairs merged p merged.size =
      (slicePairs merged 0 merged.size).drop p :=
    (slicePairs_drop merged p merged.size).symm
  have hmemR : (slicePairs merged 0 merged.size)[p]'hpos ∈
      (slicePairs merged 0 merged.size).drop p := by
    rw [List.drop_eq_getElem_cons hpos]
    exact List.mem_cons_self
  refine ⟨?_, ?_, hhkL, hrlL, hhkR, hrlR⟩
  · intro x hx
    rw [hseqL, hSL] at hx
    have hxS : x ∈ slicePairs merged 0 merged.size :=
      List.mem_of_mem_take hx
    have hsplit : KeyLt x.1 ((slicePairs merged 0 merged.size)[p]'hpos).1 :=
      take_lt_keyLt _ p hsorted x hx _ hmemR
    rw [hSp] at hsplit
    exact ⟨hlow x hxS, hsplit⟩
  · intro y hy
    rw [hseqR, hSR] at hy
    have hyS : y ∈ slicePairs merged 0 merged.size :=
      List.mem_of_mem_drop hy
    have hhead := drop_head_keyLt _ p hsorted hpos y hy
    rw [hSp] at hhead
    have hlow' : y.1 = splitKey ∨ KeyLt splitKey y.1 := by
      cases hhead with
      | inl hye => exact Or.inl (by rw [hye])
      | inr hlt => exact Or.inr hlt
    exact ⟨hlow', hhigh y hyS⟩


end Proofs

end JomoDB

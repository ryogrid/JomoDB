import Proofs.TreePreserve

namespace JomoDB.Proofs

/-!
# Item 5, step (ii): posting the separator into the located parent

Assembly of `TreeInvMid` (the mid-split invariant of
`Proofs/TreePreserve.lean`, produced by `treeInv_split_link`)
back into `TreeInv` after the split's separator `(splitKey, sib)`
is posted into the located parent `par` at slot `slot`
(`Tree.postSeparator`'s shape: `src` is `par`'s child at slot
`slot - 1`, and `insertInternalCell` inserts the new cell at
slot `slot`, shifting the old slots `≥ slot` one up).

## Status — read first (no silent weakening)

The target fixed in TODO-PROOF.md's Cluster A note is
`treeInv_split_post`, concluding `TreeInv (t₂.update par
parImg')` (after the Round 5 redefinition of `TreeInv.i3_link`,
the conclusion is `TreeInv` itself, not Round 4's
`TreeInvWeak`).  This module proves:

* the two recorded obligations in full, as standalone lemmas:
  the decomposition `inTree_post_decomp` (every derivation in
  the posted tree is either an unchanged `t₂` derivation of a
  page other than `src`/`sib`, the re-based derivation of
  `src` at `(Lsrc, some splitKey, depthP + 1)`, or the new
  derivation of `sib` at `(some splitKey, Hsrc, depthP + 1)`),
  and its forward mirror `inTree_post_fwd` (every `t₂`
  derivation transports to the posted tree, with `src`'s
  derivations — all of which factor through `par` at slot
  `slot - 1` — re-based to routed high `splitKey`);
* the full assembly `treeInv_split_post_with_sib_link_end`:
  `TreeInv (t₂.update par parImg')`, under the hypotheses of
  the fixed signature (with `hsrcpar` adjusted as below, and
  the section-level freshness hypothesis `hfreshSib` of
  item (3) below) plus ONE additional hypothesis `hsibEnd`,
  stated precisely at the theorem;
* the headline assembly `treeInv_split_post`: the same
  conclusion in the fixed signature, with `hsibEnd`
  discharged from `TreeInvMid.sib_link_end` (see (2) below).

Step (ii) is proved: `treeInv_split_post` holds in the
fixed signature.  The recorded notes are the flagged
phrasing resolutions for `hsrcpar` (1) and for the
section-level freshness hypothesis `hfreshSib` (3):

(1) `hsrcpar` adjustment (flagged, as the task permits for
    this hypothesis).  The fixed phrasing — every `t₂`
    derivation of `src` has the bounds `(Lsrc, Hsrc,
    depthP + 1)` read off `par`'s slot `slot - 1` — does not
    suffice, and the statement with only that phrasing is
    false over abstract `AbsTree` states: it admits a second
    parent page `q ≠ par` whose child pointer also names
    `src`, with the `q`-route's bounds arranged to equal the
    fixed bounds (the depth and bounds conditions are
    satisfiable simultaneously).  Posting does not touch
    `q`, so in the posted tree `src` still derives via `q`
    with routed high `Hsrc`, while its stored high key is
    `splitKey` — `i2_high` at `src` fails.  The bounds
    phrasing also does not imply `slot - 1 <
    cellCount (t₂.imgOf par)` (the slot exhibiting `src` as
    `par`'s child must be a real child slot), without which
    even `src`'s reachability is not derivable.  This module
    therefore states `hsrcpar` in the unique-parent
    factorisation form that TODO-PROOF.md's note names it
    by ("the unique-parent factorisation `hsrcpar`"): the
    slot-validity conjunct `slot - 1 < cellCount (t₂.imgOf
    par)`, plus: every occurrence of `src` as a child of a
    reachable page is `par`'s slot `slot - 1`, over the
    given derivation `(lowP, highP, depthP)` of `par`.  The
    fixed bounds phrasing is *derived* from this form
    (`src_bounds_of_factorisation`), so nothing the fixed
    phrasing asserted is lost; the factorisation is the
    strictly stronger, usable form.

(2) Gap (b) — DISCHARGED in Round 5: `i3_end` at `sib`.
    When `src`'s old routed high is `none` (`Hsrc = none`,
    i.e. `src` was the rightmost leaf and `highP = none`),
    the posted tree routes `sib` at high `none`, so
    `TreeInv.i3_end` demands
    `rightLink (t₂.imgOf sib) = 0`.  As originally defined,
    no field of `TreeInvMid` implied this: `sib_i3` only
    says that a nonzero right link of `sib` names a page
    derivable in `t₂` at
    `(some (highKey (t₂.imgOf sib)), ·, depthP + 1)`, and
    such a page can consistently exist in an abstract
    `TreeInvMid` state without the extra field (the
    countermodel shape was recorded in the previous wave's
    header).  The missing fact is precisely:

      sib_link_end : ∀ low depth, InTree t₂ src low none
        depth → TreePage.rightLink (t₂.imgOf sib) = 0

    i.e. `TreeInvMid` should carry the end-of-chain fact
    for the sibling, the link analogue of its
    `sib_high_end` field.  That field has now been added:
    `TreeInvMid.sib_link_end` was added to
    `Proofs/TreePreserve.lean` in Round 5, proved in
    `treeInv_split_link` (there `sib` inherits `src`'s old
    right link, which the pre-split `TreeInv.i3_end` at
    `src` forces to `0` when `src` is rightmost, i.e. when
    its old routed high was `none`).  Hence
    `treeInv_split_post_with_sib_link_end`'s explicit extra
    hypothesis `hsibEnd` is now supplied by
    `hmid.sib_link_end`, and `treeInv_split_post` below
    holds in the fixed signature with no extra hypothesis
    of this kind (the section context's `hfreshSib` is
    item (3) below).

(3) `hfreshSib` (flagged).  Both assemblies share this
    module's section context, which includes
    `hfreshSib : ∀ l hh d, ¬ InTree t₂ sib l hh d` — the
    split sibling `sib` is not derivable in the mid tree
    `t₂`.  This hypothesis is NOT in the signature fixed
    in TODO-PROOF.md's Cluster A note, and it does NOT
    follow from `TreeInvMid` (whose `sib_absent` forces
    only that a derivable `sib` would be keyless).  It is
    the same freshness fact `treeInv_root_split` carries
    explicitly, and it is true of the real split, where
    `sib` is a freshly allocated page; it is used
    essentially (excluding `sib` derivations in the
    decomposition and the forward mirror).  The headline
    theorem therefore holds in the fixed signature PLUS
    `hfreshSib`; apart from the `hsrcpar` form (1) and
    this hypothesis, no hypothesis or conclusion differs
    from the fixed signature.

Everything else in the assembly — `local_inv`, `i2_high`,
`i2_range`, the new `i2_sep_range` (including the posted
separator itself, via `splitKey_in_par_range`), `i1_unique`,
`i3_link` (including the forward mirror for targets that are
`src`), and `i4_levels` — is proved in full below.
-/

/-- A derivation either stays at the root or its first step
leaves the root, which is then internal. -/
theorem inTree_eq_root_or_root_internal {t : AbsTree}
    {x : PageId} {l hh : Option ByteArray} {d : Nat}
    (h : InTree t x l hh d) :
    x = t.root ∨
      TreePage.type (t.imgOf t.root) = PageType.internal := by
  induction h with
  | root => exact Or.inl rfl
  | child _ htype _ ih =>
    cases ih with
    | inl he => rw [he] at htype; exact Or.inr htype
    | inr hri => exact Or.inr hri

/-- `KeyLe` is transitive (Cluster B's
`compareBytes_le_trans`, restated). -/
theorem keyLe_trans {a b c : ByteArray} (h1 : KeyLe a b)
    (h2 : KeyLe b c) : KeyLe a c :=
  compareBytes_le_trans h1 h2

/-- `KeyLt` is transitive: non-strict transitivity plus the
fact that `compareBytes a c = 0` would force `a = c`
(`compareBytes_eq_zero_iff`), contradicting `a < b < c`
via `compareBytes_neg`. -/
theorem keyLt_trans {a b c : ByteArray} (h1 : KeyLt a b)
    (h2 : KeyLt b c) : KeyLt a c := by
  have h1' : compareBytes a b < 0 := h1
  have h2' : compareBytes b c < 0 := h2
  have hab : compareBytes a b ≤ 0 := by omega
  have hbc : compareBytes b c ≤ 0 := by omega
  have hle : compareBytes a c ≤ 0 :=
    compareBytes_le_trans hab hbc
  show compareBytes a c < 0
  by_cases hz : compareBytes a c = 0
  · have hac : a = c := compareBytes_eq_zero_iff.mp hz
    subst hac
    have hn := compareBytes_neg b a
    omega
  · omega

/-- `KeyLe` is reflexive (`compareBytes_self`). -/
theorem keyLe_refl (a : ByteArray) : KeyLe a a := by
  have h := compareBytes_self a
  show compareBytes a a ≤ 0
  omega

section SplitPost

variable {t₂ : AbsTree} {src sib : PageId} {splitKey : ByteArray}
  (hmid : TreeInvMid t₂ src sib splitKey)
  {par : PageId} {lowP highP : Option ByteArray} {depthP : Nat}
  (hpar : InTree t₂ par lowP highP depthP)
  (hparType : TreePage.type (t₂.imgOf par) = PageType.internal)
  {slot : Nat} (hslot1 : 1 ≤ slot)
  (hcell : (TreePage.internalCell (t₂.imgOf par) (slot - 1)).child
    = src)
  (hCnt655 : TreePage.cellCount (t₂.imgOf par) + 1 < 65536)
  (hKeySize : splitKey.size < 65536)
  (hFree : (internalContent splitKey sib).size + slotSize ≤
    TreePage.freeSpace (t₂.imgOf par))
  (hNb1 : ∀ y ∈ (sepKeys (t₂.imgOf par)).take (slot - 1),
    KeyLt y splitKey)
  (hNb2 : ∀ y ∈ (sepKeys (t₂.imgOf par)).drop (slot - 1),
    KeyLt splitKey y)
  {parImg' : PageImage}
  (himg' : TreePage.insertInternalCell (t₂.imgOf par) slot
    splitKey sib = some parImg')
  (hfreshSib : ∀ l hh d, ¬ InTree t₂ sib l hh d)
  -- ADJUSTED `hsrcpar` (see the module header, item (1)):
  -- the unique-parent factorisation form — slot validity,
  -- plus every occurrence of `src` as a child of a reachable
  -- page is `par`'s slot `slot - 1` over the derivation
  -- `(lowP, highP, depthP)`.  The fixed bounds phrasing is
  -- derived from this in `src_bounds_of_factorisation`.
  (hsrcpar : (slot - 1 < TreePage.cellCount (t₂.imgOf par)) ∧
    ∀ {p : PageId} {lp : Option ByteArray}
      {hp : Option ByteArray} {dp : Nat},
      InTree t₂ p lp hp dp → ∀ {i : Nat},
        i < TreePage.cellCount (t₂.imgOf p) →
        (TreePage.internalCell (t₂.imgOf p) i).child = src →
        p = par ∧ i = slot - 1 ∧ lp = lowP ∧ hp = highP ∧
          dp = depthP)

include hmid
  hpar
  hparType
  hslot1
  hcell
  hCnt655
  hKeySize
  hFree
  hNb1
  hNb2
  himg'
  hfreshSib
  hsrcpar



theorem slot_sub_one_lt : slot - 1 <
    TreePage.cellCount (t₂.imgOf par) := hsrcpar.1

theorem slot_le : slot ≤ TreePage.cellCount (t₂.imgOf par) := by
  have h := hsrcpar.1
  omega

theorem par_cellInv : TreePage.CellInv (t₂.imgOf par) :=
  (hmid.local_inv par lowP highP depthP hpar).1

/-- The posted image is the no-compaction `insertFinal` image:
`hFree` puts the insert in the branch Stage 1 characterises. -/
theorem parImg'_eq : parImg' = insertFinal (t₂.imgOf par) slot
    (internalContent splitKey sib) := by
  have hr := (insertInternalCell_roundtrip (t₂.imgOf par) slot
    splitKey sib (par_cellInv hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hparType
    (slot_le hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hCnt655 hKeySize hFree).1
  rw [hr] at himg'
  exact (Option.some.inj himg').symm

theorem parImg'_cellCount :
    TreePage.cellCount parImg' =
      TreePage.cellCount (t₂.imgOf par) + 1 := by
  rw [parImg'_eq hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar]
  exact (insertInternalCell_roundtrip (t₂.imgOf par) slot
    splitKey sib (par_cellInv hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hparType
    (slot_le hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hCnt655 hKeySize hFree).2.1

theorem parImg'_cell_slot_key :
    (TreePage.internalCell parImg' slot).key = splitKey := by
  rw [parImg'_eq hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar]
  exact (insertInternalCell_roundtrip (t₂.imgOf par) slot
    splitKey sib (par_cellInv hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hparType
    (slot_le hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hCnt655 hKeySize hFree).2.2.1

theorem parImg'_cell_slot_child :
    (TreePage.internalCell parImg' slot).child = sib := by
  rw [parImg'_eq hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar]
  exact (insertInternalCell_roundtrip (t₂.imgOf par) slot
    splitKey sib (par_cellInv hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hparType
    (slot_le hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hCnt655 hKeySize hFree).2.2.2.1

theorem parImg'_cell_lt {i : Nat} (hi : i < slot) :
    TreePage.internalCell parImg' i =
      TreePage.internalCell (t₂.imgOf par) i := by
  rw [parImg'_eq hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar]
  exact (insertInternalCell_roundtrip (t₂.imgOf par) slot
    splitKey sib (par_cellInv hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hparType
    (slot_le hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hCnt655 hKeySize hFree).2.2.2.2.1 i hi

theorem parImg'_cell_gt {i : Nat} (hi1 : slot < i)
    (hi2 : i ≤ TreePage.cellCount (t₂.imgOf par)) :
    TreePage.internalCell parImg' i =
      TreePage.internalCell (t₂.imgOf par) (i - 1) := by
  rw [parImg'_eq hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar]
  exact (insertInternalCell_roundtrip (t₂.imgOf par) slot
    splitKey sib (par_cellInv hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hparType
    (slot_le hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hCnt655 hKeySize hFree).2.2.2.2.2 i hi1 hi2

theorem parImg'_type : TreePage.type parImg' =
    PageType.internal := by
  rw [parImg'_eq hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar, type_insertFinal _ _ _ (par_cellInv hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hFree]
  exact hparType

theorem parImg'_level : TreePage.level parImg' =
    TreePage.level (t₂.imgOf par) := by
  rw [parImg'_eq hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar]
  exact level_insertFinal _ _ _ (par_cellInv hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar)
    (slot_le hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hFree

theorem parImg'_highKey : TreePage.highKey parImg' =
    TreePage.highKey (t₂.imgOf par) := by
  rw [parImg'_eq hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar]
  exact highKey_insertFinal _ _ _ (par_cellInv hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar)
    (slot_le hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hFree

theorem parImg'_rightLink : TreePage.rightLink parImg' =
    TreePage.rightLink (t₂.imgOf par) := by
  rw [parImg'_eq hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar]
  exact rightLink_insertFinal _ _ _ (par_cellInv hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar)
    (slot_le hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar) hFree

/-- The canonical mid-tree derivation of `src`: the child step
from `par` at slot `slot - 1`.  Its bounds are exactly the
fixed signature's `Lsrc`/`Hsrc` expressions. -/
theorem src_inTree : InTree t₂ src (if slot - 1 = 0 then lowP
      else some (TreePage.internalCell (t₂.imgOf par) (slot - 1)).key)
    (if slot < TreePage.cellCount (t₂.imgOf par)
      then some (TreePage.internalCell (t₂.imgOf par) slot).key
      else highP) (depthP + 1) := by
  have h := InTree.child hpar hparType (slot_sub_one_lt hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar)
  rw [hcell] at h
  have e : slot - 1 + 1 = slot := by omega
  rw [e] at h
  exact h

/-- `src` is not the root: the root is either `par` (internal)
or a page whose only derivations are trivial, while `par` is
reachable and internal and `src` is a leaf (below).  Proved
via levels after `src_level_zero`. -/
theorem src_level_zero :
    (TreePage.level (t₂.imgOf src)).toNat = 0 := by
  have hsrc := src_inTree hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar
  have h1 := hmid.sib_level _ _ _ hsrc
  have h2 := (hmid.sib_local).2.1.1 hmid.sib_type
  rw [h1] at h2
  exact congrArg UInt16.toNat h2

theorem src_type_leaf :
    TreePage.type (t₂.imgOf src) = PageType.leaf := by
  have hsrc := src_inTree hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar
  have hshape := (hmid.local_inv _ _ _ _ hsrc).2.1
  cases hty : TreePage.type (t₂.imgOf src) with
  | leaf => rfl
  | internal =>
    have hpos := hshape.2 hty
    have hz := src_level_zero hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar
    have h0 : TreePage.level (t₂.imgOf src) = 0 :=
      UInt16.toNat_inj.mp hz
    rw [h0] at hpos
    exact absurd hpos (by decide)

theorem par_ne_src : par ≠ src := by
  intro he
  have hshape := (hmid.local_inv par lowP highP depthP hpar).2.1
  have hpos := hshape.2 hparType
  have hz := src_level_zero hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar
  have h0 : TreePage.level (t₂.imgOf src) = 0 :=
    UInt16.toNat_inj.mp hz
  have h0' : TreePage.level (t₂.imgOf par) = 0 := by
    rw [he]; exact h0
  rw [h0'] at hpos
  exact absurd hpos (by decide)

theorem src_ne_root : src ≠ t₂.root := by
  intro he
  have hleaf : TreePage.type (t₂.imgOf t₂.root) =
      PageType.leaf := he ▸ src_type_leaf hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar
  cases inTree_eq_root_or_root_internal hpar with
  | inl hpr =>
    exact par_ne_src hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar
      (hpr.trans he.symm)
  | inr hint =>
    rw [hleaf] at hint
    cases hint

theorem par_ne_sib : par ≠ sib := by
  intro he
  exact hfreshSib lowP highP depthP (he ▸ hpar)

theorem sib_ne_src : sib ≠ src := by
  intro he
  subst he
  exact hfreshSib _ _ _ (src_inTree hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar)

/-- The fixed signature's bounds phrasing of `hsrcpar`,
derived from the factorisation form: every mid-tree
derivation of `src` has bounds `(Lsrc, Hsrc, depthP + 1)`. -/
theorem src_bounds_of_factorisation {l : Option ByteArray}
    {hh : Option ByteArray} {d : Nat} (h : InTree t₂ src l hh d) :
    l = (if slot - 1 = 0 then lowP
      else some (TreePage.internalCell (t₂.imgOf par) (slot - 1)).key) ∧
    hh = (if slot < TreePage.cellCount (t₂.imgOf par)
      then some (TreePage.internalCell (t₂.imgOf par) slot).key
      else highP) ∧ d = depthP + 1 := by
  have hne := src_ne_root hmid hpar hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar
  cases h with
  | root => exact absurd rfl hne
  | @child p lp hp dp i hp' htypep hip =>
    obtain ⟨hpar_eq, hi_eq, hlp_eq, hhp_eq, hdp_eq⟩ :=
      hsrcpar.2 hp' hip rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hpar_eq, hlp_eq, hi_eq]
    · rw [hpar_eq, hhp_eq, hi_eq,
        show slot - 1 + 1 = slot by omega]
    · rw [hdp_eq]

/-- The split key lies in `par`'s routed range, for *every*
derivation of `par`: chain `src_key_range` at the `src`
derivation through this parent with `i2_sep_range` at this
parent for the neighbouring separators (slot `slot - 1` on
the low side, slot `slot` on the high side).  This is what
the new `i2_sep_range` field of the conclusion needs for the
posted separator, and it is also the `(lowP, highP)` instance
the fixed signature's sketch described. -/
theorem splitKey_in_par_range {lp : Option ByteArray}
    {hp : Option ByteArray} {dp : Nat}
    (hpard : InTree t₂ par lp hp dp) :
    InRange splitKey lp hp := by
  have hsrc : InTree t₂ src
      (if slot - 1 = 0 then lp
       else some (TreePage.internalCell (t₂.imgOf par)
         (slot - 1)).key)
      (if slot < TreePage.cellCount (t₂.imgOf par)
       then some (TreePage.internalCell (t₂.imgOf par) slot).key
       else hp) (dp + 1) := by
    have h := InTree.child hpard hparType
      (slot_sub_one_lt hmid hpar hparType hslot1 hcell hCnt655
        hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar)
    rw [hcell] at h
    have e : slot - 1 + 1 = slot := by omega
    rw [e] at h
    exact h
  obtain ⟨hlo, hhi⟩ := hmid.src_key_range _ _ _ hsrc
  refine ⟨?_, ?_⟩
  · cases lp with
    | none => trivial
    | some l' =>
      by_cases h0 : slot - 1 = 0
      · rw [if_pos h0] at hlo
        exact hlo
      · rw [if_neg h0] at hlo
        have hlo' : KeyLe
            (TreePage.internalCell (t₂.imgOf par)
              (slot - 1)).key splitKey := hlo
        have hsep := hmid.i2_sep_range par _ hp dp hpard
          hparType (slot - 1) (by omega)
          (slot_sub_one_lt hmid hpar hparType hslot1 hcell
            hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
            hsrcpar)
        have hsep_lo : KeyLe l'
            (TreePage.internalCell (t₂.imgOf par)
              (slot - 1)).key := hsep.1
        show KeyLe l' splitKey
        exact keyLe_trans hsep_lo hlo'
  · cases hp with
    | none => trivial
    | some h' =>
      by_cases hc : slot < TreePage.cellCount (t₂.imgOf par)
      · rw [if_pos hc] at hhi
        have hhi' : KeyLt splitKey
            (TreePage.internalCell (t₂.imgOf par) slot).key :=
          hhi
        have hsep := hmid.i2_sep_range par lp _ dp hpard
          hparType slot hslot1 hc
        have hsep_hi : KeyLt
            (TreePage.internalCell (t₂.imgOf par) slot).key
            h' := hsep.2
        show KeyLt splitKey h'
        exact keyLt_trans hhi' hsep_hi
      · rw [if_neg hc] at hhi
        show KeyLt splitKey h'
        exact hhi

/- **Recorded obligation (1): decomposition of derivations
in the posted tree.**  Every derivation in
`t₂.update par parImg'` is one of:

* an unchanged `t₂` derivation of a page other than
  `src`/`sib` (same bounds, same depth);
* the re-based derivation of `src`: routed low as in the
  mid tree, routed high now `splitKey`, at depth
  `depthP + 1`;
* the new derivation of `sib` at `(some splitKey, Hsrc,
  depthP + 1)`, where `Hsrc` is `src`'s old routed high.

The proof is by induction on the posted-tree derivation.
Steps from a page other than `par` use the old image; steps
from `par` are analysed by slot: slots `< slot` keep their
old cells (slot `slot - 1` is `src`, re-based; the other
slots' children keep their bounds because their high
neighbour is still below the insertion), slot `slot` is the
new cell, and slots `> slot` are the old slots shifted by
one, whose routed bounds are unchanged.  Occurrences of
`src` under any other parent, or at any other slot of
`par`, are excluded by the factorisation `hsrcpar`;
occurrences of `sib` in `t₂` are excluded by `hfreshSib`. -/
set_option maxHeartbeats 1000000 in
theorem inTree_post_decomp {x : PageId} {l : Option ByteArray}
    {hh : Option ByteArray} {d : Nat}
    (h : InTree (t₂.update par parImg') x l hh d) :
    (InTree t₂ x l hh d ∧ x ≠ src ∧ x ≠ sib) ∨
    (x = src ∧
      l = (if slot - 1 = 0 then lowP
        else some (TreePage.internalCell (t₂.imgOf par)
          (slot - 1)).key) ∧
      hh = some splitKey ∧ d = depthP + 1) ∨
    (x = sib ∧ l = some splitKey ∧
      hh = (if slot < TreePage.cellCount (t₂.imgOf par)
        then some (TreePage.internalCell (t₂.imgOf par)
          slot).key
        else highP) ∧
      d = depthP + 1) := by
  induction h with
  | root =>
    have hroot : (t₂.update par parImg').root = t₂.root := rfl
    refine Or.inl ⟨InTree.root, ?_, ?_⟩
    · rw [hroot]
      exact Ne.symm (src_ne_root hmid hpar hparType hslot1 hcell
        hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
        hsrcpar)
    · rw [hroot]
      intro he
      exact hfreshSib none none 0 (he ▸ InTree.root)
  | @child p lp hp dp i hp' htypep hip ih =>
    rcases ih with ⟨hpT, hpns, hpnb⟩ |
      ⟨hps, -, -, hpd⟩ | ⟨hpb, -, -, hpd⟩
    · -- parent has an unchanged t₂ derivation, p ≠ src, sib
      by_cases hpp : p = par
      · rw [hpp] at hpT htypep hip ⊢
        have himgp : (t₂.update par parImg').imgOf par =
            parImg' := AbsTree.update_self _ _ _
        rw [himgp] at htypep hip ⊢
        have hcc' : TreePage.cellCount parImg' =
            TreePage.cellCount (t₂.imgOf par) + 1 :=
          parImg'_cellCount hmid hpar hparType hslot1 hcell
            hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
            hsrcpar
        rw [hcc'] at hip
        obtain ⟨-, -, hlp_eq, hhp_eq, hdp_eq⟩ :=
          hsrcpar.2 hpT (slot_sub_one_lt hmid hpar hparType
            hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg'
            hfreshSib hsrcpar) hcell
        by_cases hi1 : i = slot - 1
        · -- the src step, re-based
          subst hi1
          have hlt : slot - 1 < slot := by omega
          have htarget : (TreePage.internalCell parImg'
              (slot - 1)).child = src := by
            rw [parImg'_cell_lt hmid hpar hparType hslot1 hcell
              hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
              hsrcpar hlt]
            exact hcell
          have hl : (if slot - 1 = 0 then lp
              else some (TreePage.internalCell parImg'
                (slot - 1)).key) =
              (if slot - 1 = 0 then lowP
              else some (TreePage.internalCell (t₂.imgOf par)
                (slot - 1)).key) := by
            rw [parImg'_cell_lt hmid hpar hparType hslot1 hcell
              hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
              hsrcpar hlt, hlp_eq]
          have hhh : (if slot - 1 + 1 <
                TreePage.cellCount parImg'
              then some (TreePage.internalCell parImg'
                (slot - 1 + 1)).key
              else hp) = some splitKey := by
            have e1 : slot - 1 + 1 = slot := by omega
            rw [e1, hcc', if_pos (by
              have h := slot_le hmid hpar hparType hslot1 hcell
                hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
                hsrcpar
              omega), parImg'_cell_slot_key hmid hpar hparType
              hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2
              himg' hfreshSib hsrcpar]
          exact Or.inr (Or.inl ⟨htarget, hl, hhh, by
            rw [hdp_eq]⟩)
        · by_cases hi2 : i = slot
          · -- the new sib step
            rw [hi2] at ⊢
            have hl : (if slot = 0 then lp
                else some (TreePage.internalCell parImg'
                  slot).key) = some splitKey := by
              rw [if_neg (by omega : ¬ slot = 0),
                parImg'_cell_slot_key hmid hpar hparType hslot1
                hcell hCnt655 hKeySize hFree hNb1 hNb2 himg'
                hfreshSib hsrcpar]
            have hhh : (if slot + 1 <
                  TreePage.cellCount parImg'
                then some (TreePage.internalCell parImg'
                  (slot + 1)).key
                else hp) =
                (if slot < TreePage.cellCount (t₂.imgOf par)
                then some (TreePage.internalCell (t₂.imgOf par)
                  slot).key
                else highP) := by
              by_cases hc : slot <
                  TreePage.cellCount (t₂.imgOf par)
              · rw [hcc', if_pos (by omega : slot + 1 <
                    TreePage.cellCount (t₂.imgOf par) + 1),
                  parImg'_cell_gt hmid hpar hparType hslot1
                    hcell hCnt655 hKeySize hFree hNb1 hNb2 himg'
                    hfreshSib hsrcpar (by omega : slot < slot + 1)
                    (by omega : slot + 1 ≤
                      TreePage.cellCount (t₂.imgOf par)),
                  show slot + 1 - 1 = slot by omega, if_pos hc]
              · rw [hcc', if_neg (by
                    have h := slot_le hmid hpar hparType hslot1
                      hcell hCnt655 hKeySize hFree hNb1 hNb2
                      himg' hfreshSib hsrcpar
                    omega : ¬ slot + 1 <
                      TreePage.cellCount (t₂.imgOf par) + 1),
                  if_neg hc, hhp_eq]
            exact Or.inr (Or.inr
              ⟨parImg'_cell_slot_child hmid hpar hparType
                hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2
                himg' hfreshSib hsrcpar, hl, hhh, by
                rw [hdp_eq]⟩)
          · by_cases hi3 : i < slot
            · -- an old slot below the insertion
              have hcell_i : TreePage.internalCell parImg' i =
                  TreePage.internalCell (t₂.imgOf par) i :=
                parImg'_cell_lt hmid hpar hparType hslot1 hcell
                  hCnt655 hKeySize hFree hNb1 hNb2 himg'
                  hfreshSib hsrcpar hi3
              have hi_cnt : i <
                  TreePage.cellCount (t₂.imgOf par) := by omega
              have hder : InTree t₂
                  ((TreePage.internalCell (t₂.imgOf par)
                    i).child)
                  (if i = 0 then lp
                  else some (TreePage.internalCell
                    (t₂.imgOf par) i).key)
                  (if i + 1 < TreePage.cellCount (t₂.imgOf par)
                  then some (TreePage.internalCell
                    (t₂.imgOf par) (i + 1)).key
                  else hp) (dp + 1) :=
                InTree.child hpT hparType hi_cnt
              have hhh : (if i + 1 <
                    TreePage.cellCount parImg'
                  then some (TreePage.internalCell parImg'
                    (i + 1)).key
                  else hp) =
                  (if i + 1 < TreePage.cellCount (t₂.imgOf par)
                  then some (TreePage.internalCell
                    (t₂.imgOf par) (i + 1)).key
                  else hp) := by
                rw [hcc', if_pos (by omega : i + 1 <
                      TreePage.cellCount (t₂.imgOf par) + 1),
                    if_pos (by omega : i + 1 <
                      TreePage.cellCount (t₂.imgOf par)),
                    parImg'_cell_lt hmid hpar hparType hslot1
                      hcell hCnt655 hKeySize hFree hNb1 hNb2
                      himg' hfreshSib hsrcpar (by omega : i + 1 <
                        slot)]
              have hxsrc : (TreePage.internalCell parImg'
                  i).child ≠ src := by
                rw [hcell_i]
                intro hch
                obtain ⟨-, hi_eq, -⟩ := hsrcpar.2 hpT hi_cnt hch
                exact hi1 hi_eq
              have hxsib : (TreePage.internalCell parImg'
                  i).child ≠ sib := by
                rw [hcell_i]
                intro hch
                have hder' := hder
                rw [hch] at hder'
                exact hfreshSib _ _ _ hder'
              refine Or.inl ⟨?_, hxsrc, hxsib⟩
              rwa [← hhh, ← hcell_i] at hder
            · -- an old slot above the insertion, shifted by one
              have hi_gt : slot < i := by omega
              have hi_le : i ≤
                  TreePage.cellCount (t₂.imgOf par) := by omega
              have hcell_i : TreePage.internalCell parImg' i =
                  TreePage.internalCell (t₂.imgOf par) (i - 1) :=
                parImg'_cell_gt hmid hpar hparType hslot1 hcell
                  hCnt655 hKeySize hFree hNb1 hNb2 himg'
                  hfreshSib hsrcpar hi_gt hi_le
              have hi1_cnt : i - 1 <
                  TreePage.cellCount (t₂.imgOf par) := by omega
              have hder : InTree t₂
                  ((TreePage.internalCell (t₂.imgOf par)
                    (i - 1)).child)
                  (if i - 1 = 0 then lp
                  else some (TreePage.internalCell
                    (t₂.imgOf par) (i - 1)).key)
                  (if (i - 1) + 1 <
                    TreePage.cellCount (t₂.imgOf par)
                  then some (TreePage.internalCell
                    (t₂.imgOf par) ((i - 1) + 1)).key
                  else hp) (dp + 1) :=
                InTree.child hpT hparType hi1_cnt
              have hl : (if i = 0 then lp
                  else some (TreePage.internalCell parImg'
                    i).key) =
                  (if i - 1 = 0 then lp
                  else some (TreePage.internalCell
                    (t₂.imgOf par) (i - 1)).key) := by
                rw [if_neg (by omega : ¬ i = 0),
                  if_neg (by omega : ¬ i - 1 = 0), hcell_i]
              have hhh : (if i + 1 <
                    TreePage.cellCount parImg'
                  then some (TreePage.internalCell parImg'
                    (i + 1)).key
                  else hp) =
                  (if (i - 1) + 1 <
                    TreePage.cellCount (t₂.imgOf par)
                  then some (TreePage.internalCell
                    (t₂.imgOf par) ((i - 1) + 1)).key
                  else hp) := by
                rw [hcc']
                by_cases hc : i + 1 <
                    TreePage.cellCount (t₂.imgOf par) + 1
                · rw [if_pos hc, if_pos (by omega : (i - 1) + 1 <
                        TreePage.cellCount (t₂.imgOf par)),
                      parImg'_cell_gt hmid hpar hparType hslot1
                        hcell hCnt655 hKeySize hFree hNb1 hNb2
                        himg' hfreshSib hsrcpar (by omega :
                          slot < i + 1) (by omega : i + 1 ≤
                          TreePage.cellCount (t₂.imgOf par)),
                      show i + 1 - 1 = (i - 1) + 1 by omega]
                · rw [if_neg hc, if_neg (by omega :
                      ¬ (i - 1) + 1 <
                        TreePage.cellCount (t₂.imgOf par))]
              have hxsrc : (TreePage.internalCell parImg'
                  i).child ≠ src := by
                rw [hcell_i]
                intro hch
                obtain ⟨-, hi_eq, -⟩ := hsrcpar.2 hpT hi1_cnt
                  hch
                omega
              have hxsib : (TreePage.internalCell parImg'
                  i).child ≠ sib := by
                rw [hcell_i]
                intro hch
                have hder' := hder
                rw [hch] at hder'
                exact hfreshSib _ _ _ hder'
              refine Or.inl ⟨?_, hxsrc, hxsib⟩
              rwa [← hl, ← hhh, ← hcell_i] at hder
      · -- parent is not par: image unchanged
        have himgp : (t₂.update par parImg').imgOf p =
            t₂.imgOf p := AbsTree.update_ne t₂ par parImg' hpp
        rw [himgp] at htypep hip ⊢
        by_cases hxsrc : (TreePage.internalCell (t₂.imgOf p)
            i).child = src
        · exfalso
          obtain ⟨hpar_eq, -⟩ := hsrcpar.2 hpT hip hxsrc
          exact hpp hpar_eq
        · by_cases hxsib : (TreePage.internalCell (t₂.imgOf p)
              i).child = sib
          · exfalso
            have hder := InTree.child hpT htypep hip
            rw [hxsib] at hder
            exact hfreshSib _ _ _ hder
          · exact Or.inl ⟨InTree.child hpT htypep hip, hxsrc,
              hxsib⟩
    · -- parent is src in the posted tree: a leaf, no step
      have himgp : (t₂.update par parImg').imgOf p =
          t₂.imgOf p := by
        rw [hps]
        exact AbsTree.update_ne t₂ par parImg'
          (Ne.symm (par_ne_src hmid hpar hparType hslot1 hcell
            hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
            hsrcpar))
      rw [himgp, hps, src_type_leaf hmid hpar hparType hslot1
        hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
        hsrcpar] at htypep
      cases htypep
    · -- parent is sib in the posted tree: a leaf, no step
      have himgp : (t₂.update par parImg').imgOf p =
          t₂.imgOf p := by
        rw [hpb]
        exact AbsTree.update_ne t₂ par parImg'
          (Ne.symm (par_ne_sib hmid hpar hparType hslot1 hcell
            hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
            hsrcpar))
      rw [himgp, hpb, hmid.sib_type] at htypep
      cases htypep

/- **Recorded obligation (2): the forward mirror.**  Every
`t₂` derivation transports to the posted tree with the same
bounds, except derivations of `src` itself: by the
factorisation `hsrcpar`, every such derivation ends with
`par`'s slot `slot - 1` step over `(lowP, highP, depthP)`,
and it transports to the re-based derivation of `src` at
`(Lsrc, some splitKey, depthP + 1)` (the last component).
Steps from `par` at slots other than `slot - 1` are shifted
to the corresponding posted slot (`i` below the insertion,
`i + 1` above it) with unchanged bounds. -/
set_option maxHeartbeats 1000000 in
theorem inTree_post_fwd {x : PageId} {l : Option ByteArray}
    {hh : Option ByteArray} {d : Nat}
    (h : InTree t₂ x l hh d) :
    InTree (t₂.update par parImg') x l hh d ∨
    (x = src ∧
      l = (if slot - 1 = 0 then lowP
        else some (TreePage.internalCell (t₂.imgOf par)
          (slot - 1)).key) ∧
      hh = (if slot < TreePage.cellCount (t₂.imgOf par)
        then some (TreePage.internalCell (t₂.imgOf par)
          slot).key
        else highP) ∧
      d = depthP + 1 ∧
      InTree (t₂.update par parImg') src
        (if slot - 1 = 0 then lowP
        else some (TreePage.internalCell (t₂.imgOf par)
          (slot - 1)).key)
        (some splitKey) (depthP + 1)) := by
  induction h with
  | root => exact Or.inl InTree.root
  | @child p lp hp dp i hp' htypep hip ih =>
    rcases ih with hpT' | ⟨hps, -, -, -, -⟩
    · by_cases hpp : p = par
      · rw [hpp] at hpT' hp' htypep hip ⊢
        have himgp : (t₂.update par parImg').imgOf par =
            parImg' := AbsTree.update_self _ _ _
        have hcc' : TreePage.cellCount parImg' =
            TreePage.cellCount (t₂.imgOf par) + 1 :=
          parImg'_cellCount hmid hpar hparType hslot1 hcell
            hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
            hsrcpar
        by_cases hi1 : i = slot - 1
        · -- the src step: re-based transport
          subst hi1
          obtain ⟨-, -, hlp_eq, hhp_eq, hdp_eq⟩ :=
            hsrcpar.2 hp' hip hcell
          have hparT' : InTree (t₂.update par parImg') par
              lowP highP depthP := by
            rwa [hlp_eq, hhp_eq, hdp_eq] at hpT'
          have hstep : InTree (t₂.update par parImg') src
              (if slot - 1 = 0 then lowP
              else some (TreePage.internalCell (t₂.imgOf par)
                (slot - 1)).key)
              (some splitKey) (depthP + 1) := by
            have hst := InTree.child hparT'
              (show TreePage.type
                ((t₂.update par parImg').imgOf par) =
                PageType.internal by
                rw [himgp]
                exact parImg'_type hmid hpar hparType hslot1
                  hcell hCnt655 hKeySize hFree hNb1 hNb2 himg'
                  hfreshSib hsrcpar)
              (show slot - 1 <
                TreePage.cellCount
                  ((t₂.update par parImg').imgOf par) by
                rw [himgp, hcc']
                have h := slot_sub_one_lt hmid hpar hparType
                  hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2
                  himg' hfreshSib hsrcpar
                omega)
            rw [himgp] at hst
            have hlt : slot - 1 < slot := by omega
            rw [parImg'_cell_lt hmid hpar hparType hslot1 hcell
              hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
              hsrcpar hlt, hcell] at hst
            have e1 : slot - 1 + 1 = slot := by omega
            rw [e1, hcc', if_pos (show
              slot < TreePage.cellCount (t₂.imgOf par) + 1 by
              have h := slot_le hmid hpar hparType hslot1 hcell
                hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
                hsrcpar
              omega), parImg'_cell_slot_key hmid hpar hparType
              hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2
              himg' hfreshSib hsrcpar] at hst
            exact hst
          refine Or.inr ⟨hcell, ?_, ?_, ?_, hstep⟩
          · rw [hlp_eq]
          · rw [hhp_eq, show slot - 1 + 1 = slot by omega]
          · rw [hdp_eq]
        · by_cases hi3 : i < slot - 1
          · -- old slot below the insertion: same posted slot
            have hcell_i : TreePage.internalCell parImg' i =
                TreePage.internalCell (t₂.imgOf par) i :=
              parImg'_cell_lt hmid hpar hparType hslot1 hcell
                hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
                hsrcpar (by omega : i < slot)
            have hstep := InTree.child hpT'
                (show TreePage.type
                  ((t₂.update par parImg').imgOf par) =
                  PageType.internal by
                  rw [himgp]
                  exact parImg'_type hmid hpar hparType hslot1
                    hcell hCnt655 hKeySize hFree hNb1 hNb2 himg'
                    hfreshSib hsrcpar)
                (show i < TreePage.cellCount
                    ((t₂.update par parImg').imgOf par) by
                  rw [himgp, hcc']; omega)
            have hhh : (if i + 1 < TreePage.cellCount parImg'
                then some (TreePage.internalCell parImg'
                  (i + 1)).key
                else hp) =
                (if i + 1 < TreePage.cellCount (t₂.imgOf par)
                then some (TreePage.internalCell (t₂.imgOf par)
                  (i + 1)).key
                else hp) := by
              rw [hcc', if_pos (by omega : i + 1 <
                    TreePage.cellCount (t₂.imgOf par) + 1),
                  if_pos (by omega : i + 1 <
                    TreePage.cellCount (t₂.imgOf par)),
                  parImg'_cell_lt hmid hpar hparType hslot1
                    hcell hCnt655 hKeySize hFree hNb1 hNb2 himg'
                    hfreshSib hsrcpar (by omega : i + 1 < slot)]
            rw [himgp] at hstep
            exact Or.inl (by rwa [hhh, hcell_i] at hstep)
          · -- old slot above slot - 1: posted slot i + 1
            have hcell_i : TreePage.internalCell parImg'
                (i + 1) =
                TreePage.internalCell (t₂.imgOf par) i :=
              parImg'_cell_gt hmid hpar hparType hslot1 hcell
                hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
                hsrcpar (by omega : slot < i + 1)
                (by omega : i + 1 ≤
                  TreePage.cellCount (t₂.imgOf par))
            have hstep := InTree.child hpT'
                (show TreePage.type
                  ((t₂.update par parImg').imgOf par) =
                  PageType.internal by
                  rw [himgp]
                  exact parImg'_type hmid hpar hparType hslot1
                    hcell hCnt655 hKeySize hFree hNb1 hNb2 himg'
                    hfreshSib hsrcpar)
                (show i + 1 < TreePage.cellCount
                    ((t₂.update par parImg').imgOf par) by
                  rw [himgp, hcc']; omega)
            have hl : (if i + 1 = 0 then lp
                else some (TreePage.internalCell parImg'
                  (i + 1)).key) =
                (if i = 0 then lp
                else some (TreePage.internalCell (t₂.imgOf par)
                  i).key) := by
              by_cases hi0 : i = 0
              · exfalso
                omega
              · rw [if_neg (by omega : ¬ i + 1 = 0),
                  if_neg hi0, hcell_i]
            have hhh : (if (i + 1) + 1 <
                  TreePage.cellCount parImg'
                then some (TreePage.internalCell parImg'
                  (i + 1 + 1)).key
                else hp) =
                (if i + 1 < TreePage.cellCount (t₂.imgOf par)
                then some (TreePage.internalCell (t₂.imgOf par)
                  (i + 1)).key
                else hp) := by
              rw [hcc']
              by_cases hc : i + 1 <
                  TreePage.cellCount (t₂.imgOf par)
              · rw [if_pos (by omega : i + 1 + 1 <
                      TreePage.cellCount (t₂.imgOf par) + 1),
                    if_pos hc,
                    parImg'_cell_gt hmid hpar hparType hslot1
                      hcell hCnt655 hKeySize hFree hNb1 hNb2
                      himg' hfreshSib hsrcpar (by omega :
                        slot < i + 1 + 1) (by omega : i + 1 + 1 ≤
                        TreePage.cellCount (t₂.imgOf par)),
                    show i + 1 + 1 - 1 = i + 1 by omega]
              · rw [if_neg (by omega : ¬ i + 1 + 1 <
                      TreePage.cellCount (t₂.imgOf par) + 1),
                    if_neg hc]
            rw [himgp] at hstep
            exact Or.inl (by rwa [hl, hhh, hcell_i] at hstep)
      · -- parent is not par: image unchanged
        have himgp : (t₂.update par parImg').imgOf p =
            t₂.imgOf p := AbsTree.update_ne t₂ par parImg' hpp
        have hstep := InTree.child hpT'
          (show TreePage.type
            ((t₂.update par parImg').imgOf p) =
            PageType.internal by rw [himgp]; exact htypep)
          (show i < TreePage.cellCount
              ((t₂.update par parImg').imgOf p) by
            rw [himgp]; exact hip)
        rw [himgp] at hstep
        exact Or.inl hstep
    · -- parent is src in the mid tree: a leaf, no step
      rw [hps, src_type_leaf hmid hpar hparType hslot1 hcell
        hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
        hsrcpar] at htypep
      cases htypep

/-- The located parent's derivation transports unchanged
(`par ≠ src`, so the forward mirror's re-based case does
not apply). -/
theorem par_inTree_post :
    InTree (t₂.update par parImg') par lowP highP depthP := by
  rcases inTree_post_fwd hmid hpar hparType hslot1 hcell
      hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar
      hpar with h | ⟨hps, -⟩
  · exact h
  · exact absurd hps (par_ne_src hmid hpar hparType hslot1
      hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
      hsrcpar)

/-- The new derivation of `sib` in the posted tree: the
child step from `par` at the inserted slot. -/
theorem sib_inTree_post :
    InTree (t₂.update par parImg') sib (some splitKey)
      (if slot < TreePage.cellCount (t₂.imgOf par)
      then some (TreePage.internalCell (t₂.imgOf par) slot).key
      else highP) (depthP + 1) := by
  have hpar' := par_inTree_post hmid hpar hparType hslot1 hcell
    hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar
  have himgp : (t₂.update par parImg').imgOf par = parImg' :=
    AbsTree.update_self _ _ _
  have hcc' : TreePage.cellCount parImg' =
      TreePage.cellCount (t₂.imgOf par) + 1 :=
    parImg'_cellCount hmid hpar hparType hslot1 hcell hCnt655
      hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar
  have hstep := InTree.child hpar'
    (show TreePage.type ((t₂.update par parImg').imgOf par) =
      PageType.internal by
      rw [himgp]
      exact parImg'_type hmid hpar hparType hslot1 hcell
        hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
        hsrcpar)
    (show slot < TreePage.cellCount
        ((t₂.update par parImg').imgOf par) by
      rw [himgp, hcc']
      have h := slot_le hmid hpar hparType hslot1 hcell hCnt655
        hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar
      omega)
  rw [himgp] at hstep
  have hhh : (if slot + 1 < TreePage.cellCount parImg'
      then some (TreePage.internalCell parImg'
        (slot + 1)).key
      else highP) =
      (if slot < TreePage.cellCount (t₂.imgOf par)
      then some (TreePage.internalCell (t₂.imgOf par)
        slot).key
      else highP) := by
    by_cases hc : slot < TreePage.cellCount (t₂.imgOf par)
    · rw [hcc', if_pos (by omega : slot + 1 <
          TreePage.cellCount (t₂.imgOf par) + 1),
        parImg'_cell_gt hmid hpar hparType hslot1 hcell hCnt655
          hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar
          (by omega : slot < slot + 1) (by omega : slot + 1 ≤
            TreePage.cellCount (t₂.imgOf par)),
        show slot + 1 - 1 = slot by omega, if_pos hc]
    · rw [hcc', if_neg (by
          have h := slot_le hmid hpar hparType hslot1 hcell
            hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
            hsrcpar
          omega : ¬ slot + 1 <
            TreePage.cellCount (t₂.imgOf par) + 1), if_neg hc]
  rwa [parImg'_cell_slot_child hmid hpar hparType hslot1 hcell
    hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar,
    if_neg (by omega : ¬ slot = 0),
    parImg'_cell_slot_key hmid hpar hparType hslot1 hcell
    hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar,
    hhh] at hstep

/- **Item 5, step (ii): the posting assembly**, with the
one extra hypothesis recorded in the module header.
`hsibEnd` is the sibling end-of-chain fact
(`sib_link_end`): when `src`'s mid-tree routed high is
`none`, `sib`'s right link is `0`.  It is exactly what
`TreeInv.i3_end` at the newly routed `sib` needs, and it was
*not* implied by `TreeInvMid`'s fields as defined in
Round 4 (see the header's countermodel shape) — Round 5
added it as the field `TreeInvMid.sib_link_end`, which is
how the headline theorem discharges it; every other field
of the conclusion is assembled from `TreeInvMid` alone.
With `hsibEnd`
supplied, the posted tree satisfies the full `TreeInv`
(Round 5 checker-faithful form). -/
set_option maxHeartbeats 1000000 in
theorem treeInv_split_post_with_sib_link_end
    (hsibEnd : ∀ low depth, InTree t₂ src low none depth →
      TreePage.rightLink (t₂.imgOf sib) = 0) :
    TreeInv (t₂.update par parImg') := by
  have hsrcDeriv := src_inTree hmid hpar hparType hslot1 hcell
    hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar
  have hdecomp : ∀ {x : PageId} {l hh : Option ByteArray}
      {d : Nat}, InTree (t₂.update par parImg') x l hh d →
      (InTree t₂ x l hh d ∧ x ≠ src ∧ x ≠ sib) ∨
      (x = src ∧
        l = (if slot - 1 = 0 then lowP
          else some (TreePage.internalCell (t₂.imgOf par)
            (slot - 1)).key) ∧
        hh = some splitKey ∧ d = depthP + 1) ∨
      (x = sib ∧ l = some splitKey ∧
        hh = (if slot < TreePage.cellCount (t₂.imgOf par)
          then some (TreePage.internalCell (t₂.imgOf par)
            slot).key
          else highP) ∧
        d = depthP + 1) :=
    fun h => inTree_post_decomp hmid hpar hparType hslot1 hcell
      hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar h
  have hfwd : ∀ {x : PageId} {l hh : Option ByteArray}
      {d : Nat}, InTree t₂ x l hh d →
      InTree (t₂.update par parImg') x l hh d ∨
      (x = src ∧
        l = (if slot - 1 = 0 then lowP
          else some (TreePage.internalCell (t₂.imgOf par)
            (slot - 1)).key) ∧
        hh = (if slot < TreePage.cellCount (t₂.imgOf par)
          then some (TreePage.internalCell (t₂.imgOf par)
            slot).key
          else highP) ∧
        d = depthP + 1 ∧
        InTree (t₂.update par parImg') src
          (if slot - 1 = 0 then lowP
          else some (TreePage.internalCell (t₂.imgOf par)
            (slot - 1)).key)
          (some splitKey) (depthP + 1)) :=
    fun h => inTree_post_fwd hmid hpar hparType hslot1 hcell
      hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib hsrcpar h
  have hsibPost := sib_inTree_post hmid hpar hparType hslot1
    hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
    hsrcpar
  have himg_par : (t₂.update par parImg').imgOf par = parImg' :=
    AbsTree.update_self _ _ _
  have himg_src : (t₂.update par parImg').imgOf src =
      t₂.imgOf src :=
    AbsTree.update_ne _ _ _ (Ne.symm (par_ne_src hmid hpar
      hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2
      himg' hfreshSib hsrcpar))
  have himg_sib : (t₂.update par parImg').imgOf sib =
      t₂.imgOf sib :=
    AbsTree.update_ne _ _ _ (Ne.symm (par_ne_sib hmid hpar
      hparType hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2
      himg' hfreshSib hsrcpar))
  have hhigh : ∀ p, TreePage.highKey
      ((t₂.update par parImg').imgOf p) =
      TreePage.highKey (t₂.imgOf p) := by
    intro p
    by_cases hp : p = par
    · subst hp
      rw [himg_par, parImg'_highKey hmid hpar hparType hslot1
        hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
        hsrcpar]
    · rw [AbsTree.update_ne _ _ _ hp]
  have hlinkF : ∀ p, TreePage.rightLink
      ((t₂.update par parImg').imgOf p) =
      TreePage.rightLink (t₂.imgOf p) := by
    intro p
    by_cases hp : p = par
    · subst hp
      rw [himg_par, parImg'_rightLink hmid hpar hparType
        hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg'
        hfreshSib hsrcpar]
    · rw [AbsTree.update_ne _ _ _ hp]
  have hlevel : ∀ p, TreePage.level
      ((t₂.update par parImg').imgOf p) =
      TreePage.level (t₂.imgOf p) := by
    intro p
    by_cases hp : p = par
    · subst hp
      rw [himg_par, parImg'_level hmid hpar hparType hslot1
        hcell hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
        hsrcpar]
    · rw [AbsTree.update_ne _ _ _ hp]
  have hrootlevel : TreePage.level
      ((t₂.update par parImg').imgOf
        (t₂.update par parImg').root) =
      TreePage.level (t₂.imgOf t₂.root) := by
    have hr : (t₂.update par parImg').root = t₂.root := rfl
    rw [hr]
    exact hlevel _
  refine {
    local_inv := ?_, i2_high := ?_, i2_range := ?_,
    i2_sep_range := ?_, i1_unique := ?_, i3_link := ?_,
    i3_end := ?_, i4_levels := ?_ }
  · intro x l hh d hx
    rcases hdecomp hx with ⟨hxT, -, -⟩ | ⟨hxeq, -, -, -⟩ |
      ⟨hxeq, -, -, -⟩
    · by_cases hxpar : x = par
      · rw [hxpar] at hxT ⊢
        rw [himg_par]
        exact pageLocalInv_insertInternalCell (t₂.imgOf par)
          slot splitKey sib (hmid.local_inv _ _ _ _ hxT)
          hparType (slot_le hmid hpar hparType hslot1 hcell
            hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
            hsrcpar) hslot1 hCnt655 hKeySize hFree hNb1 hNb2
          parImg' himg'
      · rw [AbsTree.update_ne _ _ _ hxpar]
        exact hmid.local_inv _ _ _ _ hxT
    · rw [hxeq, himg_src]
      exact hmid.local_inv _ _ _ _ hsrcDeriv
    · rw [hxeq, himg_sib]
      exact hmid.sib_local
  · intro x l hh d hx
    rcases hdecomp hx with ⟨hxT, hxns, -⟩ |
      ⟨hxeq, -, hhh, -⟩ | ⟨hxeq, -, hhh, -⟩
    · rw [hhigh x]
      exact hmid.i2_high x l hh d hxT hxns
    · rw [hxeq, hhh]
      show TreePage.highKey
          ((t₂.update par parImg').imgOf src) = splitKey
      rw [himg_src]
      exact hmid.src_high
    · rw [hxeq, hhh, himg_sib]
      exact hmid.sib_high _ _ _ hsrcDeriv
  · intro x l hh d hx hty k hk
    rcases hdecomp hx with ⟨hxT, hxns, -⟩ |
      ⟨hxeq, hl, hhh, -⟩ | ⟨hxeq, hl, hhh, -⟩
    · by_cases hxpar : x = par
      · rw [hxpar] at hty
        rw [himg_par, parImg'_type hmid hpar hparType hslot1
          hcell hCnt655 hKeySize hFree hNb1 hNb2 himg'
          hfreshSib hsrcpar] at hty
        cases hty
      · rw [AbsTree.update_ne _ _ _ hxpar] at hty hk
        exact hmid.i2_range _ _ _ _ hxT hty hxns k hk
    · rw [hxeq, himg_src] at hk
      rw [hl, hhh]
      exact hmid.src_range _ _ _ hsrcDeriv k hk
    · rw [hxeq, himg_sib] at hk
      rw [hl, hhh]
      have hsib := hmid.sib_range _ _ _ hsrcDeriv k hk
      refine ⟨?_, hsib.2⟩
      show KeyLe splitKey k
      cases hsib.1 with
      | inl he => rw [he]; exact keyLe_refl _
      | inr hlt =>
        have h' : compareBytes splitKey k < 0 := hlt
        show compareBytes splitKey k ≤ 0
        omega
  · intro x l hh d hx hty i hi1 hi2
    rcases hdecomp hx with ⟨hxT, -, -⟩ | ⟨hxeq, -, -, -⟩ |
      ⟨hxeq, -, -, -⟩
    · by_cases hxpar : x = par
      · rw [hxpar] at hxT hty hi2 ⊢
        rw [himg_par] at hty hi2 ⊢
        rw [parImg'_cellCount hmid hpar hparType hslot1 hcell
          hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
          hsrcpar] at hi2
        by_cases hi_slot : i = slot
        · rw [hi_slot, parImg'_cell_slot_key hmid hpar
            hparType hslot1 hcell hCnt655 hKeySize hFree hNb1
            hNb2 himg' hfreshSib hsrcpar]
          exact splitKey_in_par_range hmid hpar hparType
            hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg'
            hfreshSib hsrcpar hxT
        · by_cases hi_lt : i < slot
          · rw [parImg'_cell_lt hmid hpar hparType hslot1
              hcell hCnt655 hKeySize hFree hNb1 hNb2 himg'
              hfreshSib hsrcpar hi_lt]
            exact hmid.i2_sep_range _ _ _ _ hxT hparType i hi1
              (by omega)
          · rw [parImg'_cell_gt hmid hpar hparType hslot1
              hcell hCnt655 hKeySize hFree hNb1 hNb2 himg'
              hfreshSib hsrcpar (by omega : slot < i)
              (by omega : i ≤
                TreePage.cellCount (t₂.imgOf par))]
            exact hmid.i2_sep_range _ _ _ _ hxT hparType
              (i - 1) (by omega) (by omega)
      · rw [AbsTree.update_ne _ _ _ hxpar] at hty hi2 ⊢
        exact hmid.i2_sep_range _ _ _ _ hxT hty i hi1 hi2
    · rw [hxeq, himg_src, src_type_leaf hmid hpar hparType
        hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg'
        hfreshSib hsrcpar] at hty
      cases hty
    · rw [hxeq, himg_sib, hmid.sib_type] at hty
      cases hty
  · intro x₁ l₁ hh₁ d₁ x₂ l₂ hh₂ d₂ hx₁ hx₂ ht₁ ht₂ hne k
      hk₁ hk₂
    rcases hdecomp hx₁ with ⟨hx₁T, hx₁ns, hx₁nb⟩ |
      ⟨hx₁eq, -, -, -⟩ | ⟨hx₁eq, -, -, -⟩
    · -- x₁ unchanged in t₂
      have ht₁T : TreePage.type (t₂.imgOf x₁) =
          PageType.leaf := by
        by_cases he : x₁ = par
        · rw [he] at ht₁
          rw [himg_par, parImg'_type hmid hpar hparType
            hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2
            himg' hfreshSib hsrcpar] at ht₁
          cases ht₁
        · rwa [AbsTree.update_ne _ _ _ he] at ht₁
      have hk₁T : k ∈ leafKeys (t₂.imgOf x₁) := by
        by_cases he : x₁ = par
        · rw [he] at ht₁
          rw [himg_par, parImg'_type hmid hpar hparType
            hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2
            himg' hfreshSib hsrcpar] at ht₁
          cases ht₁
        · rwa [AbsTree.update_ne _ _ _ he] at hk₁
      rcases hdecomp hx₂ with ⟨hx₂T, hx₂ns, hx₂nb⟩ |
        ⟨hx₂eq, -, -, -⟩ | ⟨hx₂eq, -, -, -⟩
      · have ht₂T : TreePage.type (t₂.imgOf x₂) =
            PageType.leaf := by
          by_cases he : x₂ = par
          · rw [he, himg_par, parImg'_type hmid hpar
              hparType hslot1 hcell hCnt655 hKeySize hFree
              hNb1 hNb2 himg' hfreshSib hsrcpar] at ht₂
            cases ht₂
          · rwa [AbsTree.update_ne _ _ _ he] at ht₂
        have hk₂T : k ∈ leafKeys (t₂.imgOf x₂) := by
          by_cases he : x₂ = par
          · rw [he, himg_par, parImg'_type hmid hpar
              hparType hslot1 hcell hCnt655 hKeySize hFree
              hNb1 hNb2 himg' hfreshSib hsrcpar] at ht₂
            cases ht₂
          · rwa [AbsTree.update_ne _ _ _ he] at hk₂
        exact hmid.i1_unique _ _ _ _ _ _ _ _ hx₁T hx₂T ht₁T
          ht₂T hne k hk₁T hk₂T
      · rw [hx₂eq, himg_src] at hk₂
        exact hmid.i1_unique _ _ _ _ _ _ _ _ hx₁T hsrcDeriv
          ht₁T (src_type_leaf hmid hpar hparType hslot1 hcell
            hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
            hsrcpar) hx₁ns k hk₁T hk₂
      · rw [hx₂eq, himg_sib] at hk₂
        exact hmid.sib_absent _ _ _ _ hx₁T ht₁T hx₁ns k hk₂
          hk₁T
    · -- x₁ = src
      have hk₁T : k ∈ leafKeys (t₂.imgOf src) := by
        rwa [hx₁eq, himg_src] at hk₁
      rcases hdecomp hx₂ with ⟨hx₂T, hx₂ns, hx₂nb⟩ |
        ⟨hx₂eq, -, -, -⟩ | ⟨hx₂eq, -, -, -⟩
      · have ht₂T : TreePage.type (t₂.imgOf x₂) =
            PageType.leaf := by
          by_cases he : x₂ = par
          · rw [he, himg_par, parImg'_type hmid hpar
              hparType hslot1 hcell hCnt655 hKeySize hFree
              hNb1 hNb2 himg' hfreshSib hsrcpar] at ht₂
            cases ht₂
          · rwa [AbsTree.update_ne _ _ _ he] at ht₂
        have hk₂T : k ∈ leafKeys (t₂.imgOf x₂) := by
          by_cases he : x₂ = par
          · rw [he, himg_par, parImg'_type hmid hpar
              hparType hslot1 hcell hCnt655 hKeySize hFree
              hNb1 hNb2 himg' hfreshSib hsrcpar] at ht₂
            cases ht₂
          · rwa [AbsTree.update_ne _ _ _ he] at hk₂
        exact hmid.i1_unique _ _ _ _ _ _ _ _ hsrcDeriv hx₂T
          (src_type_leaf hmid hpar hparType hslot1 hcell
            hCnt655 hKeySize hFree hNb1 hNb2 himg' hfreshSib
            hsrcpar) ht₂T (fun he => hx₂ns he.symm) k hk₁T hk₂T
      · exact hne (hx₁eq.trans hx₂eq.symm)
      · rw [hx₂eq, himg_sib] at hk₂
        have hlt : KeyLt k k := hmid.sib_disjoint k hk₂ k hk₁T
        have hlt' : compareBytes k k < 0 := hlt
        rw [compareBytes_self] at hlt'
        exact absurd hlt' (by decide)
    · -- x₁ = sib
      have hk₁T : k ∈ leafKeys (t₂.imgOf sib) := by
        rwa [hx₁eq, himg_sib] at hk₁
      rcases hdecomp hx₂ with ⟨hx₂T, hx₂ns, hx₂nb⟩ |
        ⟨hx₂eq, -, -, -⟩ | ⟨hx₂eq, -, -, -⟩
      · have ht₂T : TreePage.type (t₂.imgOf x₂) =
            PageType.leaf := by
          by_cases he : x₂ = par
          · rw [he, himg_par, parImg'_type hmid hpar
              hparType hslot1 hcell hCnt655 hKeySize hFree
              hNb1 hNb2 himg' hfreshSib hsrcpar] at ht₂
            cases ht₂
          · rwa [AbsTree.update_ne _ _ _ he] at ht₂
        have hk₂T : k ∈ leafKeys (t₂.imgOf x₂) := by
          by_cases he : x₂ = par
          · rw [he, himg_par, parImg'_type hmid hpar
              hparType hslot1 hcell hCnt655 hKeySize hFree
              hNb1 hNb2 himg' hfreshSib hsrcpar] at ht₂
            cases ht₂
          · rwa [AbsTree.update_ne _ _ _ he] at hk₂
        exact hmid.sib_absent _ _ _ _ hx₂T ht₂T hx₂ns k hk₁T
          hk₂T
      · rw [hx₂eq, himg_src] at hk₂
        have hlt : KeyLt k k := hmid.sib_disjoint k hk₁T k hk₂
        have hlt' : compareBytes k k < 0 := hlt
        rw [compareBytes_self] at hlt'
        exact absurd hlt' (by decide)
      · exact hne (hx₁eq.trans hx₂eq.symm)
  · intro x l hh d hx q hq_eq hq0
    have hlink_t : TreePage.rightLink (t₂.imgOf x) = q := by
      rw [← hq_eq]
      exact (hlinkF x).symm
    rcases hdecomp hx with ⟨hxT, hxns, -⟩ |
      ⟨hxeq, -, -, hd⟩ | ⟨hxeq, -, -, hd⟩
    · obtain ⟨hh₂, hder, hlev⟩ := (hmid.i3_link x l hh d hxT
        q hlink_t hq0).resolve_left (fun hcon => hxns hcon.1)
      rcases hfwd hder with hder' |
        ⟨hqsrc, hql, -, hqd, hder'⟩
      · exact ⟨hh₂, by rw [hhigh x]; exact hder',
          by rw [hlevel q, hlevel x]; exact hlev⟩
      · rw [hqsrc] at hlev ⊢
        refine ⟨some splitKey, ?_, ?_⟩
        · have hder'' : InTree (t₂.update par parImg') src
              (some (TreePage.highKey (t₂.imgOf x)))
              (some splitKey) (depthP + 1) := by
            rwa [← hql] at hder'
          rw [hhigh x, hqd]
          exact hder''
        · rw [hlevel src, hlevel x]
          exact hlev
    · -- x = src: its right link is sib (the left disjunct of
      -- TreeInvMid.i3_link), or an old successor transported
      rw [hxeq] at hlink_t ⊢
      rcases hmid.i3_link _ _ _ _ hsrcDeriv q hlink_t hq0 with
        ⟨-, hqsib⟩ | ⟨hh₂, hder, hlev⟩
      · rw [hqsib] at ⊢
        refine ⟨(if slot < TreePage.cellCount (t₂.imgOf par)
          then some (TreePage.internalCell (t₂.imgOf par)
            slot).key
          else highP), ?_, ?_⟩
        · rw [hd, hhigh src, hmid.src_high]
          exact hsibPost
        · rw [hlevel sib, hlevel src]
          exact hmid.sib_level _ _ _ hsrcDeriv
      · rcases hfwd hder with hder' |
          ⟨hqsrc, hql, -, -, hder'⟩
        · refine ⟨hh₂, ?_, ?_⟩
          · rw [hd, hhigh src]
            exact hder'
          · rw [hlevel q, hlevel src]
            exact hlev
        · rw [hqsrc] at ⊢
          refine ⟨some splitKey, ?_, ?_⟩
          · have hder'' : InTree (t₂.update par parImg') src
                (some (TreePage.highKey (t₂.imgOf src)))
                (some splitKey) (depthP + 1) := by
              rwa [← hql] at hder'
            rw [hd, hhigh src]
            exact hder''
          · exact rfl
    · -- x = sib: its right link's target comes from sib_i3
      rw [hxeq] at hlink_t ⊢
      obtain ⟨hh₂, hder, hlev⟩ :=
        hmid.sib_i3 _ _ _ hsrcDeriv q hlink_t hq0
      rcases hfwd hder with hder' |
        ⟨hqsrc, hql, -, -, hder'⟩
      · refine ⟨hh₂, ?_, ?_⟩
        · rw [hd, hhigh sib]
          exact hder'
        · rw [hlevel q, hlevel sib]
          exact hlev
      · rw [hqsrc] at hlev ⊢
        refine ⟨some splitKey, ?_, ?_⟩
        · have hder'' : InTree (t₂.update par parImg') src
              (some (TreePage.highKey (t₂.imgOf sib)))
              (some splitKey) (depthP + 1) := by
            rwa [← hql] at hder'
          rw [hd, hhigh sib]
          exact hder''
        · rw [hlevel src, hlevel sib]
          exact hlev
  · intro x l d hx
    rcases hdecomp hx with ⟨hxT, hxns, -⟩ |
      ⟨hxeq, -, hhh, -⟩ | ⟨hxeq, -, hhh, -⟩
    · rw [hlinkF x]
      exact hmid.i3_end x l d hxT hxns
    · cases hhh
    · -- x = sib with routed high none: the recorded gap,
      -- discharged by hsibEnd (see the module header)
      have hH : (if slot < TreePage.cellCount (t₂.imgOf par)
          then some (TreePage.internalCell (t₂.imgOf par)
            slot).key
          else highP) = none := hhh.symm
      have hsrcNone : InTree t₂ src
          (if slot - 1 = 0 then lowP
          else some (TreePage.internalCell (t₂.imgOf par)
            (slot - 1)).key)
          none (depthP + 1) := by
        have h := hsrcDeriv
        rwa [hH] at h
      rw [hxeq, hlinkF sib]
      exact hsibEnd _ _ hsrcNone
  · intro x l hh d hx
    rcases hdecomp hx with ⟨hxT, -, -⟩ |
      ⟨hxeq, -, -, hd⟩ | ⟨hxeq, -, -, hd⟩
    · have hold := hmid.i4_levels x l hh d hxT
      rw [hlevel x, hrootlevel]
      exact hold
    · have hold := hmid.i4_levels _ _ _ _ hsrcDeriv
      rw [hxeq, hlevel src, hrootlevel, hd]
      exact hold
    · have hold := hmid.i4_levels _ _ _ _ hsrcDeriv
      have hlev := hmid.sib_level _ _ _ hsrcDeriv
      rw [hxeq, hlevel sib, hrootlevel, hd, hlev]
      exact hold

/-- **Item 5, step (ii): the posting assembly**, in the
signature fixed in TODO-PROOF.md's Cluster A note (with the
`hsrcpar` factorisation phrasing flagged there and in the
module header).  This is
`treeInv_split_post_with_sib_link_end` with its one extra
hypothesis `hsibEnd` discharged by `TreeInvMid.sib_link_end`
(`hmid.sib_link_end`), the field added to `TreeInvMid` in
`Proofs/TreePreserve.lean` in Round 5 and proved in
`treeInv_split_link`.  The shared section context also
includes the freshness hypothesis `hfreshSib` (the split
sibling is not derivable in the mid tree), flagged as
item (3) in the module header; apart from it and the
`hsrcpar` form, no hypothesis or conclusion differs from
the fixed signature. -/
theorem treeInv_split_post :
    TreeInv (t₂.update par parImg') :=
  treeInv_split_post_with_sib_link_end hmid hpar hparType
    hslot1 hcell hCnt655 hKeySize hFree hNb1 hNb2 himg'
    hfreshSib hsrcpar hmid.sib_link_end

end SplitPost

end JomoDB.Proofs

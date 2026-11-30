import JomoDB
import Proofs.PageCodec

namespace JomoDB.Proofs

/-!
# Tree invariants I1–I4 (Stage 2, items 5 and 6 — invariant half)

This module states the B-link tree invariants I1–I4 of
`jomodb-design/03-b-link-tree.md` §2 as precise predicates, at two
levels, and proves the preservation facts that are reachable in
this round.

## Honesty notes (read first)

* The page-local predicates (`LeafSorted`, `SepSorted`,
  `PageLocalInv`) are predicates over real page images, using the
  implementation's own accessors (`TreePage.leafCell`,
  `TreePage.internalCell`, `TreePage.level`, `TreePage.type`) and
  the implementation's own key order (`compareBytes`, exactly as
  `Test/TreeChecker.lean` uses it).  Their preservation under the
  page-level cell operations is *proved* below from the Stage 1
  round-trip characterizations in `Proofs/PageCodec.lean`
  (`insertLeafCell_roundtrip`, `insertInternalCell_roundtrip`,
  `eraseCell_roundtrip`): the cell sequence of the updated page is
  identified explicitly (`leafSeq_insertLeafCell`,
  `leafSeq_eraseCell`, `sepSeq_insertInternalCell`), and sortedness
  preservation is a generic list lemma about inserting into /
  deleting from a `List.Pairwise` list.

* The tree-wide predicates (`TreeInv`) are predicates over an
  *abstract tree state* (`AbsTree`): a finite partial map from
  `PageId` to page images plus a root id.  This is honestly
  labelled: it is an abstraction of the buffer pool's contents at a
  moment when no operation is in flight (the same viewpoint
  `Test/TreeChecker.lean` takes — it fetches page copies through
  the pool and may only run quiescently).  I2 is stated relative to
  the routing bounds assigned by the DFS from the root, exactly as
  the checker computes them; I3 says the right-link chain of each
  level is exactly the level's DFS node list, in order, with each
  page's high key equal to its successor's low bound; I4 says
  children sit exactly one level down and all leaves are at one
  depth.  No fill bound is asserted anywhere: I6 makes underfull
  and even empty non-root leaves legal, so none is true.

* What is *not* claimed here: that the IO-level operations of
  `JomoDB/Tree.lean` (which run over the buffer pool, with latches)
  preserve `TreeInv`.  That is a Stage 5/6-style refinement
  obligation; the exact boundary is recorded in
  `Proofs/TreeCorrect.lean`.  What *is* proved about preservation
  at tree level is preservation for the abstract operations of
  `Proofs/TreeCorrect.lean`, which mirror `Tree.lean`'s algorithm
  structure (descend with move-right, modify the leaf, post splits
  by re-descent), over the leaf-chain abstraction.

* Concurrency honesty: `TreeInv` is a *quiescent-state* invariant.
  During a split, the sibling is reachable via `rightLink` before
  its parent separator is posted (split posting is by re-descent),
  and during a root split the root id still names the old root
  while its `rightLink` already points at the new sibling (I7).
  At such intermediate moments the DFS-from-root in the checker
  would *not* see the sibling, so the I3 clause "the chain is
  exactly the DFS list" is false mid-split; it is a statement
  about states between operations, not about every latch-held
  instant.  Search correctness *during* splits is the move-right
  lemma of `Proofs/TreeCorrect.lean`, which is stated over a
  single level's chain and does not need the parent separator.
-/

-- ------------------------------------------------------------------
-- Key order (the implementation's own, as in Test/TreeChecker)
-- ------------------------------------------------------------------

/-- Strict key order: bytewise lexicographic, via the tree layer's
own `compareBytes` (the same predicate the executable invariant
checker uses: `compareBytes p k < 0`). -/
def KeyLt (a b : ByteArray) : Prop := compareBytes a b < 0

/-- Non-strict key order, checker-style (`compareBytes k l >= 0`
in `Test/TreeChecker.inRange` is `KeyLe l k`). -/
def KeyLe (a b : ByteArray) : Prop := compareBytes a b ≤ 0

-- ------------------------------------------------------------------
-- Cell sequences of a page image
-- ------------------------------------------------------------------

/-- The leaf cell sequence of a page image, in slot order: the
owned-data view `Tree.readLeafCells` computes. -/
def leafSeq (img : ByteArray) : List (ByteArray × ByteArray) :=
  (List.range (TreePage.cellCount img)).map fun i =>
    ((TreePage.leafCell img i).key, (TreePage.leafCell img i).value)

/-- The leaf key sequence of a page image, in slot order. -/
def leafKeys (img : ByteArray) : List ByteArray :=
  (leafSeq img).map Prod.fst

/-- The separator sequence of an internal page image: slots
`1 .. cellCount-1` (slot 0 is the pseudo-cell holding only the
leftmost child), in slot order — the owned-data view
`Tree.readSeparators` computes. -/
def sepSeq (img : ByteArray) : List (ByteArray × PageId) :=
  (List.range' 1 (TreePage.cellCount img - 1)).map fun i =>
    ((TreePage.internalCell img i).key, (TreePage.internalCell img i).child)

/-- The separator key sequence of an internal page image. -/
def sepKeys (img : ByteArray) : List ByteArray :=
  (sepSeq img).map Prod.fst

theorem leafSeq_length (img : ByteArray) :
    (leafSeq img).length = TreePage.cellCount img := by
  simp [leafSeq]

theorem leafKeys_length (img : ByteArray) :
    (leafKeys img).length = TreePage.cellCount img := by
  simp [leafKeys, leafSeq]

theorem sepSeq_length (img : ByteArray) :
    (sepSeq img).length = TreePage.cellCount img - 1 := by
  simp [sepSeq]

-- ------------------------------------------------------------------
-- Page-local invariants (I1 page part, I4 page part)
-- ------------------------------------------------------------------

/-- I1, page part, for a leaf page: cell keys strictly ascending
in slot order.  This is exactly the checker's "leaf keys not
strictly increasing" test, as a predicate. -/
def LeafSorted (img : ByteArray) : Prop :=
  (leafKeys img).Pairwise KeyLt

/-- I1, page part, for an internal page: separator keys (slots
`1..`) strictly ascending in slot order — the checker's
"separators not strictly increasing" test.  Slot 0's pseudo-cell
has an empty key and is not a separator. -/
def SepSorted (img : ByteArray) : Prop :=
  (sepKeys img).Pairwise KeyLt

/-- I4, page part: the page's type and level fields agree the way
the design requires — a leaf page is at level 0, an internal page
is at a level `> 0`.  (That children sit one level down and that
all leaves share a depth is tree-wide; see `TreeInv`.) -/
def PageShape (img : ByteArray) : Prop :=
  (TreePage.type img = PageType.leaf → TreePage.level img = 0) ∧
  (TreePage.type img = PageType.internal → 0 < TreePage.level img)

/-- The page-local invariant bundle Stage 2 maintains: the Stage 1
format invariant `TreePage.CellInv`, the shape condition, and
sortedness of whichever cell sequence the page's type carries. -/
def PageLocalInv (img : ByteArray) : Prop :=
  TreePage.CellInv img ∧ PageShape img ∧
  (TreePage.type img = PageType.leaf → LeafSorted img) ∧
  (TreePage.type img = PageType.internal → SepSorted img)

/-- The empty page produced by `TreePage.init` satisfies the
page-local invariant, for a leaf at level 0 or an internal page at
any level `> 0`: there are no cells, so sortedness is vacuous, and
`CellInv` is `cellInv_init` from Stage 1.  The level side
conditions are exactly `PageShape`'s content, so an internal page
"at level 0" — which the checker rejects — is excluded by
hypothesis, not proved away. -/
theorem pageLocalInv_init_leaf (lvl : UInt16) (hk : ByteArray)
    (hhk : hk.size ≤ maxKeySize) (hlvl : lvl = 0) :
    PageLocalInv (TreePage.init .leaf lvl hk) := by
  refine ⟨TreePage.cellInv_init .leaf lvl hk hhk, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro _
    rw [init_level .leaf lvl hk hhk]
    exact hlvl
  · intro h
    have ht : TreePage.type (TreePage.init .leaf lvl hk) = .leaf :=
      init_type .leaf lvl hk hhk
    rw [ht] at h; cases h
  · intro _
    show (leafKeys _).Pairwise KeyLt
    have hc : TreePage.cellCount (TreePage.init .leaf lvl hk) = 0 :=
      init_cellCount .leaf lvl hk hhk
    simp [LeafSorted, leafKeys, leafSeq, hc]
  · intro h
    have ht : TreePage.type (TreePage.init .leaf lvl hk) = .leaf :=
      init_type .leaf lvl hk hhk
    rw [ht] at h; cases h

theorem pageLocalInv_init_internal (lvl : UInt16) (hk : ByteArray)
    (hhk : hk.size ≤ maxKeySize) (hlvl : 0 < lvl) :
    PageLocalInv (TreePage.init .internal lvl hk) := by
  refine ⟨TreePage.cellInv_init .internal lvl hk hhk, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    have ht : TreePage.type (TreePage.init .internal lvl hk) =
        .internal := init_type .internal lvl hk hhk
    rw [ht] at h; cases h
  · intro _
    rw [init_level .internal lvl hk hhk]
    exact hlvl
  · intro h
    have ht : TreePage.type (TreePage.init .internal lvl hk) =
        .internal := init_type .internal lvl hk hhk
    rw [ht] at h; cases h
  · intro _
    have hc : TreePage.cellCount (TreePage.init .internal lvl hk) = 0 :=
      init_cellCount .internal lvl hk hhk
    simp [SepSorted, sepKeys, sepSeq, hc]

-- ------------------------------------------------------------------
-- Generic list facts: Pairwise under take/drop/insert/delete
--
-- These are relation-generic: no property of `KeyLt` beyond what
-- the caller supplies is used.  In particular the insertion lemma
-- needs *no* transitivity: every new pair is either an old pair or
-- one of the two neighbour conditions.
-- ------------------------------------------------------------------

theorem pairwise_take {R : α → α → Prop} {l : List α} (n : Nat)
    (h : l.Pairwise R) : (l.take n).Pairwise R := by
  induction n generalizing l with
  | zero => simpa using h
  | succ k ih =>
    cases l with
    | nil => simpa using h
    | cons a l =>
      rw [List.take_succ_cons]
      cases (List.pairwise_cons.mp h) with
      | intro h1 h2 =>
        exact List.Pairwise.cons
          (fun x hx => h1 x (List.mem_of_mem_take hx)) (ih h2)

theorem pairwise_drop {R : α → α → Prop} {l : List α} (n : Nat)
    (h : l.Pairwise R) : (l.drop n).Pairwise R := by
  induction n generalizing l with
  | zero => simpa using h
  | succ k ih =>
    cases l with
    | nil => simpa using h
    | cons a l =>
      rw [List.drop_succ_cons]
      exact ih (List.pairwise_cons.mp h).2

/-- Inserting `x` at position `pos` into a pairwise list preserves
the pairwise property, given exactly the two neighbour conditions:
everything before `pos` is `R`-below `x`, and `x` is `R`-below
everything from `pos` on.  No transitivity or totality of `R` is
needed. -/
theorem pairwise_insertAt {R : α → α → Prop} {l : List α} {x : α}
    {pos : Nat} (h : l.Pairwise R)
    (h1 : ∀ y ∈ l.take pos, R y x)
    (h2 : ∀ y ∈ l.drop pos, R x y) :
    (l.take pos ++ x :: l.drop pos).Pairwise R := by
  induction l generalizing pos with
  | nil =>
    simp only [List.take_nil, List.drop_nil, List.nil_append]
    exact List.Pairwise.cons (fun y hy => by simp at hy) List.Pairwise.nil
  | cons a l ih =>
    cases pos with
    | zero =>
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      exact List.Pairwise.cons
        (fun y hy => by
          cases List.mem_cons.mp hy with
          | inl hy => rw [hy]; exact h2 a (by simp)
          | inr hy => exact h2 y (List.mem_cons_of_mem a hy)) h
    | succ p =>
      rw [List.take_succ_cons, List.drop_succ_cons]
      have h' := (List.pairwise_cons.mp h).2
      have h1' : ∀ y ∈ l.take p, R y x :=
        fun y hy => h1 y (List.mem_cons_of_mem a hy)
      have h2' : ∀ y ∈ l.drop p, R x y := h2
      have ih' := ih h' h1' h2'
      simp only [List.cons_append]
      refine List.Pairwise.cons ?_ ih'
      intro y hy
      have ha : ∀ z ∈ l, R a z := (List.pairwise_cons.mp h).1
      cases List.mem_append.mp hy with
      | inl hy =>
        exact ha y (List.mem_of_mem_take hy)
      | inr hy =>
        cases List.mem_cons.mp hy with
        | inl hy => rw [hy]; exact h1 a (by simp)
        | inr hy => exact ha y (List.mem_of_mem_drop hy)

/-- Deleting the element at position `pos` from a pairwise list
preserves the pairwise property.  (This is the list shadow of I6:
delete only removes; nothing is merged or rebalanced.) -/
theorem pairwise_eraseAt {R : α → α → Prop} {l : List α} {pos : Nat}
    (h : l.Pairwise R) :
    (l.take pos ++ l.drop (pos + 1)).Pairwise R := by
  induction l generalizing pos with
  | nil => simp [h]
  | cons a l ih =>
    cases pos with
    | zero =>
      simp only [List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.nil_append]
      exact (List.pairwise_cons.mp h).2
    | succ p =>
      rw [List.take_succ_cons, List.drop_succ_cons]
      have h' := (List.pairwise_cons.mp h).2
      have ih' := ih (pos := p) h'
      refine List.Pairwise.cons ?_ ih'
      intro y hy
      have ha : ∀ z ∈ l, R a z := (List.pairwise_cons.mp h).1
      cases List.mem_append.mp hy with
      | inl hy =>
        exact ha y (List.mem_of_mem_take hy)
      | inr hy =>
        exact ha y (List.mem_of_mem_drop hy)

-- ------------------------------------------------------------------
-- Cell-sequence identities for the page operations (from Stage 1)
-- ------------------------------------------------------------------

/-- Helper: two lists of pairs with equal length whose entries
agree pointwise (keys and values read back through the page
accessors) are equal.  Used to lift the Stage 1 slot-wise
round-trip facts to whole-sequence identities. -/
theorem leafSeq_eq_of_pointwise {a b : ByteArray}
    (hlen : TreePage.cellCount a = TreePage.cellCount b)
    (h : ∀ i, i < TreePage.cellCount a →
      TreePage.leafCell a i = TreePage.leafCell b i) :
    leafSeq a = leafSeq b := by
  unfold leafSeq
  rw [hlen]
  apply List.map_congr_left
  intro i hi
  have hi' : i < TreePage.cellCount a := by
    have h2 := List.mem_range.mp hi
    omega
  rw [h i hi']

/-- Pointwise-equal functions give equal maps over two `range'`
lists of the same length, even with different starting points.
Used to identify the tail of a cell sequence after an insert or
erase with the shifted tail of the original sequence. -/
theorem map_range'_shift {α : Type} (f g : Nat → α) (s₁ s₂ n : Nat)
    (h : ∀ t, t < n → g (s₁ + t) = f (s₂ + t)) :
    (List.range' s₁ n).map g = (List.range' s₂ n).map f := by
  induction n generalizing s₁ s₂ with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons,
      ih (s₁ + 1) (s₂ + 1) (fun t ht => by
        have h2 := h (t + 1) (by omega)
        rwa [show s₁ + 1 + t = s₁ + (t + 1) by omega,
          show s₂ + 1 + t = s₂ + (t + 1) by omega])]
    have h0 := h 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h0
    rw [h0]

/- The cell sequence after a successful no-compaction
`insertLeafCell`: the old sequence with `(key, value)` inserted at
`pos`.  All hypotheses are those of Stage 1's
`insertLeafCell_roundtrip`; in particular this is the
no-compaction branch only (the new cell fits the existing free
gap).  The compact-first branch remains a Stage 2 debt recorded
in TODO-PROOF.md's Stage 1 follow-up item — it is *not* silently
covered here. -/
set_option maxHeartbeats 1000000 in
theorem leafSeq_insertLeafCell (img : PageImage) (pos : Nat)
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
    leafSeq img' = (leafSeq img).take pos ++ (key, value) ::
      (leafSeq img).drop pos ∧
    TreePage.cellCount img' = TreePage.cellCount img + 1 := by
  obtain ⟨heq, hcnt, hkey, hval, hbelow, habove⟩ :=
    insertLeafCell_roundtrip img pos key value hinv htype hpos
      hcount hk hv hfree
  rw [heq] at himg'
  have himg'' : img' = insertFinal img pos (leafContent key value) :=
    (Option.some.inj himg').symm
  subst himg''
  refine ⟨?_, hcnt⟩
  have hlen_eq : (leafSeq img).length = TreePage.cellCount img :=
    leafSeq_length img
  have hL : (leafSeq (insertFinal img pos (leafContent key value))).length
      = (leafSeq img).length + 1 := by
    rw [leafSeq_length, hcnt, ← leafSeq_length]
  have htake : (leafSeq (insertFinal img pos
      (leafContent key value))).take pos = (leafSeq img).take pos := by
    unfold leafSeq
    rw [hcnt, ← List.map_take, ← List.map_take, List.take_range,
      List.take_range, Nat.min_eq_left (show pos ≤
        TreePage.cellCount img + 1 by omega), Nat.min_eq_left hpos]
    apply List.map_congr_left
    intro i hi
    have hi' : i < pos := List.mem_range.mp hi
    rw [hbelow i hi']
  have hposL : pos < (leafSeq (insertFinal img pos
      (leafContent key value))).length := by omega
  have hmid : (leafSeq (insertFinal img pos
      (leafContent key value)))[pos]'hposL = (key, value) := by
    simp only [leafSeq, List.getElem_map, List.getElem_range]
    exact Prod.ext hkey hval
  have hdrop0 : (leafSeq (insertFinal img pos
      (leafContent key value))).drop pos = (key, value) ::
      (leafSeq (insertFinal img pos (leafContent key value))).drop
        (pos + 1) := by
    rw [List.drop_eq_getElem_cons hposL, hmid]
  have hdrop1 : (leafSeq (insertFinal img pos
      (leafContent key value))).drop (pos + 1) =
      (leafSeq img).drop pos := by
    unfold leafSeq
    rw [hcnt, ← List.map_drop, ← List.map_drop, List.range_eq_range',
      List.range_eq_range', List.drop_range', List.drop_range']
    simp only [Nat.mul_one, Nat.zero_add]
    rw [show TreePage.cellCount img + 1 - (pos + 1) =
      TreePage.cellCount img - pos by omega]
    apply map_range'_shift
    intro t _
    show ((TreePage.leafCell (insertFinal img pos
      (leafContent key value)) (pos + 1 + t)).key,
      (TreePage.leafCell (insertFinal img pos
        (leafContent key value)) (pos + 1 + t)).value) =
      ((TreePage.leafCell img (pos + t)).key,
        (TreePage.leafCell img (pos + t)).value)
    have h := habove (pos + 1 + t) (by omega) (by omega)
    rw [show pos + 1 + t - 1 = pos + t by omega] at h
    rw [h]
  calc leafSeq (insertFinal img pos (leafContent key value))
      = (leafSeq (insertFinal img pos (leafContent key value))).take pos ++
        (leafSeq (insertFinal img pos (leafContent key value))).drop pos :=
        (List.take_append_drop pos _).symm
    _ = (leafSeq img).take pos ++
        (leafSeq (insertFinal img pos (leafContent key value))).drop pos := by
        rw [htake]
    _ = (leafSeq img).take pos ++ (key, value) ::
        (leafSeq (insertFinal img pos (leafContent key value))).drop
          (pos + 1) := by
        rw [hdrop0]
    _ = (leafSeq img).take pos ++ (key, value) ::
        (leafSeq img).drop pos := by
        rw [hdrop1]

/- The cell sequence after `eraseCell`: the old sequence with the
element at `pos` dropped.  Hypotheses are those of Stage 1's
`eraseCell_roundtrip`. -/
set_option maxHeartbeats 1000000 in
theorem leafSeq_eraseCell (img : PageImage) (pos : Nat)
    (hinv : TreePage.CellInv img) (hpos : pos < TreePage.cellCount img) :
    leafSeq (TreePage.eraseCell img pos) =
      (leafSeq img).take pos ++ (leafSeq img).drop (pos + 1) ∧
    TreePage.cellCount (TreePage.eraseCell img pos) =
      TreePage.cellCount img - 1 := by
  obtain ⟨heq, hcnt, hbelow, habove, -, -⟩ :=
    eraseCell_roundtrip img pos hinv hpos
  refine ⟨?_, by rw [heq]; exact hcnt⟩
  have htake : (leafSeq (TreePage.eraseCell img pos)).take pos =
      (leafSeq img).take pos := by
    unfold leafSeq
    rw [heq, hcnt, ← List.map_take, ← List.map_take, List.take_range,
      List.take_range, Nat.min_eq_left (show pos ≤
        TreePage.cellCount img - 1 by omega),
      Nat.min_eq_left (show pos ≤ TreePage.cellCount img by omega)]
    apply List.map_congr_left
    intro i hi
    have hi' : i < pos := List.mem_range.mp hi
    rw [hbelow i hi']
  have hdrop : (leafSeq (TreePage.eraseCell img pos)).drop pos =
      (leafSeq img).drop (pos + 1) := by
    unfold leafSeq
    rw [heq, hcnt, ← List.map_drop, ← List.map_drop, List.range_eq_range',
      List.range_eq_range', List.drop_range', List.drop_range']
    simp only [Nat.mul_one, Nat.zero_add]
    rw [show TreePage.cellCount img - (pos + 1) =
      TreePage.cellCount img - 1 - pos by omega]
    apply map_range'_shift
    intro t _
    show ((TreePage.leafCell (eraseFinal img pos) (pos + t)).key,
      (TreePage.leafCell (eraseFinal img pos) (pos + t)).value) =
      ((TreePage.leafCell img (pos + 1 + t)).key,
        (TreePage.leafCell img (pos + 1 + t)).value)
    have h := habove (pos + t) (by omega) (by omega)
    rw [show pos + t + 1 = pos + 1 + t by omega] at h
    rw [h]
  calc leafSeq (TreePage.eraseCell img pos)
      = (leafSeq (TreePage.eraseCell img pos)).take pos ++
        (leafSeq (TreePage.eraseCell img pos)).drop pos :=
        (List.take_append_drop pos _).symm
    _ = (leafSeq img).take pos ++ (leafSeq img).drop (pos + 1) := by
        rw [htake, hdrop]

/- The separator sequence after a successful no-compaction
`insertInternalCell` at slot `pos ≥ 1`: the old separator sequence
with `(key, child)` inserted at separator index `pos - 1`.  Same
scope as `leafSeq_insertLeafCell` (no-compaction branch, Stage 1
hypotheses).  The hypothesis `1 ≤ pos` is essential, not a
convenience: at `pos = 0` the identity is false — slot 0 is the
leftmost child pointer, not a separator, so inserting there does
not insert into the separator sequence at index `0 - 1 = 0` (e.g.
on an empty internal page the left side is `[]` while the right
side is `[(key, child)]`).  `Tree.postSeparator`, the only caller
shape this mirrors, always inserts at a slot `≥ 1`. -/
set_option maxHeartbeats 1000000 in
theorem sepSeq_insertInternalCell (img : PageImage) (pos : Nat)
    (key : ByteArray) (child : PageId)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.internal)
    (hpos : pos ≤ TreePage.cellCount img) (hpos1 : 1 ≤ pos)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : key.size < 65536)
    (hfree : (internalContent key child).size + slotSize ≤
      TreePage.freeSpace img)
    (img' : PageImage)
    (himg' : TreePage.insertInternalCell img pos key child = some img') :
    sepSeq img' = (sepSeq img).take (pos - 1) ++ (key, child) ::
      (sepSeq img).drop (pos - 1) ∧
    TreePage.cellCount img' = TreePage.cellCount img + 1 := by
  obtain ⟨heq, hcnt, hkey, hchild, hbelow, habove⟩ :=
    insertInternalCell_roundtrip img pos key child hinv htype hpos
      hcount hk hfree
  rw [heq] at himg'
  have himg'' : img' = insertFinal img pos (internalContent key child) :=
    (Option.some.inj himg').symm
  subst himg''
  refine ⟨?_, hcnt⟩
  have hlen_eq : (sepSeq img).length = TreePage.cellCount img - 1 :=
    sepSeq_length img
  have hL : (sepSeq (insertFinal img pos
      (internalContent key child))).length = (sepSeq img).length + 1 := by
    rw [sepSeq_length, hcnt]
    omega
  have htake : (sepSeq (insertFinal img pos
      (internalContent key child))).take (pos - 1) =
      (sepSeq img).take (pos - 1) := by
    unfold sepSeq
    rw [hcnt, ← List.map_take, ← List.map_take,
      List.take_range'_of_length_ge (show pos - 1 ≤
        TreePage.cellCount img + 1 - 1 by omega),
      List.take_range'_of_length_ge (show pos - 1 ≤
        TreePage.cellCount img - 1 by omega)]
    apply map_range'_shift
    intro t _
    show ((TreePage.internalCell (insertFinal img pos
      (internalContent key child)) (1 + t)).key,
      (TreePage.internalCell (insertFinal img pos
        (internalContent key child)) (1 + t)).child) =
      ((TreePage.internalCell img (1 + t)).key,
        (TreePage.internalCell img (1 + t)).child)
    rw [hbelow (1 + t) (by omega)]
  have hposL : pos - 1 < (sepSeq (insertFinal img pos
      (internalContent key child))).length := by omega
  have hmid : (sepSeq (insertFinal img pos
      (internalContent key child)))[pos - 1]'hposL = (key, child) := by
    simp only [sepSeq, List.getElem_map, List.getElem_range', Nat.one_mul]
    rw [show 1 + (pos - 1) = pos by omega]
    exact Prod.ext hkey hchild
  have hdrop0 : (sepSeq (insertFinal img pos
      (internalContent key child))).drop (pos - 1) = (key, child) ::
      (sepSeq (insertFinal img pos (internalContent key child))).drop
        pos := by
    rw [List.drop_eq_getElem_cons hposL, hmid,
      show pos - 1 + 1 = pos by omega]
  have hdrop1 : (sepSeq (insertFinal img pos
      (internalContent key child))).drop pos =
      (sepSeq img).drop (pos - 1) := by
    unfold sepSeq
    rw [hcnt, ← List.map_drop, ← List.map_drop, List.drop_range',
      List.drop_range']
    simp only [Nat.mul_one]
    rw [show TreePage.cellCount img + 1 - 1 - pos =
        TreePage.cellCount img - pos by omega,
      show 1 + (pos - 1) = pos by omega,
      show TreePage.cellCount img - 1 - (pos - 1) =
        TreePage.cellCount img - pos by omega]
    apply map_range'_shift
    intro t ht
    show ((TreePage.internalCell (insertFinal img pos
      (internalContent key child)) (1 + pos + t)).key,
      (TreePage.internalCell (insertFinal img pos
        (internalContent key child)) (1 + pos + t)).child) =
      ((TreePage.internalCell img (pos + t)).key,
        (TreePage.internalCell img (pos + t)).child)
    rw [show 1 + pos + t = pos + 1 + t by omega,
      habove (pos + 1 + t) (by omega) (by omega),
      show pos + 1 + t - 1 = pos + t by omega]
  calc sepSeq (insertFinal img pos (internalContent key child))
      = (sepSeq (insertFinal img pos (internalContent key child))).take
          (pos - 1) ++
        (sepSeq (insertFinal img pos (internalContent key child))).drop
          (pos - 1) := (List.take_append_drop (pos - 1) _).symm
    _ = (sepSeq img).take (pos - 1) ++
        (sepSeq (insertFinal img pos (internalContent key child))).drop
          (pos - 1) := by
        rw [htake]
    _ = (sepSeq img).take (pos - 1) ++ (key, child) ::
        (sepSeq (insertFinal img pos (internalContent key child))).drop
          pos := by
        rw [hdrop0]
    _ = (sepSeq img).take (pos - 1) ++ (key, child) ::
        (sepSeq img).drop (pos - 1) := by
        rw [hdrop1]

-- ------------------------------------------------------------------
-- Page-local preservation corollaries (I1 page part)
-- ------------------------------------------------------------------

/-- I1 (leaf page part) is preserved by a no-compaction
`insertLeafCell` at the sorted position: the neighbour conditions
are exactly that every key before `pos` is below the new key and
the new key is below every key from `pos` on — the conditions
`Tree.leafLowerBound`'s result satisfies in the real algorithm
(that the binary search indeed returns such a position is a
separate fact about the search loop; see the boundary record in
`Proofs/TreeCorrect.lean`). -/
theorem leafSorted_insertLeafCell (img : PageImage) (pos : Nat)
    (key value : ByteArray)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.leaf)
    (hpos : pos ≤ TreePage.cellCount img)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : key.size < 65536) (hv : value.size < 65536)
    (hfree : (leafContent key value).size + slotSize ≤
      TreePage.freeSpace img)
    (hsorted : LeafSorted img)
    (h1 : ∀ y ∈ (leafKeys img).take pos, KeyLt y key)
    (h2 : ∀ y ∈ (leafKeys img).drop pos, KeyLt key y)
    (img' : PageImage)
    (himg' : TreePage.insertLeafCell img pos key value = some img') :
    LeafSorted img' := by
  obtain ⟨hseq, -⟩ := leafSeq_insertLeafCell img pos key value hinv
    htype hpos hcount hk hv hfree img' himg'
  show (leafKeys img').Pairwise KeyLt
  have hkeys : leafKeys img' = (leafKeys img).take pos ++ key ::
      (leafKeys img).drop pos := by
    unfold leafKeys
    rw [hseq]
    simp [List.map_take, List.map_drop, List.map_append, List.map_cons]
  rw [hkeys]
  exact pairwise_insertAt hsorted h1 h2

/-- I1 (leaf page part) is preserved by `eraseCell`.  No side
condition: deletion cannot create a disorder (and, per I6, the
resulting underfull page is legal). -/
theorem leafSorted_eraseCell (img : PageImage) (pos : Nat)
    (hinv : TreePage.CellInv img) (hpos : pos < TreePage.cellCount img)
    (hsorted : LeafSorted img) :
    LeafSorted (TreePage.eraseCell img pos) := by
  obtain ⟨hseq, -⟩ := leafSeq_eraseCell img pos hinv hpos
  show (leafKeys (TreePage.eraseCell img pos)).Pairwise KeyLt
  have hkeys : leafKeys (TreePage.eraseCell img pos) =
      (leafKeys img).take pos ++ (leafKeys img).drop (pos + 1) := by
    unfold leafKeys
    rw [hseq]
    simp [List.map_take, List.map_drop, List.map_append]
  rw [hkeys]
  exact pairwise_eraseAt hsorted

/-- I1 (separator page part) is preserved by a no-compaction
`insertInternalCell` at the sorted position, under the analogous
neighbour conditions on the separator keys.  This is the page
shadow of separator posting (`Tree.postSeparator` inserts at the
first slot whose separator key exceeds the split key). -/
theorem sepSorted_insertInternalCell (img : PageImage) (pos : Nat)
    (key : ByteArray) (child : PageId)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.internal)
    (hpos : pos ≤ TreePage.cellCount img) (hpos1 : 1 ≤ pos)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : key.size < 65536)
    (hfree : (internalContent key child).size + slotSize ≤
      TreePage.freeSpace img)
    (hsorted : SepSorted img)
    (h1 : ∀ y ∈ (sepKeys img).take (pos - 1), KeyLt y key)
    (h2 : ∀ y ∈ (sepKeys img).drop (pos - 1), KeyLt key y)
    (img' : PageImage)
    (himg' : TreePage.insertInternalCell img pos key child = some img') :
    SepSorted img' := by
  obtain ⟨hseq, -⟩ := sepSeq_insertInternalCell img pos key child hinv
    htype hpos hpos1 hcount hk hfree img' himg'
  show (sepKeys img').Pairwise KeyLt
  have hkeys : sepKeys img' = (sepKeys img).take (pos - 1) ++ key ::
      (sepKeys img).drop (pos - 1) := by
    unfold sepKeys
    rw [hseq]
    simp [List.map_take, List.map_drop, List.map_append, List.map_cons]
  rw [hkeys]
  exact pairwise_insertAt hsorted h1 h2

-- ------------------------------------------------------------------
-- Header-field preservation under a single cell insert
--
-- A cell insert (no-compaction branch, i.e. `insertFinal`) writes
-- only: the new cell's content at `[contentStart - size,
-- contentStart)`, slot entries at `[slotsBegin, ...)`, and the
-- cell-count / content-start header fields at offsets 4 and 6.
-- Every byte in `[8, slotsBegin)` — the page-LSN field, the
-- right-link field at `[16, 24)`, the high-key-length field at
-- `[24, 26)`, and the high-key bytes at `[headerSize, slotsBegin)`
-- — is therefore preserved.  These are the facts the split
-- postconditions rest on.
-- ------------------------------------------------------------------

/- Bytes in `[8, slotsBegin img)` survive a no-compaction cell
insert.  Mirrors the proof of `getElem!_insertFinal_content`
(which covers the symmetric region at or above `contentStart`). -/
set_option maxHeartbeats 1000000 in
theorem getElem!_insertFinal_header (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img)
    (j : Nat) (hj1 : 8 ≤ j) (hj2 : j < TreePage.slotsBegin img) :
    (insertFinal img pos content)[j]! = img[j]! := by
  have hns := insert_ns_ge img content hinv hfree
  have hns64 : headerSize ≤ TreePage.contentStart img - content.size := by
    have hge := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hsb1 := slotsBegin_img1 img content hns64
  have hsbS : TreePage.slotsBegin (insertShift pos
      (TreePage.cellCount (copyRange content 0 img
        (TreePage.contentStart img - content.size) content.size))
      (copyRange content 0 img
        (TreePage.contentStart img - content.size) content.size)).2 =
      TreePage.slotsBegin img := by
    rw [slotsBegin_insertShift, hsb1]
  have eoc : offContentStart = 6 := rfl
  have ecc : offCellCount = 4 := rfl
  unfold insertFinal
  rw [getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_writeSlot_out _ _ _ _ (Or.inl (by
      rw [hsbS]; simp only [slotSize_mul]; omega)),
    getElem!_insertShift_out _ _ _ _ (Or.inl (by
      rw [hsb1]; omega)),
    copyRange_getElem!_out _ _ _ _ _ _ (Or.inl (by omega))]

set_option maxHeartbeats 1000000 in
theorem highKeyLength_insertFinal (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img) :
    TreePage.highKeyLength (insertFinal img pos content) =
      TreePage.highKeyLength img := by
  unfold TreePage.highKeyLength
  apply congrArg UInt16.toNat
  apply loadU16_congr
  intro j hj1 hj2
  have e1 : offHighKeyLen = 24 := rfl
  have hns := insert_ns_ge img content hinv hfree
  have hns64 : headerSize ≤ TreePage.contentStart img - content.size := by
    have hge := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hsb1 := slotsBegin_img1 img content hns64
  have hsbS : TreePage.slotsBegin (insertShift pos
      (TreePage.cellCount (copyRange content 0 img
        (TreePage.contentStart img - content.size) content.size))
      (copyRange content 0 img
        (TreePage.contentStart img - content.size) content.size)).2 =
      TreePage.slotsBegin img := by
    rw [slotsBegin_insertShift, hsb1]
  have hge := TreePage.slotsBegin_ge img
  have e64 : headerSize = 64 := rfl
  have ecc : offCellCount = 4 := rfl
  have eoc : offContentStart = 6 := rfl
  unfold insertFinal
  rw [getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_writeSlot_out _ _ _ _ (Or.inl (by
      rw [hsbS]; simp only [slotSize_mul]; omega)),
    getElem!_insertShift_out _ _ _ _ (Or.inl (by
      rw [hsb1]; omega)),
    copyRange_getElem!_out _ _ _ _ _ _ (Or.inl (by omega))]


set_option maxHeartbeats 1000000 in
theorem rightLink_insertFinal (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img) :
    TreePage.rightLink (insertFinal img pos content) =
      TreePage.rightLink img := by
  unfold TreePage.rightLink
  apply loadU64_congr
  intro j hj1 hj2
  have e1 : offRightLink = 16 := rfl
  have hns := insert_ns_ge img content hinv hfree
  have hns64 : headerSize ≤ TreePage.contentStart img - content.size := by
    have hge := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hsb1 := slotsBegin_img1 img content hns64
  have hsbS : TreePage.slotsBegin (insertShift pos
      (TreePage.cellCount (copyRange content 0 img
        (TreePage.contentStart img - content.size) content.size))
      (copyRange content 0 img
        (TreePage.contentStart img - content.size) content.size)).2 =
      TreePage.slotsBegin img := by
    rw [slotsBegin_insertShift, hsb1]
  have hge := TreePage.slotsBegin_ge img
  have e64 : headerSize = 64 := rfl
  have ecc : offCellCount = 4 := rfl
  have eoc : offContentStart = 6 := rfl
  unfold insertFinal
  rw [getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_writeSlot_out _ _ _ _ (Or.inl (by
      rw [hsbS]; simp only [slotSize_mul]; omega)),
    getElem!_insertShift_out _ _ _ _ (Or.inl (by
      rw [hsb1]; omega)),
    copyRange_getElem!_out _ _ _ _ _ _ (Or.inl (by omega))]


set_option maxHeartbeats 1000000 in
theorem highKey_insertFinal (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img) :
    TreePage.highKey (insertFinal img pos content) =
      TreePage.highKey img := by
  unfold TreePage.highKey
  rw [highKeyLength_insertFinal img pos content hinv hpos hfree]
  have hsb2 : headerSize + TreePage.highKeyLength img ≤ pageSize := by
    have h1 := hinv.slots_le
    have h2 := hinv.content_le
    unfold TreePage.slotsBegin at h1
    omega
  have hb1 : headerSize + TreePage.highKeyLength img ≤
      (insertFinal img pos content).size := by
    have hsz : (insertFinal img pos content).size = pageSize :=
      size_insertFinal img pos content hinv
    omega
  have hb2 : headerSize + TreePage.highKeyLength img ≤ img.size := by
    have hsz : img.size = pageSize := hinv.size_eq
    omega
  apply extract_eq_of_getElem! hb1 hb2
  intro i hi1 hi2
  have e1 : headerSize = 64 := rfl
  have hsbEq : TreePage.slotsBegin img =
      headerSize + TreePage.highKeyLength img := rfl
  have hns := insert_ns_ge img content hinv hfree
  have hns64 : headerSize ≤ TreePage.contentStart img - content.size := by
    have hge := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hsb1 := slotsBegin_img1 img content hns64
  have hsbS : TreePage.slotsBegin (insertShift pos
      (TreePage.cellCount (copyRange content 0 img
        (TreePage.contentStart img - content.size) content.size))
      (copyRange content 0 img
        (TreePage.contentStart img - content.size) content.size)).2 =
      TreePage.slotsBegin img := by
    rw [slotsBegin_insertShift, hsb1]
  have hge := TreePage.slotsBegin_ge img
  have e64 : headerSize = 64 := rfl
  have ecc : offCellCount = 4 := rfl
  have eoc : offContentStart = 6 := rfl
  unfold insertFinal
  rw [getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_writeSlot_out _ _ _ _ (Or.inl (by
      rw [hsbS]; simp only [slotSize_mul]; omega)),
    getElem!_insertShift_out _ _ _ _ (Or.inl (by
      rw [hsb1]; omega)),
    copyRange_getElem!_out _ _ _ _ _ _ (Or.inl (by omega))]


set_option maxHeartbeats 1000000 in
theorem level_insertFinal (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img) :
    TreePage.level (insertFinal img pos content) =
      TreePage.level img := by
  have hge := TreePage.slotsBegin_ge img
  have e64 : headerSize = 64 := rfl
  have ht := type_insertFinal img pos content hinv hfree
  -- level is loadU16 at offset 2; the two header stores of
  -- insertFinal are at 4 and 6, and all other writes are at or
  -- above slotsBegin ≥ 64.  Argue byte-wise like the fields above,
  -- but offset 2 is below 8, so redo the chain with j ∈ {2, 3}.
  unfold TreePage.level
  apply loadU16_congr
  intro j hj1 hj2
  have hns := insert_ns_ge img content hinv hfree
  have hns64 : headerSize ≤ TreePage.contentStart img - content.size := by
    have hge := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hsb1 := slotsBegin_img1 img content hns64
  have hsbS : TreePage.slotsBegin (insertShift pos
      (TreePage.cellCount (copyRange content 0 img
        (TreePage.contentStart img - content.size) content.size))
      (copyRange content 0 img
        (TreePage.contentStart img - content.size) content.size)).2 =
      TreePage.slotsBegin img := by
    rw [slotsBegin_insertShift, hsb1]
  have e1 : offLevel = 2 := rfl
  have ecc : offCellCount = 4 := rfl
  have eoc : offContentStart = 6 := rfl
  have hjj : j = 2 ∨ j = 3 := by omega
  unfold insertFinal
  rw [getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_writeSlot_out _ _ _ _ (Or.inl (by
      rw [hsbS]; simp only [slotSize_mul]; omega)),
    getElem!_insertShift_out _ _ _ _ (Or.inl (by
      rw [hsb1]; omega)),
    copyRange_getElem!_out _ _ _ _ _ _ (Or.inl (by omega))]

-- ------------------------------------------------------------------
-- Split postconditions at page level
--
-- `Tree.buildLeafImage highKey right cells begin end_` starts from
-- exactly the image `splitBaseImage` below and then inserts the
-- slice's cells one at a time, in order, each at the current end
-- (`insertLeafCell img (i - begin) ...` into a page holding
-- `i - begin` cells).  `Tree.buildInternalImage` is analogous.
-- The header postconditions of the starting image are proved here
-- outright; preservation of high key / right link / level under
-- each insertion step is `highKey_insertFinal` /
-- `rightLink_insertFinal` / `level_insertFinal` above (each
-- insertion that takes `insertCell`'s no-compaction branch — the
-- branch `chooseLeafSplit`'s fit checks are designed to select;
-- composing the loop itself, and the compact-first branch, are
-- recorded as open in the boundary record of
-- `Proofs/TreeCorrect.lean`).  The key-range postconditions of the
-- two halves are proved at the sequence level in
-- `Proofs/TreeCorrect.lean` (`splitLeafSeq_ranges`).
-- ------------------------------------------------------------------

/-- The starting image of `Tree.buildLeafImage` / the leaf half of
a split before its cells are inserted. -/
def splitBaseImage (highKey : ByteArray) (right : PageId) : PageImage :=
  TreePage.setRightLink (TreePage.init .leaf 0 highKey) right

theorem type_setRightLink (img : PageImage) (r : PageId) :
    TreePage.type (TreePage.setRightLink img r) = TreePage.type img := by
  unfold TreePage.setRightLink TreePage.type
  have e1 : offType = 0 := rfl
  have e2 : offRightLink = 16 := rfl
  exact congrArg PageType.ofByte (getElem!_storeU64_ne _ _ _ _ (by omega))

theorem level_setRightLink (img : PageImage) (r : PageId) :
    TreePage.level (TreePage.setRightLink img r) = TreePage.level img := by
  unfold TreePage.setRightLink TreePage.level
  have e1 : offLevel = 2 := rfl
  have e2 : offRightLink = 16 := rfl
  exact loadU16_storeU64_ne _ _ _ _ (by omega)

theorem cellCount_setRightLink (img : PageImage) (r : PageId) :
    TreePage.cellCount (TreePage.setRightLink img r) =
      TreePage.cellCount img := by
  unfold TreePage.setRightLink TreePage.cellCount
  have e1 : offCellCount = 4 := rfl
  have e2 : offRightLink = 16 := rfl
  exact congrArg UInt16.toNat (loadU16_storeU64_ne _ _ _ _ (by omega))

theorem highKeyLength_setRightLink (img : PageImage) (r : PageId) :
    TreePage.highKeyLength (TreePage.setRightLink img r) =
      TreePage.highKeyLength img := by
  unfold TreePage.setRightLink TreePage.highKeyLength
  have e1 : offHighKeyLen = 24 := rfl
  have e2 : offRightLink = 16 := rfl
  exact congrArg UInt16.toNat (loadU16_storeU64_ne _ _ _ _ (by omega))

theorem splitBaseImage_type (highKey : ByteArray) (right : PageId)
    (hhk : highKey.size ≤ maxKeySize) :
    TreePage.type (splitBaseImage highKey right) = PageType.leaf := by
  show TreePage.type (TreePage.setRightLink
    (TreePage.init .leaf 0 highKey) right) = PageType.leaf
  rw [type_setRightLink]
  exact init_type .leaf 0 highKey hhk

theorem splitBaseImage_level (highKey : ByteArray) (right : PageId)
    (hhk : highKey.size ≤ maxKeySize) :
    TreePage.level (splitBaseImage highKey right) = 0 := by
  show TreePage.level (TreePage.setRightLink
    (TreePage.init .leaf 0 highKey) right) = 0
  rw [level_setRightLink]
  exact init_level .leaf 0 highKey hhk

theorem splitBaseImage_cellCount (highKey : ByteArray) (right : PageId)
    (hhk : highKey.size ≤ maxKeySize) :
    TreePage.cellCount (splitBaseImage highKey right) = 0 := by
  show TreePage.cellCount (TreePage.setRightLink
    (TreePage.init .leaf 0 highKey) right) = 0
  rw [cellCount_setRightLink]
  exact init_cellCount .leaf 0 highKey hhk

theorem splitBaseImage_highKeyLength (highKey : ByteArray)
    (right : PageId) (hhk : highKey.size ≤ maxKeySize) :
    TreePage.highKeyLength (splitBaseImage highKey right) =
      highKey.size := by
  show TreePage.highKeyLength (TreePage.setRightLink
    (TreePage.init .leaf 0 highKey) right) = highKey.size
  rw [highKeyLength_setRightLink]
  exact init_highKeyLength .leaf 0 highKey hhk

set_option maxHeartbeats 1000000 in
theorem splitBaseImage_highKey (highKey : ByteArray) (right : PageId)
    (hhk : highKey.size ≤ maxKeySize) :
    TreePage.highKey (splitBaseImage highKey right) = highKey := by
  have hlen := splitBaseImage_highKeyLength highKey right hhk
  have hinit := init_highKey .leaf 0 highKey hhk
  have hilen := init_highKeyLength .leaf 0 highKey hhk
  have hsize : (splitBaseImage highKey right).size = pageSize := by
    show (TreePage.setRightLink (TreePage.init .leaf 0 highKey)
      right).size = pageSize
    unfold TreePage.setRightLink
    rw [size_storeU64]
    exact TreePage.size_init .leaf 0 highKey
  have hisize : (TreePage.init .leaf 0 highKey).size = pageSize :=
    TreePage.size_init .leaf 0 highKey
  have hm : maxKeySize = 1024 := rfl
  have hp : pageSize = 4096 := rfl
  have e64 : headerSize = 64 := rfl
  have hb1 : headerSize + highKey.size ≤
      (splitBaseImage highKey right).size := by omega
  have hb2 : headerSize + highKey.size ≤
      (TreePage.init .leaf 0 highKey).size := by omega
  have hex : (splitBaseImage highKey right).extract headerSize
        (headerSize + highKey.size) =
      (TreePage.init .leaf 0 highKey).extract headerSize
        (headerSize + highKey.size) := by
    apply extract_eq_of_getElem! hb1 hb2
    intro i hi1 hi2
    unfold splitBaseImage TreePage.setRightLink
    have e1 : offRightLink = 16 := rfl
    have hne : i < offRightLink ∨ offRightLink + 8 ≤ i := by omega
    rw [getElem!_storeU64_ne _ _ _ _ hne]
  unfold TreePage.highKey at hinit ⊢
  rw [hlen]
  rw [hilen] at hinit
  rw [hex, hinit]

theorem splitBaseImage_rightLink (highKey : ByteArray) (right : PageId) :
    TreePage.rightLink (splitBaseImage highKey right) = right := by
  show TreePage.rightLink (TreePage.setRightLink
    (TreePage.init .leaf 0 highKey) right) = right
  unfold TreePage.setRightLink TreePage.rightLink
  have hs : (TreePage.init .leaf 0 highKey).size = pageSize :=
    TreePage.size_init .leaf 0 highKey
  have e1 : offRightLink = 16 := rfl
  have e2 : pageSize = 4096 := rfl
  exact loadU64_storeU64 _ _ _ (by omega)

-- ------------------------------------------------------------------
-- Abstract tree state and the tree-wide invariants I1–I4
--
-- `AbsTree` is the quiescent-state abstraction described in the
-- module header: a total assignment of page images to page ids
-- (ids the tree never reaches are irrelevant) plus the root id.
-- `InTree` is the DFS reachability relation from the root,
-- carrying the routing bounds exactly as `Test/TreeChecker.dfs`
-- computes them: child `i` of an internal page inherits low bound
-- `low` for `i = 0` and separator `i`'s key otherwise, and high
-- bound separator `i+1`'s key if there is one, else the parent's
-- high bound.
-- ------------------------------------------------------------------

/-- Abstract tree state: page images by id, plus the root id.
An abstraction of the buffer pool's contents between operations. -/
structure AbsTree where
  imgOf : PageId → PageImage
  root : PageId

/-- DFS reachability with routing bounds and depth, mirroring
`Test/TreeChecker.dfs`. -/
inductive InTree (t : AbsTree) :
    PageId → Option ByteArray → Option ByteArray → Nat → Prop where
  | root : InTree t t.root none none 0
  | child {id low high depth i} (h : InTree t id low high depth)
      (htype : TreePage.type (t.imgOf id) = PageType.internal)
      (hi : i < TreePage.cellCount (t.imgOf id)) :
      InTree t ((TreePage.internalCell (t.imgOf id) i).child)
        (if i = 0 then low
         else some (TreePage.internalCell (t.imgOf id) i).key)
        (if i + 1 < TreePage.cellCount (t.imgOf id) then
           some (TreePage.internalCell (t.imgOf id) (i + 1)).key
         else high)
        (depth + 1)

/-- Range membership as the checker states it: `low ≤ k < high`,
with a missing bound read as infinity. -/
def InRange (k : ByteArray) (low high : Option ByteArray) : Prop :=
  (match low with
   | some l => KeyLe l k
   | none => True) ∧
  (match high with
   | some h => KeyLt k h
   | none => True)

/-- The tree-wide invariants I1–I4 over the abstract state, in the
checker's form.  Read clause by clause:

* `local_inv`: every reachable page satisfies the page-local bundle
  (I1 page part, I4 page part, format invariant).
* `i2_high`: a page's stored high key is exactly its routed high
  bound (empty iff the bound is `none`, i.e. the page is the
  rightmost on its level) — the checker's "page high key !=
  routed high bound" test.
* `i2_range`: every key stored in a reachable leaf lies in its
  routed range `[low, high)` (I2, leaf form; the internal form —
  every key in the subtree routed through a page lies in the
  page's range — follows by induction over `InTree`, since child
  ranges are subranges; the leaf form is what the checker tests).
* `i1_unique`: I1's tree-wide part — a key occurs in at most one
  reachable leaf.  (Within a leaf, uniqueness is the strict
  pairwise order of `LeafSorted`; across leaves this clause is
  the content.  Internal separator keys are *not* covered: a
  separator may duplicate a leaf key, by design.)
* `i3_link`: I3 — the right link of a reachable page names a page
  at the same level and the same depth whose routed low bound is
  exactly this page's stored high key; and a page with no routed
  high bound (rightmost on its level) has right link `0`.
  Together with `i2_high` this says the right-link chain of a
  level steps through the level's nodes in key order.
* `i4_levels`: I4 — a page's level plus its DFS depth is the
  root's level (so children sit exactly one level down, leaves —
  level 0 by `PageShape` — all sit at depth = root level: uniform
  height).

No clause bounds any page's fill: I6 forbids it. -/
structure TreeInv (t : AbsTree) : Prop where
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
    InTree t id₂ (some (TreePage.highKey (t.imgOf id))) high depth ∧
    TreePage.level (t.imgOf id₂) = TreePage.level (t.imgOf id)
  i3_end : ∀ id low depth, InTree t id low none depth →
    TreePage.rightLink (t.imgOf id) = 0
  i4_levels : ∀ id low high depth, InTree t id low high depth →
    (TreePage.level (t.imgOf id)).toNat + depth =
      (TreePage.level (t.imgOf t.root)).toNat

/-- The root is reachable, with no bounds, at depth 0 — the base
fact every `TreeInv` argument starts from. -/
theorem inTree_root (t : AbsTree) : InTree t t.root none none 0 :=
  InTree.root

-- ------------------------------------------------------------------
-- Cluster F remainders — `InTree`/`AbsTree` basic facts
--
-- Chosen precise forms (the first two items were marked SCHEMATIC):
-- * `inTree_children` is the `InTree.child` constructor stated as a
--   theorem: child `i` of a reachable internal page is `InTree` at
--   depth `depth + 1` with low bound `low` for `i = 0` and separator
--   `i`'s key otherwise, and high bound separator `i + 1`'s key when
--   one exists, else the parent's bound.  This is exactly the
--   computation in `Test/TreeChecker.dfs` (the `clow`/`chigh` lets
--   over `TreePage.internalCell img i`, recursing at `depth + 1`),
--   and `Tree.childForKey` (`JomoDB/Tree.lean`) only *selects* one
--   of these slots (slot `lo - 1`, resp. slot 0 when there is no
--   key), so every descent step lands on a page whose `InTree`
--   bounds are the ones proved here.
-- * `intree_level` is `TreeInv`'s `i4_levels` clause applied to an
--   `InTree` derivation (it needs exactly that field — recorded in
--   the proof, which cites nothing else), plus the leaf corollary
--   `intree_leaf_depth` (a reachable leaf sits at depth = root
--   level, via `local_inv`'s `PageShape`).
-- * `treeInv_singleton` as stated in the plan is FALSE (see
--   `treeInv_singleton_counterexample`): `PageLocalInv` constrains
--   neither the high key nor the right link, but a singleton
--   tree's root is its own rightmost page, so `i2_high`/`i3_end`
--   demand an empty high key and right link `0`.  The strongest
--   true restatement (`treeInv_singleton_restated`) adds exactly
--   those two hypotheses — each shown necessary by
--   `treeInv_singleton_necessary` — and both hold for the root
--   pages the code actually creates (`TreePage.init .leaf 0
--   ByteArray.empty` in `JomoDB/Open.lean`'s `writeFreshFile`,
--   whose high key is empty and whose right link is `0` from
--   `zeroPage`, cf. `init_rightLink` in `Proofs/PageCodec.lean`).
-- ------------------------------------------------------------------

/-- A reachable internal page's `i`-th child is `InTree` at depth
`depth + 1` with the separator-computed bounds, exactly as
`Test/TreeChecker.dfs` computes them. -/
theorem inTree_children (t : AbsTree) {id : PageId}
    {low high : Option ByteArray} {depth i : Nat}
    (h : InTree t id low high depth)
    (htype : TreePage.type (t.imgOf id) = PageType.internal)
    (hi : i < TreePage.cellCount (t.imgOf id)) :
    InTree t ((TreePage.internalCell (t.imgOf id) i).child)
      (if i = 0 then low
       else some (TreePage.internalCell (t.imgOf id) i).key)
      (if i + 1 < TreePage.cellCount (t.imgOf id) then
         some (TreePage.internalCell (t.imgOf id) (i + 1)).key
       else high)
      (depth + 1) :=
  InTree.child h htype hi

/-- Depth determines level: the uniform-depth form of I4.  The proof
uses exactly one `TreeInv` field, `i4_levels`. -/
theorem intree_level (t : AbsTree) (hinv : TreeInv t)
    {id : PageId} {low high : Option ByteArray} {depth : Nat}
    (h : InTree t id low high depth) :
    (TreePage.level (t.imgOf id)).toNat + depth =
      (TreePage.level (t.imgOf t.root)).toNat :=
  hinv.i4_levels id low high depth h

/-- Leaf corollary: a reachable leaf sits at depth = root level
(`PageShape` forces a leaf to level 0, so `i4_levels` fixes its
depth).  This is the uniform-leaf-depth check of
`Test/TreeChecker.dfs`. -/
theorem intree_leaf_depth (t : AbsTree) (hinv : TreeInv t)
    {id : PageId} {low high : Option ByteArray} {depth : Nat}
    (h : InTree t id low high depth)
    (htype : TreePage.type (t.imgOf id) = PageType.leaf) :
    depth = (TreePage.level (t.imgOf t.root)).toNat := by
  have h4 := hinv.i4_levels id low high depth h
  have hloc := hinv.local_inv id low high depth h
  have hshape : PageShape (t.imgOf id) := hloc.2.1
  have hlvl : TreePage.level (t.imgOf id) = 0 := hshape.1 htype
  have hlvl0 : (TreePage.level (t.imgOf id)).toNat = 0 := by rw [hlvl]; rfl
  omega

/-- Shape of every `InTree` derivation in a singleton tree: the only
derivation is the root itself.  A `child` step would need its parent
image (which is `img`, a leaf) to have internal type. -/
theorem inTree_singleton_shape (img : PageImage)
    (ht : TreePage.type img = PageType.leaf)
    {id : PageId} {low high : Option ByteArray} {depth : Nat}
    (h : InTree { imgOf := fun _ => img, root := 0 } id low high depth) :
    id = 0 ∧ low = none ∧ high = none ∧ depth = 0 := by
  induction h with
  | root => exact ⟨rfl, rfl, rfl, rfl⟩
  | child =>
    have hcontra : TreePage.type img = PageType.internal := by assumption
    rw [ht] at hcontra
    cases hcontra

/-- The plan's `treeInv_singleton` signature is too strong:
`PageLocalInv` does not constrain the high key, so a leaf page
carrying a nonempty high key satisfies both hypotheses while its
singleton tree violates `i2_high` (the root's routed bound is
`none`, demanding an empty high key).  Witness:
`TreePage.init .leaf 0 #[7]`. -/
theorem treeInv_singleton_counterexample :
    ∃ img : PageImage, PageLocalInv img ∧
      TreePage.type img = PageType.leaf ∧
      ¬ TreeInv { imgOf := fun _ => img, root := 0 } := by
  have hhk : (ByteArray.mk #[7]).size ≤ maxKeySize := by decide
  refine ⟨TreePage.init .leaf 0 (ByteArray.mk #[7]),
    pageLocalInv_init_leaf 0 (ByteArray.mk #[7]) hhk rfl,
    init_type .leaf 0 (ByteArray.mk #[7]) hhk, ?_⟩
  intro hfalse
  have h2 : (TreePage.highKey
      (TreePage.init .leaf 0 (ByteArray.mk #[7]))).isEmpty :=
    hfalse.i2_high 0 none none 0 InTree.root
  rw [init_highKey .leaf 0 (ByteArray.mk #[7]) hhk] at h2
  have hne : ¬ (((ByteArray.mk #[7]).isEmpty : Bool) : Prop) := by decide
  exact hne h2

/-- Necessity half of the characterization: any singleton tree
satisfying `TreeInv` has an empty high key and right link `0`.
Together with `treeInv_singleton_restated` this shows the two extra
hypotheses there are exactly the missing content — the strongest
true restatement. -/
theorem treeInv_singleton_necessary (img : PageImage)
    (hinv : TreeInv { imgOf := fun _ => img, root := 0 }) :
    (TreePage.highKey img).isEmpty ∧ TreePage.rightLink img = 0 := by
  have h2 : (TreePage.highKey img).isEmpty :=
    hinv.i2_high 0 none none 0 InTree.root
  have h3 : TreePage.rightLink img = 0 :=
    hinv.i3_end 0 none 0 InTree.root
  exact ⟨h2, h3⟩

/-- Strongest true restatement of `treeInv_singleton`: with the two
hypotheses the code's root pages actually satisfy (empty high key,
right link `0`), the singleton tree satisfies `TreeInv`.  The only
reachable page is the root (by `inTree_singleton_shape`), so
`local_inv` is the hypothesis, `i2_high`/`i3_end` are the two extra
hypotheses, `i2_range` holds vacuously over `[none, none)`,
`i1_unique`/`i3_link` hold vacuously (no second page / no nonzero
link), and `i4_levels` is `n + 0 = n`. -/
theorem treeInv_singleton_restated (img : PageImage)
    (h : PageLocalInv img) (ht : TreePage.type img = PageType.leaf)
    (hh : (TreePage.highKey img).isEmpty = true)
    (hr : TreePage.rightLink img = 0) :
    TreeInv { imgOf := fun _ => img, root := 0 } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id low high depth hIn
    obtain ⟨rfl, rfl, rfl, rfl⟩ := inTree_singleton_shape img ht hIn
    exact h
  · intro id low high depth hIn
    obtain ⟨rfl, rfl, rfl, rfl⟩ := inTree_singleton_shape img ht hIn
    exact hh
  · intro id low high depth hIn _ k _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := inTree_singleton_shape img ht hIn
    exact ⟨trivial, trivial⟩
  · intro id₁ low₁ high₁ depth₁ id₂ low₂ high₂ depth₂ h₁ h₂ _ _ hne
    obtain ⟨rfl, rfl, rfl, rfl⟩ := inTree_singleton_shape img ht h₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := inTree_singleton_shape img ht h₂
    exact (hne rfl).elim
  · intro id low high depth hIn id₂ hlink hne₂
    obtain ⟨rfl, rfl, rfl, rfl⟩ := inTree_singleton_shape img ht hIn
    have hid : id₂ = 0 := by rw [← hlink]; exact hr
    exact (hne₂ hid).elim
  · intro id low depth hIn
    obtain ⟨rfl, _, _, rfl⟩ := inTree_singleton_shape img ht hIn
    exact hr
  · intro id low high depth hIn
    obtain ⟨rfl, _, _, rfl⟩ := inTree_singleton_shape img ht hIn
    exact Nat.add_zero _

-- ------------------------------------------------------------------
-- Cluster A — tree-wide preservation over `AbsTree`
--
-- Fixed schematic forms (see TODO-PROOF.md Cluster A):
-- * `AbsTree.update` / `AbsTree.setRoot` / `AbsTree.children` /
--   `AbsTree.collectLeaves` / `AbsTree.leafChain` are the owed
--   definitions (item 0).  `leafChain` is the computable DFS leaf
--   list: fuel `rootLevel + 1` suffices because every reachable leaf
--   sits at depth = root level (`intree_leaf_depth`).
-- * `treeInv_absErase`: erase is located — quantify over the located
--   leaf page `lid` (with its `InTree` derivation) and the erased
--   image; `TreeInv` of the point-updated tree.  Matches
--   `Tree.erase`'s leaf path (`TreePage.eraseCell` at the located
--   slot; no merge per I6).
-- * `treeInv_absInsert_noSplit`: located-leaf insert without split —
--   `TreePage.insertLeafCell` returns `some` (the insert fits; the
--   `none`/oversize case is `insertLeafCell_oversize_none` and takes
--   the split path instead).  Matches `Tree.put`'s insert branch.
-- * `SplitPending` / `WeakI3` is the weakened chain-level I3
--   intermediate for the link-then-post split window (item 4,
--   definition landed; link-step/post-step proofs owed).
-- * `AbsTree.setRoot` is the root-installation operation (item 5,
--   operation landed; preservation proof owed).
--
-- Import-cycle note: `Proofs.TreeCorrect` imports this module, and
-- `Proofs.CompareOrder` imports `Proofs.TreeCorrect`, so this module
-- cannot import either (that would be an import cycle).  The
-- chain-level facts (`absErase_chainInv`, `absInsert_chainInv`,
-- `compareLinOrder`) are therefore used here through their page-level
-- shadows (`leafSorted_eraseCell`, `leafSorted_insertLeafCell`, whose
-- proofs are the page-level forms of the chain facts); instantiating
-- the abstract chain operations at `ByteArray` and composing them with
-- the DFS walk is owed to the Stage 5/6 refinement, which can see all
-- three modules.  Items (1) `treeInv_leafChain_chainInv` and
-- (6) `treeInv_leafChain_def` additionally need the
-- `InTree`-vs-`collectLeaves` DFS correspondence (every `InTree` leaf
-- appears in `leafChain` exactly once, in DFS order); that
-- correspondence is not proved here and both items remain open.
-- ------------------------------------------------------------------

/-- Point update of one page image: the abstract form of writing a
modified page back to the pool.  The root id is unchanged (root
installation is `AbsTree.setRoot`). -/
def AbsTree.update (t : AbsTree) (id : PageId) (img : PageImage) : AbsTree :=
  { imgOf := fun j => if j = id then img else t.imgOf j, root := t.root }

theorem AbsTree.update_self (t : AbsTree) (id : PageId) (img : PageImage) :
    (t.update id img).imgOf id = img := by
  simp [AbsTree.update]

theorem AbsTree.update_other (t : AbsTree) (id : PageId) (img : PageImage)
    {j : PageId} (h : j ≠ id) :
    (t.update id img).imgOf j = t.imgOf j := by
  simp [AbsTree.update, h]

theorem AbsTree.update_root (t : AbsTree) (id : PageId) (img : PageImage) :
    (t.update id img).root = t.root := rfl

/-- Re-root: the abstract form of `installRoot`'s `swapRoot`
(`Tree.lean`, `installRoot`/`swapRoot`).  Page images are untouched. -/
def AbsTree.setRoot (t : AbsTree) (root : PageId) : AbsTree :=
  { imgOf := t.imgOf, root := root }

/-- The child list of a page: the slots of an internal page, in order;
empty for a leaf.  This is the pure form of the fan-out
`Test/TreeChecker.dfs` iterates over. -/
def AbsTree.children (t : AbsTree) (id : PageId) : List PageId :=
  if TreePage.type (t.imgOf id) = PageType.internal then
    (List.range (TreePage.cellCount (t.imgOf id))).map
      fun i => (TreePage.internalCell (t.imgOf id) i).child
  else []

/-- DFS leaf collection with explicit fuel: a leaf contributes its own
cell sequence; an internal page concatenates its children's
collections in slot order (the checker's DFS order).  Fuel `0` still
reports a leaf (so depth-0 singleton trees work); running out of fuel
at an internal page contributes nothing. -/
def AbsTree.collectLeaves (t : AbsTree) :
    Nat → PageId → List (List (ByteArray × ByteArray))
  | 0, id =>
    if TreePage.type (t.imgOf id) = PageType.leaf then
      [leafSeq (t.imgOf id)]
    else []
  | Nat.succ f, id =>
    if TreePage.type (t.imgOf id) = PageType.leaf then
      [leafSeq (t.imgOf id)]
    else (t.children id).flatMap (fun c => t.collectLeaves f c)

/-- The DFS leaf list's cell sequences (item 0): the abstract tree's
contents as a leaf chain, in DFS order.  Fuel `rootLevel + 1` reaches
every leaf because every reachable leaf sits at depth = root level
(`intree_leaf_depth`). -/
def AbsTree.leafChain (t : AbsTree) : List (List (ByteArray × ByteArray)) :=
  t.collectLeaves ((TreePage.level (t.imgOf t.root)).toNat + 1) t.root

/-- `InTree` derivations survive a point update at a leaf page: the
updated page can never be the interior parent of a derivation step
(steps need internal type, the page is a leaf), and every other page's
image is untouched. -/
theorem InTree_update_of {t : AbsTree} {lid : PageId} {img' : PageImage}
    (hleaf : TreePage.type (t.imgOf lid) = PageType.leaf)
    {id : PageId} {low high : Option ByteArray} {depth : Nat}
    (h : InTree t id low high depth) :
    InTree (t.update lid img') id low high depth := by
  induction h with
  | root => exact InTree.root
  | @child pid plow phigh pdepth pi h_deriv htype hi ih =>
    by_cases hne : pid = lid
    · rw [hne, hleaf] at htype
      cases htype
    · have heq : (t.update lid img').imgOf pid = t.imgOf pid :=
        AbsTree.update_other t lid img' hne
      have htype' :
          TreePage.type ((t.update lid img').imgOf pid) =
            PageType.internal := by
        rw [heq]
        exact htype
      have hi' :
          pi < TreePage.cellCount ((t.update lid img').imgOf pid) := by
        rw [heq]
        exact hi
      rw [← heq]
      exact @InTree.child _ pid plow phigh pdepth pi ih htype' hi'

/-- Converse: derivations in the updated tree (whose new image is a
leaf) come from derivations in the old tree. -/
theorem InTree_of_update {t : AbsTree} {lid : PageId} {img' : PageImage}
    (hleaf' : TreePage.type img' = PageType.leaf)
    {id : PageId} {low high : Option ByteArray} {depth : Nat}
    (h : InTree (t.update lid img') id low high depth) :
    InTree t id low high depth := by
  induction h with
  | root => exact InTree.root
  | @child pid plow phigh pdepth pi h_deriv htype hi ih =>
    by_cases hne : pid = lid
    · rw [hne, AbsTree.update_self, hleaf'] at htype
      cases htype
    · have heq : (t.update lid img').imgOf pid = t.imgOf pid :=
        AbsTree.update_other t lid img' hne
      have htype' :
          TreePage.type (t.imgOf pid) = PageType.internal := by
        rw [← heq]
        exact htype
      have hi' : pi < TreePage.cellCount (t.imgOf pid) := by
        rw [← heq]
        exact hi
      rw [heq]
      exact @InTree.child _ pid plow phigh pdepth pi ih htype' hi'

/-- Type is preserved by a successful no-compaction `insertLeafCell`
(the result is `insertFinal`, via the Stage 1 round trip). -/
theorem type_insertLeafCell (img : PageImage) (pos : Nat)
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
    TreePage.type img' = TreePage.type img := by
  obtain ⟨heq, -, -, -, -, -⟩ :=
    insertLeafCell_roundtrip img pos key value hinv htype hpos
      hcount hk hv hfree
  rw [heq] at himg'
  have h2 := Option.some.inj himg'
  subst h2
  exact type_insertFinal img pos _ hinv hfree

/-- High key is preserved by a successful no-compaction
`insertLeafCell`. -/
theorem highKey_insertLeafCell (img : PageImage) (pos : Nat)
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
    TreePage.highKey img' = TreePage.highKey img := by
  obtain ⟨heq, -, -, -, -, -⟩ :=
    insertLeafCell_roundtrip img pos key value hinv htype hpos
      hcount hk hv hfree
  rw [heq] at himg'
  have h2 := Option.some.inj himg'
  subst h2
  exact highKey_insertFinal img pos _ hinv hpos hfree

/-- Right link is preserved by a successful no-compaction
`insertLeafCell`. -/
theorem rightLink_insertLeafCell (img : PageImage) (pos : Nat)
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
    TreePage.rightLink img' = TreePage.rightLink img := by
  obtain ⟨heq, -, -, -, -, -⟩ :=
    insertLeafCell_roundtrip img pos key value hinv htype hpos
      hcount hk hv hfree
  rw [heq] at himg'
  have h2 := Option.some.inj himg'
  subst h2
  exact rightLink_insertFinal img pos _ hinv hpos hfree

/-- Level is preserved by a successful no-compaction
`insertLeafCell`. -/
theorem level_insertLeafCell (img : PageImage) (pos : Nat)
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
    TreePage.level img' = TreePage.level img := by
  obtain ⟨heq, -, -, -, -, -⟩ :=
    insertLeafCell_roundtrip img pos key value hinv htype hpos
      hcount hk hv hfree
  rw [heq] at himg'
  have h2 := Option.some.inj himg'
  subst h2
  exact level_insertFinal img pos _ hinv hpos hfree

/-- Erase is located (Cluster A item 2, schematic fixed): erasing the
cell at `pos` of the located leaf `lid` preserves `TreeInv`.  This is
the abstract form of `Tree.erase`'s leaf path: `TreePage.eraseCell`
at the located slot, no merge (I6), the sibling/parent structure
untouched.  The page-level sortedness half is `leafSorted_eraseCell`;
global uniqueness survives because erasing only removes (the chain
shadow is `absErase_chainInv`, not imported per the cycle note).
The high-key / right-link / level equalities are page-level framing
hypotheses: `eraseCell` only rewrites the slot area and the
cell-count header field (cf. `getElem!_eraseFinal_content` for the
content region); the byte-level header preservation mirroring
`highKey_insertFinal` / `rightLink_insertFinal` / `level_insertFinal`
is owed page-level work. -/
theorem treeInv_absErase (t : AbsTree) (hinv : TreeInv t)
    {lid : PageId} {low high : Option ByteArray} {depth pos : Nat}
    (hIn : InTree t lid low high depth)
    (htype : TreePage.type (t.imgOf lid) = PageType.leaf)
    (hinvPage : TreePage.CellInv (t.imgOf lid))
    (hpos : pos < TreePage.cellCount (t.imgOf lid))
    (hcell' : TreePage.CellInv (TreePage.eraseCell (t.imgOf lid) pos))
    (hshape' : PageShape (TreePage.eraseCell (t.imgOf lid) pos))
    (hhigh' : TreePage.highKey (TreePage.eraseCell (t.imgOf lid) pos) =
      TreePage.highKey (t.imgOf lid))
    (hright' : TreePage.rightLink (TreePage.eraseCell (t.imgOf lid) pos) =
      TreePage.rightLink (t.imgOf lid))
    (hlevel' : TreePage.level (TreePage.eraseCell (t.imgOf lid) pos) =
      TreePage.level (t.imgOf lid)) :
    TreeInv (t.update lid (TreePage.eraseCell (t.imgOf lid) pos)) := by
  have htypeE : TreePage.type (TreePage.eraseCell (t.imgOf lid) pos) =
      PageType.leaf := by
    rw [eraseCell_eq, type_eraseFinal _ _ hinvPage]
    exact htype
  have hkeys : leafKeys (TreePage.eraseCell (t.imgOf lid) pos) =
      (leafKeys (t.imgOf lid)).take pos ++
        (leafKeys (t.imgOf lid)).drop (pos + 1) := by
    obtain ⟨hseq, -⟩ :=
      leafSeq_eraseCell (t.imgOf lid) pos hinvPage hpos
    unfold leafKeys
    rw [hseq]
    simp [List.map_take, List.map_drop, List.map_append]
  have hmem : ∀ k,
      k ∈ leafKeys (TreePage.eraseCell (t.imgOf lid) pos) →
      k ∈ leafKeys (t.imgOf lid) := by
    intro k hk
    rw [hkeys] at hk
    cases List.mem_append.mp hk with
    | inl h => exact List.mem_of_mem_take h
    | inr h => exact List.mem_of_mem_drop h
  have hsortedOld : LeafSorted (t.imgOf lid) :=
    ((hinv.local_inv lid low high depth hIn).2.2.1) htype
  have hsorted' :
      LeafSorted (TreePage.eraseCell (t.imgOf lid) pos) :=
    leafSorted_eraseCell _ _ hinvPage hpos hsortedOld
  have hlocalLid :
      PageLocalInv (TreePage.eraseCell (t.imgOf lid) pos) := by
    refine ⟨hcell', hshape', ?_, ?_⟩
    · intro _
      exact hsorted'
    · intro hcontra
      rw [htypeE] at hcontra
      cases hcontra
  have htypeAll : ∀ j,
      TreePage.type ((t.update lid
        (TreePage.eraseCell (t.imgOf lid) pos)).imgOf j) =
        TreePage.type (t.imgOf j) := by
    intro j
    by_cases h : j = lid
    · subst j
      rw [AbsTree.update_self]
      exact htypeE.trans htype.symm
    · rw [AbsTree.update_other _ _ _ h]
  have hhighAll : ∀ j,
      TreePage.highKey ((t.update lid
        (TreePage.eraseCell (t.imgOf lid) pos)).imgOf j) =
        TreePage.highKey (t.imgOf j) := by
    intro j
    by_cases h : j = lid
    · subst j
      rw [AbsTree.update_self]
      exact hhigh'
    · rw [AbsTree.update_other _ _ _ h]
  have hrightAll : ∀ j,
      TreePage.rightLink ((t.update lid
        (TreePage.eraseCell (t.imgOf lid) pos)).imgOf j) =
        TreePage.rightLink (t.imgOf j) := by
    intro j
    by_cases h : j = lid
    · subst j
      rw [AbsTree.update_self]
      exact hright'
    · rw [AbsTree.update_other _ _ _ h]
  have hlevAll : ∀ j,
      TreePage.level ((t.update lid
        (TreePage.eraseCell (t.imgOf lid) pos)).imgOf j) =
        TreePage.level (t.imgOf j) := by
    intro j
    by_cases h : j = lid
    · subst j
      rw [AbsTree.update_self]
      exact hlevel'
    · rw [AbsTree.update_other _ _ _ h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id low' high' depth' hIn'
    have hT : InTree t id low' high' depth' :=
      InTree_of_update htypeE hIn'
    by_cases h : id = lid
    · subst id
      rw [AbsTree.update_self]
      exact hlocalLid
    · rw [AbsTree.update_other _ _ _ h]
      exact hinv.local_inv id low' high' depth' hT
  · intro id low' high' depth' hIn'
    have hT : InTree t id low' high' depth' :=
      InTree_of_update htypeE hIn'
    have h2 := hinv.i2_high id low' high' depth' hT
    by_cases h : id = lid
    · subst id
      rw [AbsTree.update_self, hhigh']
      exact h2
    · rw [AbsTree.update_other _ _ _ h]
      exact h2
  · intro id low' high' depth' hIn' htypeId k hk
    have hT : InTree t id low' high' depth' :=
      InTree_of_update htypeE hIn'
    by_cases h : id = lid
    · subst id
      rw [AbsTree.update_self] at hk
      have hkold : k ∈ leafKeys (t.imgOf lid) := hmem k hk
      exact hinv.i2_range lid low' high' depth' hT htype k hkold
    · rw [AbsTree.update_other _ _ _ h] at htypeId hk
      exact hinv.i2_range id low' high' depth' hT htypeId k hk
  · intro id₁ low₁ high₁ depth₁ id₂ low₂ high₂ depth₂
      h₁' h₂' ht₁ ht₂ hne k hk₁ hk₂
    have h₁ : InTree t id₁ low₁ high₁ depth₁ :=
      InTree_of_update htypeE h₁'
    have h₂ : InTree t id₂ low₂ high₂ depth₂ :=
      InTree_of_update htypeE h₂'
    by_cases hA : id₁ = lid
    · subst id₁
      rw [AbsTree.update_self] at hk₁
      have hk₁old : k ∈ leafKeys (t.imgOf lid) := hmem k hk₁
      by_cases hB : id₂ = lid
      · subst id₂
        exact absurd rfl hne
      · rw [AbsTree.update_other _ _ _ hB] at hk₂ ht₂
        exact hinv.i1_unique lid low₁ high₁ depth₁ id₂ low₂ high₂
          depth₂ h₁ h₂ htype ht₂ hne k hk₁old hk₂
    · rw [AbsTree.update_other _ _ _ hA] at hk₁ ht₁
      by_cases hB : id₂ = lid
      · subst id₂
        rw [AbsTree.update_self] at hk₂
        have hk₂old : k ∈ leafKeys (t.imgOf lid) := hmem k hk₂
        exact hinv.i1_unique id₁ low₁ high₁ depth₁ lid low₂ high₂
          depth₂ h₁ h₂ ht₁ htype hne k hk₁ hk₂old
      · rw [AbsTree.update_other _ _ _ hB] at hk₂ ht₂
        exact hinv.i1_unique id₁ low₁ high₁ depth₁ id₂ low₂ high₂
          depth₂ h₁ h₂ ht₁ ht₂ hne k hk₁ hk₂
  · intro id low' high' depth' hIn' id₂ hlink hne₂
    have hT : InTree t id low' high' depth' :=
      InTree_of_update htypeE hIn'
    have hlinkOld : TreePage.rightLink (t.imgOf id) = id₂ := by
      by_cases h : id = lid
      · subst id
        rw [AbsTree.update_self] at hlink
        exact hright'.symm.trans hlink
      · rw [AbsTree.update_other _ _ _ h] at hlink
        exact hlink
    obtain ⟨hSucc, hlvl⟩ :=
      hinv.i3_link id low' high' depth' hT id₂ hlinkOld hne₂
    have hSucc' : InTree
        (t.update lid (TreePage.eraseCell (t.imgOf lid) pos)) id₂
        (some (TreePage.highKey ((t.update lid
          (TreePage.eraseCell (t.imgOf lid) pos)).imgOf id)))
        high' depth' := by
      rw [hhighAll id]
      exact InTree_update_of htype hSucc
    refine ⟨hSucc', ?_⟩
    rw [hlevAll id₂, hlevAll id]
    exact hlvl
  · intro id low' depth' hIn'
    have hT : InTree t id low' none depth' :=
      InTree_of_update htypeE hIn'
    have h0 := hinv.i3_end id low' depth' hT
    by_cases h : id = lid
    · subst id
      rw [AbsTree.update_self, hright']
      exact h0
    · rw [AbsTree.update_other _ _ _ h]
      exact h0
  · intro id low' high' depth' hIn'
    have hT : InTree t id low' high' depth' :=
      InTree_of_update htypeE hIn'
    have h4 := hinv.i4_levels id low' high' depth' hT
    have hroot : (t.update lid
        (TreePage.eraseCell (t.imgOf lid) pos)).root = t.root :=
      AbsTree.update_root _ _ _
    rw [hroot, hlevAll id, hlevAll t.root]
    exact h4

/-- Located insert without split (Cluster A item 3, schematic fixed):
inserting `key`/`value` at the sorted position `pos` of the located
leaf `lid` preserves `TreeInv`, when the insert fits (returns `some`;
the `none`/oversize case is `insertLeafCell_oversize_none` and takes
the split path instead).  This is the abstract form of `Tree.put`'s
insert branch.  The page-level sortedness half is
`leafSorted_insertLeafCell` (the page shadow of `absInsert_chainInv`,
not imported per the cycle note); header preservation
(type/high-key/right-link/level) is derived from the Stage 1
`insertFinal` facts, so no header hypotheses are needed.  `hrange`
says the located leaf is the right one (the key lies in every routed
range of `lid`); `habsent` says the key occurs in no other leaf
(the global uniqueness half of the located-insert contract). -/
theorem treeInv_absInsert_noSplit (t : AbsTree) (hinv : TreeInv t)
    {lid : PageId} {low high : Option ByteArray} {depth pos : Nat}
    {key value : ByteArray}
    (hIn : InTree t lid low high depth)
    (htype : TreePage.type (t.imgOf lid) = PageType.leaf)
    (hinvPage : TreePage.CellInv (t.imgOf lid))
    (hpos : pos ≤ TreePage.cellCount (t.imgOf lid))
    (hcount : TreePage.cellCount (t.imgOf lid) + 1 < 65536)
    (hk : key.size < 65536) (hv : value.size < 65536)
    (hfree : (leafContent key value).size + slotSize ≤
      TreePage.freeSpace (t.imgOf lid))
    (h1 : ∀ y ∈ (leafKeys (t.imgOf lid)).take pos, KeyLt y key)
    (h2 : ∀ y ∈ (leafKeys (t.imgOf lid)).drop pos, KeyLt key y)
    (hrange : ∀ low' high' depth', InTree t lid low' high' depth' →
      InRange key low' high')
    (habsent : ∀ id' low' high' depth', InTree t id' low' high' depth' →
      TreePage.type (t.imgOf id') = PageType.leaf → id' ≠ lid →
      key ∉ leafKeys (t.imgOf id'))
    (img' : PageImage)
    (himg' : TreePage.insertLeafCell (t.imgOf lid) pos key value =
      some img')
    (hcell' : TreePage.CellInv img')
    (hshape' : PageShape img') :
    TreeInv (t.update lid img') := by
  have htypeI : TreePage.type img' = PageType.leaf :=
    (type_insertLeafCell (t.imgOf lid) pos key value hinvPage htype hpos
      hcount hk hv hfree img' himg').trans htype
  have hhighI : TreePage.highKey img' =
      TreePage.highKey (t.imgOf lid) :=
    highKey_insertLeafCell (t.imgOf lid) pos key value hinvPage htype
      hpos hcount hk hv hfree img' himg'
  have hrightI : TreePage.rightLink img' =
      TreePage.rightLink (t.imgOf lid) :=
    rightLink_insertLeafCell (t.imgOf lid) pos key value hinvPage htype
      hpos hcount hk hv hfree img' himg'
  have hlevelI : TreePage.level img' =
      TreePage.level (t.imgOf lid) :=
    level_insertLeafCell (t.imgOf lid) pos key value hinvPage htype
      hpos hcount hk hv hfree img' himg'
  have hseq : leafSeq img' = (leafSeq (t.imgOf lid)).take pos ++
      (key, value) :: (leafSeq (t.imgOf lid)).drop pos := by
    obtain ⟨hseq', -⟩ :=
      leafSeq_insertLeafCell (t.imgOf lid) pos key value hinvPage htype
        hpos hcount hk hv hfree img' himg'
    exact hseq'
  have hkeys : leafKeys img' =
      (leafKeys (t.imgOf lid)).take pos ++ key ::
        (leafKeys (t.imgOf lid)).drop pos := by
    unfold leafKeys
    rw [hseq]
    simp [List.map_take, List.map_drop, List.map_append, List.map_cons]
  have hmemOr : ∀ k, k ∈ leafKeys img' →
      k = key ∨ k ∈ leafKeys (t.imgOf lid) := by
    intro k hk'
    rw [hkeys] at hk'
    cases List.mem_append.mp hk' with
    | inl h => exact Or.inr (List.mem_of_mem_take h)
    | inr h =>
      cases List.mem_cons.mp h with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr (List.mem_of_mem_drop h)
  have hsortedOld : LeafSorted (t.imgOf lid) :=
    ((hinv.local_inv lid low high depth hIn).2.2.1) htype
  have hsorted' : LeafSorted img' :=
    leafSorted_insertLeafCell (t.imgOf lid) pos key value hinvPage htype
      hpos hcount hk hv hfree hsortedOld h1 h2 img' himg'
  have hlocalLid : PageLocalInv img' := by
    refine ⟨hcell', hshape', ?_, ?_⟩
    · intro _
      exact hsorted'
    · intro hcontra
      rw [htypeI] at hcontra
      cases hcontra
  have htypeAll : ∀ j,
      TreePage.type ((t.update lid img').imgOf j) =
        TreePage.type (t.imgOf j) := by
    intro j
    by_cases h : j = lid
    · subst j
      rw [AbsTree.update_self]
      exact htypeI.trans htype.symm
    · rw [AbsTree.update_other _ _ _ h]
  have hhighAll : ∀ j,
      TreePage.highKey ((t.update lid img').imgOf j) =
        TreePage.highKey (t.imgOf j) := by
    intro j
    by_cases h : j = lid
    · subst j
      rw [AbsTree.update_self]
      exact hhighI
    · rw [AbsTree.update_other _ _ _ h]
  have hrightAll : ∀ j,
      TreePage.rightLink ((t.update lid img').imgOf j) =
        TreePage.rightLink (t.imgOf j) := by
    intro j
    by_cases h : j = lid
    · subst j
      rw [AbsTree.update_self]
      exact hrightI
    · rw [AbsTree.update_other _ _ _ h]
  have hlevAll : ∀ j,
      TreePage.level ((t.update lid img').imgOf j) =
        TreePage.level (t.imgOf j) := by
    intro j
    by_cases h : j = lid
    · subst j
      rw [AbsTree.update_self]
      exact hlevelI
    · rw [AbsTree.update_other _ _ _ h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id low' high' depth' hIn'
    have hT : InTree t id low' high' depth' :=
      InTree_of_update htypeI hIn'
    by_cases h : id = lid
    · subst id
      rw [AbsTree.update_self]
      exact hlocalLid
    · rw [AbsTree.update_other _ _ _ h]
      exact hinv.local_inv id low' high' depth' hT
  · intro id low' high' depth' hIn'
    have hT : InTree t id low' high' depth' :=
      InTree_of_update htypeI hIn'
    have h2' := hinv.i2_high id low' high' depth' hT
    by_cases h : id = lid
    · subst id
      rw [AbsTree.update_self, hhighI]
      exact h2'
    · rw [AbsTree.update_other _ _ _ h]
      exact h2'
  · intro id low' high' depth' hIn' htypeId k hk'
    have hT : InTree t id low' high' depth' :=
      InTree_of_update htypeI hIn'
    by_cases h : id = lid
    · subst id
      rw [AbsTree.update_self] at hk'
      cases hmemOr k hk' with
      | inl hkk =>
        rw [hkk]
        exact hrange low' high' depth' hT
      | inr hkold =>
        exact hinv.i2_range lid low' high' depth' hT htype k hkold
    · rw [AbsTree.update_other _ _ _ h] at htypeId hk'
      exact hinv.i2_range id low' high' depth' hT htypeId k hk'
  · intro id₁ low₁ high₁ depth₁ id₂ low₂ high₂ depth₂
      h₁' h₂' ht₁ ht₂ hne k hk₁ hk₂
    have h₁ : InTree t id₁ low₁ high₁ depth₁ :=
      InTree_of_update htypeI h₁'
    have h₂ : InTree t id₂ low₂ high₂ depth₂ :=
      InTree_of_update htypeI h₂'
    by_cases hA : id₁ = lid
    · subst id₁
      rw [AbsTree.update_self] at hk₁
      by_cases hB : id₂ = lid
      · subst id₂
        exact absurd rfl hne
      · rw [AbsTree.update_other _ _ _ hB] at hk₂ ht₂
        cases hmemOr k hk₁ with
        | inl hkk =>
          rw [hkk] at hk₂
          exact absurd hk₂ (habsent id₂ low₂ high₂ depth₂ h₂ ht₂ hB)
        | inr hk₁old =>
          exact hinv.i1_unique lid low₁ high₁ depth₁ id₂ low₂ high₂
            depth₂ h₁ h₂ htype ht₂ hne k hk₁old hk₂
    · rw [AbsTree.update_other _ _ _ hA] at hk₁ ht₁
      by_cases hB : id₂ = lid
      · subst id₂
        rw [AbsTree.update_self] at hk₂
        cases hmemOr k hk₂ with
        | inl hkk =>
          rw [hkk] at hk₁
          exact absurd hk₁ (habsent id₁ low₁ high₁ depth₁ h₁ ht₁ hA)
        | inr hk₂old =>
          exact hinv.i1_unique id₁ low₁ high₁ depth₁ lid low₂ high₂
            depth₂ h₁ h₂ ht₁ htype hne k hk₁ hk₂old
      · rw [AbsTree.update_other _ _ _ hB] at hk₂ ht₂
        exact hinv.i1_unique id₁ low₁ high₁ depth₁ id₂ low₂ high₂
          depth₂ h₁ h₂ ht₁ ht₂ hne k hk₁ hk₂
  · intro id low' high' depth' hIn' id₂ hlink hne₂
    have hT : InTree t id low' high' depth' :=
      InTree_of_update htypeI hIn'
    have hlinkOld : TreePage.rightLink (t.imgOf id) = id₂ := by
      by_cases h : id = lid
      · subst id
        rw [AbsTree.update_self] at hlink
        exact hrightI.symm.trans hlink
      · rw [AbsTree.update_other _ _ _ h] at hlink
        exact hlink
    obtain ⟨hSucc, hlvl⟩ :=
      hinv.i3_link id low' high' depth' hT id₂ hlinkOld hne₂
    have hSucc' : InTree (t.update lid img') id₂
        (some (TreePage.highKey ((t.update lid img').imgOf id)))
        high' depth' := by
      rw [hhighAll id]
      exact InTree_update_of htype hSucc
    refine ⟨hSucc', ?_⟩
    rw [hlevAll id₂, hlevAll id]
    exact hlvl
  · intro id low' depth' hIn'
    have hT : InTree t id low' none depth' :=
      InTree_of_update htypeI hIn'
    have h0 := hinv.i3_end id low' depth' hT
    by_cases h : id = lid
    · subst id
      rw [AbsTree.update_self, hrightI]
      exact h0
    · rw [AbsTree.update_other _ _ _ h]
      exact h0
  · intro id low' high' depth' hIn'
    have hT : InTree t id low' high' depth' :=
      InTree_of_update htypeI hIn'
    have h4 := hinv.i4_levels id low' high' depth' hT
    have hroot : (t.update lid img').root = t.root :=
      AbsTree.update_root _ _ _
    rw [hroot, hlevAll id, hlevAll t.root]
    exact h4

/-- A pending split sibling (Cluster A item 4, definition): the
two-way `splitLeaf` branch (`Tree.lean`, lines ~535–562) links the
sibling via `rightLink` and publishes both page images before the
separator is posted by re-descent (`postSeparator`).  At that
intermediate moment the sibling is *not* DFS-reachable (no parent
points at it yet), so full `TreeInv`'s `i3_link` — which demands the
right-link target be `InTree` — is not the right predicate. -/
structure SplitPending (t : AbsTree) where
  splitPage : PageId
  sibling : PageId
  splitKey : ByteArray
  oldHigh : ByteArray
  oldRight : PageId

/-- Weakened chain-level I3 for the mid-split window: every page but
the split page satisfies the full `i3_link` clause; the split page's
right link names the pending sibling, which sits at the same level
and carries the old high key and old right link; the two pages'
contents refine the old range (`splitLeafSeq_ranges` at chain level:
left keys below the split key, right keys at or above it).  The owed
item-4 proofs are: the link step (publish both images) preserves
`WeakI3`, and posting the separator restores full `TreeInv`. -/
def WeakI3 (t : AbsTree) (p : SplitPending t) : Prop :=
  (∀ id low high depth, InTree t id low high depth → id ≠ p.splitPage →
    ∀ id₂, TreePage.rightLink (t.imgOf id) = id₂ → id₂ ≠ 0 →
      InTree t id₂ (some (TreePage.highKey (t.imgOf id))) high depth ∧
      TreePage.level (t.imgOf id₂) = TreePage.level (t.imgOf id)) ∧
  TreePage.rightLink (t.imgOf p.splitPage) = p.sibling ∧
  TreePage.type (t.imgOf p.sibling) = PageType.leaf ∧
  TreePage.level (t.imgOf p.sibling) =
    TreePage.level (t.imgOf p.splitPage) ∧
  TreePage.highKey (t.imgOf p.sibling) = p.oldHigh ∧
  TreePage.rightLink (t.imgOf p.sibling) = p.oldRight ∧
  (∀ k ∈ leafKeys (t.imgOf p.splitPage), KeyLt k p.splitKey) ∧
  (∀ k ∈ leafKeys (t.imgOf p.sibling), KeyLe p.splitKey k)

end JomoDB.Proofs

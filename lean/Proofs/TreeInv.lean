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
* `i2_sep_range`: every separator key of a reachable internal
  page — the keys of its cells at slots ≥ 1, exactly the keys
  `InTree` uses as child low bounds — lies in the page's own
  routed range `[low, high)` (I2, separator form).  Added in
  Round 5 per Ryo's decision (2026-11-30): without it, a
  separator can sit outside its page's range whenever the
  neighbouring subtree is keyless, which is exactly the gap
  that falsified `treeInv_leafChain_chainInv` in Round 4
  (there, page `P` is routed `[none, [3])` yet stores the
  separator `[95]`).
* `i1_unique`: I1's tree-wide part — a key occurs in at most one
  reachable leaf.  (Within a leaf, uniqueness is the strict
  pairwise order of `LeafSorted`; across leaves this clause is
  the content.  Internal separator keys are *not* covered: a
  separator may duplicate a leaf key, by design.)
* `i3_link`: I3 — the right link of a reachable page names a page
  at the same level and the same depth whose routed low bound is
  exactly this page's stored high key; and a page with no routed
  high bound (rightmost on its level) has right link `0`.
  The target's own routed high bound is *not* constrained (it is
  existentially quantified): this is exactly what the checker
  verifies (successor low = source high key, plus chain = DFS
  order).  Round 3 originally stated the stronger form — the
  target derivable at the *source's* routed high bound — which
  Round 4 falsified by proof (it already fails for an ordinary
  two-leaf tree; see `treeInv_root_split_not_strong`, Round 4,
  since removed).  Redefined to this checker-faithful form in
  Round 5 per Ryo's decision (2026-11-30).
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

/-- The root is reachable, with no bounds, at depth 0 — the base
fact every `TreeInv` argument starts from. -/
theorem inTree_root (t : AbsTree) : InTree t t.root none none 0 :=
  InTree.root

end JomoDB.Proofs

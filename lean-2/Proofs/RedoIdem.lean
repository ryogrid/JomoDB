import Proofs.TreeInv
import Proofs.TreeCorrect
import Proofs.PageCodec

namespace JomoDB.Proofs

/-!
# Redo idempotence at page and tree level (Stage 2)

This module supplies the "at page and tree level" half of the Stage 2
item *redo idempotence: applying a committed record's after-image
twice equals applying it once (absolute images)*.  The content-level
half is already in `Proofs/RecoveryFacts.lean`
(`contentApplyImage_idem`, `applyCommitted_idem`,
`foldl_applyCommitted_dup`,
`committedStateFrom_append_dup_update`); those definitions are not
redefined here.  What is proved here is the corresponding statement
over the tree's own data structures:

* `modelInsert_idem` — the sorted-list model insertion is idempotent
  for a fixed `(k, v)` (`§ ModelInsert`);
* `findVal_insert_same` and
  `leafSeq_insert_same_value_findVal` — on a leaf page, re-inserting
  the same `(k, v)` preserves the page model's lookup of `k` when it
  already held `v` (`§ Page`); this is the strongest true form of the
  naive "second insert at the same slot is a no-op" claim (see the
  falsification below);
* `reinsert_same_pos_not_noop` — the naive claim *is false*: a plain
  second `insertLeafCell` at the same slot grows the cell count, so
  the leaf sequence cannot be unchanged.  The honest page-level
  redo step follows `Tree.put`'s overwrite path (erase at the slot,
  then insert at the same slot); `leafSeq_put_overwrite_same` proves
  that this is exactly a no-op on the cell sequence when the value is
  unchanged, hence on the model map;
* `absInsert_flatten_idem` — the abstract tree insert, applied twice
  with the same `(k, v)`, is idempotent *at the level of the chain's
  flattening* (the tree's finite-map content), under `ChainInv` only.
  Chain **shape**
  equality is FALSE unconditionally: a chain leaf at (or near) the
  split threshold is split again by the second insert; the
  executable counterexample is
  `absInsert_repeated_split_changes_shape` (`§ ChainShape`).  The
  flatten statement is thus the strongest true form, and it
  is exactly the content-level statement redo needs;
* `chainFold_flatten_dup` / `foldl_modelInsert_dup` — a redo *pass*
  that folds the same committed record twice into a chain (or into a
  sorted leaf sequence) has the same flattening as folding it once.
  These are the page/tree-level analogues of
  `RecoveryFacts.committedStateFrom_append_dup_update` and
  `RecoveryFacts.foldl_applyCommitted_dup`.

Scope/boundary record.  Everything here is pure (no IO): the
correspondence with `Recovery.applyImage`'s `Tree.put`/`Tree.erase`
calls is the same Stage 5/6 refinement obligation recorded in
`TODO-PROOF.md` (Cluster D).  Two genuine hypotheses recur:

* the no-compaction branch of `insertLeafCell`
  (`insertLeafCell_roundtrip`'s hypotheses), as everywhere in
  `PageCodec`/`TreeInv`;
* `TreePage.CellInv (eraseCell img pos)` for the overwrite-path
  composition.  The implementation's erase does preserve the layout
  invariant, but no such preservation lemma exists in the tree yet;
  it is carried explicitly rather than silently assumed.  (The erase
  and insert sequence identities it is used with are unconditional,
  see `leafSeq_eraseCell` / `leafSeq_insertLeafCell`.)
-/

-- ------------------------------------------------------------------
-- § ModelInsert: idempotence of the sorted-list model insertion
-- ------------------------------------------------------------------

section ModelInsert

variable {α β : Type} [DecidableEq α] [o : LinOrder α]

/-- **`modelInsert` is idempotent** for a fixed `(k, v)`, for an
arbitrary (not necessarily sorted) association list.  The first
application either inserts `(k, v)` in front of the first key that
is at least `k`, or replaces the first entry with key `k`; a second
application then meets the entry with key `k` at that very position
and replaces it with the same value, keeping the tail.  No
sortedness or key-uniqueness hypothesis is needed. -/
theorem modelInsert_idem (l : List (α × β)) (k : α) (v : β) :
    modelInsert (modelInsert l k v) k v = modelInsert l k v := by
  induction l with
  | nil =>
    show modelInsert [(k, v)] k v = [(k, v)]
    unfold modelInsert
    rw [ite_eq_right (o.ltB_not_true (o.lt_irrefl k)), ite_eq_left rfl]
  | cons e rest ih =>
    obtain ⟨k', v'⟩ := e
    by_cases h1 : o.ltB k k' = true
    · have hstep : modelInsert ((k', v') :: rest) k v =
          (k, v) :: (k', v') :: rest := by
        rw [modelInsert.eq_2, ite_eq_left h1]
      rw [hstep]
      unfold modelInsert
      rw [ite_eq_right (o.ltB_not_true (o.lt_irrefl k)), ite_eq_left rfl]
    · by_cases h2 : k = k'
      · have hstep : modelInsert ((k', v') :: rest) k v =
            (k, v) :: rest := by
          rw [modelInsert.eq_2, ite_eq_right h1, ite_eq_left h2]
        rw [hstep]
        unfold modelInsert
        rw [ite_eq_right (o.ltB_not_true (o.lt_irrefl k)), ite_eq_left rfl]
      · have hstep : modelInsert ((k', v') :: rest) k v =
            (k', v') :: modelInsert rest k v := by
          rw [modelInsert.eq_2, ite_eq_right h1, ite_eq_right h2]
        have hstep2 : modelInsert ((k', v') :: modelInsert rest k v) k v =
            (k', v') :: modelInsert (modelInsert rest k v) k v := by
          rw [modelInsert.eq_2, ite_eq_right h1, ite_eq_right h2]
        rw [hstep, hstep2, ih]

end ModelInsert

-- ------------------------------------------------------------------
-- § Page: findVal preservation under a same-value re-insert
-- ------------------------------------------------------------------

section PageFindVal

/-- List-level core: if the model already maps `k` to `v`, inserting
`(k, v)` at any position of the sequence still maps `k` to `v`.
Duplicates and non-sorted lists are allowed: the hypothesis pins the
*first* occurrence of `k` to `v`, and the inserted entry either comes
first (value `v`) or leaves that first occurrence in place. -/
theorem findVal_insert_same (l : List (ByteArray × ByteArray))
    (k v : ByteArray) (h : findVal l k = some v) (pos : Nat) :
    findVal (l.take pos ++ (k, v) :: l.drop pos) k = some v := by
  induction l generalizing pos with
  | nil =>
    simp only [List.take_nil, List.drop_nil, List.nil_append]
    show findVal [(k, v)] k = some v
    unfold findVal
    rw [ite_eq_left rfl]
  | cons e rest ih =>
    obtain ⟨k', v'⟩ := e
    cases pos with
    | zero =>
      show findVal ((k, v) :: (k', v') :: rest) k = some v
      unfold findVal
      rw [ite_eq_left rfl]
    | succ p =>
      rw [List.take_succ_cons, List.drop_succ_cons]
      show findVal ((k', v') :: (rest.take p ++ (k, v) :: rest.drop p)) k =
        some v
      unfold findVal
      by_cases hkk : k' = k
      · rw [ite_eq_left hkk]
        unfold findVal at h
        rw [ite_eq_left hkk] at h
        exact h
      · rw [ite_eq_right hkk]
        unfold findVal at h
        rw [ite_eq_right hkk] at h
        exact ih h p

/-- **Page-level redo preservation (after-image already present).**
If the leaf page's model already maps `key` to `value`, then a
successful `insertLeafCell` of `(key, value)` at *any* position
preserves the model's lookup of `key`.  This is the honest page-level
form of "applying the same absolute after-image is a no-op on the
model map": the *slot layout* is not unchanged (a second insertion
at the same slot adds a duplicate cell — see
`reinsert_same_pos_not_noop`), but the map is. -/
theorem leafSeq_insert_same_value_findVal
    (img : PageImage) (pos : Nat) (k v : ByteArray)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.leaf)
    (hpos : pos ≤ TreePage.cellCount img)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : k.size < 65536) (hv : v.size < 65536)
    (hfree : (leafContent k v).size + slotSize ≤ TreePage.freeSpace img)
    (hval : findVal (leafSeq img) k = some v)
    (img' : PageImage)
    (himg' : TreePage.insertLeafCell img pos k v = some img') :
    findVal (leafSeq img') k = some v := by
  obtain ⟨hseq, -⟩ :=
    leafSeq_insertLeafCell img pos k v hinv htype hpos hcount hk hv hfree
      img' himg'
  rw [hseq]
  exact findVal_insert_same (leafSeq img) k v hval pos

-- ------------------------------------------------------------------
-- § Page: the naive "second insert at the same slot is a no-op" is
--   FALSE (cell count strictly grows), and the true overwrite path
-- ------------------------------------------------------------------

/-- **Falsification of the naive page-level redo statement.**  If
`insertLeafCell img pos k v = some img₁` and the *same plain insert*
at the *same slot* succeeds again on `img₁` giving `img₂`, then
`leafSeq img₂ ≠ leafSeq img₁`: each successful no-compaction insert
increments the cell count, so the cell sequence strictly grows.  This
is a fully general counterexample schema (no instance is needed to
refute the universal claim); the implementation's redo path must
therefore be the `Tree.put` overwrite path, proved next. -/
theorem reinsert_same_pos_not_noop
    (img : PageImage) (pos : Nat) (k v : ByteArray)
    (img₁ img₂ : PageImage)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.leaf)
    (hpos : pos ≤ TreePage.cellCount img)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : k.size < 65536) (hv : v.size < 65536)
    (hfree : (leafContent k v).size + slotSize ≤ TreePage.freeSpace img)
    (himg₁ : TreePage.insertLeafCell img pos k v = some img₁)
    (hinv₁ : TreePage.CellInv img₁)
    (htype₁ : TreePage.type img₁ = PageType.leaf)
    (hpos₁ : pos ≤ TreePage.cellCount img₁)
    (hcount₁ : TreePage.cellCount img₁ + 1 < 65536)
    (hfree₁ : (leafContent k v).size + slotSize ≤ TreePage.freeSpace img₁)
    (himg₂ : TreePage.insertLeafCell img₁ pos k v = some img₂) :
    leafSeq img₂ ≠ leafSeq img₁ := by
  obtain ⟨-, hc₁⟩ :=
    leafSeq_insertLeafCell img pos k v hinv htype hpos hcount hk hv hfree
      img₁ himg₁
  obtain ⟨-, hc₂⟩ :=
    leafSeq_insertLeafCell img₁ pos k v hinv₁ htype₁ hpos₁ hcount₁ hk hv
      hfree₁ img₂ himg₂
  intro h
  have hlen := congrArg List.length h
  rw [leafSeq_length, leafSeq_length] at hlen
  omega

/-- The inserted pair at a valid slot reconstructs the sequence. -/
theorem take_drop_insert_getElem? {γ : Type} (l : List γ) (pos : Nat) (x : γ)
    (hpos : pos < l.length) (h : l[pos]? = some x) :
    l.take pos ++ x :: l.drop (pos + 1) = l := by
  have hget : l[pos]'hpos = x := by
    have h2 : l[pos]? = some (l[pos]'hpos) := List.getElem?_eq_getElem hpos
    rw [h] at h2
    exact (Option.some.inj h2).symm
  calc l.take pos ++ x :: l.drop (pos + 1)
      = l.take pos ++ l[pos]'hpos :: l.drop (pos + 1) := by rw [← hget]
    _ = l.take pos ++ l.drop pos := by
        rw [← List.drop_eq_getElem_cons hpos]
    _ = l := List.take_append_drop pos l

/-- Composition of erase-at-`pos` with insert-at-`pos` on the cell
sequence: taking/dropping the erased sequence recovers the original
prefix and suffix.  Pure list identity; no page invariant needed. -/
theorem take_drop_take_cons_drop {γ : Type} (l : List γ) (pos : Nat) (x : γ) :
    (l.take pos ++ l.drop (pos + 1)).take pos ++ x ::
      (l.take pos ++ l.drop (pos + 1)).drop pos =
    l.take pos ++ x :: l.drop (pos + 1) := by
  induction l generalizing pos with
  | nil => cases pos <;> simp
  | cons a rest ih =>
    cases pos with
    | zero => simp
    | succ p =>
      rw [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
        List.take_succ_cons, List.drop_succ_cons]
      rw [List.cons_append, ih p, ← List.cons_append]

/-- **The true page-level redo no-op (overwrite path).**  This is
exactly `Tree.put`'s found-key *in-place* branch
(`usedAfter ≤ pageSize`): erase the cell at `pos`, then insert
`(k, v)` at the same `pos`.  If the erased slot held `(k, v)`, the
resulting cell sequence is the original one — so the whole page image
is a redo no-op at the level of the owned data, even though its
bytes are repacked (`eraseCell` leaves a hole and the re-insert may
land at a different offset).  The found-key *split* branch is the
tree-level `absInsert_flatten_idem` statement, not this one.

`hinv₁` (`CellInv` of the erased page) is the only non-Stage-1
hypothesis; erase preserves the layout invariant in the code, but the
preservation lemma is not yet in the tree, so it is carried
explicitly. -/
theorem leafSeq_put_overwrite_same
    (img : PageImage) (pos : Nat) (k v : ByteArray) (img₁ : PageImage)
    (hinv : TreePage.CellInv img)
    (hpos : pos < TreePage.cellCount img)
    (hval : (leafSeq img)[pos]? = some (k, v))
    (hinv₁ : TreePage.CellInv (TreePage.eraseCell img pos))
    (htype₁ : TreePage.type (TreePage.eraseCell img pos) = PageType.leaf)
    (hcount₁ : TreePage.cellCount (TreePage.eraseCell img pos) + 1 < 65536)
    (hk : k.size < 65536) (hv : v.size < 65536)
    (hfree₁ : (leafContent k v).size + slotSize ≤
      TreePage.freeSpace (TreePage.eraseCell img pos))
    (himg₁ : TreePage.insertLeafCell (TreePage.eraseCell img pos) pos k v =
      some img₁) :
    leafSeq img₁ = leafSeq img := by
  have hcnt₁ : TreePage.cellCount (TreePage.eraseCell img pos) =
      TreePage.cellCount img - 1 := by
    rw [eraseCell_eq]
    exact cellCount_eraseFinal img pos hinv
  have hpos₁ : pos ≤ TreePage.cellCount (TreePage.eraseCell img pos) := by
    rw [hcnt₁]
    omega
  obtain ⟨hseq₂, -⟩ :=
    leafSeq_insertLeafCell (TreePage.eraseCell img pos) pos k v hinv₁ htype₁
      hpos₁ hcount₁ hk hv hfree₁ img₁ himg₁
  obtain ⟨hseq₁, -⟩ := leafSeq_eraseCell img pos hinv hpos
  have hlen : pos < (leafSeq img).length := by
    rw [leafSeq_length]
    exact hpos
  calc leafSeq img₁
      = (leafSeq (TreePage.eraseCell img pos)).take pos ++ (k, v) ::
          (leafSeq (TreePage.eraseCell img pos)).drop pos := hseq₂
    _ = ((leafSeq img).take pos ++ (leafSeq img).drop (pos + 1)).take pos
          ++ (k, v) ::
          ((leafSeq img).take pos ++ (leafSeq img).drop (pos + 1)).drop pos := by
        rw [hseq₁]
    _ = (leafSeq img).take pos ++ (k, v) :: (leafSeq img).drop (pos + 1) :=
        take_drop_take_cons_drop (leafSeq img) pos (k, v)
    _ = leafSeq img :=
        take_drop_insert_getElem? (leafSeq img) pos (k, v) hlen hval

/-- Model-map corollary of `leafSeq_put_overwrite_same`: the
`Tree.put` overwrite path with an unchanged value preserves every
key's lookup (in particular `k`'s). -/
theorem findVal_put_overwrite_same
    (img : PageImage) (pos : Nat) (k v : ByteArray) (img₁ : PageImage)
    (hinv : TreePage.CellInv img)
    (hpos : pos < TreePage.cellCount img)
    (hval : (leafSeq img)[pos]? = some (k, v))
    (hinv₁ : TreePage.CellInv (TreePage.eraseCell img pos))
    (htype₁ : TreePage.type (TreePage.eraseCell img pos) = PageType.leaf)
    (hcount₁ : TreePage.cellCount (TreePage.eraseCell img pos) + 1 < 65536)
    (hk : k.size < 65536) (hv : v.size < 65536)
    (hfree₁ : (leafContent k v).size + slotSize ≤
      TreePage.freeSpace (TreePage.eraseCell img pos))
    (himg₁ : TreePage.insertLeafCell (TreePage.eraseCell img pos) pos k v =
      some img₁) (k' : ByteArray) :
    findVal (leafSeq img₁) k' = findVal (leafSeq img) k' := by
  rw [leafSeq_put_overwrite_same img pos k v img₁ hinv hpos hval
    hinv₁ htype₁ hcount₁ hk hv hfree₁ himg₁]

end PageFindVal

-- ------------------------------------------------------------------
-- § Tree: idempotence of the abstract insert at content (flatten)
--   level, and the redo-pass fold
-- ------------------------------------------------------------------

section TreeRedo

variable {α β : Type} [DecidableEq α] [o : LinOrder α]

/-- `absInsert` never returns the empty chain: the replacement prefix
keeps the surrounding leaves, and the new material is a cons (a split
can produce an empty half, but it is still a cons cell in the chain).
This holds for the empty chain too — the first insert produces the
singleton chain `[[(k, v)]]`. -/
theorem absInsert_ne_nil (cap : Nat) (leaves : List (List (α × β)))
    (k : α) (v : β) :
    absInsert cap leaves k v ≠ [] := by
  intro h
  cases leaves with
  | nil => simp [absInsert] at h
  | cons leaf rest =>
    unfold absInsert at h
    dsimp only at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · simp at h

/-- **Tree-level redo idempotence (content form).**  Applying the
same absolute after-image `(k, v)` twice via the abstract chain
insert leaves the chain's flattening unchanged — i.e. the tree's
finite-map content is idempotent under redo.  This is the strongest
unconditional form: chain *shape* equality fails
(`absInsert_repeated_split_changes_shape`), because a second
identical insert can split a leaf that already sits at the split
threshold. -/
theorem absInsert_flatten_idem (cap : Nat) (leaves : List (List (α × β)))
    (k : α) (v : β) (hInv : ChainInv leaves) :
    (absInsert cap (absInsert cap leaves k v) k v).flatten =
      (absInsert cap leaves k v).flatten := by
  cases leaves with
  | nil =>
    have h0 : absInsert cap [] k v = [[(k, v)]] := rfl
    rw [h0, absInsert_flatten cap [[(k, v)]] k v (by simp)
      (by simp [ChainInv])]
    have hidem := modelInsert_idem ([] : List (α × β)) k v
    change modelInsert [(k, v)] k v = [(k, v)] at hidem
    exact hidem
  | cons leaf rest =>
    have hne : (leaf :: rest) ≠ [] := by simp
    have hInv' : ChainInv (absInsert cap (leaf :: rest) k v) :=
      absInsert_chainInv cap (leaf :: rest) k v hne hInv
    rw [absInsert_flatten cap (absInsert cap (leaf :: rest) k v) k v
        (absInsert_ne_nil cap (leaf :: rest) k v) hInv',
      absInsert_flatten cap (leaf :: rest) k v hne hInv, modelInsert_idem]

/-- The flatten characterization of `absInsert` for every chain,
including the empty one (where both sides are `[(k, v)]`). -/
theorem absInsert_flatten_all (cap : Nat) (leaves : List (List (α × β)))
    (k : α) (v : β) (hInv : ChainInv leaves) :
    (absInsert cap leaves k v).flatten = modelInsert leaves.flatten k v := by
  cases leaves with
  | nil => rfl
  | cons leaf rest =>
    exact absInsert_flatten cap (leaf :: rest) k v (by simp) hInv

/-- Chain-invariant preservation by `absInsert`, including the empty
chain (where the result is the singleton leaf `[(k, v)]`). -/
theorem absInsert_chainInv_all (cap : Nat) (leaves : List (List (α × β)))
    (k : α) (v : β) (hInv : ChainInv leaves) :
    ChainInv (absInsert cap leaves k v) := by
  cases leaves with
  | nil => exact absInsert_chainInv_nil cap k v
  | cons leaf rest =>
    exact absInsert_chainInv cap (leaf :: rest) k v (by simp) hInv

/-- A redo pass over a leaf chain: fold the abstract insert over a
list of records `(key, value)`. -/
def chainFold (cap : Nat) (leaves : List (List (α × β)))
    (recs : List (α × β)) : List (List (α × β)) :=
  recs.foldl (fun leaves e => absInsert cap leaves e.1 e.2) leaves

/-- The same pass at content level (sorted-list model insertion). -/
def contentFold (c : List (α × β)) (recs : List (α × β)) :
    List (α × β) :=
  recs.foldl (fun c e => modelInsert c e.1 e.2) c

/-- Flattening commutes with a redo pass: the tree's content after
folding the records equals the sorted-list fold starting from the
chain's flattening.  Induction on the record list, using
`absInsert_flatten_all` and the preservation of the chain invariant. -/
theorem chainFold_flatten (cap : Nat) :
    ∀ (leaves : List (List (α × β))) (_ : ChainInv leaves)
      (recs : List (α × β)),
      (chainFold cap leaves recs).flatten = contentFold leaves.flatten recs := by
  intro leaves hInv recs
  induction recs generalizing leaves with
  | nil => rfl
  | cons e rs ih =>
    obtain ⟨k, v⟩ := e
    show (rs.foldl (fun leaves e => absInsert cap leaves e.1 e.2)
            (absInsert cap leaves k v)).flatten
        = rs.foldl (fun c e => modelInsert c e.1 e.2)
            (modelInsert leaves.flatten k v)
    rw [← absInsert_flatten_all cap leaves k v hInv]
    exact ih (absInsert cap leaves k v) (absInsert_chainInv_all cap leaves k v hInv)

/-- Generic duplicate elimination: if a list step is idempotent at
one element, repeating that element in the fold input does not
change the result. -/
theorem foldl_dup_of_idem {σ τ : Type} (step : σ → τ → σ) (x : τ)
    (h : ∀ z, step (step z x) x = step z x) :
    ∀ (l₁ l₂ : List τ) (y : σ),
      (l₁ ++ x :: x :: l₂).foldl step y =
        (l₁ ++ x :: l₂).foldl step y := by
  intro l₁ l₂ y
  rw [List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons]
  rw [h]

/-- Duplicate elimination for the sorted-list model fold — the
page/leaf-sequence analogue of
`RecoveryFacts.foldl_applyCommitted_dup`. -/
theorem foldl_modelInsert_dup (l₁ l₂ : List (α × β)) (k : α) (v : β)
    (y : List (α × β)) :
    (l₁ ++ (k, v) :: (k, v) :: l₂).foldl
        (fun c e => modelInsert c e.1 e.2) y =
      (l₁ ++ (k, v) :: l₂).foldl (fun c e => modelInsert c e.1 e.2) y := by
  refine foldl_dup_of_idem (fun c e => modelInsert c e.1 e.2) (k, v) ?_ l₁ l₂ y
  intro z
  exact modelInsert_idem z k v

/-- **Redo-pass corollary (tree content).**  Folding the same
committed record twice into a leaf chain has the same flattening as
folding it once — the tree-level analogue of
`RecoveryFacts.committedStateFrom_append_dup_update`.  Both chains
are flattened; their *shapes* may differ (the duplicated record can
cause an extra split), which is why the statement is at flatten
level. -/
theorem chainFold_flatten_dup (cap : Nat) (leaves : List (List (α × β)))
    (hInv : ChainInv leaves)
    (l₁ l₂ : List (α × β)) (k : α) (v : β) :
    (chainFold cap leaves (l₁ ++ (k, v) :: (k, v) :: l₂)).flatten =
      (chainFold cap leaves (l₁ ++ (k, v) :: l₂)).flatten := by
  rw [chainFold_flatten cap leaves hInv (l₁ ++ (k, v) :: (k, v) :: l₂),
    chainFold_flatten cap leaves hInv (l₁ ++ (k, v) :: l₂)]
  exact foldl_modelInsert_dup l₁ l₂ k v leaves.flatten

end TreeRedo

-- ------------------------------------------------------------------
-- § ChainShape: chain-shape idempotence is FALSE
--
-- A concrete executable counterexample: with `cap = 0`, the first
-- insert into `[[(0, 0)]]` splits into two one-cell leaves; the
-- second identical insert finds the second leaf, whose length (1) is
-- again `> cap`, and splits it at position `1 / 2 = 0`, producing
-- the three-leaf chain `[[(0,0)], [], [(1,1)]]`.  The flattening is
-- unchanged (the empty middle leaf contributes nothing), which is
-- exactly why the content-level statement is the correct one.
-- ------------------------------------------------------------------

/-- The standard order on `Nat` as an explicit `LinOrder` (used only
-- to instantiate the abstract chain operations at a concrete type for
-- the counterexample; not registered globally). -/
@[instance_reducible]
def natLinOrder : LinOrder Nat where
  lt := (· < ·)
  le := (· ≤ ·)
  ltB := fun a b => decide (a < b)
  leB := fun a b => decide (a ≤ b)
  ltB_iff := fun {_ _} => decide_eq_true_iff
  leB_iff := fun {_ _} => decide_eq_true_iff
  le_refl := fun a => Nat.le_refl a
  le_trans := fun h1 h2 => Nat.le_trans h1 h2
  le_antisymm := fun h1 h2 => Nat.le_antisymm h1 h2
  le_total := fun a b => Nat.le_total a b
  lt_iff := fun {_ _} => Nat.lt_iff_le_and_not_ge

section ChainShape

attribute [local instance] natLinOrder

/-- **Falsification of tree-level chain-shape idempotence.**  The
second identical abstract insert splits again, so the chain shape
changes (`[[(0,0)],[(1,1)]]` becomes `[[(0,0)],[],[(1,1)]]`). -/
theorem absInsert_repeated_split_changes_shape :
    absInsert 0 (absInsert 0 [[(0, 0)]] 1 1) 1 1 ≠
      absInsert 0 [[(0, 0)]] 1 1 := by
  decide

/-- The same counterexample at flatten level: the content is
unchanged, illustrating `absInsert_flatten_idem`. -/
theorem absInsert_repeated_split_flatten_eq :
    (absInsert 0 (absInsert 0 [[(0, 0)]] 1 1) 1 1).flatten =
      (absInsert 0 [[(0, 0)]] 1 1).flatten := by
  decide

end ChainShape

end JomoDB.Proofs

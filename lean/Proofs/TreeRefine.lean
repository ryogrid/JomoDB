import JomoDB
import Proofs.TreeInv
import Proofs.TreeCorrect
import Proofs.KeyOrder
import Proofs.TreeCorrectScan
import Proofs.TreePreserve
import Init.Internal.Order.While

namespace JomoDB.Proofs

/-!
# Cluster D — IO-level refinement (Stage 6, Stage 2 item 11 / item 6(c))

This module closes out Cluster D of `TODO-PROOF.md` ("Cluster D —
IO-level refinement": `leafLowerBound_eq`, `locateLoop_spec`,
`absTree_of_pool`, `tree_ops_model`).  It is the first module of
the development that is *about* the refinement boundary itself:
what connects the proved abstract development (`AbsTree`,
`TreeInv`, the chain/page model of `Proofs/TreeCorrect.lean`) to
the IO operations of `JomoDB/Tree.lean` running over the buffer
pool of `JomoDB/BufferPool.lean`.

## Final state of Cluster D, per sub-item (honest map)

1.  `leafLowerBound_eq` — **PROVED** (`leafLowerBound_eq` below,
    with corollaries `leafLowerBound_eq_of_mem` and
    `leafLowerBound_not_mem`).  `Tree.leafLowerBound`
    (`JomoDB/Tree.lean:144`) is a pure `while` loop over a page
    image, so no refinement relation is needed for it: the loop
    is characterised by the structural recursion `lbSearch`
    (`lbLoop_eq`), the recursion's lower-bound specification is
    proved by induction (`lbSearch_spec`), and the two are
    composed.  The Round 4 deferral reason for this item — that
    its content "only becomes a theorem when composed with the
    descent" — was too strong: the page-level statement is a
    theorem about the implementation function itself, and it is
    exactly the neighbour hypothesis the page-level insert/erase
    preservation theorems of `Proofs/TreeInv.lean` assume about
    the position `Tree.put`/`Tree.erase` pass them
    (`JomoDB/Tree.lean:818`, `JomoDB/Tree.lean:870`).  What the
    proof does *not* do is show that the page the descent hands
    to `leafLowerBound` is the right page; that is sub-item 3.

2.  `absTree_of_pool` — **DEFINED + STATED** (`PoolSnapshot`,
    `absTree_of_pool`, `PoolFrameCoherent`, `PoolQuiescent`,
    `QuiescentPoolInv` below; two adequacy lemmas proved:
    `absTree_of_pool_root`, `absTree_of_pool_imgOf_resident`).
    The blocker recorded in Round 4 was that no pool-state
    abstraction existed; it is supplied here.  It cannot be a
    plain function `BufferPool → AbsTree`: a `BufferPool`
    (`JomoDB/BufferPool.lean:71`) stores its bookkeeping in an
    `IO.Ref PoolState` (`JomoDB/BufferPool.lean:64`) and each
    frame's image behind an `IO.Ref` inside `BufferFrame`
    (`JomoDB/BufferPool.lean:52`), readable only in `IO` and
    only meaningfully under the frame's latch
    (`PageGuard.bytes`, `JomoDB/BufferPool.lean:247`).  The
    abstraction is therefore taken over a *snapshot record*
    (`PoolSnapshot`): the `PoolState` value, the per-frame
    images, a per-frame latched flag (the one piece of pool
    state that lives in `BufferFrame.latch`, not in
    `PoolState`), and the root id (which lives in `DbInner`,
    not in the pool at all: `DbInner.rootPageId`,
    `JomoDB/Db.lean:139`, exposed to the tree as
    `Tree.Env.rootPageId` via `DbInner.treeEnv`,
    `JomoDB/Db.lean:226`).  `absTree_of_pool` maps a resident
    page id (present in `pageTable`) to its frame's snapshot
    image and a non-resident id to `zeroPage` — non-resident
    ids are unreachable in any `InTree` derivation over a
    coherent snapshot, so the default is irrelevant, exactly
    the licence `AbsTree`'s own header records
    (`Proofs/TreeInv.lean`, § AbsTree).  `QuiescentPoolInv` is
    the quiescent invariant as a proposition: no frame pinned,
    loading, evicting or latched; page-table/frame coherence;
    and `TreeInv (absTree_of_pool s)`.  This is the proposition
    form of what `Test/TreeChecker.run`
    (`Test/TreeChecker.lean:136`) checks executably: the
    checker's DFS (`Test/TreeChecker.lean:65`) tests precisely
    the clauses `TreeInv` packages (page-local sortedness,
    routed ranges, high keys, uniform leaf depth), and its
    chain walk tests the `i3_link`/`i3_end` content; the
    checker itself fetches copies through the pool
    (`Test/TreeChecker.lean:30`) and "may only run when no
    operation is in flight", which is `PoolQuiescent`.
    **Not proved, and not claimed:** that `TreeInv` of the
    abstraction is *preserved* by the IO operations, and that
    every reachable quiescent pool state *satisfies* it.  The
    remaining lemmas, named precisely:
    (a) *Snapshot adequacy* — an IO lemma that reading a real
        pool's refs at a quiescent moment yields a
        `PoolSnapshot` whose `absTree_of_pool` agrees with the
        checker's fetched copies.  Blocked on the same missing
        IO execution relation as sub-item 3: there is no
        semantics in this development for "the values these
        `IO.Ref`s hold at a moment", only for pure functions.
    (b) *Frame identity across fetch/release* — that a page's
        snapshot image is stable while its frame is neither
        evicted nor written: `BufferPool.fetch`
        (`JomoDB/BufferPool.lean:428`) may remap a frame to a
        different page (`getFrame`,
        `JomoDB/BufferPool.lean:348`, victim claim F1 in
        `lookupLocked`, `JomoDB/BufferPool.lean:311`), so the
        statement needs the pin discipline (a pinned frame is
        never a victim: `pickVictim` skips `pinCount > 0`)
        lifted into the missing execution relation.
    (c) *Latch discipline* — that snapshot images are read
        only under the corresponding frame latch is a
        property of interleaved executions of `Std.BaseSharedMutex`
        operations; the development's only handle on it is the
        platform assumption recorded in Stage 3/6
        (`PlatformMutexAtomicity` in the model development):
        mutex operations are atomic steps.  No per-frame
        latch-state machine exists yet to state (c) against.

3.  `locateLoop_spec` — **GAP, named; statement supplied**
    (`LocateLoopSpec` below).  `Tree.locateLoop`
    (`JomoDB/Tree.lean:411`) is a `partial def` over `IO` with
    latch coupling.  A machine-checked specification of it
    needs an execution/refinement relation for `Tree` IO
    operations — a relation between runs of the IO descent
    (fetch, latch, release, recurse) and steps of an abstract
    walk over `AbsTree` — and **no such relation exists in
    this development**: every proved module reasons about
    pure functions, abstract state machines over pure states
    (Stage 3/4/5), or page images as values.  `partial def`
    additionally gives no equation lemmas for the loop, so
    even a single-step unfolding is unavailable without first
    giving the descent a total, fuelled pure counterpart and
    proving the two agree on terminating runs — itself a
    statement in the missing relation.  `LocateLoopSpec`
    below is the precise statement the theorem would take
    against sub-item 2's definitions: the returned guard's
    page is `InTree` at the requested stop level, its routed
    range contains the key, and the move-right stop condition
    holds of it (its stored high key is empty or above the
    key).  What *is* proved, at the abstract level, is the
    walk this statement abstracts: `moveRight_sound`,
    `moveRight_unique`, `moveRight_first`
    (`Proofs/TreeCorrect.lean`, § MoveRight, over
    `compareLinOrder` since Cluster B) and the leaf-chain
    form `locateLeaf_spec` / `locateLeaf_before`
    (`Proofs/TreeCorrect.lean`, § ChainOps).
    Code-level correspondence audit (locateLoop vs the
    abstract walk, step by step):
    * Entry: `Tree.locate` (`JomoDB/Tree.lean:448`) reads the
      root id once via `env.rootPageId` and calls
      `locateLoop … root none .read` — the abstract walk
      starts at `AbsTree.root` / `InTree.root`.
    * Fetch + coupling: `locateLoop` fetches `pageId` in
      `mode` *before* releasing `parent`
      (`JomoDB/Tree.lean:415-423`) — the abstract step
      "advance to the next node" is taken while the current
      node is still pinned/latched, which is what makes the
      snapshot of the two touched pages simultaneously valid;
      the abstract walk needs no such hypothesis because it
      reads one immutable `AbsTree`.
    * Level guard: a page below `stopLevel` is `Corrupt`
      (`JomoDB/Tree.lean:425-427`) — the abstract counterpart
      is `TreeInv.i4_levels` (levels decrease by exactly one
      per DFS edge), under which this branch is unreachable.
    * Move-right: if `hasKey` and the stored high key is
      non-empty and `compareBytes key high ≥ 0`, recurse on
      `TreePage.rightLink img` with the current page as held
      parent and the *same* mode (`JomoDB/Tree.lean:428-434`)
      — exactly `moveRight`'s step (advance while
      `¬ target < high`) and `ChainOk`'s contiguity clause;
      `LocateLoopSpec`'s final clause is the negation of
      this step's condition.
    * Stop / upgrade: at `level = stopLevel`, return the
      guard if the mode already is `leafMode`; otherwise
      release and re-fetch the same page in `leafMode`,
      looping to re-check the high key
      (`JomoDB/Tree.lean:435-443`) — no abstract counterpart
      exists or is needed: the abstract walk has no latch
      modes.  This is a second, independent reason the spec
      needs an execution relation, not just a function
      equation: the returned *guard's mode* is part of the
      contract callers use.
    * Descent: otherwise recurse on
      `childForKey img key hasKey` (`JomoDB/Tree.lean:444-446`)
      — the child `InTree.child` selects, with `childForKey`'s
      binary search over separators the internal analogue of
      sub-item 1 (its own lower-bound loop,
      `JomoDB/Tree.lean:159-171`; a `childForKey` spec is the
      same kind of pure proof as `leafLowerBound_eq` and is
      *not* part of Cluster D's four items — it is recorded
      here as the one further pure gap the descent audit
      exposes, dischargeable by the `lbSearch` method).

4.  `tree_ops_model` — **DEFINED + STATED; composition GAP,
    named** (`TreeGetModel`, `TreePutModel`, `TreeEraseModel`,
    `TreeScanModel` below).  These are the four statement
    shapes: the IO operations' observable effect on the
    quiescent abstraction equals, respectively, `findVal`,
    `modelInsert`, `modelErase`, `absScan` applied to
    `t.leafChain.flatten`.  The dependency chain is exactly
    1 → 3 → 4 with 2 as the state language: `Tree.get`
    (`JomoDB/Tree.lean:467`) is `locate` + the in-page test at
    `leafLowerBound` (sub-item 1 discharges the in-page half;
    the descent half is sub-item 3); `Tree.put`
    (`JomoDB/Tree.lean:799`) and `Tree.erase`
    (`JomoDB/Tree.lean:860`) additionally mutate through
    `PageGuard.setBytes` and the split machinery, so their
    model statements need a *frame-update* form of sub-item 2
    (a write under a write latch updates exactly
    `absTree_of_pool`'s image at that page — the snapshot
    adequacy lemma (a)/(b) of sub-item 2, in write form);
    `Tree.scanRange` (`JomoDB/Tree.lean:960`, via
    `scanRangeVisit`/`scanLoop`,
    `JomoDB/Tree.lean:941`/`889`) needs the descent statement
    plus a right-link chain traversal statement of the same
    missing kind.  What *is* already proved at the abstract
    level, and is the entire content these statements would
    refine: `pageFind_iff` and the model insert/erase facts
    (`Proofs/TreeCorrect.lean`, § PageModel);
    `absInsert_flatten` / `absErase_flatten`
    (`Proofs/TreeCorrect.lean`, § ChainOps);
    `absScan_eq` / `absScan_leafwise` / `absScan_sorted` and
    the Cluster E window forms (`Proofs/TreeCorrectScan.lean`);
    and the preservation half, `treeInv_absInsert_noSplit`,
    `treeInv_absErase`, `treeInv_split_post`,
    `treeInv_root_split` (`Proofs/TreePreserve.lean`,
    `Proofs/TreeSplitPost.lean`).  The precise residual is
    therefore a single named object: **an IO execution /
    refinement relation for `Tree` operations over
    `PoolSnapshot`s, with frame-identity and latch-discipline
    lemmas** — the same object sub-items 2(a)-(c) and 3 are
    blocked on.  No part of sub-item 4 is blocked on anything
    else.

No `sorry`, no new axioms, no `native_decide` in this module;
the proved theorems depend only on the standard axioms the
rest of the development uses.
-/

-- ------------------------------------------------------------------
-- Order facts for `KeyLt` / `KeyLe` (from Cluster B's
-- `compareBytes` characterisation in `Proofs/KeyOrder.lean`)
-- ------------------------------------------------------------------

theorem keyLt_irrefl (a : ByteArray) : ¬ KeyLt a a := by
  unfold KeyLt; rw [compareBytes_self]; decide

theorem keyLt_trans_refine {a b c : ByteArray} (h1 : KeyLt a b)
    (h2 : KeyLt b c) : KeyLt a c := by
  unfold KeyLt at *
  have hle : compareBytes a c ≤ 0 :=
    compareBytes_le_trans (a := a) (b := b) (c := c) (by omega)
      (by omega)
  by_cases h0 : compareBytes a c = 0
  · have hac : a = c := compareBytes_eq_zero_iff.mp h0
    rw [← hac] at h2
    have hn := compareBytes_neg a b
    omega
  · omega

theorem keyLe_trans {a b c : ByteArray} (h1 : KeyLe a b)
    (h2 : KeyLe b c) : KeyLe a c :=
  compareBytes_le_trans h1 h2

theorem keyLe_lt_trans_refine {a b c : ByteArray} (h1 : KeyLe a b)
    (h2 : KeyLt b c) : KeyLt a c := by
  unfold KeyLe KeyLt at *
  have hle : compareBytes a c ≤ 0 :=
    compareBytes_le_trans (a := a) (b := b) (c := c) h1
      (by omega)
  by_cases h0 : compareBytes a c = 0
  · have hac : a = c := compareBytes_eq_zero_iff.mp h0
    rw [← hac] at h2
    have hn := compareBytes_neg a b
    omega
  · omega

theorem keyLe_of_keyLt {a b : ByteArray} (h : KeyLt a b) :
    KeyLe a b := by unfold KeyLe KeyLt at *; omega

theorem keyLe_of_not_keyLt {a b : ByteArray} (h : ¬ KeyLt b a) :
    KeyLe a b := by
  unfold KeyLe KeyLt at *
  have hn := compareBytes_neg a b
  omega

/-- The key at slot `i` of a leaf page, as `leafKeys` sees it. -/
theorem leafKeys_getElem (img : ByteArray) (i : Nat)
    (hi : i < TreePage.cellCount img) :
    (leafKeys img)[i]'(by rw [leafKeys_length]; exact hi) =
      (TreePage.leafCell img i).key := by
  simp only [leafKeys, leafSeq, List.getElem_map, List.getElem_range]

/-- Sortedness of a leaf page in index form. -/
theorem leafSorted_getElem {img : ByteArray} (h : LeafSorted img)
    {i j : Nat} (hij : i < j) (hj : j < TreePage.cellCount img) :
    KeyLt (TreePage.leafCell img i).key
      (TreePage.leafCell img j).key := by
  have h2 := (List.pairwise_iff_getElem.mp h) i j
    (by rw [leafKeys_length]; omega) (by rw [leafKeys_length]; exact hj) hij
  rwa [leafKeys_getElem img i (by omega), leafKeys_getElem img j hj] at h2

-- ------------------------------------------------------------------
-- Sub-item 1: `leafLowerBound_eq` — PROVED
-- ------------------------------------------------------------------

/-- Structural recursion mirroring `Tree.leafLowerBound`'s
binary-search loop (`JomoDB/Tree.lean:144-155`): state `(lo, hi)`,
fuel `hi - lo` at entry.  At each step `mid = lo + (hi - lo) / 2`;
if the cell key at `mid` is below the target, search `[mid+1, hi)`,
else search `[lo, mid)`. -/
def lbSearch (img : ByteArray) (key : ByteArray) :
    Nat → Nat → Nat → Nat × Nat
  | 0, lo, hi => (lo, hi)
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := lo + (hi - lo) / 2
      if compareBytes (TreePage.leafCell img mid).key key < 0 then
        lbSearch img key fuel (mid + 1) hi
      else
        lbSearch img key fuel lo mid
    else (lo, hi)

/-- The implementation's `while` loop (a `Lean.Loop.forIn` over
the `(lo, hi)` state, as in `Proofs/PageCodec.lean`'s loop
characterisations) is `lbSearch` at any fuel `≥ hi - lo`. -/
theorem lbLoop_eq (img : ByteArray) (key : ByteArray) :
    ∀ (fuel lo hi : Nat), hi - lo ≤ fuel →
    (Lean.Loop.forIn ({} : Lean.Loop) (lo, hi)
        (fun (_ : Unit) (__s : Nat × Nat) =>
          if __s.1 < __s.2 then
            if compareBytes
                (TreePage.leafCell img
                  (__s.1 + (__s.2 - __s.1) / 2)).key key < 0 then
              pure (ForInStep.yield
                (__s.1 + (__s.2 - __s.1) / 2 + 1, __s.2))
            else
              pure (ForInStep.yield
                (__s.1, __s.1 + (__s.2 - __s.1) / 2))
          else pure (ForInStep.done (__s.1, __s.2))) :
        Id (Nat × Nat))
      = lbSearch img key fuel lo hi := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi h
    have hle : ¬ lo < hi := by omega
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp only [hle, ↓reduceIte]
    rfl
  | succ fuel ih =>
    intro lo hi h
    rw [Lean.Loop.forIn_eq_of_monadTail]
    by_cases hlt : lo < hi
    · by_cases hc : compareBytes
          (TreePage.leafCell img (lo + (hi - lo) / 2)).key key < 0
      · have e : lbSearch img key (fuel + 1) lo hi =
            lbSearch img key fuel (lo + (hi - lo) / 2 + 1) hi := by
          simp only [lbSearch, hlt, ↓reduceIte, hc]
        rw [e]
        simp only [hlt, ↓reduceIte, hc]
        exact ih _ _ (by omega)
      · have e : lbSearch img key (fuel + 1) lo hi =
            lbSearch img key fuel lo (lo + (hi - lo) / 2) := by
          simp only [lbSearch, hlt, ↓reduceIte, hc]
        rw [e]
        simp only [hlt, ↓reduceIte, hc]
        exact ih _ _ (by omega)
    · simp only [hlt, ↓reduceIte]
      have e : lbSearch img key (fuel + 1) lo hi = (lo, hi) := by
        simp only [lbSearch, hlt, ↓reduceIte]
      rw [e]
      rfl

/-- The loop in `Tree.leafLowerBound` is `lbSearch` started at
`(0, cellCount img)`. -/
theorem leafLowerBound_eq_lbSearch (img : ByteArray)
    (key : ByteArray) :
    Tree.leafLowerBound img key =
      (lbSearch img key (TreePage.cellCount img) 0
        (TreePage.cellCount img)).1 := by
  unfold Tree.leafLowerBound
  show (Lean.Loop.forIn ({} : Lean.Loop)
      (0, TreePage.cellCount img)
      (fun (_ : Unit) (__s : Nat × Nat) =>
        if __s.1 < __s.2 then
          if compareBytes
              (TreePage.leafCell img
                (__s.1 + (__s.2 - __s.1) / 2)).key key < 0 then
            pure (ForInStep.yield
              (__s.1 + (__s.2 - __s.1) / 2 + 1, __s.2))
          else
            pure (ForInStep.yield
              (__s.1, __s.1 + (__s.2 - __s.1) / 2))
        else pure (ForInStep.done (__s.1, __s.2))) :
      Id (Nat × Nat)).1 =
    (lbSearch img key (TreePage.cellCount img) 0
      (TreePage.cellCount img)).1
  rw [lbLoop_eq img key (TreePage.cellCount img) 0
    (TreePage.cellCount img) (by omega)]

/-- Specification of `lbSearch`: under index-form sortedness and
the loop invariants (everything before `lo` is below the key;
everything from `hi` on is at or above it), the returned lower
bound `r` splits the page exactly at the key: everything before
`r` is `KeyLt` the key, everything at or after `r` is not. -/
theorem lbSearch_spec (img : ByteArray) (key : ByteArray)
    (hsorted : ∀ i j, i < j → j < TreePage.cellCount img →
      KeyLt (TreePage.leafCell img i).key
        (TreePage.leafCell img j).key) :
    ∀ (fuel lo hi : Nat), lo ≤ hi → hi ≤ TreePage.cellCount img →
    (∀ i, i < lo → KeyLt (TreePage.leafCell img i).key key) →
    (∀ i, hi ≤ i → i < TreePage.cellCount img →
      KeyLe key (TreePage.leafCell img i).key) →
    hi - lo ≤ fuel →
    let r := (lbSearch img key fuel lo hi).1
    r ≤ TreePage.cellCount img ∧
    (∀ i, i < r → KeyLt (TreePage.leafCell img i).key key) ∧
    (∀ i, r ≤ i → i < TreePage.cellCount img →
      KeyLe key (TreePage.leafCell img i).key) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlohi hhi hb ha hf
    have hEq : lo = hi := by omega
    show lo ≤ TreePage.cellCount img ∧
      (∀ i, i < lo → KeyLt (TreePage.leafCell img i).key key) ∧
      (∀ i, lo ≤ i → i < TreePage.cellCount img →
        KeyLe key (TreePage.leafCell img i).key)
    refine ⟨by omega, hb, fun i hi1 hi2 => ha i (by omega) hi2⟩
  | succ fuel ih =>
    intro lo hi hlohi hhi hb ha hf
    by_cases hlt : lo < hi
    · by_cases hc : compareBytes
          (TreePage.leafCell img (lo + (hi - lo) / 2)).key key < 0
      · -- Cell at the midpoint is below the key: search right.
        have e : lbSearch img key (fuel + 1) lo hi =
            lbSearch img key fuel (lo + (hi - lo) / 2 + 1) hi := by
          simp only [lbSearch, hlt, ↓reduceIte, hc]
        rw [e]
        refine ih (lo + (hi - lo) / 2 + 1) hi (by omega) hhi ?_ ha
          (by omega)
        intro i hi1
        by_cases him : i < lo + (hi - lo) / 2
        · exact keyLt_trans_refine
            (hsorted i (lo + (hi - lo) / 2) him (by omega)) hc
        · have him2 : i = lo + (hi - lo) / 2 := by omega
          rw [him2]; exact hc
      · -- Cell at the midpoint is at or above the key: go left.
        have e : lbSearch img key (fuel + 1) lo hi =
            lbSearch img key fuel lo (lo + (hi - lo) / 2) := by
          simp only [lbSearch, hlt, ↓reduceIte, hc]
        rw [e]
        refine ih lo (lo + (hi - lo) / 2) (by omega) (by omega) hb
          ?_ (by omega)
        intro i hi1 hi2
        by_cases him : i = lo + (hi - lo) / 2
        · rw [him]
          exact keyLe_of_not_keyLt (by
            unfold KeyLt; omega)
        · have him2 : lo + (hi - lo) / 2 < i := by omega
          exact keyLe_trans
            (keyLe_of_not_keyLt (by unfold KeyLt; omega))
            (keyLe_of_keyLt
              (hsorted (lo + (hi - lo) / 2) i him2 hi2))
    · have hEq : lo = hi := by omega
      have e : lbSearch img key (fuel + 1) lo hi = (lo, hi) := by
        simp only [lbSearch, hlt, ↓reduceIte]
      rw [e]
      exact ⟨by omega, hb, fun i hi1 hi2 => ha i (by omega) hi2⟩

/-- **`leafLowerBound_eq` (Cluster D, sub-item 1) — PROVED.**
For a leaf page satisfying `LeafSorted` — the leaf half of
`PageLocalInv`, the sortedness invariant the development uses
(`Proofs/TreeInv.lean`) — `Tree.leafLowerBound img key` is the
lower bound of `key` in `leafSeq img`: it is at most the cell
count, every entry before it is `KeyLt` the key, and every
entry at or after it satisfies `KeyLe key entry` (i.e. is not
`KeyLt` the key, by Cluster B's order facts).  The entries are
stated through `TreePage.leafCell`, which is `leafSeq`'s
definition pointwise (`leafKeys_getElem`). -/
theorem leafLowerBound_eq (img : ByteArray) (key : ByteArray)
    (hsorted : LeafSorted img) :
    let r := Tree.leafLowerBound img key
    r ≤ TreePage.cellCount img ∧
    (∀ i, i < r → KeyLt (TreePage.leafCell img i).key key) ∧
    (∀ i, r ≤ i → i < TreePage.cellCount img →
      KeyLe key (TreePage.leafCell img i).key) := by
  rw [leafLowerBound_eq_lbSearch]
  exact lbSearch_spec img key
    (fun i j hij hj => leafSorted_getElem hsorted hij hj)
    (TreePage.cellCount img) 0 (TreePage.cellCount img)
    (by omega) (by omega) (fun i hi => by omega)
    (fun i hi1 hi2 => by omega) (by omega)

/- Corollary: if `key` occurs in the leaf, `leafLowerBound`
lands exactly on its (unique, by sortedness) slot — the fact
`Tree.get`'s equality test at the returned position
(`JomoDB/Tree.lean:476-481`) relies on. -/
set_option maxHeartbeats 1000000 in
theorem leafLowerBound_eq_of_mem (img : ByteArray)
    (key : ByteArray) (hsorted : LeafSorted img)
    {j : Nat} (hj : j < TreePage.cellCount img)
    (hjk : (TreePage.leafCell img j).key = key) :
    Tree.leafLowerBound img key = j ∧
      (TreePage.leafCell img (Tree.leafLowerBound img key)).key
        = key := by
  obtain ⟨hrle, hb, ha⟩ := leafLowerBound_eq img key hsorted
  have hrj : Tree.leafLowerBound img key ≤ j := by
    by_cases h : j < Tree.leafLowerBound img key
    · exfalso
      have hlt := hb j h
      rw [hjk] at hlt
      exact keyLt_irrefl key hlt
    · omega
  have hjr : j ≤ Tree.leafLowerBound img key := by
    by_cases h : Tree.leafLowerBound img key < j
    · have h1 := ha (Tree.leafLowerBound img key) (by omega)
        (by omega)
      have h2 : KeyLt
          (TreePage.leafCell img (Tree.leafLowerBound img key)).key
          key := by
        have h2' := leafSorted_getElem hsorted h hj
        rwa [hjk] at h2'
      exact (keyLt_irrefl key (keyLe_lt_trans_refine (a := key) h1 h2)).elim
    · omega
  have hrjeq : Tree.leafLowerBound img key = j := by omega
  refine ⟨hrjeq, ?_⟩
  rw [hrjeq]
  exact hjk

/-- Corollary: if `key` does not occur in the leaf, the slot
`leafLowerBound` returns is either past the end or holds a
different key — `Tree.get`'s not-found branch is correct. -/
theorem leafLowerBound_not_mem (img : ByteArray)
    (key : ByteArray) (hsorted : LeafSorted img)
    (hmem : key ∉ leafKeys img) :
    let r := Tree.leafLowerBound img key
    r = TreePage.cellCount img ∨
      (TreePage.leafCell img r).key ≠ key := by
  by_cases h : Tree.leafLowerBound img key =
      TreePage.cellCount img
  · exact Or.inl h
  · refine Or.inr ?_
    intro hEq
    apply hmem
    obtain ⟨hrle, -, -⟩ := leafLowerBound_eq img key hsorted
    have hrlt : Tree.leafLowerBound img key <
        TreePage.cellCount img := by omega
    have : (leafKeys img)[Tree.leafLowerBound img key]'
        (by rw [leafKeys_length]; exact hrlt) =
        (TreePage.leafCell img (Tree.leafLowerBound img key)).key :=
      leafKeys_getElem img _ hrlt
    rw [hEq] at this
    rw [← this]
    exact List.getElem_mem _

-- ------------------------------------------------------------------
-- Sub-item 2: `absTree_of_pool` — DEFINED + STATED
-- (see the module header for the unproved residuals (a)–(c))
-- ------------------------------------------------------------------

/-- A quiescent-moment snapshot of a buffer pool, in the
implementation's own types where they are pure values:
`poolState` is `BufferPool`'s mutex state as a value
(`JomoDB/BufferPool.lean:64`); `frameImage` is the image each
frame's `IO.Ref` holds at the snapshot moment (the value
`PageGuard.bytes` would return under the frame's latch,
`JomoDB/BufferPool.lean:247`); `frameLatched` records whether
each frame's `Std.BaseSharedMutex` (which lives in
`BufferFrame`, `JomoDB/BufferPool.lean:52`, not in `PoolState`)
is held; `root` is the root page id, which lives in `DbInner`
(`DbInner.rootPageId`, `JomoDB/Db.lean:139`).  A snapshot is
an abstraction *record*, not a function of a live `BufferPool`:
extracting one from a running pool is an IO action, and
relating the two is residual (a) in the module header. -/
structure PoolSnapshot where
  poolState : PoolState
  frameImage : Nat → PageImage
  frameLatched : Nat → Bool
  root : PageId

/-- The pool abstraction: resident page ids (those the page
table names) map to their frame's snapshot image; non-resident
ids map to `zeroPage`, which is irrelevant — over a coherent
snapshot every `InTree`-reachable id is resident, and
`AbsTree`'s contract only constrains reachable ids. -/
def absTree_of_pool (s : PoolSnapshot) : AbsTree where
  imgOf := fun id =>
    match s.poolState.pageTable.get? id with
    | some frame => s.frameImage frame
    | none => zeroPage
  root := s.root

theorem absTree_of_pool_root (s : PoolSnapshot) :
    (absTree_of_pool s).root = s.root := rfl

/-- Adequacy, resident case: the abstraction of a resident
page is exactly its frame's snapshot image. -/
theorem absTree_of_pool_imgOf_resident (s : PoolSnapshot)
    (id : PageId) (frame : Nat)
    (h : s.poolState.pageTable.get? id = some frame) :
    (absTree_of_pool s).imgOf id = s.frameImage frame := by
  simp only [absTree_of_pool, h]

/-- Adequacy, non-resident case: the (irrelevant) default. -/
theorem absTree_of_pool_imgOf_nonresident (s : PoolSnapshot)
    (id : PageId)
    (h : s.poolState.pageTable.get? id = none) :
    (absTree_of_pool s).imgOf id = zeroPage := by
  simp only [absTree_of_pool, h]

/-- Frame identity / page-table coherence of a snapshot: the
page table and the frame metas agree, in both directions, and
every resident frame is in range.  This is the pure content
of fetch's claim discipline (finding F1 in `lookupLocked`,
`JomoDB/BufferPool.lean:311`: a page is claimed in the table
before its frame is loaded, and a frame names exactly the
page it was claimed for).  Whether every *reachable* pool
state satisfies it is residual (b) in the module header. -/
def PoolFrameCoherent (s : PoolSnapshot) : Prop :=
  (∀ id frame, s.poolState.pageTable.get? id = some frame →
    frame < s.poolState.metas.size ∧
    (s.poolState.metas[frame]!).pageId = some id) ∧
  (∀ frame id, frame < s.poolState.metas.size →
    (s.poolState.metas[frame]!).pageId = some id →
    s.poolState.pageTable.get? id = some frame)

/-- Quiescence of a snapshot: no frame is pinned, loading,
evicting, or latched.  This is the precondition under which
`Test/TreeChecker.run` may run ("it may only run when no
operation is in flight", `Test/TreeChecker.lean:1-11`) and
under which `absTree_of_pool` is a meaningful abstraction at
all: a pinned or latched frame's image may be mutating, and a
loading/evicting frame's image does not yet / no longer
belong to the page its meta names. -/
def PoolQuiescent (s : PoolSnapshot) : Prop :=
  ∀ frame, frame < s.poolState.metas.size →
    (s.poolState.metas[frame]!).pinCount = 0 ∧
    (s.poolState.metas[frame]!).loading = false ∧
    (s.poolState.metas[frame]!).evicting = false ∧
    s.frameLatched frame = false

/-- **The quiescent invariant, as a proposition**: a quiescent,
coherent snapshot whose abstraction satisfies `TreeInv`.
This is the statement form of what `Test/TreeChecker.run`
checks executably — its DFS clauses are `TreeInv`'s clauses
and its chain walk is `i3_link`/`i3_end` — and it is the
invariant sub-items 3 and 4 would have to show the IO
operations preserve.  This module *states* it; preservation
is not proved and is not claimed (header, residuals
(a)–(c)). -/
def QuiescentPoolInv (s : PoolSnapshot) : Prop :=
  PoolQuiescent s ∧ PoolFrameCoherent s ∧
    TreeInv (absTree_of_pool s)

-- ------------------------------------------------------------------
-- Sub-item 3: `locateLoop_spec` — GAP (named in the header);
-- the precise statement shape, as a proposition
-- ------------------------------------------------------------------

/-- The statement `locateLoop_spec` would take, against
sub-item 2's abstraction: `leafId` — the page whose guard
`Tree.locateLoop` returns, for a key descent (`hasKey = true`)
stopping at `stopLevel` — is reachable in `t` at exactly that
level, its routed range contains `key`, and the move-right
step no longer applies to it (its stored high key is empty,
i.e. it is the rightmost page of its level, or lies above
`key`).  The third clause is the negation of the move-right
condition at `JomoDB/Tree.lean:428-434`; the first two are
the abstract walk's conclusion (`moveRight_sound` /
`locateLeaf_spec`, `Proofs/TreeCorrect.lean`).  No theorem
of this shape is proved in this module: the missing object
is an execution/refinement relation for the IO descent
(header, sub-item 3). -/
def LocateLoopSpec (t : AbsTree) (key : ByteArray)
    (stopLevel : UInt16) (leafId : PageId) : Prop :=
  ∃ low high depth, InTree t leafId low high depth ∧
    TreePage.level (t.imgOf leafId) = stopLevel ∧
    InRange key low high ∧
    ((TreePage.highKey (t.imgOf leafId)).isEmpty ∨
      KeyLt key (TreePage.highKey (t.imgOf leafId)))

-- ------------------------------------------------------------------
-- Sub-item 4: `tree_ops_model` — DEFINED + STATED;
-- the composition is the GAP named in the header
-- ------------------------------------------------------------------

/-- `tree_ops_model`, get clause: the value `Tree.get`
returns for `key` in a tree whose quiescent abstraction is
`t` is the finite-map model of the tree's content,
`t.leafChain.flatten` (the flattening is the tree's content
in DFS order: `treeInv_leafChain_def`,
`Proofs/TreePreserve.lean`). -/
def TreeGetModel (t : AbsTree) (key : ByteArray)
    (result : Option ByteArray) : Prop :=
  result = findVal t.leafChain.flatten key

/-- `tree_ops_model`, put clause: after `Tree.put key value`,
the content of the quiescent abstraction is the model's
insert of `(key, value)` into the content before (at the
concrete `compareLinOrder` of Cluster B). -/
def TreePutModel (before after : AbsTree) (key value : ByteArray) :
    Prop :=
  after.leafChain.flatten =
    @modelInsert ByteArray ByteArray _ compareLinOrder
      before.leafChain.flatten key value

/-- `tree_ops_model`, erase clause: after `Tree.erase key`,
the content of the quiescent abstraction is the model's
erase of `key` from the content before. -/
def TreeEraseModel (before after : AbsTree) (key : ByteArray) :
    Prop :=
  after.leafChain.flatten =
    @modelErase ByteArray ByteArray _
      before.leafChain.flatten key

/-- `tree_ops_model`, scan clause: the entries
`Tree.scanRange lo hi` returns are the abstract scan of the
tree's leaf chain (Cluster E's `absScan`, at the concrete
order). -/
def TreeScanModel (t : AbsTree) (lo hi : ByteArray)
    (result : List (ByteArray × ByteArray)) : Prop :=
  result = @absScan ByteArray ByteArray compareLinOrder
    t.leafChain lo hi

end JomoDB.Proofs

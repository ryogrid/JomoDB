import Proofs.TreeInv

namespace JomoDB.Proofs

/-!
# B-link correctness against a finite-map model (Stage 2, item 6)

Three layers, in decreasing order of abstraction:

1.  **The move-right lemma** (§ MoveRight): over an abstract
    right-link chain at one level — a list of nodes with low/high
    bounds satisfying the I2/I3 chain conditions — following right
    links while `target ≥ highKey` terminates at the unique node
    whose range contains the target, and every node skipped on
    the way does not contain it (so a from-the-left scan selects
    the same node).  This is the core B-link search fact, and it
    is stated at exactly the strength the implementation
    maintains: it is a fact about *one level's chain at one
    instant*, it needs no parent separator (which is why searches
    stay correct while a split's separator is still unposted, and
    during the root-split window of I7), and it says nothing
    about what happens if the chain mutates *during* the walk —
    the implementation's latch coupling is what freezes the two
    pages a step touches, and that is a Stage 3/6 concern, not
    claimed here.

2.  **Page-level model correctness** (§ PageModel): a single leaf
    page, viewed through its cell sequence `leafSeq`, behaves
    exactly like the finite-map model `findVal` (an association
    list lookup) — search agrees with the model, and the Stage 1
    cell operations update the model the way `insert`/`erase`
    should.  Uniqueness of keys in the sequence is a hypothesis:
    it is I1's content, supplied at page level by `LeafSorted`
    plus the (separately owed) irreflexivity of `compareBytes`.

3.  **Abstract chain operations** (§ ChainOps): the leaf chain of
    a whole tree, abstracted as a list of sorted leaves whose
    concatenation is strictly sorted (this single condition *is*
    I1 + the leaf form of I2/I3 at the leaf level: leaves are
    sorted, ranges are disjoint and in order).  Abstract
    insert/delete mirror `Tree.lean`'s structure — locate the
    leaf by the move-right discipline on leaf high bounds, modify
    the leaf, split an overfull leaf into two chain neighbours —
    and are proved to act on the chain's concatenation exactly as
    the sorted-list model operations act, hence to preserve the
    invariant.  Delete never merges: an emptied leaf stays in the
    chain (I6).

## Boundary record (what this round does NOT prove)

* The IO-level operations of `JomoDB/Tree.lean` itself — `get`,
  `put`, `erase`, `scanRange` over the buffer pool — are not
  proved correct here.  The gap is precisely: (i) `Tree.locate`'s
  descent loop (a `partial def` over `IO` with latch coupling)
  would have to be related to the abstract `moveRight` /
  `locateLeaf` walks; (ii) `Tree.leafLowerBound`'s binary search
  would have to be shown to return the sorted position the
  page-level preservation theorems assume as neighbour
  hypotheses; (iii) `Tree.buildLeafImage` /
  `buildInternalImage`'s insertion loops would have to be
  composed from the single-insert facts of `Proofs/TreeInv.lean`
  (including the compact-first branch of `insertCell`, still open
  from Stage 1); (iv) the buffer-pool / latch refinement that
  turns "quiescent abstract state" into "state under concurrent
  operations" is Stage 5/6 work.  Items (i)–(iii) are pure but
  loop-heavy; nothing in this module silently assumes them.
* `compareBytes` is not yet known to this development to be a
  linear order: no reflexivity / transitivity / totality lemmas
  for it are proved anywhere in `Proofs/` yet.  That is why the
  move-right and chain results are proved over a generic
  `LinearOrder` key type, and the page-level results are stated
  with `KeyLt` but need no order axioms beyond the neighbour
  hypotheses.  Instantiating § MoveRight / § ChainOps at
  `ByteArray` awaits a `compareBytes` order characterization
  (its loop is a lexicographic scan; the characterization is a
  Stage 2 debt, recorded here, not hidden).
* Separator posting and root installation are represented in
  § ChainOps only by their leaf-chain shadow (a split adds a
  chain neighbour).  The internal-page invariants under posting
  are the `SepSorted` preservation theorem of
  `Proofs/TreeInv.lean`; assembling them into a whole-tree
  preservation proof over `AbsTree`/`TreeInv` is not done this
  round — `TreeInv` is delivered as precise predicates plus
  page-level and chain-level preservation, and the assembly is
  owed to the Stage 5/6 refinement.
-/

-- ------------------------------------------------------------------
-- An explicit decidable linear order
--
-- Lean core v4.36 refactored its order typeclasses (there is no
-- `LinearOrder` class to bind, and the new `Std.IsLinearOrder`
-- hierarchy carries different lemma names).  The abstract
-- results below therefore take the order as an explicit
-- structure: two relations with their Bool reflections and the
-- linear-order axioms as fields.  Nothing is assumed beyond
-- what the fields state.  Instantiating this at `ByteArray` is
-- exactly the `compareBytes` linear-order characterization
-- recorded as owed in the boundary record above.
-- ------------------------------------------------------------------

/-- A decidable linear order on `α`, packaged explicitly (a
class, so it can be bound as a named instance and the order
facts below can be used through it). -/
class LinOrder (α : Type) where
  lt : α → α → Prop
  le : α → α → Prop
  ltB : α → α → Bool
  leB : α → α → Bool
  ltB_iff : ∀ {a b}, ltB a b = true ↔ lt a b
  leB_iff : ∀ {a b}, leB a b = true ↔ le a b
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff : ∀ {a b}, lt a b ↔ (le a b ∧ ¬ le b a)

section OrderFacts

variable {α : Type}

theorem LinOrder.le_of_lt (o : LinOrder α) {a b : α}
    (h : o.lt a b) : o.le a b := (o.lt_iff.mp h).1

theorem LinOrder.not_le_of_lt (o : LinOrder α) {a b : α}
    (h : o.lt a b) : ¬ o.le b a := (o.lt_iff.mp h).2

theorem LinOrder.lt_of_le_of_lt (o : LinOrder α) {a b c : α}
    (h1 : o.le a b) (h2 : o.lt b c) : o.lt a c :=
  o.lt_iff.mpr ⟨o.le_trans h1 (o.le_of_lt h2),
    fun hc => (o.lt_iff.mp h2).2 (o.le_trans hc h1)⟩

theorem LinOrder.lt_of_lt_of_le (o : LinOrder α) {a b c : α}
    (h1 : o.lt a b) (h2 : o.le b c) : o.lt a c :=
  o.lt_iff.mpr ⟨o.le_trans (o.le_of_lt h1) h2,
    fun hc => (o.lt_iff.mp h1).2 (o.le_trans h2 hc)⟩

theorem LinOrder.lt_trans (o : LinOrder α) {a b c : α}
    (h1 : o.lt a b) (h2 : o.lt b c) : o.lt a c :=
  o.lt_of_le_of_lt (o.le_of_lt h1) h2

theorem LinOrder.le_of_not_lt (o : LinOrder α) {a b : α}
    (h : ¬ o.lt a b) : o.le b a := by
  cases o.le_total a b with
  | inl hab =>
    by_cases hba : o.le b a
    · exact hba
    · exact absurd (o.lt_iff.mpr ⟨hab, hba⟩) h
  | inr hba => exact hba

theorem LinOrder.lt_or_ge (o : LinOrder α) (a b : α) :
    o.lt a b ∨ o.le b a := by
  by_cases h : o.lt a b
  · exact Or.inl h
  · exact Or.inr (o.le_of_not_lt h)

theorem LinOrder.lt_irrefl (o : LinOrder α) (a : α) :
    ¬ o.lt a a := fun h => (o.lt_iff.mp h).2 (o.le_refl a)

theorem LinOrder.le_of_eq (o : LinOrder α) {a b : α}
    (h : a = b) : o.le a b := h ▸ o.le_refl a

theorem LinOrder.lt_of_le_of_ne (o : LinOrder α) {a b : α}
    (h1 : o.le a b) (h2 : a ≠ b) : o.lt a b := by
  by_cases hba : o.le b a
  · exact absurd (o.le_antisymm h1 hba) h2
  · exact o.lt_iff.mpr ⟨h1, hba⟩

theorem LinOrder.ltB_true (o : LinOrder α) {a b : α}
    (h : o.lt a b) : o.ltB a b = true := o.ltB_iff.mpr h

theorem LinOrder.ltB_not_true (o : LinOrder α) {a b : α}
    (h : ¬ o.lt a b) : ¬ (o.ltB a b = true) :=
  fun hb => h (o.ltB_iff.mp hb)

end OrderFacts

-- ------------------------------------------------------------------
-- § MoveRight: the B-link move-right lemma over an abstract chain
-- ------------------------------------------------------------------

section MoveRight

variable {α : Type} [o : LinOrder α]

local infix:50 " <ₒ " => LinOrder.lt
local infix:50 " ≤ₒ " => LinOrder.le

/-- One node of an abstract right-link chain: its low bound and
its high key (`none` = +infinity, the rightmost node).  The chain
is the list of nodes in key order — I3's chain, at one level. -/
structure ChainNode (α : Type) where
  low : α
  high : Option α
  deriving DecidableEq, Repr, Inhabited

/-- The node's range contains `t`: `low ≤ t < high`, with a
missing high bound read as +infinity (I2's reading). -/
def ChainNode.Contains (n : ChainNode α) (t : α) : Prop :=
  o.le n.low t ∧ ∀ h, n.high = some h → o.lt t h

/-- The move-right walk of `Tree.locate`'s inner step, abstracted:
at each node, move right while `target ≥ highKey`; stop at the
first node whose high key exceeds the target, or at the
rightmost node.  Returns the index of the selected node.
Structural recursion on the chain — termination is definitional,
which is the abstract content of "the chain is finite and the
walk terminates". -/
def moveRight : List (ChainNode α) → α → Nat
  | [], _ => 0
  | n :: rest, t =>
    match n.high with
    | none => 0
    | some h => if o.ltB t h then 0 else 1 + moveRight rest t

/-- The I2/I3 chain conditions, inductively: consecutive nodes
are contiguous (`high` of each = `low` of its successor — I3's
"high key equals the low bound of the rightLink target"), and
the last node's high key is absent (it is the rightmost node). -/
inductive ChainOk : List (ChainNode α) → Prop where
  | nil : ChainOk []
  | single (n : ChainNode α) (h : n.high = none) : ChainOk [n]
  | cons {n m : ChainNode α} {rest : List (ChainNode α)}
      (h : n.high = some m.low) (hc : ChainOk (m :: rest)) :
      ChainOk (n :: m :: rest)

/-- Each node's low bound is below its own high key (the node
covers a nonempty range) — the per-node content of I2. -/
def ChainValid (chain : List (ChainNode α)) : Prop :=
  ∀ n ∈ chain, ∀ h, n.high = some h → n.low <ₒ h

theorem chainOk_of_cons {n : ChainNode α} {rest : List (ChainNode α)}
    (h : ChainOk (n :: rest)) : ChainOk rest := by
  cases rest with
  | nil => exact ChainOk.nil
  | cons m rest =>
    cases h with
    | cons _ hc => exact hc

theorem chainOk_head_high {n m : ChainNode α} {rest : List (ChainNode α)}
    (h : ChainOk (n :: m :: rest)) : n.high = some m.low := by
  cases h with
  | cons hh _ => exact hh

theorem chainOk_single_high {n : ChainNode α} (h : ChainOk [n]) :
    n.high = none := by
  cases h with
  | single _ hh => exact hh

theorem chainValid_cons {n : ChainNode α} {rest : List (ChainNode α)}
    (h : ChainValid (n :: rest)) : ChainValid rest :=
  fun x hx => h x (List.mem_cons_of_mem n hx)

/-- In a contiguous chain, the high bound of a node is at or
below the low bound of every later node.  (Proof: the immediate
successor's low *is* the high bound; further successors are
reached by stepping through nonempty ranges.) -/
theorem chain_high_le_low_of_mem :
    ∀ (chain : List (ChainNode α)), ChainOk chain → ChainValid chain →
      ∀ (n : ChainNode α) (rest : List (ChainNode α)),
        chain = n :: rest → ∀ x ∈ rest, ∀ h, n.high = some h →
        h ≤ₒ x.low := by
  intro chain
  induction chain with
  | nil =>
    intro hok hvalid n rest hchain
    cases hchain
  | cons a chain ih =>
    intro hok hvalid n rest hchain x hx h hh
    cases hchain
    cases chain with
    | nil => cases hx
    | cons m chain =>
      have hcont : a.high = some m.low := chainOk_head_high hok
      have hok' : ChainOk (m :: chain) := chainOk_of_cons hok
      have hvalid' : ChainValid (m :: chain) := chainValid_cons hvalid
      cases List.mem_cons.mp hx with
      | inl hxm =>
        rw [← hxm, hh] at hcont
        exact o.le_of_eq (Option.some.inj hcont)
      | inr hxr =>
        have hstep : ∀ h', m.high = some h' → h' ≤ₒ x.low :=
          ih hok' hvalid' m chain rfl x hxr
        cases hm : m.high with
        | none =>
          -- m is the last node: rest beyond it is empty.
          cases chain with
          | nil => cases hxr
          | cons m' chain' =>
            have := chainOk_head_high hok'
            rw [hm] at this
            cases this
        | some h' =>
          have h1 : m.low <ₒ h' := hvalid m (by simp) h' hm
          have h2 : h' ≤ₒ x.low := hstep h' hm
          rw [hh] at hcont
          have h3 : h = m.low := Option.some.inj hcont
          rw [h3]
          exact o.le_trans (o.le_of_lt h1) h2

/-- **Move-right soundness.**  If the chain satisfies the I2/I3
chain conditions and the target is at or above the first node's
low bound, the walk stops at a node whose range contains the
target. -/
theorem moveRight_sound :
    ∀ (chain : List (ChainNode α)), ChainOk chain → ChainValid chain →
      ∀ (t : α) (n₀ : ChainNode α) (rest : List (ChainNode α)),
        chain = n₀ :: rest → n₀.low ≤ₒ t →
        ∃ (n : ChainNode α) (tl : List (ChainNode α)),
          chain.drop (moveRight chain t) = n :: tl ∧
          n.Contains t := by
  intro chain
  induction chain with
  | nil =>
    intro hok hvalid t n₀ rest hchain
    cases hchain
  | cons a chain ih =>
    intro hok hvalid t n₀ rest hchain hlow
    cases hchain
    show ∃ n tl, (a :: chain).drop (moveRight (a :: chain) t) =
      n :: tl ∧ n.Contains t
    cases ha : a.high with
    | none =>
      refine ⟨a, chain, ?_, hlow, fun h hh => by rw [ha] at hh; cases hh⟩
      show (a :: chain).drop (moveRight (a :: chain) t) = a :: chain
      have : moveRight (a :: chain) t = 0 := by
        unfold moveRight
        rw [ha]
      rw [this, List.drop_zero]
    | some h =>
      by_cases ht : t <ₒ h
      · refine ⟨a, chain, ?_, hlow, fun h' hh => by
          rw [ha] at hh; exact Option.some.inj hh ▸ ht⟩
        have hm : moveRight (a :: chain) t = 0 := by
          unfold moveRight
          rw [ha]
          exact if_pos (o.ltB_true ht)
        rw [hm, List.drop_zero]
      · -- Move right: the successor exists (a is not last, since
        -- its high key is present) and its low bound is h ≤ t.
        cases chain with
        | nil =>
          have := chainOk_single_high hok
          rw [ha] at this
          cases this
        | cons m chain' =>
          have hcont : a.high = some m.low := chainOk_head_high hok
          rw [ha] at hcont
          have hmlow : h = m.low := Option.some.inj hcont
          have hok' : ChainOk (m :: chain') := chainOk_of_cons hok
          have hvalid' : ChainValid (m :: chain') := chainValid_cons hvalid
          obtain ⟨n, tl, hdrop, hcontains⟩ :=
            ih hok' hvalid' t m chain' rfl
              (hmlow ▸ o.le_of_not_lt ht)
          refine ⟨n, tl, ?_, hcontains⟩
          have hm : moveRight (a :: m :: chain') t =
              moveRight (m :: chain') t + 1 := by
            have hm1 : moveRight (a :: m :: chain') t =
                1 + moveRight (m :: chain') t := by
              unfold moveRight
              rw [ha]
              exact if_neg (o.ltB_not_true ht)
            rw [hm1, Nat.add_comm]
          rw [hm]
          show (m :: chain').drop (moveRight (m :: chain') t) = n :: tl
          exact hdrop

/-- **Move-right uniqueness.**  Any node of the chain whose range
contains the target is the node the walk selects — so a
from-the-left scan for the first containing node and the
move-right walk agree.  Together with `moveRight_sound` this is
the B-link search lemma: the walk terminates at the *unique*
page whose range contains the target. -/
theorem moveRight_unique :
    ∀ (chain : List (ChainNode α)), ChainOk chain → ChainValid chain →
      ∀ (t : α) (x : ChainNode α), x ∈ chain → x.Contains t →
      ∀ (n₀ : ChainNode α) (rest : List (ChainNode α)),
        chain = n₀ :: rest → n₀.low ≤ₒ t →
        ∃ tl, chain.drop (moveRight chain t) = x :: tl := by
  intro chain
  induction chain with
  | nil =>
    intro hok hvalid t x hx hxcontains n₀ rest hchain
    cases hchain
  | cons a chain ih =>
    intro hok hvalid t x hx hxcontains n₀ rest hchain hlow
    cases hchain
    cases List.mem_cons.mp hx with
    | inl hxa =>
      rw [← hxa]
      refine ⟨chain, ?_⟩
      have hm : moveRight (x :: chain) t = 0 := by
        unfold moveRight
        cases ha : x.high with
        | none => rfl
        | some h =>
          exact if_pos (o.ltB_true (hxcontains.2 h ha))
      rw [hm, List.drop_zero]
    | inr hxr =>
      -- The walk must step past a: if t < a.high, then every
      -- later node's low bound is ≥ a.high, contradicting
      -- x.Contains t (x.low ≤ t).
      cases ha : a.high with
      | none =>
        cases chain with
        | nil => cases hxr
        | cons m chain' =>
          have := chainOk_head_high hok
          rw [ha] at this
          cases this
      | some h =>
        have hnot : ¬ t <ₒ h := by
          intro ht
          have hle : h ≤ₒ x.low :=
            chain_high_le_low_of_mem (a :: chain) hok hvalid a chain
              rfl x hxr h ha
          exact (o.lt_iff.mp ht).2 (o.le_trans hle hxcontains.1)
        cases chain with
        | nil => cases hxr
        | cons m chain' =>
          have hcont : a.high = some m.low := chainOk_head_high hok
          rw [ha] at hcont
          have hmlow : h = m.low := Option.some.inj hcont
          have hok' : ChainOk (m :: chain') := chainOk_of_cons hok
          have hvalid' : ChainValid (m :: chain') := chainValid_cons hvalid
          obtain ⟨tl, hdrop⟩ :=
            ih hok' hvalid' t x hxr hxcontains m chain' rfl
              (hmlow ▸ o.le_of_not_lt hnot)
          refine ⟨tl, ?_⟩
          have hm : moveRight (a :: m :: chain') t =
              moveRight (m :: chain') t + 1 := by
            have hm1 : moveRight (a :: m :: chain') t =
                1 + moveRight (m :: chain') t := by
              unfold moveRight
              rw [ha]
              exact if_neg (o.ltB_not_true hnot)
            rw [hm1, Nat.add_comm]
          rw [hm]
          show (m :: chain').drop (moveRight (m :: chain') t) = x :: tl
          exact hdrop

/-- **Move-right firstness.**  Every node the walk skips fails to
contain the target — the walk stops at the *first* containing
node in chain order, which is the node a from-the-left scan
selects. -/
theorem moveRight_first :
    ∀ (chain : List (ChainNode α)), ChainOk chain → ChainValid chain →
      ∀ (t : α) (n₀ : ChainNode α) (rest : List (ChainNode α)),
        chain = n₀ :: rest → n₀.low ≤ₒ t →
        ∀ y ∈ chain.take (moveRight chain t), ¬ y.Contains t := by
  intro chain
  induction chain with
  | nil =>
    intro hok hvalid t n₀ rest hchain
    cases hchain
  | cons a chain ih =>
    intro hok hvalid t n₀ rest hchain hlow y hy hycontains
    cases hchain
    cases ha : a.high with
    | none =>
      have hm : moveRight (a :: chain) t = 0 := by
        unfold moveRight; rw [ha]
      rw [hm, List.take_zero] at hy
      cases hy
    | some h =>
      by_cases ht : t <ₒ h
      · have hm : moveRight (a :: chain) t = 0 := by
          unfold moveRight
          rw [ha]
          exact if_pos (o.ltB_true ht)
        rw [hm, List.take_zero] at hy
        cases hy
      · cases chain with
        | nil =>
          have := chainOk_single_high hok
          rw [ha] at this; cases this
        | cons m chain' =>
          have hcont : a.high = some m.low := chainOk_head_high hok
          rw [ha] at hcont
          have hmlow : h = m.low := Option.some.inj hcont
          have hm : moveRight (a :: m :: chain') t =
              moveRight (m :: chain') t + 1 := by
            have hm1 : moveRight (a :: m :: chain') t =
                1 + moveRight (m :: chain') t := by
              unfold moveRight
              rw [ha]
              exact if_neg (o.ltB_not_true ht)
            rw [hm1, Nat.add_comm]
          rw [hm] at hy
          have hy' : y ∈ a :: (m :: chain').take
              (moveRight (m :: chain') t) := hy
          cases List.mem_cons.mp hy' with
          | inl hya =>
            subst hya
            exact absurd (hycontains.2 h ha) ht
          | inr hyr =>
            have hok' : ChainOk (m :: chain') := chainOk_of_cons hok
            have hvalid' : ChainValid (m :: chain') :=
              chainValid_cons hvalid
            exact ih hok' hvalid' t m chain' rfl
              (hmlow ▸ o.le_of_not_lt ht) y hyr hycontains

end MoveRight

-- ------------------------------------------------------------------
-- § SplitRanges: key-range postconditions of a split, at the
-- sequence level (the halves `Tree.splitLeaf` / `splitInternal`
-- build, via `buildLeafImage` / `buildInternalImage`, from the
-- merged sorted sequence)
-- ------------------------------------------------------------------

section SplitRanges

variable {α β : Type} [o : LinOrder α]

local infix:50 " <ₒ " => LinOrder.lt
local infix:50 " ≤ₒ " => LinOrder.le

/-- Every key in the left part of a split of a sorted sequence is
below every key in the right part.  Pure list fact; the induction
is on the sequence, using only the head condition of `Pairwise`. -/
theorem take_lt_drop_of_pairwise :
    ∀ (l : List (α × β)) (pos : Nat),
      l.Pairwise (fun a b => a.1 <ₒ b.1) →
      ∀ x ∈ l.take pos, ∀ y ∈ l.drop pos, x.1 <ₒ y.1 := by
  intro l
  induction l with
  | nil =>
    intro pos h x hx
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

/-- **Leaf split postconditions** (sequence level).  Splitting the
merged sorted sequence `l` at `pos` (the position
`Tree.chooseLeafSplit` selects, `1 ≤ pos < l.length` in the
two-way case) into left = `take pos`, right = `drop pos`, with
split key = first key of the right half:

* both halves are sorted (I1 preserved in each new page);
* left ++ right is the merged sequence (no cell lost or gained);
* every left key is `< splitKey` and every right key is
  `≥ splitKey` — i.e. with the implementation's assignments
  (`left.highKey := splitKey`, `right.highKey := old highKey`,
  `left.rightLink := right page`, `right.rightLink := old right
  link`) the two pages' ranges are `[low, splitKey)` and
  `[splitKey, oldHigh)`, a contiguous refinement of the old
  page's range (I2/I3 for the two halves), *provided* the merged
  sequence itself lay in `[low, oldHigh)`, which the last clause
  uses. -/
theorem splitLeafSeq_ranges (l : List (α × β)) (pos : Nat)
    (hsorted : l.Pairwise (fun a b => a.1 <ₒ b.1))
    (hpos : pos < l.length) :
    (l.take pos).Pairwise (fun a b => a.1 <ₒ b.1) ∧
    (l.drop pos).Pairwise (fun a b => a.1 <ₒ b.1) ∧
    l.take pos ++ l.drop pos = l ∧
    (∀ x ∈ l.take pos, ∀ y ∈ l.drop pos, x.1 <ₒ y.1) ∧
    (∀ y ∈ l.drop pos, (l[pos]'hpos).1 ≤ₒ y.1) ∧
    (∀ x ∈ l.take pos, x.1 <ₒ (l[pos]'hpos).1) := by
  refine ⟨pairwise_take pos hsorted, pairwise_drop pos hsorted,
    List.take_append_drop pos l,
    fun x hx y hy => take_lt_drop_of_pairwise l pos hsorted x hx y hy,
    ?_, ?_⟩
  · intro y hy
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
      | inl hye => rw [hye]; exact o.le_refl _
      | inr hyr =>
        have hmem : e ∈ l.take (pos + 1) := by
          rw [← h4, List.take_succ_eq_append_getElem hpos]
          exact List.mem_append_right _ List.mem_cons_self
        have hytail : y ∈ l.drop (pos + 1) := by
          have h2 : l.drop (pos + 1) = (l.drop pos).tail :=
            (List.tail_drop).symm
          rw [h2, hdrop]
          exact hyr
        exact o.le_of_lt (take_lt_drop_of_pairwise l (pos + 1)
          hsorted e hmem y hytail)
  · intro x hx
    have hmem : l[pos]'hpos ∈ l.drop pos := by
      rw [List.drop_eq_getElem_cons hpos]
      exact List.mem_cons_self
    exact take_lt_drop_of_pairwise l pos hsorted x hx _ hmem

/-- **Internal split postconditions** (sequence level).  Splitting
the merged separator sequence at `mid` — the separator at `mid`
*moves up* and is copied into neither half (the design's
`splitInternalNode` behaviour) — left = `take mid`,
right = `drop (mid+1)`, up key = `l[mid].key`:

* both halves sorted; every left key `< upKey <` every right key;
* the halves plus the moved-up separator reconstruct the merged
  sequence.  With the implementation's assignments (left page
  gets `highKey := upKey`, right page gets the old high key and
  `l[mid].child` as its leftmost child) the parent, once the
  separator is posted, routes `[low, upKey)` left and
  `[upKey, oldHigh)` right (I2/I3 for the internal halves). -/
theorem splitInternalSeq_ranges (l : List (α × β)) (mid : Nat)
    (hsorted : l.Pairwise (fun a b => a.1 <ₒ b.1))
    (hmid : mid < l.length) :
    (l.take mid).Pairwise (fun a b => a.1 <ₒ b.1) ∧
    (l.drop (mid + 1)).Pairwise (fun a b => a.1 <ₒ b.1) ∧
    l.take mid ++ l[mid] :: l.drop (mid + 1) = l ∧
    (∀ x ∈ l.take mid, x.1 <ₒ l[mid].1) ∧
    (∀ y ∈ l.drop (mid + 1), l[mid].1 <ₒ y.1) := by
  refine ⟨pairwise_take mid hsorted, pairwise_drop (mid + 1) hsorted,
    ?_, ?_, ?_⟩
  · have h := List.take_append_drop (mid + 1) l
    rw [List.take_succ_eq_append_getElem hmid] at h
    simpa using h
  · intro x hx
    have hmem : l[mid]'(by omega) ∈ l.drop mid := by
      rw [List.drop_eq_getElem_cons (show mid < l.length from hmid)]
      exact List.mem_cons_self
    exact take_lt_drop_of_pairwise l mid hsorted x hx _ hmem
  · intro y hy
    have hmem : l[mid]'(by omega) ∈ l.take (mid + 1) := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      exact List.mem_append_right _ List.mem_cons_self
    exact take_lt_drop_of_pairwise l (mid + 1) hsorted _ hmem y hy

end SplitRanges

-- ------------------------------------------------------------------
-- § PageModel: a leaf page against the finite-map model
-- ------------------------------------------------------------------

section PageModel

/-- The finite-map model of a cell sequence: association-list
lookup by exact key equality.  This is the model
`Test/TreeTest.lean`'s reference implementation uses (a sorted
association list searched by `compareBytes … == 0`). -/
def findVal : List (ByteArray × ByteArray) → ByteArray → Option ByteArray
  | [], _ => none
  | (k', v) :: rest, k => if k' = k then some v else findVal rest k

/-- Search agrees with the model: under key uniqueness (I1's
content for one page), `findVal` returns `some v` for `k` iff
`(k, v)` is a cell of the sequence. -/
theorem findVal_eq_some_iff {l : List (ByteArray × ByteArray)}
    (huniq : (l.map Prod.fst).Nodup) {k : ByteArray} {v : ByteArray} :
    findVal l k = some v ↔ (k, v) ∈ l := by
  induction l with
  | nil => simp [findVal]
  | cons e rest ih =>
    obtain ⟨k', v'⟩ := e
    have hnotmem : k' ∉ rest.map Prod.fst := by
      have h := (List.nodup_cons.mp huniq).1
      simpa using h
    have hrest : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp huniq).2
    have ih' := ih hrest
    show findVal ((k', v') :: rest) k = some v ↔ (k, v) ∈ (k', v') :: rest
    unfold findVal
    by_cases hkk : k' = k
    · subst hkk
      rw [if_pos rfl]
      constructor
      · intro h
        have : v' = v := Option.some.inj h
        subst this
        exact List.mem_cons_self
      · intro h
        cases List.mem_cons.mp h with
        | inl h' => rw [Prod.mk.injEq] at h'; rw [← h'.2]
        | inr h' =>
          have : k' ∈ rest.map Prod.fst :=
            List.mem_map_of_mem h'
          cases (hnotmem this)
    · rw [if_neg hkk]
      constructor
      · intro h
        exact List.mem_cons_of_mem _ (ih'.mp h)
      · intro h
        cases List.mem_cons.mp h with
        | inl h' =>
          rw [Prod.mk.injEq] at h'
          exact absurd h'.1.symm hkk
        | inr h' => exact ih'.mpr h'

/-- The page-level search statement: searching a leaf page's cell
sequence (the owned-data form of `Tree.get`'s in-page step)
returns the value iff the model map does.  `Tree.get` itself
locates the slot by binary search (`leafLowerBound`); that the
binary search finds the same slot as this linear model is the
search-loop fact recorded as owed in the boundary record — what
is proved here is that the *page contents* determine the answer
exactly as the model says. -/
theorem pageFind_iff (img : ByteArray)
    (huniq : (leafKeys img).Nodup) {k v : ByteArray} :
    findVal (leafSeq img) k = some v ↔ (k, v) ∈ leafSeq img :=
  findVal_eq_some_iff (by simpa [leafKeys] using huniq)

/-- Model update by insertion: inserting `(k, v)` at any position
of a sequence not containing `k` makes the model map `k` to `v`
and leaves every other key's image unchanged. -/
theorem findVal_insert {l : List (ByteArray × ByteArray)}
    (huniq : (l.map Prod.fst).Nodup) {k : ByteArray}
    (hk : k ∉ l.map Prod.fst) (v : ByteArray) :
    ∀ pos, findVal (l.take pos ++ (k, v) :: l.drop pos) k = some v ∧
      ∀ k', k' ≠ k → findVal (l.take pos ++ (k, v) :: l.drop pos) k' =
        findVal l k' := by
  induction l with
  | nil =>
    intro pos
    simp only [List.take_nil, List.drop_nil, List.nil_append]
    refine ⟨by simp [findVal], fun k' hk' => by
      unfold findVal
      rw [if_neg (fun h => hk' h.symm)]
      rfl⟩
  | cons e rest ih =>
    obtain ⟨k', v'⟩ := e
    have hnotmem : k' ∉ rest.map Prod.fst := by
      have h := (List.nodup_cons.mp huniq).1
      simpa using h
    have hrest : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp huniq).2
    have hk' : k ≠ k' := by
      intro h
      apply hk
      rw [h]
      simp
    have hkrest : k ∉ rest.map Prod.fst := by
      intro h
      apply hk
      exact List.mem_cons_of_mem k' (by simpa using h)
    have ih' := ih hrest hkrest
    intro pos
    cases pos with
    | zero =>
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      refine ⟨by simp [findVal], ?_⟩
      intro k'' hk''
      show findVal ((k, v) :: (k', v') :: rest) k'' =
        findVal ((k', v') :: rest) k''
      unfold findVal
      rw [if_neg (Ne.symm hk'')]
      rfl
    | succ p =>
      obtain ⟨ih1, ih2⟩ := ih' p
      rw [List.take_succ_cons, List.drop_succ_cons]
      refine ⟨?_, ?_⟩
      · show findVal ((k', v') :: (rest.take p ++ (k, v) :: rest.drop p)) k =
          some v
        unfold findVal
        rw [if_neg (Ne.symm hk')]
        exact ih1
      · intro k'' hk''
        show findVal ((k', v') :: (rest.take p ++ (k, v) :: rest.drop p)) k'' =
          findVal ((k', v') :: rest) k''
        by_cases h : k' = k''
        · subst h
          unfold findVal
          rw [if_pos rfl, if_pos rfl]
        · unfold findVal
          rw [if_neg h, if_neg h]
          exact ih2 k'' hk''

/-- Model update by deletion: deleting the element at `pos` from
a sequence makes the model lose exactly that element's key (if
the deleted element's key is queried, the answer is `none`),
and leaves every other key's image unchanged. -/
theorem findVal_erase {l : List (ByteArray × ByteArray)}
    (huniq : (l.map Prod.fst).Nodup) {pos : Nat}
    (hpos : pos < l.length) :
    findVal (l.take pos ++ l.drop (pos + 1)) l[pos].1 = none ∧
    ∀ k', k' ≠ l[pos].1 →
      findVal (l.take pos ++ l.drop (pos + 1)) k' = findVal l k' := by
  induction l generalizing pos with
  | nil => cases hpos
  | cons e rest ih =>
    obtain ⟨k', v'⟩ := e
    have hnotmem : k' ∉ rest.map Prod.fst := by
      have h := (List.nodup_cons.mp huniq).1
      simpa using h
    have hrest : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp huniq).2
    cases pos with
    | zero =>
      simp only [List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.nil_append, List.length_cons]
      have hget : ((k', v') :: rest)[0] = (k', v') := rfl
      refine ⟨?_, ?_⟩
      · -- findVal rest k' = none since k' ∉ rest keys
        have hne : ∀ (l : List (ByteArray × ByteArray)) (k : ByteArray),
            k ∉ l.map Prod.fst → findVal l k = none := by
          intro l k hk
          induction l with
          | nil => rfl
          | cons e' l ihl =>
            obtain ⟨a, b⟩ := e'
            unfold findVal
            rw [if_neg (by
              intro h
              apply hk
              rw [h]
              simp)]
            exact ihl (fun h => hk (List.mem_cons_of_mem a (by
              simpa using h)))
        exact hne rest k' hnotmem
      · intro k'' hk''
        have hk2 : k' ≠ k'' := Ne.symm hk''
        show findVal rest k'' =
          (if k' = k'' then some v' else findVal rest k'')
        rw [if_neg hk2]
    | succ p =>
      have hp : p < rest.length := by
        simpa using hpos
      obtain ⟨ih1, ih2⟩ := ih hrest hp
      rw [List.take_succ_cons, List.drop_succ_cons]
      refine ⟨?_, ?_⟩
      · show findVal ((k', v') :: (rest.take p ++ rest.drop (p + 1)))
          (rest[p]'hp).1 = none
        unfold findVal
        rw [if_neg (by
          intro h
          -- k' = rest[p].1 would put k' among rest's keys twice:
          -- rest[p].1 ∈ rest keys, and k' ∉ rest keys.
          have : (rest[p]'hp).1 ∈ rest.map Prod.fst :=
            List.mem_map_of_mem (List.getElem_mem hp)
          rw [← h] at this
          exact hnotmem this)]
        exact ih1
      · intro k'' hk''
        have hk''' : k'' ≠ (rest[p]'hp).1 := hk''
        show findVal ((k', v') :: (rest.take p ++ rest.drop (p + 1))) k'' =
          findVal ((k', v') :: rest) k''
        by_cases h : k' = k''
        · subst h
          unfold findVal
          rw [if_pos rfl, if_pos rfl]
        · unfold findVal
          rw [if_neg h, if_neg h]
          exact ih2 k'' hk'''

/-- **Page insert correctness against the model.**  A successful
no-compaction `insertLeafCell` at a position where the key is
absent updates the page's model exactly as map insertion should:
the new key maps to the new value, all other keys are unchanged.
(Scope: the no-compaction branch, as in `leafSeq_insertLeafCell`;
the key-absent hypothesis is what `Tree.put`'s binary search
establishes before choosing this branch.) -/
theorem pageInsert_model (img : PageImage) (pos : Nat)
    (key value : ByteArray)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.leaf)
    (hpos : pos ≤ TreePage.cellCount img)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : key.size < 65536) (hv : value.size < 65536)
    (hfree : (leafContent key value).size + slotSize ≤
      TreePage.freeSpace img)
    (huniq : (leafKeys img).Nodup)
    (habsent : key ∉ leafKeys img)
    (img' : PageImage)
    (himg' : TreePage.insertLeafCell img pos key value = some img') :
    findVal (leafSeq img') key = some value ∧
    ∀ k', k' ≠ key → findVal (leafSeq img') k' = findVal (leafSeq img) k' := by
  obtain ⟨hseq, -⟩ := leafSeq_insertLeafCell img pos key value hinv
    htype hpos hcount hk hv hfree img' himg'
  rw [hseq]
  have huniq' : ((leafSeq img).map Prod.fst).Nodup := by
    simpa [leafKeys] using huniq
  have habsent' : key ∉ (leafSeq img).map Prod.fst := by
    simpa [leafKeys] using habsent
  exact findVal_insert huniq' habsent' value pos

/-- **Page delete correctness against the model.**  `eraseCell`
at `pos` removes exactly the model entry for the erased cell's
key and leaves all others unchanged. -/
theorem pageErase_model (img : PageImage) (pos : Nat)
    (hinv : TreePage.CellInv img) (hpos : pos < TreePage.cellCount img)
    (huniq : (leafKeys img).Nodup) :
    findVal (leafSeq (TreePage.eraseCell img pos))
        ((leafSeq img)[pos]'(by rw [leafSeq_length]; exact hpos)).1 =
      none ∧
    ∀ k', k' ≠ ((leafSeq img)[pos]'(by rw [leafSeq_length]; exact hpos)).1 →
      findVal (leafSeq (TreePage.eraseCell img pos)) k' =
        findVal (leafSeq img) k' := by
  obtain ⟨hseq, -⟩ := leafSeq_eraseCell img pos hinv hpos
  rw [hseq]
  have huniq' : ((leafSeq img).map Prod.fst).Nodup := by
    simpa [leafKeys] using huniq
  have hpos' : pos < (leafSeq img).length := by
    rw [leafSeq_length]; exact hpos
  exact findVal_erase huniq' hpos'

end PageModel

-- ------------------------------------------------------------------
-- § ChainOps: abstract insert/delete over the leaf chain
-- ------------------------------------------------------------------

section ChainOps

variable {α β : Type} [DecidableEq α] [o : LinOrder α]

local infix:50 " <ₒ " => LinOrder.lt
local infix:50 " ≤ₒ " => LinOrder.le

/-- Sorted-list model insertion (the finite-map model of a whole
tree's contents, as one sorted association list). -/
def modelInsert : List (α × β) → α → β → List (α × β)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
    if o.ltB k k' then (k, v) :: (k', v') :: rest
    else if k = k' then (k, v) :: rest
    else (k', v') :: modelInsert rest k v

/-- Sorted-list model deletion. -/
def modelErase : List (α × β) → α → List (α × β)
  | [], _ => []
  | (k', v') :: rest, k =>
    if k = k' then rest else (k', v') :: modelErase rest k

/-- The leaf-chain invariant: the concatenation of the leaves is
strictly sorted by key.  This one condition packages the leaf
level of I1 (each leaf sorted, keys unique across the tree) and
I2/I3 (leaf ranges are disjoint and appear in key order).  No
condition on leaf sizes: empty and underfull leaves are legal
(I6). -/
def ChainInv (leaves : List (List (α × β))) : Prop :=
  leaves.flatten.Pairwise (fun a b => a.1 <ₒ b.1)

/-- Model insertion preserves sortedness. -/
theorem modelInsert_sorted {l : List (α × β)} {k : α} {v : β}
    (h : l.Pairwise (fun a b => a.1 <ₒ b.1)) :
    (modelInsert l k v).Pairwise (fun a b => a.1 <ₒ b.1) := by
  induction l with
  | nil =>
    exact List.Pairwise.cons (fun y hy => by cases hy) List.Pairwise.nil
  | cons e rest ih =>
    obtain ⟨k', v'⟩ := e
    have h' := (List.pairwise_cons.mp h).2
    have ha := (List.pairwise_cons.mp h).1
    show modelInsert ((k', v') :: rest) k v |>.Pairwise _
    unfold modelInsert
    by_cases h1 : k <ₒ k'
    · rw [if_pos (o.ltB_true h1)]
      refine List.Pairwise.cons ?_ h
      intro y hy
      cases List.mem_cons.mp hy with
      | inl hy => rw [hy]; exact h1
      | inr hy => exact o.lt_trans h1 (ha y hy)
    · rw [if_neg (o.ltB_not_true h1)]
      by_cases h2 : k = k'
      · rw [if_pos h2]
        subst h2
        refine List.Pairwise.cons ?_ h'
        intro y hy
        exact ha y hy
      · rw [if_neg h2]
        have ih' := ih h'
        refine List.Pairwise.cons ?_ ih'
        intro y hy
        -- y ∈ modelInsert rest k v: its key is either k or a key
        -- of rest; both are > k'.
        have hmem : y.1 = k ∨ y ∈ rest := by
          have hgen : ∀ (l : List (α × β)) (k : α) (v : β) (y : α × β),
              y ∈ modelInsert l k v → y.1 = k ∨ y ∈ l := by
            intro l
            induction l with
            | nil =>
              intro k v y hy
              simp only [modelInsert] at hy
              cases List.mem_singleton.mp hy
              exact Or.inl rfl
            | cons e' l ihl =>
              obtain ⟨a, b⟩ := e'
              intro k v y hy
              unfold modelInsert at hy
              by_cases h1' : k <ₒ a
              · rw [if_pos (o.ltB_true h1')] at hy
                cases List.mem_cons.mp hy with
                | inl hy => exact Or.inl (congrArg Prod.fst hy)
                | inr hy => exact Or.inr hy
              · rw [if_neg (o.ltB_not_true h1')] at hy
                by_cases h2' : k = a
                · rw [if_pos h2'] at hy
                  cases List.mem_cons.mp hy with
                  | inl hy => exact Or.inl (congrArg Prod.fst hy)
                  | inr hy => exact Or.inr (List.mem_cons_of_mem _ hy)
                · rw [if_neg h2'] at hy
                  cases List.mem_cons.mp hy with
                  | inl hy =>
                    cases hy
                    exact Or.inr List.mem_cons_self
                  | inr hy =>
                    cases ihl k v y hy with
                    | inl hkk => exact Or.inl hkk
                    | inr hyr => exact Or.inr (List.mem_cons_of_mem _ hyr)
          exact hgen rest k v y hy
        cases hmem with
        | inl hkk =>
          rw [hkk]
          exact o.lt_of_le_of_ne (o.le_of_not_lt h1)
            (fun hh => h2 hh.symm)
        | inr hyr => exact ha y hyr

/-- Model deletion is a sublist. -/
theorem modelErase_sublist {l : List (α × β)} {k : α} :
    (modelErase l k).Sublist l := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons e rest ih =>
    obtain ⟨k', v'⟩ := e
    show modelErase ((k', v') :: rest) k |>.Sublist _
    unfold modelErase
    by_cases h : k = k'
    · rw [if_pos h]
      exact List.Sublist.cons _ (List.Sublist.refl _)
    · rw [if_neg h]
      exact List.Sublist.cons_cons _ ih

/-- Pairwise is preserved under sublists. -/
theorem pairwise_of_sublist {R : γ → γ → Prop} {l₁ l₂ : List γ}
    (hs : l₁.Sublist l₂) (h : l₂.Pairwise R) : l₁.Pairwise R := by
  induction hs with
  | slnil => exact List.Pairwise.nil
  | cons a hs ih => exact ih ((List.pairwise_cons.mp h).2)
  | cons_cons a hs ih =>
    refine List.Pairwise.cons ?_ (ih ((List.pairwise_cons.mp h).2))
    intro x hx
    exact (List.pairwise_cons.mp h).1 x (hs.subset hx)

/-- Model deletion preserves sortedness. -/
theorem modelErase_sorted {l : List (α × β)} {k : α}
    (h : l.Pairwise (fun a b => a.1 <ₒ b.1)) :
    (modelErase l k).Pairwise (fun a b => a.1 <ₒ b.1) :=
  pairwise_of_sublist modelErase_sublist h

/-- Model deletion of an absent key is the identity. -/
theorem modelErase_eq_self_of_not_mem {l : List (α × β)} {k : α}
    (hk : k ∉ l.map Prod.fst) : modelErase l k = l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k', v'⟩ := e
    have hk' : k ≠ k' := by
      intro h
      apply hk
      rw [h]
      simp
    have hkrest : k ∉ l.map Prod.fst :=
      fun h => hk (List.mem_cons_of_mem _ h)
    show modelErase ((k', v') :: l) k = (k', v') :: l
    unfold modelErase
    rw [if_neg hk', ih hkrest]

/-- Model deletion over an append, when the key is absent from
the right part: the (single) deletion, if any, happens in the
left part.  The unrestricted distribution
`modelErase (A ++ B) k = modelErase A k ++ modelErase B k` is
FALSE — `modelErase` removes only the first occurrence, so with
the key in both parts the two sides differ. -/
theorem modelErase_append_not_mem_right (A B : List (α × β))
    (k : α) (hB : k ∉ B.map Prod.fst) :
    modelErase (A ++ B) k = modelErase A k ++ B := by
  induction A with
  | nil =>
    simp only [List.nil_append]
    exact modelErase_eq_self_of_not_mem hB
  | cons e A ih =>
    obtain ⟨k', v'⟩ := e
    show modelErase (((k', v') :: A) ++ B) k =
      modelErase ((k', v') :: A) k ++ B
    simp only [List.cons_append]
    unfold modelErase
    by_cases h : k = k'
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, List.cons_append, ih]

/-- Model deletion over an append, when the key is absent from
the left part: the left part is untouched. -/
theorem modelErase_append_not_mem_left (A B : List (α × β))
    (k : α) (hA : k ∉ A.map Prod.fst) :
    modelErase (A ++ B) k = A ++ modelErase B k := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    obtain ⟨k', v'⟩ := e
    have hk' : k ≠ k' := by
      intro h
      apply hA
      rw [h]
      simp
    have hA' : k ∉ A.map Prod.fst :=
      fun h => hA (List.mem_cons_of_mem _ h)
    show (if k = k' then A ++ B
        else (k', v') :: modelErase (A ++ B) k) =
      ((k', v') :: A) ++ modelErase B k
    rw [if_neg hk', List.cons_append, ih hA']

/-- **Abstract delete** over the leaf chain: erase the key from
every leaf.  Under `ChainInv` the key lives in at most one leaf,
and `modelErase` is the identity on leaves not containing it, so
this leaf-local form has exactly the effect of `Tree.erase`'s
locate-and-erase — while making the no-merge policy (I6)
definitional: the chain's shape never changes, an emptied leaf
stays. -/
def absErase (leaves : List (List (α × β))) (k : α) :
    List (List (α × β)) :=
  leaves.map (fun leaf => modelErase leaf k)

/-- Strict sortedness gives key uniqueness (the `Nodup` form
the append lemmas need). -/
theorem nodup_map_fst_of_pairwise {l : List (α × β)}
    (h : l.Pairwise (fun a b => a.1 <ₒ b.1)) :
    (l.map Prod.fst).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons e l ih =>
    have h' := (List.pairwise_cons.mp h).2
    have ha := (List.pairwise_cons.mp h).1
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih h'⟩
    intro hmem
    obtain ⟨y, hy, hyf⟩ := List.mem_map.mp hmem
    have hlt := ha y hy
    rw [hyf] at hlt
    exact o.lt_irrefl _ hlt

/-- Abstract delete acts on the concatenation exactly as the
model deletion does — PROVIDED the chain's keys are unique,
which `ChainInv` supplies via `nodup_map_fst_of_pairwise`.
Without uniqueness the statement is false: with the key in two
leaves (e.g. `[[(k, 1)], [(k, 2)]]`), erasing from every leaf
removes both copies while `modelErase` on the concatenation
removes only the first. -/
theorem absErase_flatten (leaves : List (List (α × β))) (k : α)
    (huniq : (leaves.flatten.map Prod.fst).Nodup) :
    (absErase leaves k).flatten = modelErase leaves.flatten k := by
  induction leaves with
  | nil => rfl
  | cons leaf leaves ih =>
    have hnd := List.nodup_append.mp
      (show (leaf.map Prod.fst ++ leaves.flatten.map Prod.fst).Nodup
        from by simpa using huniq)
    have ih' := ih hnd.2.1
    show (modelErase leaf k) ++ (absErase leaves k).flatten =
      modelErase (leaf ++ leaves.flatten) k
    rw [ih']
    by_cases hk : k ∈ leaf.map Prod.fst
    · have hknot : k ∉ leaves.flatten.map Prod.fst :=
        fun hmem => hnd.2.2 k hk k hmem rfl
      rw [modelErase_append_not_mem_right leaf leaves.flatten k hknot,
        modelErase_eq_self_of_not_mem hknot]
    · rw [modelErase_append_not_mem_left leaf leaves.flatten k hk,
        modelErase_eq_self_of_not_mem hk]

/-- Abstract delete preserves the chain invariant. -/
theorem absErase_chainInv {leaves : List (List (α × β))} {k : α}
    (h : ChainInv leaves) : ChainInv (absErase leaves k) := by
  unfold ChainInv at *
  rw [absErase_flatten leaves k (nodup_map_fst_of_pairwise h)]
  exact modelErase_sorted h

/-- Model insertion, append form (right): if every key of `A` is
below `k`, insertion into `A ++ B` happens entirely in `B`. -/
theorem modelInsert_append_right (A B : List (α × β)) (k : α) (v : β)
    (hA : ∀ e ∈ A, e.1 <ₒ k) :
    modelInsert (A ++ B) k v = A ++ modelInsert B k v := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    obtain ⟨k', v'⟩ := e
    have hk' : k' <ₒ k := hA _ List.mem_cons_self
    have hA' : ∀ e ∈ A, e.1 <ₒ k :=
      fun e he => hA e (List.mem_cons_of_mem _ he)
    have hn1 : ¬ (k <ₒ k') :=
      fun hh => o.lt_irrefl k (o.lt_trans hh hk')
    have hn2 : ¬ (k = k') :=
      fun hh => o.lt_irrefl k (hh.symm ▸ hk')
    show (if o.ltB k k' then (k, v) :: ((k', v') :: (A ++ B))
        else if k = k' then (k, v) :: (A ++ B)
        else (k', v') :: modelInsert (A ++ B) k v) =
      ((k', v') :: A) ++ modelInsert B k v
    rw [if_neg (o.ltB_not_true hn1), if_neg hn2, ih hA',
      List.cons_append]

/-- Model insertion, append form (left): if `k` is at or below
some key of `A` and strictly below every key of `B`, insertion
into `A ++ B` happens entirely in `A`. -/
theorem modelInsert_append_left (A B : List (α × β)) (k : α) (v : β)
    (hB : ∀ e ∈ B, k <ₒ e.1) (hA : ∃ e ∈ A, k ≤ₒ e.1) :
    modelInsert (A ++ B) k v = modelInsert A k v ++ B := by
  induction A with
  | nil => obtain ⟨e, he, -⟩ := hA; cases he
  | cons e A ih =>
    obtain ⟨k', v'⟩ := e
    show (if o.ltB k k' then (k, v) :: ((k', v') :: (A ++ B))
        else if k = k' then (k, v) :: (A ++ B)
        else (k', v') :: modelInsert (A ++ B) k v) =
      (if o.ltB k k' then (k, v) :: ((k', v') :: A)
        else if k = k' then (k, v) :: A
        else (k', v') :: modelInsert A k v) ++ B
    by_cases h1 : k <ₒ k'
    · rw [if_pos (o.ltB_true h1), if_pos (o.ltB_true h1),
        List.cons_append, List.cons_append]
    · rw [if_neg (o.ltB_not_true h1), if_neg (o.ltB_not_true h1)]
      by_cases h2 : k = k'
      · rw [if_pos h2, if_pos h2, List.cons_append]
      · have hA' : ∃ e ∈ A, k ≤ₒ e.1 := by
          obtain ⟨e₀, he₀, hk₀⟩ := hA
          cases List.mem_cons.mp he₀ with
          | inl h =>
            rw [h] at hk₀
            exact absurd (o.lt_of_le_of_ne hk₀ h2) h1
          | inr h => exact ⟨e₀, h, hk₀⟩
        rw [if_neg h2, if_neg h2, List.cons_append, ih hA']

/-- Membership of the last element, from its `getLast?`
characterization. -/
theorem mem_of_getLast? {l : List (α × β)} {e₀ : α × β}
    (h : l.getLast? = some e₀) : e₀ ∈ l := by
  have hne : l ≠ [] := by
    intro hl
    rw [hl] at h
    cases h
  have h2 : l.getLast? = some (l.getLast hne) :=
    List.getLast?_eq_some_getLast hne
  rw [h2] at h
  have he : e₀ = l.getLast hne := (Option.some.inj h).symm
  rw [he]
  exact List.getLast_mem hne

/-- Every element of a sorted list is at or below its last
element. -/
theorem le_of_getLast? : ∀ (l : List (α × β)) (e₀ : α × β),
    l.Pairwise (fun a b => a.1 <ₒ b.1) → l.getLast? = some e₀ →
    ∀ e ∈ l, e.1 ≤ₒ e₀.1 := by
  intro l
  induction l with
  | nil => intro e₀ _ hg; simp at hg
  | cons a l ih =>
    intro e₀ hp hg e he
    cases l with
    | nil =>
      have haa : e₀ = a := by
        have h3 : (a :: []).getLast? = some a := rfl
        rw [h3] at hg
        exact (Option.some.inj hg).symm
      cases List.mem_singleton.mp he
      rw [haa]
      exact o.le_refl _
    | cons b l' =>
      have hp' := (List.pairwise_cons.mp hp).2
      have ha := (List.pairwise_cons.mp hp).1
      have hg' : (b :: l').getLast? = some e₀ := hg
      cases List.mem_cons.mp he with
      | inl h =>
        rw [h]
        exact o.le_of_lt (ha e₀ (mem_of_getLast? hg'))
      | inr h => exact ih e₀ hp' hg' e h

/-- The move-right stop test for one leaf: does the target fall
at or below this leaf's high bound (its last key)?  An empty leaf
never stops the walk — its range is empty. -/
def leafBound (leaf : List (α × β)) (k : α) : Bool :=
  match leaf.getLast? with
  | none => false
  | some e => o.leB k e.1

/-- Locating a leaf by the move-right discipline on leaf high
bounds: walk right while the target exceeds the leaf's last key
(an empty leaf is skipped — its range is empty, exactly as a
move-right step past it).  Returns an index into the chain; for
a nonempty chain the result is always a valid index (the last
leaf at worst). -/
def locateLeaf : List (List (α × β)) → α → Nat
  | [], _ => 0
  | [_leaf], _ => 0
  | leaf :: rest, k =>
    if leafBound leaf k then 0 else 1 + locateLeaf rest k

theorem locateLeaf_cons_cons (leaf : List (α × β))
    (leaf' : List (α × β)) (leaves' : List (List (α × β))) (k : α) :
    locateLeaf (leaf :: leaf' :: leaves') k =
      if leafBound leaf k then 0
      else 1 + locateLeaf (leaf' :: leaves') k := rfl

theorem locateLeaf_lt (leaves : List (List (α × β))) (k : α)
    (h : leaves ≠ []) : locateLeaf leaves k < leaves.length := by
  induction leaves with
  | nil => cases h rfl
  | cons leaf leaves ih =>
    cases leaves with
    | nil =>
      have h0 : locateLeaf [leaf] k = 0 := rfl
      rw [h0]
      exact Nat.zero_lt_one
    | cons leaf' leaves' =>
      rw [locateLeaf_cons_cons]
      by_cases hb : leafBound leaf k
      · rw [if_pos hb]; simp
      · rw [if_neg hb]
        have ih' := ih (by simp)
        rw [List.length_cons]
        omega

/-- A single leaf of the chain is sorted (it is a prefix of the
flattened concatenation, up to its own length). -/
theorem leaf_sorted_of_chainInv {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) (leaf : List (α × β)) (rest : List (List (α × β)))
    (h : leaves = leaf :: rest) : leaf.Pairwise (fun a b => a.1 <ₒ b.1) := by
  unfold ChainInv at hInv
  rw [h, List.flatten_cons] at hInv
  have h2 := pairwise_take leaf.length hInv
  rwa [List.take_left] at h2

/-- Every key in a leaf before the located leaf is below the
target: the located leaf is the first that can contain it. -/
theorem locateLeaf_before {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) (k : α) :
    ∀ leaf ∈ leaves.take (locateLeaf leaves k), ∀ e ∈ leaf,
      e.1 <ₒ k := by
  induction leaves with
  | nil => intro leaf hleaf; cases hleaf
  | cons leaf leaves ih =>
    intro leaf' hleaf' e he
    cases leaves with
    | nil =>
      have h0 : locateLeaf [leaf] k = 0 := rfl
      rw [h0, List.take_zero] at hleaf'
      cases hleaf'
    | cons leaf'' leaves'' =>
      have hInv' : ChainInv (leaf'' :: leaves'') := by
        unfold ChainInv at *
        rw [List.flatten_cons] at hInv ⊢
        have h2 := pairwise_drop leaf.length hInv
        rwa [List.drop_left] at h2
      by_cases hstop : locateLeaf (leaf :: leaf'' :: leaves'') k = 0
      · rw [hstop, List.take_zero] at hleaf'
        cases hleaf'
      · -- The walk stepped past `leaf`: its bound test failed.
        have hb : ¬ leafBound leaf k := by
          intro hbtrue
          apply hstop
          rw [locateLeaf_cons_cons, if_pos hbtrue]
        have hstep : locateLeaf (leaf :: leaf'' :: leaves'') k =
            locateLeaf (leaf'' :: leaves'') k + 1 := by
          rw [locateLeaf_cons_cons, if_neg hb]
          exact Nat.add_comm _ _
        rw [hstep, List.take_succ_cons] at hleaf'
        cases List.mem_cons.mp hleaf' with
        | inl h =>
          rw [h] at he
          cases hlast : leaf.getLast? with
          | none =>
            rw [List.getLast?_eq_none_iff] at hlast
            rw [hlast] at he
            cases he
          | some e₀ =>
            have hbf : leafBound leaf k = false :=
              Bool.eq_false_iff.mpr hb
            have hk : ¬ (k ≤ₒ e₀.1) := by
              intro hle
              apply hb
              have h2 : leafBound leaf k = o.leB k e₀.1 := by
                unfold leafBound
                rw [hlast]
              rw [h2, o.leB_iff.mpr hle]
            have hle : e.1 ≤ₒ e₀.1 :=
              le_of_getLast? leaf e₀
                (leaf_sorted_of_chainInv hInv leaf (leaf'' :: leaves'')
                  rfl) hlast e he
            cases o.lt_or_ge e.1 k with
            | inl h => exact h
            | inr h => exact absurd (o.le_trans h hle) hk
        | inr h =>
          exact ih hInv' leaf' h e he

/-- The located leaf's stop condition: either some key in it is
at or above the target (the move-right walk stopped *inside*
its range), or it is the last leaf of the chain (nothing to its
right).  The located leaf is named via `drop`/`head?` rather
than a dependent `getElem`, so the statement rewrites cleanly
under the walk's step equation. -/
theorem locateLeaf_spec {leaves : List (List (α × β))}
    (hne : leaves ≠ []) (k : α) :
    (∃ leaf_i, (leaves.drop (locateLeaf leaves k)).head? =
        some leaf_i ∧
      ∃ e ∈ leaf_i, k ≤ₒ e.1) ∨
    leaves.drop (locateLeaf leaves k + 1) = [] := by
  induction leaves with
  | nil => cases hne rfl
  | cons leaf leaves ih =>
    cases leaves with
    | nil =>
      right
      show (leaf :: []).drop (0 + 1) = []
      rfl
    | cons leaf' leaves' =>
      by_cases hb : leafBound leaf k
      · left
        have h0 : locateLeaf (leaf :: leaf' :: leaves') k = 0 := by
          rw [locateLeaf_cons_cons, if_pos hb]
        rw [h0]
        cases hlast : leaf.getLast? with
        | none =>
          have hbf : leafBound leaf k = false := by
            unfold leafBound
            rw [hlast]
          rw [hbf] at hb
          cases hb
        | some e₀ =>
          have hk : k ≤ₒ e₀.1 := by
            have hbt : leafBound leaf k = true := hb
            have h2 : leafBound leaf k = o.leB k e₀.1 := by
              unfold leafBound
              rw [hlast]
            rw [h2] at hbt
            exact o.leB_iff.mp hbt
          exact ⟨leaf, rfl, e₀, mem_of_getLast? hlast, hk⟩
      · have hstep : locateLeaf (leaf :: leaf' :: leaves') k =
            locateLeaf (leaf' :: leaves') k + 1 := by
          rw [locateLeaf_cons_cons, if_neg hb]
          exact Nat.add_comm _ _
        have ih' := ih (by simp)
        cases ih' with
        | inl h =>
          obtain ⟨leaf_i, hhead, e, he, hk⟩ := h
          left
          refine ⟨leaf_i, ?_, e, he, hk⟩
          rw [hstep]
          exact hhead
        | inr h =>
          right
          rw [hstep]
          exact h

/-- **Abstract insert** over the leaf chain, mirroring
`Tree.put` + `Tree.splitLeaf`: locate the leaf by move-right on
leaf high bounds, insert into it in sorted position, and if the
leaf exceeds the capacity `cap`, split it at its midpoint into
two chain neighbours (the left half keeps the leaf's chain
position; the right half becomes the next leaf — the chain shadow
of "the sibling is linked in via `rightLink` and its separator is
posted to the parent").  Replacement is written with
`take`/`drop` rather than `List.set` — the same list, in the
shape the flatten lemmas consume. -/
def absInsert (cap : Nat) (leaves : List (List (α × β))) (k : α)
    (v : β) : List (List (α × β)) :=
  match leaves with
  | [] => [[(k, v)]]
  | _ =>
    let i := locateLeaf leaves k
    match leaves[i]? with
    | none => leaves ++ [[(k, v)]]
    | some leaf =>
      let leaf' := modelInsert leaf k v
      if leaf'.length ≤ cap then
        leaves.take i ++ leaf' :: leaves.drop (i + 1)
      else
        leaves.take i ++ leaf'.take (leaf'.length / 2) ::
          leaf'.drop (leaf'.length / 2) :: leaves.drop (i + 1)

/-- The flatten of a chain decomposes around any index. -/
theorem flatten_decomp (leaves : List (List (α × β))) (i : Nat)
    (hi : i < leaves.length) :
    leaves.flatten = (leaves.take i).flatten ++ leaves[i]'hi ++
      (leaves.drop (i + 1)).flatten := by
  have h1 : leaves = leaves.take i ++ leaves[i]'hi ::
      leaves.drop (i + 1) := by
    have h2 : leaves = leaves.take i ++ leaves.drop i :=
      (List.take_append_drop i leaves).symm
    rw [List.drop_eq_getElem_cons hi] at h2
    exact h2
  have h3 : leaves.flatten =
      (leaves.take i ++ leaves[i]'hi :: leaves.drop (i + 1)).flatten :=
    congrArg List.flatten h1
  rw [h3, List.flatten_append, List.flatten_cons,
    List.append_assoc]

/-- In a pairwise-sorted concatenation, everything in the left
part is below everything in the right part. -/
theorem lt_of_mem_append_pairwise :
    ∀ (l₁ l₂ : List (α × β)),
      (l₁ ++ l₂).Pairwise (fun a b => a.1 <ₒ b.1) →
      ∀ x ∈ l₁, ∀ y ∈ l₂, x.1 <ₒ y.1 := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ _ x hx; cases hx
  | cons a l₁ ih =>
    intro l₂ h x hx y hy
    have ha := (List.pairwise_cons.mp h).1
    have h' := (List.pairwise_cons.mp h).2
    cases List.mem_cons.mp hx with
    | inl h => rw [h]; exact ha y (List.mem_append_right l₁ hy)
    | inr h => exact ih l₂ h' x h y hy

/-- **Abstract insert acts on the concatenation exactly as the
model insertion does** — given the three range facts about the
located leaf: keys before it are below `k` (this is
`locateLeaf_before`), keys after it are above `k`, and the
insertion lands inside the located leaf (witnessed by a key at
or above `k` in it, or by there being nothing to its right).
The assembled form `absInsert_flatten`, below, discharges all
three from `ChainInv`. -/
theorem absInsert_flatten_of_located (cap : Nat)
    (leaves : List (List (α × β))) (k : α) (v : β)
    (hne : leaves ≠ [])
    (hbefore : ∀ e ∈ (leaves.take (locateLeaf leaves k)).flatten,
      e.1 <ₒ k)
    (hafter : ∀ e ∈ (leaves.drop (locateLeaf leaves k + 1)).flatten,
      k <ₒ e.1)
    (hwithin : (∃ leaf_i, (leaves.drop (locateLeaf leaves k)).head? =
          some leaf_i ∧ ∃ e ∈ leaf_i, k ≤ₒ e.1) ∨
      leaves.drop (locateLeaf leaves k + 1) = []) :
    (absInsert cap leaves k v).flatten =
      modelInsert leaves.flatten k v := by
  have hilt : locateLeaf leaves k < leaves.length :=
    locateLeaf_lt leaves k hne
  obtain ⟨leaf_i, hleaf_i⟩ :
      ∃ x, x = leaves[locateLeaf leaves k]'hilt := ⟨_, rfl⟩
  have hdecomp := flatten_decomp leaves (locateLeaf leaves k) hilt
  have hget : leaves[locateLeaf leaves k]? = some leaf_i := by
    rw [hleaf_i]
    exact List.getElem?_eq_getElem hilt
  have hmodel : modelInsert leaves.flatten k v =
      (leaves.take (locateLeaf leaves k)).flatten ++
        modelInsert leaf_i k v ++
          (leaves.drop (locateLeaf leaves k + 1)).flatten := by
    rw [hdecomp]
    cases hwithin with
    | inl hw =>
      obtain ⟨leaf_j, hhead, e, he, hk⟩ := hw
      have h2 : leaves[locateLeaf leaves k]? = some leaf_j := by
        rw [← List.head?_drop]
        exact hhead
      have hget0 : leaves[locateLeaf leaves k]? =
          some (leaves[locateLeaf leaves k]'hilt) :=
        List.getElem?_eq_getElem hilt
      rw [hget0] at h2
      have hlj : leaf_j = leaves[locateLeaf leaves k]'hilt :=
        (Option.some.inj h2).symm
      have hw' : ∃ e ∈ (leaves.take (locateLeaf leaves k)).flatten ++
          leaf_j, k ≤ₒ e.1 :=
        ⟨e, List.mem_append_right _ he, hk⟩
      have step1 : modelInsert
          ((leaves.take (locateLeaf leaves k)).flatten ++ leaf_j ++
            (leaves.drop (locateLeaf leaves k + 1)).flatten) k v =
          modelInsert ((leaves.take (locateLeaf leaves k)).flatten ++
            leaf_j) k v ++
            (leaves.drop (locateLeaf leaves k + 1)).flatten :=
        modelInsert_append_left _ _ k v hafter hw'
      have step2 : modelInsert
          ((leaves.take (locateLeaf leaves k)).flatten ++ leaf_j) k v =
          (leaves.take (locateLeaf leaves k)).flatten ++
            modelInsert leaf_j k v :=
        modelInsert_append_right _ _ k v hbefore
      rw [hlj] at step1 step2
      rw [step1, step2, ← hleaf_i]
    | inr hw =>
      rw [hw, List.flatten_nil, List.append_nil, List.append_nil,
        modelInsert_append_right _ _ k v hbefore, ← hleaf_i]
  -- Compute the abstract side.
  have habs : absInsert cap leaves k v =
      if (modelInsert leaf_i k v).length ≤ cap then
        leaves.take (locateLeaf leaves k) ++
          modelInsert leaf_i k v ::
          leaves.drop (locateLeaf leaves k + 1)
      else
        leaves.take (locateLeaf leaves k) ++
          (modelInsert leaf_i k v).take
            ((modelInsert leaf_i k v).length / 2) ::
          (modelInsert leaf_i k v).drop
            ((modelInsert leaf_i k v).length / 2) ::
          leaves.drop (locateLeaf leaves k + 1) := by
    unfold absInsert
    cases hleaves : leaves with
    | nil => cases hne hleaves
    | cons a leaves' =>
      rw [hleaves] at hget
      dsimp only
      rw [hget]
  rw [habs]
  by_cases hfit : (modelInsert leaf_i k v).length ≤ cap
  · rw [if_pos hfit]
    simp only [List.flatten_append, List.flatten_cons]
    rw [← List.append_assoc]
    exact hmodel.symm
  · rw [if_neg hfit]
    have hsplit : (leaves.take (locateLeaf leaves k) ++
        (modelInsert leaf_i k v).take
          ((modelInsert leaf_i k v).length / 2) ::
        (modelInsert leaf_i k v).drop
          ((modelInsert leaf_i k v).length / 2) ::
        leaves.drop (locateLeaf leaves k + 1)).flatten =
        (leaves.take (locateLeaf leaves k)).flatten ++
          modelInsert leaf_i k v ++
          (leaves.drop (locateLeaf leaves k + 1)).flatten := by
      simp only [List.flatten_append, List.flatten_cons]
      rw [← List.append_assoc
          ((modelInsert leaf_i k v).take
            ((modelInsert leaf_i k v).length / 2))
          ((modelInsert leaf_i k v).drop
            ((modelInsert leaf_i k v).length / 2))
          ((leaves.drop (locateLeaf leaves k + 1)).flatten),
        List.take_append_drop, List.append_assoc]
    rw [hsplit]
    exact hmodel.symm

/-- **Abstract insert, assembled**: for a chain satisfying
`ChainInv`, abstract insert's concatenation is exactly the model
insertion.  The range facts are discharged: `hbefore` is
`locateLeaf_before`; for `hafter`/`hwithin`, `locateLeaf_spec`
gives either a witness key in the located leaf at or above `k`
(and then every later key exceeds it, by the cross-leaf order in
the flattened invariant), or nothing to the right at all. -/
theorem absInsert_flatten (cap : Nat)
    (leaves : List (List (α × β))) (k : α) (v : β)
    (hne : leaves ≠ []) (hInv : ChainInv leaves) :
    (absInsert cap leaves k v).flatten =
      modelInsert leaves.flatten k v := by
  have hilt := locateLeaf_lt leaves k hne
  have hbefore : ∀ e ∈ (leaves.take (locateLeaf leaves k)).flatten,
      e.1 <ₒ k := by
    intro e he
    obtain ⟨leaf, hleaf, he'⟩ := List.mem_flatten.mp he
    exact locateLeaf_before hInv k leaf hleaf e he'
  have hspec := locateLeaf_spec hne k
  have hleaf_i : ∀ leaf_i,
      (leaves.drop (locateLeaf leaves k)).head? = some leaf_i →
      leaf_i = leaves[locateLeaf leaves k]'hilt := by
    intro leaf_i hhead
    have h2 : leaves[locateLeaf leaves k]? = some leaf_i := by
      rw [← List.head?_drop]
      exact hhead
    rw [List.getElem?_eq_getElem hilt] at h2
    exact (Option.some.inj h2).symm
  have hafter : ∀ e ∈ (leaves.drop (locateLeaf leaves k + 1)).flatten,
      k <ₒ e.1 := by
    cases hspec with
    | inr h => rw [h]; simp
    | inl h =>
      obtain ⟨leaf_i, hhead, e₀, he₀, hk₀⟩ := h
      rw [hleaf_i leaf_i hhead] at he₀
      intro e he
      have hdecomp := flatten_decomp leaves (locateLeaf leaves k) hilt
      have hlt : e₀.1 <ₒ e.1 := by
        have hflat : leaves.flatten.Pairwise (fun a b => a.1 <ₒ b.1) :=
          hInv
        rw [hdecomp] at hflat
        exact lt_of_mem_append_pairwise _ _ hflat e₀
          (List.mem_append_right _ he₀) e he
      exact o.lt_of_le_of_lt hk₀ hlt
  exact absInsert_flatten_of_located cap leaves k v hne hbefore
    hafter hspec

/-- Abstract insert preserves the chain invariant (nonempty
chain).  For the empty chain the result is a single one-element
leaf, trivially invariant — see `absInsert_chainInv_nil`. -/
theorem absInsert_chainInv (cap : Nat)
    (leaves : List (List (α × β))) (k : α) (v : β)
    (hne : leaves ≠ []) (hInv : ChainInv leaves) :
    ChainInv (absInsert cap leaves k v) := by
  unfold ChainInv at *
  rw [absInsert_flatten cap leaves k v hne hInv]
  exact modelInsert_sorted hInv

theorem absInsert_chainInv_nil (cap : Nat) (k : α) (v : β) :
    ChainInv (absInsert cap [] k v) := by
  show ChainInv [[(k, v)]]
  unfold ChainInv
  simp [List.Pairwise]

end ChainOps

end JomoDB.Proofs

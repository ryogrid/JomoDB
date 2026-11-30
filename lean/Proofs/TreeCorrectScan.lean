import Proofs.TreeCorrect

namespace JomoDB.Proofs

/-!
# Scan / range semantics over the abstract leaf chain (Cluster E)

The abstract counterpart of `Tree.scanRange` (design
`03-b-link-tree.md` §8): the scan locates the leaf for `lo` by the
move-right discipline, then walks right collecting entries with
`lo ≤ key < hi`, stopping once a leaf lies entirely at or after
`hi`.  At the chain level of `Proofs/TreeCorrect.lean` (an
arbitrary `[o : LinOrder α]`), the model of that walk is the
sorted filter of the concatenation, `absScan` below.

What is proved:

* `absScan_eq` — the definition, restated (the inventory's first
  item is definitional).
* `absScan_leafwise` — the scan is the concatenation of the
  per-leaf filters, in chain order (filter/flatten commutation).
* `absScan_append`, `absScan_singleton` — the segment algebra the
  decomposition uses.
* `absScan_before_start` — leaves before the located start leaf
  (`locateLeaf leaves lo`) contribute nothing: every key in them
  is `< lo` (`locateLeaf_before`).
* `absScan_after_end` — leaves after the located end leaf
  (`locateLeaf leaves hi`) contribute nothing: every key in them
  is `≥ hi` (the hi-bound analogue, via `locateLeaf_spec` at `hi`
  plus the cross-leaf order of `ChainInv`).
* `absScan_sorted` — the scan result is strictly sorted under
  `ChainInv` (the inventory's third item).

PARKED (round 3 snapshot, 2026-11-30): the following statements
were drafted by the Cluster E worker but their proofs were
incomplete when the round was snapshotted; they are recorded
as unchecked items in TODO-PROOF.md (Stage 2, Cluster E
remainders) with their exact signatures, and are NOT in this
file: `mem_flatten_take_mono`, `locateLeaf_mono`, `list_window`,
`absScan_window`, `absScan_decomp_single`, `absScan_decomp`,
`filter_lt_eq_takeWhile`, `filter_ge_eq_dropWhile`,
`filter_scanPred`, `absScan_start_leaf`, `absScan_end_leaf`
(the window/decomposition forms of the scan and the
takeWhile/dropWhile prefix/suffix forms on a sorted leaf).

Everything is over the abstract chain, like `TreeCorrect`; the
IO-level refinement of `Tree.scanRange` itself is Cluster D /
Stage 5/6 work, not claimed here.
-/

section Scan

variable {α β : Type} [DecidableEq α] [o : LinOrder α]

local infix:50 " <ₒ " => LinOrder.lt
local infix:50 " ≤ₒ " => LinOrder.le

/-- The scan predicate: `lo ≤ key < hi`, as a Bool (the form
`Tree.scanRange`'s per-cell test takes). -/
def scanPred (lo hi : α) (e : α × β) : Bool :=
  o.leB lo e.1 && o.ltB e.1 hi

/-- Abstract scan over the leaf chain: the model of `scanRange`.
(Cluster E, item 1 — the definition as given in the inventory.) -/
def absScan (leaves : List (List (α × β))) (lo hi : α) :
    List (α × β) :=
  leaves.flatten.filter (fun e => o.leB lo e.1 && o.ltB e.1 hi)

/-- The definition, restated: `absScan` is the filter of the
concatenation.  (Definitional, as the inventory notes; the real
content is the per-leaf and decomposition forms below.) -/
theorem absScan_eq (leaves : List (List (α × β))) (lo hi : α)
    (_hInv : ChainInv leaves) :
    absScan leaves lo hi =
      leaves.flatten.filter (fun e => o.leB lo e.1 && o.ltB e.1 hi) :=
  rfl

/-- Filter distributes over flatten, leaf by leaf. -/
theorem filter_flatten (leaves : List (List (α × β)))
    (p : α × β → Bool) :
    (leaves.map (fun leaf => leaf.filter p)).flatten =
      leaves.flatten.filter p := by
  induction leaves with
  | nil => rfl
  | cons leaf leaves ih =>
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, ih,
      List.filter_append]

/-- **Per-leaf form of the scan**: the scan is the concatenation,
in chain order, of the per-leaf filters. -/
theorem absScan_leafwise (leaves : List (List (α × β))) (lo hi : α) :
    absScan leaves lo hi =
      (leaves.map (fun leaf =>
        leaf.filter (fun e => o.leB lo e.1 && o.ltB e.1 hi))).flatten :=
  (filter_flatten leaves _).symm

/-- The scan of a concatenation of chains is the concatenation of
the scans (segment algebra for the decomposition). -/
theorem absScan_append (A B : List (List (α × β))) (lo hi : α) :
    absScan (A ++ B) lo hi = absScan A lo hi ++ absScan B lo hi := by
  unfold absScan
  rw [List.flatten_append, List.filter_append]

/-- The scan of a one-leaf chain is that leaf's filter. -/
theorem absScan_singleton (leaf : List (α × β)) (lo hi : α) :
    absScan [leaf] lo hi =
      leaf.filter (fun e => o.leB lo e.1 && o.ltB e.1 hi) := by
  simp [absScan]

/-- A chain all of whose leaves filter to nothing scans to
nothing. -/
theorem absScan_eq_nil_of_forall {L : List (List (α × β))}
    (lo hi : α)
    (h : ∀ leaf ∈ L,
      leaf.filter (fun e => o.leB lo e.1 && o.ltB e.1 hi) = []) :
    absScan L lo hi = [] := by
  rw [absScan_leafwise]
  induction L with
  | nil => rfl
  | cons leaf L ih =>
    rw [List.map_cons, List.flatten_cons,
      h leaf List.mem_cons_self,
      ih (fun leaf' hleaf' =>
        h leaf' (List.mem_cons_of_mem leaf hleaf')), List.nil_append]

/-- Filtering a list by a predicate no element satisfies is the
empty list. -/
theorem filter_eq_nil_of_forall {l : List (α × β)} {p : α × β → Bool}
    (h : ∀ e ∈ l, p e = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.filter_cons, h e List.mem_cons_self,
      Bool.false_eq_true, ite_false]
    exact ih (fun e' he' => h e' (List.mem_cons_of_mem e he'))

/-- Filtering a list by a predicate every element satisfies is
the list itself. -/
theorem filter_eq_self_of_forall {l : List (α × β)} {p : α × β → Bool}
    (h : ∀ e ∈ l, p e = true) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.filter_cons, h e List.mem_cons_self, ite_true]
    rw [ih (fun e' he' => h e' (List.mem_cons_of_mem e he'))]

/-- **Skip fact, start side.**  Leaves before the located start
leaf contribute nothing to the scan: every key in them is
`< lo` (that is `locateLeaf_before`), so the `lo ≤ key` half of
the scan predicate fails on every entry. -/
theorem absScan_before_start {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) (lo hi : α) :
    absScan (leaves.take (locateLeaf leaves lo)) lo hi = [] := by
  apply absScan_eq_nil_of_forall
  intro leaf hleaf
  apply filter_eq_nil_of_forall
  intro e he
  have hlt : e.1 <ₒ lo := locateLeaf_before hInv lo leaf hleaf e he
  have hle : ¬ (o.leB lo e.1 = true) := by
    intro hb
    have h1 : lo ≤ₒ e.1 := o.leB_iff.mp hb
    exact o.lt_irrefl _ (o.lt_of_lt_of_le hlt h1)
  show (o.leB lo e.1 && o.ltB e.1 hi) = false
  rw [Bool.eq_false_iff.mpr hle]
  rfl

/-- Every leaf of a `ChainInv` chain, named by index, is itself
sorted. -/
theorem pairwise_getElem_of_chainInv {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) {j : Nat} (hj : j < leaves.length) :
    (leaves[j]'hj).Pairwise (fun a b => a.1 <ₒ b.1) := by
  have hdecomp := flatten_decomp leaves j hj
  have hflat : leaves.flatten.Pairwise (fun a b => a.1 <ₒ b.1) :=
    hInv
  rw [hdecomp] at hflat
  have h2 := pairwise_drop ((leaves.take j).flatten.length) hflat
  rw [List.append_assoc, List.drop_left] at h2
  have h3 := pairwise_take (leaves[j]'hj).length h2
  rwa [List.take_left] at h3

/-- **Skip fact, end side (hi-bound analogue of
`locateLeaf_before`).**  Leaves after the located end leaf
contribute nothing: the located end leaf contains a key
`≥ hi` (or there is nothing after it at all), and every key in a
later leaf exceeds that key by the cross-leaf order of
`ChainInv`, so the `key < hi` half of the scan predicate fails
on every entry there. -/
theorem absScan_after_end {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) (hne : leaves ≠ []) (lo hi : α) :
    absScan (leaves.drop (locateLeaf leaves hi + 1)) lo hi = [] := by
  cases hspec : locateLeaf_spec hne hi with
  | inr h =>
    rw [h]
    rfl
  | inl h =>
    obtain ⟨leaf_i, hhead, e₀, he₀, hk₀⟩ := h
    have hj : locateLeaf leaves hi < leaves.length :=
      locateLeaf_lt leaves hi hne
    have hleaf_i : leaf_i = leaves[locateLeaf leaves hi]'hj := by
      have h2 : leaves[locateLeaf leaves hi]? = some leaf_i := by
        rw [← List.head?_drop]
        exact hhead
      rw [List.getElem?_eq_getElem hj] at h2
      exact (Option.some.inj h2).symm
    apply absScan_eq_nil_of_forall
    intro leaf hleaf
    apply filter_eq_nil_of_forall
    intro e he
    -- e₀ (in the located end leaf) is below e (in a later leaf).
    have hdecomp := flatten_decomp leaves (locateLeaf leaves hi) hj
    have hflat : leaves.flatten.Pairwise (fun a b => a.1 <ₒ b.1) :=
      hInv
    rw [hdecomp] at hflat
    have hmem₀ : e₀ ∈ (leaves.take (locateLeaf leaves hi)).flatten ++
        leaves[locateLeaf leaves hi]'hj :=
      List.mem_append_right _ (hleaf_i ▸ he₀)
    have hmem : e ∈ (leaves.drop (locateLeaf leaves hi + 1)).flatten :=
      List.mem_flatten.mpr ⟨leaf, hleaf, he⟩
    have hlt : e₀.1 <ₒ e.1 :=
      lt_of_mem_append_pairwise _ _ hflat e₀ hmem₀ e hmem
    have hge : hi ≤ₒ e.1 := o.le_trans hk₀ (o.le_of_lt hlt)
    have hnb : ¬ (o.ltB e.1 hi = true) := by
      intro hb
      have h1 : e.1 <ₒ hi := o.ltB_iff.mp hb
      exact o.lt_irrefl _ (o.lt_of_lt_of_le h1 hge)
    show (o.leB lo e.1 && o.ltB e.1 hi) = false
    rw [Bool.eq_false_iff.mpr hnb, Bool.and_false]

/-- The leaf-bound stop test is antitone in the target: if the
walk stops at `leaf` for `hi`, it stops there for every
`lo ≤ hi` too. -/
theorem leafBound_of_le {leaf : List (α × β)} {lo hi : α}
    (hle : lo ≤ₒ hi) (hb : leafBound leaf hi = true) :
    leafBound leaf lo = true := by
  cases hlast : leaf.getLast? with
  | none =>
    rw [leafBound, hlast] at hb
    cases hb
  | some e₀ =>
    have h1 : leafBound leaf hi = o.leB hi e₀.1 := by
      unfold leafBound
      rw [hlast]
    rw [h1] at hb
    have h2 : leafBound leaf lo = o.leB lo e₀.1 := by
      unfold leafBound
      rw [hlast]
    rw [h2]
    exact o.leB_iff.mpr (o.le_trans hle (o.leB_iff.mp hb))

/-- The window of a single located leaf is that leaf alone. -/
theorem take_one_drop_eq (L : List (List (α × β))) {i : Nat}
    (hi : i < L.length) : (L.drop i).take 1 = [L[i]'hi] := by
  rw [List.drop_eq_getElem_cons hi]
  rfl

/-- **The scan result is sorted** (Cluster E, item 3): under
`ChainInv` the concatenation is strictly sorted, and filtering
preserves the pairwise order (`pairwise_of_sublist` from
`TreeCorrect`). -/
theorem absScan_sorted (leaves : List (List (α × β))) (lo hi : α)
    (hInv : ChainInv leaves) :
    (absScan leaves lo hi).Pairwise (fun a b => a.1 <ₒ b.1) :=
  pairwise_of_sublist List.filter_sublist hInv

end Scan

end JomoDB.Proofs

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

LANDED (round 4, 2026-11-30): all of the above are now proved
below (`Remainders` section), discharging the TODO-PROOF.md
Stage 2 Cluster E remainder item. Two auxiliary lemmas were
added along the way (`mem_take_mono`, `window_split_three`).
The index-bound hypotheses that TODO-PROOF.md wrote schematically
as `·` are stated explicitly as `locateLeaf_lt` facts.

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

-- ------------------------------------------------------------------
-- Cluster E remainders (round-3 parked items, landed round 4):
-- window/decomposition forms of the scan and the takeWhile/dropWhile
-- prefix/suffix forms on a sorted leaf.
-- ------------------------------------------------------------------

/-- A leaf present in an early prefix-take is present in every later
prefix-take. -/
theorem mem_take_mono {L : List (List (α × β))} {i j : Nat} (hij : i ≤ j)
    {x : List (α × β)} (h : x ∈ L.take i) : x ∈ L.take j := by
  induction L generalizing i j with
  | nil => cases i <;> simp at h
  | cons a L ih =>
    cases i with
    | zero => cases h
    | succ i =>
      cases j with
      | zero => exact absurd hij (by omega)
      | succ j =>
        have hij' : i ≤ j := by omega
        simp only [List.take_succ_cons] at h ⊢
        cases List.mem_cons.mp h with
        | inl h' => rw [h']; exact List.mem_cons_self
        | inr h' => exact List.mem_cons_of_mem _ (ih hij' h')

/-- Membership in a flattened early prefix-take persists into every
later prefix-take's flatten. -/
theorem mem_flatten_take_mono {L : List (List (α × β))} {i j : Nat}
    (hij : i ≤ j) {e : α × β} (h : e ∈ (L.take i).flatten) :
    e ∈ (L.take j).flatten := by
  obtain ⟨leaf, hleaf, he⟩ := List.mem_flatten.mp h
  exact List.mem_flatten.mpr ⟨leaf, mem_take_mono hij hleaf, he⟩

/-- The located-leaf index is monotone in the target: a larger target
walks at least as far right.  Needs no sortedness — if the walk for
`lo` steps past a leaf (its bound test fails), the walk for `hi ≥ lo`
steps past it too, by the contrapositive of `leafBound_of_le`. -/
theorem locateLeaf_mono (leaves : List (List (α × β))) (lo hi : α)
    (hle : lo ≤ₒ hi) : locateLeaf leaves lo ≤ locateLeaf leaves hi := by
  induction leaves with
  | nil => exact Nat.zero_le _
  | cons leaf rest ih =>
    cases rest with
    | nil => exact Nat.le_refl _
    | cons leaf' rest' =>
      by_cases hb : leafBound leaf lo = true
      · have h0 : locateLeaf (leaf :: leaf' :: rest') lo = 0 := by
          rw [locateLeaf_cons_cons, if_pos hb]
        rw [h0]
        exact Nat.zero_le _
      · have hb' : ¬ (leafBound leaf hi = true) :=
          fun htrue => hb (leafBound_of_le hle htrue)
        have s1 : locateLeaf (leaf :: leaf' :: rest') lo =
            locateLeaf (leaf' :: rest') lo + 1 := by
          rw [locateLeaf_cons_cons, if_neg hb, Nat.add_comm]
        have s2 : locateLeaf (leaf :: leaf' :: rest') hi =
            locateLeaf (leaf' :: rest') hi + 1 := by
          rw [locateLeaf_cons_cons, if_neg hb', Nat.add_comm]
        rw [s1, s2]
        exact Nat.succ_le_succ ih

/-- A list is its prefix before `i`, the window `[i, j]`, and the
suffix after `j`. -/
theorem list_window (L : List (List (α × β))) {i j : Nat} (hij : i ≤ j)
    (hj : j < L.length) :
    L = L.take i ++ (L.drop i).take (j + 1 - i) ++ L.drop (j + 1) := by
  induction L generalizing i j with
  | nil => simp at hj
  | cons a L ih =>
    cases i with
    | zero =>
      have e : j + 1 - 0 = j + 1 := by omega
      simp only [List.take_zero, List.drop_zero, List.nil_append, e]
      exact (List.take_append_drop (j + 1) (a :: L)).symm
    | succ i =>
      cases j with
      | zero => exact absurd hij (by omega)
      | succ j =>
        have hij' : i ≤ j := by omega
        have hj' : j < L.length := by
          have hlen : (a :: L).length = L.length + 1 := rfl
          omega
        have e1 : j + 1 + 1 - (i + 1) = j + 1 - i := by omega
        have ih' := ih hij' hj'
        simp only [List.take_succ_cons, List.drop_succ_cons, e1,
          List.cons_append]
        rw [← ih']

/-- On a sorted leaf, filtering by `key < hi` is taking the prefix
while `key < hi`. -/
theorem filter_lt_eq_takeWhile (leaf : List (α × β))
    (hsorted : leaf.Pairwise (fun a b => a.1 <ₒ b.1)) (hi : α) :
    leaf.filter (fun e => o.ltB e.1 hi) =
      leaf.takeWhile (fun e => o.ltB e.1 hi) := by
  induction leaf with
  | nil => rfl
  | cons a rest ih =>
    have h' := (List.pairwise_cons.mp hsorted).2
    have ha := (List.pairwise_cons.mp hsorted).1
    by_cases h : o.ltB a.1 hi = true
    · simp only [List.filter_cons, List.takeWhile_cons, h, eq_self_iff_true,
        ite_true, ih h']
    · have hf : o.ltB a.1 hi = false := Bool.eq_false_iff.mpr h
      have hflt : rest.filter (fun e => o.ltB e.1 hi) = [] := by
        apply filter_eq_nil_of_forall
        intro e he
        have hnb : ¬ ((fun e => o.ltB e.1 hi) e = true) := by
          intro hb
          apply h
          exact o.ltB_true (o.lt_trans (ha e he) (o.ltB_iff.mp hb))
        exact Bool.eq_false_iff.mpr hnb
      simp only [List.filter_cons, List.takeWhile_cons, hf,
        Bool.false_eq_true, ite_false, hflt]

/-- On a sorted leaf, filtering by `lo ≤ key` is dropping the prefix
while `key < lo`. -/
theorem filter_ge_eq_dropWhile (leaf : List (α × β))
    (hsorted : leaf.Pairwise (fun a b => a.1 <ₒ b.1)) (lo : α) :
    leaf.filter (fun e => o.leB lo e.1) =
      leaf.dropWhile (fun e => o.ltB e.1 lo) := by
  induction leaf with
  | nil => rfl
  | cons a rest ih =>
    have h' := (List.pairwise_cons.mp hsorted).2
    have ha := (List.pairwise_cons.mp hsorted).1
    by_cases h : o.ltB a.1 lo = true
    · have hgef : o.leB lo a.1 = false :=
        Bool.eq_false_iff.mpr (by
          intro hb
          have h1 : a.1 <ₒ lo := o.ltB_iff.mp h
          have h2 : lo ≤ₒ a.1 := o.leB_iff.mp hb
          exact o.lt_irrefl _ (o.lt_of_lt_of_le h1 h2))
      simp only [List.filter_cons, List.dropWhile_cons, h, hgef,
        eq_self_iff_true, ite_true, Bool.false_eq_true, ite_false, ih h']
    · have hf : o.ltB a.1 lo = false := Bool.eq_false_iff.mpr h
      have hge : o.leB lo a.1 = true :=
        o.leB_iff.mpr (o.le_of_not_lt (fun hlt => h (o.ltB_true hlt)))
      have hrest : rest.filter (fun e => o.leB lo e.1) = rest := by
        apply filter_eq_self_of_forall
        intro e he
        exact o.leB_iff.mpr (o.le_trans
          (o.le_of_not_lt (fun hlt => h (o.ltB_true hlt)))
          (o.le_of_lt (ha e he)))
      simp only [List.filter_cons, List.dropWhile_cons, hge, hf,
        eq_self_iff_true, ite_true, Bool.false_eq_true, ite_false, hrest]

/-- The scan predicate filter is the `lo ≤ key` filter followed by the
`key < hi` filter. -/
theorem filter_scanPred (leaf : List (α × β)) (lo hi : α) :
    leaf.filter (fun e => o.leB lo e.1 && o.ltB e.1 hi) =
      (leaf.filter (fun e => o.leB lo e.1)).filter
        (fun e => o.ltB e.1 hi) := by
  have hcomm : leaf.filter (fun e => o.leB lo e.1 && o.ltB e.1 hi) =
      leaf.filter (fun e => o.ltB e.1 hi && o.leB lo e.1) := by
    apply List.filter_congr
    intro e _
    rw [Bool.and_comm]
  rw [hcomm, ← List.filter_filter]

/-- **Window form of the scan**: only the leaves between the located
start and end leaves (inclusive) contribute; the leaves before the
start (`absScan_before_start`) and after the end
(`absScan_after_end`) scan to nothing. -/
theorem absScan_window {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) (hne : leaves ≠ []) {lo hi : α}
    (hle : lo ≤ₒ hi) :
    absScan leaves lo hi =
      absScan ((leaves.drop (locateLeaf leaves lo)).take
        (locateLeaf leaves hi + 1 - locateLeaf leaves lo)) lo hi := by
  have hab : locateLeaf leaves lo ≤ locateLeaf leaves hi :=
    locateLeaf_mono leaves lo hi hle
  have hb : locateLeaf leaves hi < leaves.length :=
    locateLeaf_lt leaves hi hne
  have hwin := list_window leaves hab hb
  rw (occs := .pos [1]) [hwin]
  rw [absScan_append, absScan_append]
  rw [absScan_before_start hInv lo hi, absScan_after_end hInv hne lo hi,
    List.nil_append, List.append_nil]

/-- A multi-leaf window is its first leaf, the strictly interior
leaves, and its last leaf. -/
theorem window_split_three (L : List (List (α × β))) {a b : Nat}
    (hab : a < b) (hb : b < L.length) :
    (L.drop a).take (b + 1 - a) =
      [L[a]'(by omega)] ++
        (((L.drop (a + 1)).take (b - (a + 1))) ++ [L[b]'hb]) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + 1 + k := ⟨b - (a + 1), by omega⟩
  have ha : a < L.length := by omega
  have hM : k < (L.drop (a + 1)).length := by
    have hlen : (L.drop (a + 1)).length = L.length - (a + 1) :=
      List.length_drop
    omega
  have e1 : L.drop a = L[a]'ha :: L.drop (a + 1) :=
    List.drop_eq_getElem_cons ha
  have e2 : a + 1 + k + 1 - a = k + 1 + 1 := by omega
  have e3 : a + 1 + k - (a + 1) = k := by omega
  have helem : (L.drop (a + 1))[k]'hM = L[a + 1 + k]'(by omega) :=
    List.getElem_drop
  rw [e3, e1, e2, List.take_succ_cons,
    List.take_succ_eq_append_getElem hM, helem, List.cons_append,
    List.nil_append]

/-- **Single-leaf decomposition**: when both bounds locate to the
same leaf, the scan is that leaf's scan-predicate filter. -/
theorem absScan_decomp_single {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) (hne : leaves ≠ []) {lo hi : α}
    (hle : lo ≤ₒ hi) (hsame : locateLeaf leaves lo = locateLeaf leaves hi) :
    absScan leaves lo hi =
      (leaves[locateLeaf leaves lo]'(locateLeaf_lt leaves lo hne)).filter
        (fun e => o.leB lo e.1 && o.ltB e.1 hi) := by
  have hwin := absScan_window hInv hne hle
  rw [← hsame] at hwin
  have e : locateLeaf leaves lo + 1 - locateLeaf leaves lo = 1 := by omega
  rw [e, take_one_drop_eq _ (locateLeaf_lt leaves lo hne),
    absScan_singleton] at hwin
  exact hwin

/-- **Three-part decomposition**: when the bounds locate to different
leaves, the scan is the start leaf's filter, the scan of the strictly
interior leaves, and the end leaf's filter. -/
theorem absScan_decomp {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) (hne : leaves ≠ []) {lo hi : α}
    (hle : lo ≤ₒ hi) (hlt : locateLeaf leaves lo < locateLeaf leaves hi) :
    absScan leaves lo hi =
      (leaves[locateLeaf leaves lo]'(locateLeaf_lt leaves lo hne)).filter
        (fun e => o.leB lo e.1 && o.ltB e.1 hi) ++
      absScan ((leaves.drop (locateLeaf leaves lo + 1)).take
        (locateLeaf leaves hi - (locateLeaf leaves lo + 1))) lo hi ++
      (leaves[locateLeaf leaves hi]'(locateLeaf_lt leaves hi hne)).filter
        (fun e => o.leB lo e.1 && o.ltB e.1 hi) := by
  have hwin := absScan_window hInv hne hle
  have hsplit := window_split_three leaves hlt (locateLeaf_lt leaves hi hne)
  rw [hsplit, absScan_append, absScan_append, absScan_singleton,
    absScan_singleton] at hwin
  simp only [List.append_assoc] at hwin ⊢
  exact hwin

/-- **Start-leaf prefix/suffix form**: the start leaf's scan filter is
the `key < hi` filter of the leaf with the `key < lo` prefix dropped
(the interior subdivision the IO scan loop consumes). -/
theorem absScan_start_leaf {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) (hne : leaves ≠ []) (lo hi : α) :
    (leaves[locateLeaf leaves lo]'(locateLeaf_lt leaves lo hne)).filter
        (fun e => o.leB lo e.1 && o.ltB e.1 hi) =
      ((leaves[locateLeaf leaves lo]'(locateLeaf_lt leaves lo hne)).dropWhile
        (fun e => o.ltB e.1 lo)).filter (fun e => o.ltB e.1 hi) := by
  have hsorted := pairwise_getElem_of_chainInv hInv
    (locateLeaf_lt leaves lo hne)
  rw [filter_scanPred _ lo hi, filter_ge_eq_dropWhile _ hsorted lo]

/-- **End-leaf prefix form**: every key of the end leaf is at or above
`lo` (it exceeds a witness key of the start leaf at or above `lo` by
the cross-leaf order), so its scan filter is the `key < hi` prefix. -/
theorem absScan_end_leaf {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) (hne : leaves ≠ [])
    {lo hi : α} (hlt : locateLeaf leaves lo < locateLeaf leaves hi) :
    (leaves[locateLeaf leaves hi]'(locateLeaf_lt leaves hi hne)).filter
        (fun e => o.leB lo e.1 && o.ltB e.1 hi) =
      (leaves[locateLeaf leaves hi]'(locateLeaf_lt leaves hi hne)).takeWhile
        (fun e => o.ltB e.1 hi) := by
  have hb : locateLeaf leaves hi < leaves.length :=
    locateLeaf_lt leaves hi hne
  have ha : locateLeaf leaves lo < leaves.length :=
    locateLeaf_lt leaves lo hne
  have hsorted : (leaves[locateLeaf leaves hi]'hb).Pairwise
      (fun a b => a.1 <ₒ b.1) :=
    pairwise_getElem_of_chainInv hInv hb
  have hall : ∀ e ∈ leaves[locateLeaf leaves hi]'hb, o.leB lo e.1 = true := by
    intro e he
    have hspec := locateLeaf_spec hne lo
    have hne2 : leaves.drop (locateLeaf leaves lo + 1) ≠ [] := by
      intro hcon
      have hlen : (leaves.drop (locateLeaf leaves lo + 1)).length = 0 := by
        simp [hcon]
      have hlen2 : (leaves.drop (locateLeaf leaves lo + 1)).length =
          leaves.length - (locateLeaf leaves lo + 1) := List.length_drop
      omega
    cases hspec with
    | inr h => exact absurd h hne2
    | inl h =>
      obtain ⟨leaf_i, hhead, e₀, he₀, hk₀⟩ := h
      have hli : leaf_i = leaves[locateLeaf leaves lo]'ha := by
        have h2 : leaves[locateLeaf leaves lo]? = some leaf_i := by
          rw [← List.head?_drop]
          exact hhead
        rw [List.getElem?_eq_getElem ha] at h2
        exact (Option.some.inj h2).symm
      have hmem₀ : e₀ ∈ (leaves.take (locateLeaf leaves hi)).flatten := by
        apply List.mem_flatten.mpr
        refine ⟨leaves[locateLeaf leaves lo]'ha, ?_, hli ▸ he₀⟩
        have hsub : locateLeaf leaves lo + 1 ≤ locateLeaf leaves hi := by
          omega
        have h1 : leaves[locateLeaf leaves lo]'ha ∈
            leaves.take (locateLeaf leaves lo + 1) := by
          rw [List.take_succ_eq_append_getElem ha]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        exact mem_take_mono hsub h1
      have hdecomp := flatten_decomp leaves (locateLeaf leaves hi) hb
      have hlt' : e₀.1 <ₒ e.1 := by
        have hflat : leaves.flatten.Pairwise (fun a b => a.1 <ₒ b.1) := hInv
        rw [hdecomp, List.append_assoc] at hflat
        exact lt_of_mem_append_pairwise _ _ hflat e₀ hmem₀ e
          (List.mem_append_left _ he)
      exact o.leB_iff.mpr (o.le_trans hk₀ (o.le_of_lt hlt'))
  have hself : (leaves[locateLeaf leaves hi]'hb).filter
      (fun e => o.leB lo e.1) = leaves[locateLeaf leaves hi]'hb := by
    apply filter_eq_self_of_forall
    intro e he
    exact hall e he
  rw [filter_scanPred _ lo hi, hself, filter_lt_eq_takeWhile _ hsorted hi]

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

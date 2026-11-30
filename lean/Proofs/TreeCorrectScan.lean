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

Also proved (round 4, Cluster E remainders — the window /
decomposition forms of the scan and the takeWhile/dropWhile
prefix/suffix forms on a sorted leaf, with the exact signatures
recorded in TODO-PROOF.md, Stage 2, Cluster E remainders):
`mem_flatten_take_mono`, `locateLeaf_mono`, `list_window`,
`absScan_window`, `absScan_decomp_single`, `absScan_decomp`,
`filter_lt_eq_takeWhile`, `filter_ge_eq_dropWhile`,
`filter_scanPred`, `absScan_start_leaf`, `absScan_end_leaf`.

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

/-- Membership in a flattened prefix is monotone in the prefix
length. -/
theorem mem_flatten_take_mono {L : List (List (α × β))} {i j : Nat}
    (hij : i ≤ j) {e : α × β} (h : e ∈ (L.take i).flatten) :
    e ∈ (L.take j).flatten := by
  have h1 : (L.take j).take i = L.take i := by
    rw [List.take_take, Nat.min_eq_left hij]
  have hsplit : L.take j = L.take i ++ (L.take j).drop i := by
    rw [← h1]
    exact (List.take_append_drop i (L.take j)).symm
  rw [hsplit, List.flatten_append]
  exact List.mem_append_left _ h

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

/-- **Monotonicity of location.**  For `lo ≤ hi`, the leaf
located for `lo` is at or before the leaf located for `hi` —
the start leaf of a scan never lies right of its end leaf. -/
theorem locateLeaf_mono :
    ∀ (leaves : List (List (α × β))) (lo hi : α), lo ≤ₒ hi →
      locateLeaf leaves lo ≤ locateLeaf leaves hi := by
  intro leaves
  induction leaves with
  | nil => intro lo hi _; exact Nat.le_refl 0
  | cons leaf leaves ih =>
    intro lo hi hle
    cases leaves with
    | nil => exact Nat.le_refl 0
    | cons leaf' leaves' =>
      rw [locateLeaf_cons_cons, locateLeaf_cons_cons]
      by_cases hb : leafBound leaf hi
      · rw [if_pos (leafBound_of_le hle hb), if_pos hb]
        exact Nat.le_refl 0
      · rw [if_neg hb]
        by_cases hb' : leafBound leaf lo
        · rw [if_pos hb']
          exact Nat.zero_le _
        · rw [if_neg hb']
          exact Nat.add_le_add_left (ih lo hi hle) 1

/-- The list-level window identity behind the decomposition:
for `i ≤ j < L.length`, `L` splits as prefix ++ window ++ suffix
with window `(L.drop i).take (j + 1 - i)`. -/
theorem list_window (L : List (List (α × β))) {i j : Nat}
    (hij : i ≤ j) (hj : j < L.length) :
    L = L.take i ++ (L.drop i).take (j + 1 - i) ++ L.drop (j + 1) := by
  have h2 : (L.drop i).drop (j + 1 - i) = L.drop (j + 1) := by
    rw [List.drop_drop]
    congr 1
    omega
  have h1 : L.drop i = (L.drop i).take (j + 1 - i) ++ L.drop (j + 1) := by
    rw [← h2]
    exact (List.take_append_drop (j + 1 - i) (L.drop i)).symm
  calc L = L.take i ++ L.drop i := (List.take_append_drop i L).symm
    _ = L.take i ++ ((L.drop i).take (j + 1 - i) ++ L.drop (j + 1)) :=
        congrArg (fun x => L.take i ++ x) h1
    _ = L.take i ++ (L.drop i).take (j + 1 - i) ++ L.drop (j + 1) :=
        (List.append_assoc _ _ _).symm

/-- **Window form of the scan.**  For `lo ≤ hi` over a nonempty
`ChainInv` chain, the scan equals the scan of the window of
leaves from the located start leaf through the located end leaf:
everything before the window scans to nothing
(`absScan_before_start`) and everything after it scans to
nothing (`absScan_after_end`). -/
theorem absScan_window {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) (hne : leaves ≠ [])
    {lo hi : α} (hle : lo ≤ₒ hi) :
    absScan leaves lo hi =
      absScan ((leaves.drop (locateLeaf leaves lo)).take
        (locateLeaf leaves hi + 1 - locateLeaf leaves lo)) lo hi := by
  have hmono : locateLeaf leaves lo ≤ locateLeaf leaves hi :=
    locateLeaf_mono leaves lo hi hle
  have hj : locateLeaf leaves hi < leaves.length :=
    locateLeaf_lt leaves hi hne
  have hwin : absScan leaves lo hi =
      absScan (leaves.take (locateLeaf leaves lo) ++
        (leaves.drop (locateLeaf leaves lo)).take
          (locateLeaf leaves hi + 1 - locateLeaf leaves lo) ++
        leaves.drop (locateLeaf leaves hi + 1)) lo hi :=
    congrArg (fun L => absScan L lo hi) (list_window leaves hmono hj)
  rw [hwin, absScan_append, absScan_append, absScan_before_start hInv,
    absScan_after_end hInv hne, List.nil_append, List.append_nil]

/-- The window of a single located leaf is that leaf alone. -/
theorem take_one_drop_eq (L : List (List (α × β))) {i : Nat}
    (hi : i < L.length) : (L.drop i).take 1 = [L[i]'hi] := by
  rw [List.drop_eq_getElem_cons hi]
  rfl

/-- **Decomposition, single-leaf case.**  If both bounds locate
the same leaf, the whole scan is that leaf's filter: a suffix of
it (entries `≥ lo`) further cut to a prefix (entries `< hi`) —
see `absScan_start_leaf` / `filter_lt_eq_takeWhile`. -/
theorem absScan_decomp_single {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) (hne : leaves ≠ [])
    {lo hi : α} (hle : lo ≤ₒ hi)
    (hsame : locateLeaf leaves lo = locateLeaf leaves hi) :
    absScan leaves lo hi =
      (leaves[locateLeaf leaves lo]'(locateLeaf_lt leaves lo hne)).filter
        (fun e => o.leB lo e.1 && o.ltB e.1 hi) := by
  rw [absScan_window hInv hne hle]
  have hjlo : locateLeaf leaves lo < leaves.length :=
    locateLeaf_lt leaves lo hne
  have h1 : (leaves.drop (locateLeaf leaves lo)).take
        (locateLeaf leaves hi + 1 - locateLeaf leaves lo) =
      [leaves[locateLeaf leaves lo]'hjlo] := by
    have hlen : locateLeaf leaves hi + 1 - locateLeaf leaves lo = 1 := by
      omega
    rw [hlen]
    exact take_one_drop_eq leaves hjlo
  rw [h1, absScan_singleton]

/-- **Decomposition, two-sided case.**  If the end leaf is
strictly right of the start leaf, the scan is: the start leaf's
filter, then the scan of the whole middle leaves, then the end
leaf's filter — the chain form of design §8's walk (collect a
suffix of the located start leaf, take whole leaves while the
high key stays below `hi`, stop inside the end leaf). -/
theorem absScan_decomp {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) (hne : leaves ≠ [])
    {lo hi : α} (hle : lo ≤ₒ hi)
    (hlt : locateLeaf leaves lo < locateLeaf leaves hi) :
    absScan leaves lo hi =
      (leaves[locateLeaf leaves lo]'(locateLeaf_lt leaves lo hne)).filter
        (fun e => o.leB lo e.1 && o.ltB e.1 hi) ++
      absScan ((leaves.drop (locateLeaf leaves lo + 1)).take
        (locateLeaf leaves hi - (locateLeaf leaves lo + 1))) lo hi ++
      (leaves[locateLeaf leaves hi]'(locateLeaf_lt leaves hi hne)).filter
        (fun e => o.leB lo e.1 && o.ltB e.1 hi) := by
  have hi_lt : locateLeaf leaves lo < leaves.length :=
    locateLeaf_lt leaves lo hne
  have hj_lt : locateLeaf leaves hi < leaves.length :=
    locateLeaf_lt leaves hi hne
  rw [absScan_window hInv hne (lo := lo) (hi := hi) hle]
  -- The window splits as [start] ++ middle ++ [end].
  have hwin : (leaves.drop (locateLeaf leaves lo)).take
        (locateLeaf leaves hi + 1 - locateLeaf leaves lo) =
      [leaves[locateLeaf leaves lo]'hi_lt] ++
        (leaves.drop (locateLeaf leaves lo + 1)).take
          (locateLeaf leaves hi - (locateLeaf leaves lo + 1)) ++
        [leaves[locateLeaf leaves hi]'hj_lt] := by
    have hdrop : leaves.drop (locateLeaf leaves lo) =
        leaves[locateLeaf leaves lo]'hi_lt ::
          leaves.drop (locateLeaf leaves lo + 1) :=
      List.drop_eq_getElem_cons hi_lt
    have htake : locateLeaf leaves hi + 1 - locateLeaf leaves lo =
        (locateLeaf leaves hi - (locateLeaf leaves lo + 1)) + 1 + 1 := by
      omega
    rw [hdrop, htake, List.take_succ_cons]
    have hn : locateLeaf leaves hi - (locateLeaf leaves lo + 1) <
        (leaves.drop (locateLeaf leaves lo + 1)).length := by
      rw [List.length_drop]
      omega
    have hget : (leaves.drop (locateLeaf leaves lo + 1))[locateLeaf leaves hi - (locateLeaf leaves lo + 1)]'hn = leaves[locateLeaf leaves hi]'hj_lt := by
      rw [List.getElem_drop]
      congr 1
      omega
    have hmid : (leaves.drop (locateLeaf leaves lo + 1)).take
          (locateLeaf leaves hi - (locateLeaf leaves lo + 1) + 1) =
        (leaves.drop (locateLeaf leaves lo + 1)).take
          (locateLeaf leaves hi - (locateLeaf leaves lo + 1)) ++
          [leaves[locateLeaf leaves hi]'hj_lt] := by
      rw [List.take_succ_eq_append_getElem hn, hget]
    rw [hmid, List.cons_append, List.nil_append]
    rfl
  rw [hwin, absScan_append, absScan_append, absScan_singleton,
    absScan_singleton]

/-- On a sorted leaf, filtering by `key < hi` yields a *prefix*
of the leaf: exactly `takeWhile`.  (Once one entry is `≥ hi`,
every later entry is too, by sortedness.) -/
theorem filter_lt_eq_takeWhile :
    ∀ (leaf : List (α × β)),
      leaf.Pairwise (fun a b => a.1 <ₒ b.1) → ∀ (hi : α),
      leaf.filter (fun e => o.ltB e.1 hi) =
        leaf.takeWhile (fun e => o.ltB e.1 hi) := by
  intro leaf
  induction leaf with
  | nil => intro _ hi; rfl
  | cons e leaf ih =>
    intro hp hi
    have hp' := (List.pairwise_cons.mp hp).2
    have ha := (List.pairwise_cons.mp hp).1
    by_cases h : e.1 <ₒ hi
    · rw [List.filter_cons, List.takeWhile_cons, if_pos (o.ltB_true h),
        if_pos (o.ltB_true h), ih hp' hi]
    · rw [List.filter_cons, List.takeWhile_cons,
        if_neg (o.ltB_not_true h), if_neg (o.ltB_not_true h)]
      exact filter_eq_nil_of_forall (fun y hy => by
        have hlt : e.1 <ₒ y.1 := ha y hy
        exact Bool.eq_false_iff.mpr (o.ltB_not_true (fun hyhi =>
          h (o.lt_trans hlt hyhi))))

/-- On a sorted leaf, filtering by `lo ≤ key` yields a *suffix*
of the leaf: exactly `dropWhile (key < lo)`.  (Entries below
`lo` form a prefix, by sortedness.) -/
theorem filter_ge_eq_dropWhile :
    ∀ (leaf : List (α × β)),
      leaf.Pairwise (fun a b => a.1 <ₒ b.1) → ∀ (lo : α),
      leaf.filter (fun e => o.leB lo e.1) =
        leaf.dropWhile (fun e => o.ltB e.1 lo) := by
  intro leaf
  induction leaf with
  | nil => intro _ lo; rfl
  | cons e leaf ih =>
    intro hp lo
    have hp' := (List.pairwise_cons.mp hp).2
    have ha := (List.pairwise_cons.mp hp).1
    by_cases h : e.1 <ₒ lo
    · have hb2 : ¬ (o.leB lo e.1 = true) := fun hb => by
        have h1 : lo ≤ₒ e.1 := o.leB_iff.mp hb
        exact o.lt_irrefl _ (o.lt_of_lt_of_le h h1)
      rw [List.filter_cons, List.dropWhile_cons, if_neg hb2,
        if_pos (o.ltB_true h), ih hp' lo]
    · rw [List.filter_cons, List.dropWhile_cons,
        if_pos (o.leB_iff.mpr (o.le_of_not_lt h)),
        if_neg (o.ltB_not_true h)]
      have hrest : leaf.filter (fun e => o.leB lo e.1) = leaf :=
        filter_eq_self_of_forall (fun y hy => by
          have hlt : e.1 <ₒ y.1 := ha y hy
          exact o.leB_iff.mpr
            (o.le_trans (o.le_of_not_lt h) (o.le_of_lt hlt)))
      rw [hrest]

/-- The combined scan filter is the `lo`-filter followed by the
`hi`-filter (`List.filter_filter`, with the predicate in
`absScan`'s exact `&&` shape). -/
theorem filter_scanPred (leaf : List (α × β)) (lo hi : α) :
    leaf.filter (fun e => o.leB lo e.1 && o.ltB e.1 hi) =
      (leaf.filter (fun e => o.leB lo e.1)).filter
        (fun e => o.ltB e.1 hi) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  rw [Bool.and_comm]

/-- **Start-leaf suffix form.**  The located start leaf's scan
contribution is a suffix of the leaf — its entries from the
first key `≥ lo` on — further filtered by `key < hi`. -/
theorem absScan_start_leaf {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) (hne : leaves ≠ []) (lo hi : α) :
    (leaves[locateLeaf leaves lo]'(locateLeaf_lt leaves lo hne)).filter
        (fun e => o.leB lo e.1 && o.ltB e.1 hi) =
      ((leaves[locateLeaf leaves lo]'(locateLeaf_lt leaves lo hne)).dropWhile
        (fun e => o.ltB e.1 lo)).filter (fun e => o.ltB e.1 hi) := by
  have hp := pairwise_getElem_of_chainInv hInv
    (locateLeaf_lt leaves lo hne)
  rw [filter_scanPred, filter_ge_eq_dropWhile _ hp lo]

/-- **End-leaf prefix form.**  When the end leaf is strictly
right of the start leaf, every key in it is `≥ lo` (it exceeds a
key `≥ lo` in the start leaf, by the cross-leaf order), so its
scan contribution is a *prefix* of the leaf: `takeWhile
(key < hi)`. -/
theorem absScan_end_leaf {leaves : List (List (α × β))}
    (hInv : ChainInv leaves) (hne : leaves ≠ [])
    {lo hi : α}
    (hlt : locateLeaf leaves lo < locateLeaf leaves hi) :
    (leaves[locateLeaf leaves hi]'(locateLeaf_lt leaves hi hne)).filter
        (fun e => o.leB lo e.1 && o.ltB e.1 hi) =
      (leaves[locateLeaf leaves hi]'(locateLeaf_lt leaves hi hne)).takeWhile
        (fun e => o.ltB e.1 hi) := by
  have hi_lt : locateLeaf leaves lo < leaves.length :=
    locateLeaf_lt leaves lo hne
  have hj_lt : locateLeaf leaves hi < leaves.length :=
    locateLeaf_lt leaves hi hne
  have hp := pairwise_getElem_of_chainInv hInv hj_lt
  -- Every key of the end leaf is ≥ lo.
  have hge : ∀ e ∈ leaves[locateLeaf leaves hi]'hj_lt, lo ≤ₒ e.1 := by
    cases hspec : locateLeaf_spec hne lo with
    | inr h =>
      -- The start leaf is the last leaf, contradicting hlt.
      exfalso
      have hlen := congrArg List.length h
      rw [List.length_drop, List.length_nil] at hlen
      omega
    | inl h =>
      obtain ⟨leaf_i, hhead, e₀, he₀, hk₀⟩ := h
      have hleaf_i : leaf_i = leaves[locateLeaf leaves lo]'hi_lt := by
        have h2 : leaves[locateLeaf leaves lo]? = some leaf_i := by
          rw [← List.head?_drop]
          exact hhead
        rw [List.getElem?_eq_getElem hi_lt] at h2
        exact (Option.some.inj h2).symm
      intro e he
      -- e₀ ∈ (take hi).flatten, e ∈ the end leaf at index hi.
      have hdecomp := flatten_decomp leaves (locateLeaf leaves hi) hj_lt
      have hflat : leaves.flatten.Pairwise (fun a b => a.1 <ₒ b.1) :=
        hInv
      rw [hdecomp] at hflat
      have hmem₀ : e₀ ∈ (leaves.take (locateLeaf leaves hi)).flatten := by
        have h1 : e₀ ∈ (leaves.take (locateLeaf leaves lo + 1)).flatten := by
          have hdec := flatten_decomp leaves (locateLeaf leaves lo) hi_lt
          have htake : (leaves.take (locateLeaf leaves lo + 1)).flatten =
              (leaves.take (locateLeaf leaves lo)).flatten ++
                leaves[locateLeaf leaves lo]'hi_lt := by
            rw [List.take_succ_eq_append_getElem hi_lt, List.flatten_append,
              List.flatten_cons, List.flatten_nil, List.append_nil]
          rw [htake]
          exact List.mem_append_right _ (hleaf_i ▸ he₀)
        exact mem_flatten_take_mono (by omega) h1
      rw [List.append_assoc] at hflat
      have hlt2 : e₀.1 <ₒ e.1 :=
        lt_of_mem_append_pairwise _ _ hflat e₀ hmem₀ e
          (List.mem_append_left _ he)
      exact o.le_trans hk₀ (o.le_of_lt hlt2)
  have hfilter : (leaves[locateLeaf leaves hi]'hj_lt).filter
        (fun e => o.leB lo e.1 && o.ltB e.1 hi) =
      (leaves[locateLeaf leaves hi]'hj_lt).filter
        (fun e => o.ltB e.1 hi) := by
    apply List.filter_congr
    intro e he
    have hb : o.leB lo e.1 = true := o.leB_iff.mpr (hge e he)
    rw [hb, Bool.true_and]
  rw [hfilter, filter_lt_eq_takeWhile _ hp hi]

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

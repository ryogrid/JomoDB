import Proofs.TreeCorrect

namespace JomoDB.Proofs

/-!
# `compareBytes` is a linear order (Stage 2, Cluster B)

`JomoDB.compareBytes` (`JomoDB/Tree.lean`) is a memcmp-style
lexicographic comparison over unsigned bytes returning `-1`, `0`
or `1`: it scans the common prefix with early exit on the first
differing byte and otherwise orders by length.  This module proves
that it is a linear order, packaged as the explicit `LinOrder`
structure of `Proofs/TreeCorrect.lean` (`compareLinOrder`), and
ties the `KeyLt`/`KeyLe` predicates of `Proofs/TreeInv.lean` to it
(`keyLt_compareLinOrder`, `keyLe_compareLinOrder`, both true by
definition since `KeyLt`/`KeyLe` are stated directly through
`compareBytes`).

Proof route.  The loop is a `for i in [0:n]` loop with early
`return`s inside `Id.run`; after `unfold compareBytes` it is a
`forIn` over `List.range' 0 [:n].size` with `ForInStep.done` exits
(via `Std.Legacy.Range.forIn_eq_forIn_range'`, following the route
of `Proofs/Crc.lean`).  It is characterized by the structural
recursion `scanLoop` (`forIn_scanLoop`, by induction on the fuel
with `List.range'_succ` / `List.forIn_cons`), then identified with
the list-lexicographic comparison `lexCmp` of the byte lists
`blist a = a.data.toList` (`compareBytes_eq_lexCmp`, via the
loop-part bridge `scanLoop_lexLoop` and the size tiebreak
`tailCmp_lexLoop`).  All order laws are proved on `lexCmp` by list
induction, using only `UInt8`-to-`Nat` order facts (this
toolchain's `omega` does not see through `UInt8` comparisons, so
the bridge facts are stated explicitly; `>` is definitionally the
flipped `<`, which the `rfl` bridges below rely on).

Falsification note: no claim below needed weakening.  The one
subtle spot is the loop invariant of `scanLoop_lexLoop`: it must
be the equality `s + k = min ...` (fuel exactly covering the
common prefix), not `≤` — with `≤` the zero-fuel case is false
(the scan reports `none` while the lists may still differ).
-/

-- ------------------------------------------------------------------
-- UInt8 order toolbox (through `Nat`, definitionally: `x < y` on
-- `UInt8` unfolds to `x.toNat < y.toNat`).
-- ------------------------------------------------------------------

/-- Irreflexivity, through `Nat.lt_irrefl`. -/
theorem u8_lt_irrefl (x : UInt8) : ¬ x < x :=
  fun h => Nat.lt_irrefl x.toNat h

/-- Transitivity, through `Nat.lt_trans`. -/
theorem u8_lt_trans {x y z : UInt8} (h1 : x < y) (h2 : y < z) : x < z :=
  Nat.lt_trans h1 h2

/-- Asymmetry, via `omega` on the `toNat` projections. -/
theorem u8_lt_asymm {x y : UInt8} (h1 : x < y) : ¬ y < x := by
  intro h2
  have h1' : x.toNat < y.toNat := h1
  have h2' : y.toNat < x.toNat := h2
  omega

/-- Trichotomy, through `Nat.lt_trichotomy` and `UInt8.toNat_inj`. -/
theorem u8_trich (x y : UInt8) : x < y ∨ x = y ∨ y < x := by
  rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (UInt8.toNat_inj.mp h))
  · exact Or.inr (Or.inr h)

/-- Equality from the absence of `<` in both directions. -/
theorem u8_eq_of {x y : UInt8} (h1 : ¬ x < y) (h2 : ¬ y < x) : x = y := by
  rcases u8_trich x y with h | h | h
  · exact absurd h h1
  · exact h
  · exact absurd h h2

-- ------------------------------------------------------------------
-- List-lexicographic comparison and its order laws.
-- ------------------------------------------------------------------

/-- Lexicographic comparison of byte lists, mirroring
`compareBytes`: the first difference decides, otherwise the
shorter list is smaller.  Stated with `<` only (never `>`) so that
the `simp` dischargers below see syntactically uniform
conditions. -/
def lexCmp : List UInt8 → List UInt8 → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | x :: xs, y :: ys =>
    if x < y then -1 else if y < x then 1 else lexCmp xs ys

/-- `lexCmp` takes only the values `-1`, `0`, `1`. -/
theorem lexCmp_mem : ∀ (xs ys : List UInt8),
    lexCmp xs ys = -1 ∨ lexCmp xs ys = 0 ∨ lexCmp xs ys = 1 := by
  intro xs
  induction xs with
  | nil =>
    intro ys
    cases ys with
    | nil => simp [lexCmp]
    | cons y ys => simp [lexCmp]
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => simp [lexCmp]
    | cons y ys =>
      by_cases c1 : x < y <;> by_cases c2 : y < x <;> simp [lexCmp, c1, c2, ih]

/-- Reflexivity: every list compares equal to itself. -/
theorem lexCmp_self : ∀ (xs : List UInt8), lexCmp xs xs = 0 := by
  intro xs
  induction xs with
  | nil => simp [lexCmp]
  | cons x xs ih =>
    have h : ¬ x < x := u8_lt_irrefl x
    simp [lexCmp, h, ih]

/-- Swap negates the value. -/
theorem lexCmp_swap : ∀ (xs ys : List UInt8),
    lexCmp ys xs = -(lexCmp xs ys) := by
  intro xs
  induction xs with
  | nil =>
    intro ys
    cases ys with
    | nil => simp [lexCmp]
    | cons y ys => simp [lexCmp]
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => simp [lexCmp]
    | cons y ys =>
      by_cases c1 : x < y <;> by_cases c2 : y < x
      · exact absurd c2 (u8_lt_asymm c1)
      · simp [lexCmp, c1, c2]
      · simp [lexCmp, c1, c2]
      · simp only [lexCmp, c1, c2, ↓reduceIte]
        exact ih _

/-- Zero means equal. -/
theorem lexCmp_eq_zero : ∀ (xs ys : List UInt8), lexCmp xs ys = 0 → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => simp [lexCmp] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [lexCmp] at h
    | cons y ys =>
      simp only [lexCmp] at h
      by_cases c1 : x < y <;> by_cases c2 : y < x <;> simp only [c1, c2, ↓reduceIte] at h
      · omega
      · omega
      · omega
      · have e : x = y := u8_eq_of c1 c2
        subst e
        congr 1
        exact ih _ h

/-- Transitivity of `≤`.  Induction on both lists; the only
nontrivial case is cons-cons-cons, discharged by casing on all six
byte comparisons (`simp` reduces the `if`s) and closing each leaf
with either the induction hypothesis or `omega` on the `toNat`
projections (the six `Iff.rfl` bridges carry the case hypotheses
to `Nat`, which `omega` understands). -/
theorem lexCmp_le_trans : ∀ (xs ys zs : List UInt8),
    lexCmp xs ys ≤ 0 → lexCmp ys zs ≤ 0 → lexCmp xs zs ≤ 0 := by
  intro xs
  induction xs with
  | nil =>
    intro ys zs h1 h2
    cases ys with
    | nil => exact h2
    | cons y ys =>
      cases zs with
      | nil => simp [lexCmp]
      | cons z zs => simp [lexCmp]
  | cons x xs ih =>
    intro ys zs h1 h2
    cases ys with
    | nil =>
      simp only [lexCmp] at h1
      omega
    | cons y ys =>
      cases zs with
      | nil =>
        simp only [lexCmp] at h2
        omega
      | cons z zs =>
        simp only [lexCmp] at h1 h2 ⊢
        by_cases c1 : x < y <;> by_cases c2 : y < x <;>
          by_cases d1 : y < z <;> by_cases d2 : z < y <;>
          by_cases e1 : x < z <;> by_cases e2 : z < x <;>
          (simp only [c1, c2, d1, d2, e1, e2, ↓reduceIte] at h1 h2 ⊢;
           have e1' : x.toNat < y.toNat ↔ x < y := Iff.rfl;
           have e2' : y.toNat < x.toNat ↔ y < x := Iff.rfl;
           have e3' : y.toNat < z.toNat ↔ y < z := Iff.rfl;
           have e4' : z.toNat < y.toNat ↔ z < y := Iff.rfl;
           have e5' : x.toNat < z.toNat ↔ x < z := Iff.rfl;
           have e6' : z.toNat < x.toNat ↔ z < x := Iff.rfl;
           simp only [← e1', ← e2', ← e3', ← e4', ← e5', ← e6'] at c1 c2 d1 d2 e1 e2;
           (first
             | exact ih _ _ h1 h2
             | omega))

-- ------------------------------------------------------------------
-- The scan loop, as a structural recursion.
-- ------------------------------------------------------------------

/-- The loop part of `lexCmp`: `none` when one side runs out (the
size tiebreak is handled separately by `tailCmp`). -/
def lexLoop : List UInt8 → List UInt8 → Option Int
  | [], _ => none
  | _ :: _, [] => none
  | x :: xs, y :: ys =>
    if x < y then some (-1) else if y < x then some 1 else lexLoop xs ys

/-- Structural recursion mirroring `compareBytes`' scan loop: from
index `s` with fuel `k`, exit on the first differing byte.  The
second branch uses `>` exactly as the implementation does (it is
definitionally the flipped `<`). -/
def scanLoop (a b : ByteArray) : Nat → Nat → Option Int
  | _, 0 => none
  | s, k + 1 =>
    if a[s]! < b[s]! then some (-1)
    else if a[s]! > b[s]! then some 1
    else scanLoop a b (s + 1) k

/-- The `forIn` loop of `compareBytes` computes `scanLoop`. -/
theorem forIn_scanLoop (a b : ByteArray) (s k : Nat) :
    (forIn (List.range' s k 1) (none, ()) (fun (i : Nat) (__s : Option Int × Unit) =>
      if a[i]! < b[i]! then pure (ForInStep.done (some (-1), ()))
      else if a[i]! > b[i]! then pure (ForInStep.done (some 1, ()))
      else pure (ForInStep.yield (none, ()))) : Id (Option Int × Unit))
    = pure (scanLoop a b s k, ()) := by
  induction k generalizing s with
  | zero => simp [scanLoop]
  | succ k ih =>
    rw [List.range'_succ, List.forIn_cons]
    by_cases h1 : a[s]! < b[s]! <;> by_cases h2 : a[s]! > b[s]! <;>
      simp [h1, h2, scanLoop, ih]

-- ------------------------------------------------------------------
-- The size tiebreak.
-- ------------------------------------------------------------------

/-- The size tiebreak after the scan finds no difference.  The
second condition uses `>` exactly as the implementation does. -/
def tailCmp (la lb : Nat) : Option Int → Int
  | some r => r
  | none => if la < lb then -1 else if la > lb then 1 else 0

/-- `tailCmp` only looks at the relative order of the lengths. -/
theorem tailCmp_succ (n m : Nat) (o : Option Int) :
    tailCmp (n + 1) (m + 1) o = tailCmp n m o := by
  cases o with
  | some r => rfl
  | none =>
    have g1 : (n + 1 < m + 1) ↔ (n < m) := by constructor <;> intro h <;> omega
    have g2 : (n + 1 > m + 1) ↔ (n > m) := by constructor <;> intro h <;> omega
    simp only [tailCmp, g1, g2]

/-- The scan loop plus the size tiebreak is `lexCmp`. -/
theorem tailCmp_lexLoop : ∀ (xs ys : List UInt8),
    tailCmp xs.length ys.length (lexLoop xs ys) = lexCmp xs ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys
    cases ys with
    | nil =>
      have g1 : ¬ (0 : Nat) < 0 := by omega
      simp [tailCmp, lexLoop, lexCmp, g1]
    | cons y ys =>
      have g1 : 0 < ys.length + 1 := by omega
      simp [tailCmp, lexLoop, lexCmp, g1]
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil =>
      have g1 : ¬ xs.length + 1 < 0 := by omega
      have g2 : xs.length + 1 > 0 := by omega
      simp [tailCmp, lexLoop, lexCmp, g1, g2]
    | cons y ys =>
      by_cases h1 : x < y <;> by_cases h2 : y < x
      · simp [tailCmp, lexLoop, lexCmp, h1]
      · simp [tailCmp, lexLoop, lexCmp, h1]
      · simp [tailCmp, lexLoop, lexCmp, h1, h2]
      · simp only [List.length_cons]
        rw [tailCmp_succ]
        simp only [lexLoop, lexCmp, h1, h2, ↓reduceIte]
        exact ih _

-- ------------------------------------------------------------------
-- Bridge between `ByteArray` indexing and byte lists.
-- ------------------------------------------------------------------

/-- The byte list of a `ByteArray`, via its data array. -/
def blist (a : ByteArray) : List UInt8 := a.data.toList

/-- Lengths agree. -/
theorem blist_len (a : ByteArray) : (blist a).length = a.size :=
  Array.length_toList

/-- ByteArray indexing is array indexing of the data. -/
theorem byte_get_data (a : ByteArray) (i : Nat) (h : i < a.size) :
    a[i]'h = a.data[i]'h := by
  cases a with
  | mk data => rfl

/-- List indexing of `blist` is `get!` of the array. -/
theorem blist_getElem (a : ByteArray) (i : Nat) (h : i < (blist a).length) :
    (blist a)[i]'h = a[i]! := by
  have h' : i < a.size := by
    rw [← blist_len]
    exact h
  have e1 : a[i]! = a[i]'h' := getElem!_pos a i h'
  have e2 : a[i]'h' = a.data[i]'h' := byte_get_data a i h'
  have e3 : (blist a)[i]'h = a.data[i]'h' :=
    Array.getElem_toList (by rw [Array.length_toList]; exact h')
  rw [e1, e2]
  exact e3

/-- Dropping `s` bytes exposes `a[s]!` as the head. -/
theorem blist_drop_cons (a : ByteArray) (s : Nat) (h : s < a.size) :
    (blist a).drop s = a[s]! :: (blist a).drop (s + 1) := by
  have hlen : s < (blist a).length := by
    rw [blist_len]
    exact h
  rw [List.drop_eq_getElem_cons hlen, blist_getElem _ _ hlen]

-- ------------------------------------------------------------------
-- The scan loop computes the loop part of `lexCmp`.
-- ------------------------------------------------------------------

/-- The scan from `s` with exact fuel `min`-remaining computes the
loop part of `lexCmp` on the drops.  The invariant must be the
equality `s + k = min ...` (fuel exactly covering the common
prefix): with `≤` the zero-fuel case is false. -/
theorem scanLoop_lexLoop (a b : ByteArray) (s k : Nat)
    (hsk : s + k = min (blist a).length (blist b).length) :
    scanLoop a b s k = lexLoop ((blist a).drop s) ((blist b).drop s) := by
  induction k generalizing s with
  | zero =>
    have hs : s = min (blist a).length (blist b).length := by omega
    by_cases hle : (blist a).length ≤ (blist b).length
    · have e : min (blist a).length (blist b).length = (blist a).length := by omega
      have hle' : (blist a).length ≤ s := by omega
      have hdrop : (blist a).drop s = [] := List.drop_eq_nil_of_le hle'
      simp [scanLoop, lexLoop, hdrop]
    · have e : min (blist a).length (blist b).length = (blist b).length := by omega
      have hle' : (blist b).length ≤ s := by omega
      have hdrop : (blist b).drop s = [] := List.drop_eq_nil_of_le hle'
      rw [hdrop]
      cases (blist a).drop s with
      | nil => simp [scanLoop, lexLoop]
      | cons x l => simp [scanLoop, lexLoop]
  | succ k ih =>
    have hsa : s < (blist a).length := by omega
    have hsb : s < (blist b).length := by omega
    have ha : s < a.size := by
      rw [← blist_len]
      exact hsa
    have hb : s < b.size := by
      rw [← blist_len]
      exact hsb
    have ea := blist_drop_cons a s ha
    have eb := blist_drop_cons b s hb
    rw [ea, eb]
    simp only [scanLoop, lexLoop]
    have g : (a[s]! > b[s]!) = (b[s]! < a[s]!) := rfl
    simp only [g]
    by_cases h1 : a[s]! < b[s]! <;> by_cases h2 : b[s]! < a[s]!
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]
      exact ih (s + 1) (by omega)

/-- The full scan from `0` is the loop part on the whole lists. -/
theorem scanLoop_zero_eq (a b : ByteArray) :
    scanLoop a b 0 (min (blist a).length (blist b).length) =
      lexLoop (blist a) (blist b) := by
  have h := scanLoop_lexLoop a b 0 (min (blist a).length (blist b).length) (by omega)
  simpa [List.drop_zero] using h

-- ------------------------------------------------------------------
-- `compareBytes` is list-lexicographic comparison.
-- ------------------------------------------------------------------

/-- `compareBytes` is the scan plus the size tiebreak. -/
theorem compareBytes_eq_scan (a b : ByteArray) :
    compareBytes a b = tailCmp a.size b.size (scanLoop a b 0 (min a.size b.size)) := by
  unfold compareBytes
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsize : [:min a.size b.size].size = min a.size b.size := by
    show (min a.size b.size - 0 + 1 - 1) / 1 = min a.size b.size
    rw [Nat.div_one]
    omega
  rw [hsize, forIn_scanLoop]
  cases h : scanLoop a b 0 (min a.size b.size) <;> rfl

/-- `compareBytes` is `lexCmp` on the byte lists. -/
theorem compareBytes_eq_lexCmp (a b : ByteArray) :
    compareBytes a b = lexCmp (blist a) (blist b) := by
  have e1 := compareBytes_eq_scan a b
  have e2 := scanLoop_zero_eq a b
  have e3 := tailCmp_lexLoop (blist a) (blist b)
  rw [blist_len a, blist_len b] at e3
  have e4 : min a.size b.size = min (blist a).length (blist b).length := by
    rw [blist_len, blist_len]
  rw [e4, e2] at e1
  exact e1.trans e3

-- ------------------------------------------------------------------
-- Order laws for `compareBytes`, then the `LinOrder` instance.
-- ------------------------------------------------------------------

theorem cmpLe_refl (a : ByteArray) : compareBytes a a ≤ 0 := by
  have h : compareBytes a a = 0 := by
    rw [compareBytes_eq_lexCmp, lexCmp_self]
  omega

theorem cmpLe_trans {a b c : ByteArray} (h1 : compareBytes a b ≤ 0)
    (h2 : compareBytes b c ≤ 0) : compareBytes a c ≤ 0 := by
  rw [compareBytes_eq_lexCmp] at h1 h2 ⊢
  exact lexCmp_le_trans _ _ _ h1 h2

theorem cmpLe_antisymm {a b : ByteArray} (h1 : compareBytes a b ≤ 0)
    (h2 : compareBytes b a ≤ 0) : a = b := by
  rw [compareBytes_eq_lexCmp] at h1 h2
  have hswap := lexCmp_swap (blist a) (blist b)
  rcases lexCmp_mem (blist a) (blist b) with h | h | h
  · rw [h] at hswap
    omega
  · have e : blist a = blist b := lexCmp_eq_zero _ _ h
    have e2 : a.data = b.data := Array.toList_inj.mp (by simpa [blist] using e)
    exact ByteArray.ext e2
  · rw [h] at h1
    omega

theorem cmpLe_total (a b : ByteArray) :
    compareBytes a b ≤ 0 ∨ compareBytes b a ≤ 0 := by
  rw [compareBytes_eq_lexCmp a b, compareBytes_eq_lexCmp b a]
  have hswap := lexCmp_swap (blist a) (blist b)
  rcases lexCmp_mem (blist a) (blist b) with h | h | h
  · exact Or.inl (by rw [h]; omega)
  · exact Or.inl (by rw [h]; omega)
  · exact Or.inr (by rw [hswap, h]; omega)

theorem cmpLt_iff {a b : ByteArray} :
    compareBytes a b < 0 ↔ (compareBytes a b ≤ 0 ∧ ¬ compareBytes b a ≤ 0) := by
  rw [compareBytes_eq_lexCmp a b, compareBytes_eq_lexCmp b a]
  have hswap := lexCmp_swap (blist a) (blist b)
  rcases lexCmp_mem (blist a) (blist b) with h | h | h
  · rw [h] at hswap ⊢
    rw [hswap]
    decide
  · rw [h] at hswap ⊢
    rw [hswap]
    decide
  · rw [h] at hswap ⊢
    rw [hswap]
    decide

/-- `compareBytes` is a decidable linear order on `ByteArray`. -/
@[instance_reducible]
def compareLinOrder : LinOrder ByteArray where
  lt a b := compareBytes a b < 0
  le a b := compareBytes a b ≤ 0
  ltB a b := decide (compareBytes a b < 0)
  leB a b := decide (compareBytes a b ≤ 0)
  ltB_iff := by
    intro a b
    show decide (compareBytes a b < 0) = true ↔ compareBytes a b < 0
    simp only [decide_eq_true_eq]
  leB_iff := by
    intro a b
    show decide (compareBytes a b ≤ 0) = true ↔ compareBytes a b ≤ 0
    simp only [decide_eq_true_eq]
  le_refl := by
    intro a
    exact cmpLe_refl a
  le_trans := by
    intro a b c h1 h2
    exact cmpLe_trans h1 h2
  le_antisymm := by
    intro a b h1 h2
    exact cmpLe_antisymm h1 h2
  le_total := by
    intro a b
    exact cmpLe_total a b
  lt_iff := by
    intro a b
    exact cmpLt_iff

/-- `KeyLt` is `compareLinOrder.lt`, by definition. -/
theorem keyLt_compareLinOrder (a b : ByteArray) : KeyLt a b ↔ compareLinOrder.lt a b :=
  Iff.rfl

/-- `KeyLe` is `compareLinOrder.le`, by definition. -/
theorem keyLe_compareLinOrder (a b : ByteArray) : KeyLe a b ↔ compareLinOrder.le a b :=
  Iff.rfl

end JomoDB.Proofs

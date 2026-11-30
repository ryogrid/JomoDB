import Proofs.TreeInv
import Proofs.TreeCorrect

namespace JomoDB.Proofs

/-!
# The `compareBytes` order characterisation (Stage 2 remainder, Cluster B)

`Proofs/TreeInv.lean` orders keys by `KeyLt`/`KeyLe`, defined
directly from the implementation's `compareBytes`
(`JomoDB/Tree.lean`), while `Proofs/TreeCorrect.lean` proves its
chain and split results over an abstract `LinOrder` package.
This module discharges the recorded "order debt" between them:
it proves that `compareBytes` *is* a linear order and packages
it as a `LinOrder ByteArray` (`compareLinOrder`), with
`keyLt_compareLinOrder` / `keyLe_compareLinOrder` identifying
its relations with `KeyLt` / `KeyLe` definitionally.

## Route

`compareBytes` is memcmp: a scan over the common prefix (an
early-exit `forIn` loop over `[0 : min a.size b.size]`) followed
by the length tie-break.  The proof goes in three steps.

1.  `scanRes` is the loop state (the `Option Int` the loop
    accumulates), characterised by the recursion
    `scanRes_succ` (one `List.forIn_cons` step), and
    `compareBytes_eq_scan` identifies `compareBytes` with
    `scanRes` at `0` plus the length tie-break.  (The top-level
    `do` of `compareBytes` elaborates its `return`s through
    `Break.runK.match_1`; after unfolding the `Id` monad the
    remaining goal is closed by `split <;> simp_all`.)
2.  `lexCmp` is lexicographic comparison of byte *lists*, and
    `scanRes_finish_eq_lexCmp` (induction on the remaining scan
    length, invariant `i + k = min a.size b.size`) identifies
    the scan-plus-tie-break with `lexCmp` of the suffixes.
    Hence `compareBytes_eq_lexCmp`:
    `compareBytes a b = lexCmp a.data.toList b.data.toList`.
3.  The order theory is proved for `lexCmp` by list induction
    (`lexCmp_self`, `lexCmp_neg`, `lexCmp_eq_zero`,
    `lexCmp_le_trans` — the last by a head-case analysis in
    which the only non-vacuous, non-immediate case is equal
    heads, where it recurses) and transported to `compareBytes`
    along step 2.  Byte comparisons are decided on `UInt8.toNat`
    (`omega` does not see through `UInt8`'s `<` directly).

No statement sketched for this cluster turned out false, so the
falsification protocol has nothing to record here: reflexivity,
antisymmetry (via `compareBytes b a = - compareBytes a b` and
`compareBytes a b = 0 ↔ a = b`), totality and transitivity all
hold for the implementation's comparison as written.
-/

-- UInt8 helpers
theorem u8_lt_irrefl (x : UInt8) : ¬ x < x := by
  intro h; have h' : x.toNat < x.toNat := h; omega
theorem u8_not_lt_of_lt {x y : UInt8} (h : x < y) : ¬ y < x := by
  intro h2; have a : x.toNat < y.toNat := h; have b : y.toNat < x.toNat := h2; omega
theorem u8_lt_trans {x y z : UInt8} (h1 : x < y) (h2 : y < z) : x < z := by
  have a : x.toNat < y.toNat := h1; have b : y.toNat < z.toNat := h2
  show x.toNat < z.toNat; omega
theorem u8_eq_of_not_lt_not_gt {x y : UInt8} (h1 : ¬ x < y) (h2 : ¬ x > y) : x = y := by
  apply UInt8.toNat_inj.mp
  have a : ¬ x.toNat < y.toNat := h1
  have b : ¬ y.toNat < x.toNat := h2
  omega
theorem u8_not_lt_of_gt {x y : UInt8} (h : x > y) : ¬ x < y :=
  fun hlt => u8_not_lt_of_lt hlt h
theorem u8_lt_of_lt_of_eq {x y z : UInt8} (h1 : x < y) (h2 : y = z) : x < z := by
  have a : x.toNat < y.toNat := h1
  have b : y.toNat = z.toNat := congrArg UInt8.toNat h2
  show x.toNat < z.toNat; omega
theorem u8_lt_of_eq_of_lt {x y z : UInt8} (h1 : x = y) (h2 : y < z) : x < z := by
  have a : x.toNat = y.toNat := congrArg UInt8.toNat h1
  have b : y.toNat < z.toNat := h2
  show x.toNat < z.toNat; omega

-- lexCmp
def lexCmp : List UInt8 → List UInt8 → Int
  | [], [] => 0
  | [], _::_ => -1
  | _::_, [] => 1
  | x::xs, y::ys => if x < y then -1 else if x > y then 1 else lexCmp xs ys

theorem lexCmp_cons_cons (x y : UInt8) (xs ys : List UInt8) :
    lexCmp (x::xs) (y::ys) = if x < y then -1 else if x > y then 1 else lexCmp xs ys := rfl
theorem lexCmp_nil_cons (y : UInt8) (ys : List UInt8) : lexCmp [] (y::ys) = -1 := rfl
theorem lexCmp_cons_nil (x : UInt8) (xs : List UInt8) : lexCmp (x::xs) [] = 1 := rfl
theorem lexCmp_nil_nil : lexCmp [] [] = 0 := rfl

theorem lexCmp_cons_lt {x y : UInt8} {xs ys : List UInt8} (h : x < y) :
    lexCmp (x::xs) (y::ys) = -1 := by
  rw [lexCmp_cons_cons, ite_eq_left h]
theorem lexCmp_cons_gt {x y : UInt8} {xs ys : List UInt8} (h : x > y) :
    lexCmp (x::xs) (y::ys) = 1 := by
  rw [lexCmp_cons_cons, ite_eq_right (u8_not_lt_of_gt h), ite_eq_left h]
theorem lexCmp_cons_eq {x y : UInt8} {xs ys : List UInt8} (h : x = y) :
    lexCmp (x::xs) (y::ys) = lexCmp xs ys := by
  subst h
  rw [lexCmp_cons_cons, ite_eq_right (u8_lt_irrefl x), ite_eq_right (u8_lt_irrefl x)]

theorem lexCmp_self : ∀ (l : List UInt8), lexCmp l l = 0
  | [] => rfl
  | x::xs => by
    rw [lexCmp_cons_eq rfl, lexCmp_self xs]

theorem lexCmp_neg : ∀ (l m : List UInt8), lexCmp m l = - lexCmp l m
  | [], [] => rfl
  | [], _::_ => rfl
  | _::_, [] => rfl
  | x::xs, y::ys => by
    by_cases h1 : x < y
    · have e1 : lexCmp (x::xs) (y::ys) = -1 := lexCmp_cons_lt h1
      have e2 : lexCmp (y::ys) (x::xs) = 1 := lexCmp_cons_gt h1
      omega
    · by_cases h2 : x > y
      · have e1 : lexCmp (x::xs) (y::ys) = 1 := lexCmp_cons_gt h2
        have e2 : lexCmp (y::ys) (x::xs) = -1 := lexCmp_cons_lt h2
        omega
      · have hxy : x = y := u8_eq_of_not_lt_not_gt h1 h2
        rw [lexCmp_cons_eq hxy.symm, lexCmp_cons_eq hxy, lexCmp_neg xs ys]

theorem lexCmp_eq_zero : ∀ {l m : List UInt8}, lexCmp l m = 0 → l = m
  | [], [], _ => rfl
  | [], _::_, h => by rw [lexCmp_nil_cons] at h; exact absurd h (by decide)
  | _::_, [], h => by rw [lexCmp_cons_nil] at h; exact absurd h (by decide)
  | x::xs, y::ys, h => by
    by_cases h1 : x < y
    · rw [lexCmp_cons_lt h1] at h; exact absurd h (by decide)
    · by_cases h2 : x > y
      · rw [lexCmp_cons_gt h2] at h; exact absurd h (by decide)
      · have hxy : x = y := u8_eq_of_not_lt_not_gt h1 h2
        rw [lexCmp_cons_eq hxy] at h
        rw [hxy, lexCmp_eq_zero h]

theorem lexCmp_eq_zero_iff {l m : List UInt8} : lexCmp l m = 0 ↔ l = m :=
  ⟨fun h => lexCmp_eq_zero h, fun h => h ▸ lexCmp_self l⟩

theorem lexCmp_le_trans : ∀ {l m n : List UInt8},
    lexCmp l m ≤ 0 → lexCmp m n ≤ 0 → lexCmp l n ≤ 0 := by
  intro l
  induction l with
  | nil =>
    intro m n _ _
    cases n with
    | nil => rw [lexCmp_nil_nil]; decide
    | cons z zs => rw [lexCmp_nil_cons]; decide
  | cons x xs ih =>
    intro m n h1 h2
    cases m with
    | nil => rw [lexCmp_cons_nil] at h1; exact absurd h1 (by decide)
    | cons y ys =>
      cases n with
      | nil => rw [lexCmp_cons_nil] at h2; exact absurd h2 (by decide)
      | cons z zs =>
        by_cases hxy : x < y
        · rw [lexCmp_cons_lt hxy] at h1
          by_cases hyz : y < z
          · rw [lexCmp_cons_lt (u8_lt_trans hxy hyz)]; decide
          · by_cases hyz2 : y > z
            · rw [lexCmp_cons_gt hyz2] at h2; exact absurd h2 (by decide)
            · have hyz3 : y = z := u8_eq_of_not_lt_not_gt hyz hyz2
              rw [lexCmp_cons_lt (u8_lt_of_lt_of_eq hxy hyz3)]; decide
        · by_cases hxy2 : x > y
          · rw [lexCmp_cons_gt hxy2] at h1; exact absurd h1 (by decide)
          · have hxyeq : x = y := u8_eq_of_not_lt_not_gt hxy hxy2
            rw [lexCmp_cons_eq hxyeq] at h1
            by_cases hyz : y < z
            · rw [lexCmp_cons_lt (u8_lt_of_eq_of_lt hxyeq hyz)]; decide
            · by_cases hyz2 : y > z
              · rw [lexCmp_cons_gt hyz2] at h2; exact absurd h2 (by decide)
              · have hyzeq : y = z := u8_eq_of_not_lt_not_gt hyz hyz2
                rw [lexCmp_cons_eq hyzeq] at h2
                rw [lexCmp_cons_eq (hxyeq.trans hyzeq)]
                exact ih h1 h2

-- scanRes
def scanRes (a b : ByteArray) (i k : Nat) : Option Int :=
  (Id.run (forIn (List.range' i k) ((none, ()) : Option Int × Unit) (fun j _ =>
    let x := a[j]!; let y := b[j]!;
    if x < y then pure (ForInStep.done (some (-1), ()))
    else if x > y then pure (ForInStep.done (some 1, ()))
    else pure (ForInStep.yield (none, ()))))).1

theorem scanRes_zero (a b : ByteArray) (i : Nat) : scanRes a b i 0 = none := by
  unfold scanRes; simp

theorem scanRes_succ (a b : ByteArray) (i k : Nat) :
    scanRes a b i (k+1) =
      if a[i]! < b[i]! then some (-1)
      else if a[i]! > b[i]! then some 1
      else scanRes a b (i+1) k := by
  unfold scanRes
  rw [List.range'_succ]
  simp only [List.forIn_cons]
  by_cases h1 : a[i]! < b[i]!
  · simp [h1]
  · by_cases h2 : a[i]! > b[i]!
    · simp [h1, h2]
    · simp [h1, h2]

theorem compareBytes_eq_scan (a b : ByteArray) :
    compareBytes a b = match scanRes a b 0 (min a.size b.size) with
      | some r => r
      | none => if a.size < b.size then -1 else if a.size > b.size then 1 else 0 := by
  unfold compareBytes scanRes
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  simp only [Id.run, Bind.bind, Pure.pure]
  split <;> simp_all

theorem byteArray_getElem!_toList (a : ByteArray) (i : Nat) (h : i < a.size) :
    a[i]! = a.data.toList[i]'(by simpa using h) := by
  rw [getElem!_pos a i h]
  rfl

theorem scanRes_finish_eq_lexCmp (a b : ByteArray) :
    ∀ (k i : Nat), i + k = min a.size b.size →
      (match scanRes a b i k with
       | some r => r
       | none => if a.size < b.size then -1 else if a.size > b.size then 1 else 0)
      = lexCmp (a.data.toList.drop i) (b.data.toList.drop i) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [scanRes_zero]
    have hsa : a.data.size = a.size := rfl
    have hsb : b.data.size = b.size := rfl
    have hmin : i = min a.size b.size := by omega
    rcases Nat.lt_trichotomy a.size b.size with h | h | h
    · have hAi : a.data.toList.drop i = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [List.length_drop, Array.length_toList]
        omega
      obtain ⟨y, ys, hB⟩ : ∃ y ys, b.data.toList.drop i = y :: ys := by
        cases hB : b.data.toList.drop i with
        | nil =>
          have : (b.data.toList.drop i).length = 0 := by rw [hB]; rfl
          simp only [List.length_drop, Array.length_toList] at this
          omega
        | cons y ys => exact ⟨y, ys, rfl⟩
      rw [hAi, hB, lexCmp_nil_cons, ite_eq_left h]
    · have hAi : a.data.toList.drop i = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [List.length_drop, Array.length_toList]
        omega
      have hBi : b.data.toList.drop i = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [List.length_drop, Array.length_toList]
        omega
      rw [hAi, hBi, lexCmp_nil_nil, ite_eq_right (by omega : ¬ a.size < b.size),
        ite_eq_right (by omega : ¬ a.size > b.size)]
    · have hBi : b.data.toList.drop i = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [List.length_drop, Array.length_toList]
        omega
      obtain ⟨x, xs, hA⟩ : ∃ x xs, a.data.toList.drop i = x :: xs := by
        cases hA : a.data.toList.drop i with
        | nil =>
          have : (a.data.toList.drop i).length = 0 := by rw [hA]; rfl
          simp only [List.length_drop, Array.length_toList] at this
          omega
        | cons x xs => exact ⟨x, xs, rfl⟩
      rw [hA, hBi, lexCmp_cons_nil, ite_eq_right (by omega : ¬ a.size < b.size),
        ite_eq_left (by omega : a.size > b.size)]
  | succ k ih =>
    intro i hi
    have hai : i < a.size := by
      have : i < min a.size b.size := by omega
      omega
    have hbi : i < b.size := by
      have : i < min a.size b.size := by omega
      omega
    have hAdrop : a.data.toList.drop i =
        a.data.toList[i]'(by simpa using hai) :: a.data.toList.drop (i+1) :=
      List.drop_eq_getElem_cons (by simpa using hai)
    have hBdrop : b.data.toList.drop i =
        b.data.toList[i]'(by simpa using hbi) :: b.data.toList.drop (i+1) :=
      List.drop_eq_getElem_cons (by simpa using hbi)
    rw [← byteArray_getElem!_toList a i hai] at hAdrop
    rw [← byteArray_getElem!_toList b i hbi] at hBdrop
    rw [scanRes_succ]
    by_cases h1 : a[i]! < b[i]!
    · rw [ite_eq_left h1, hAdrop, hBdrop, lexCmp_cons_cons, ite_eq_left h1]
    · by_cases h2 : a[i]! > b[i]!
      · rw [ite_eq_right h1, ite_eq_left h2, hAdrop, hBdrop, lexCmp_cons_cons, ite_eq_right h1, ite_eq_left h2]
      · have hxy : a[i]! = b[i]! := u8_eq_of_not_lt_not_gt h1 h2
        rw [ite_eq_right h1, ite_eq_right h2, ih (i+1) (by omega), hAdrop, hBdrop,
          lexCmp_cons_eq hxy]

theorem compareBytes_eq_lexCmp (a b : ByteArray) :
    compareBytes a b = lexCmp a.data.toList b.data.toList := by
  rw [compareBytes_eq_scan,
    scanRes_finish_eq_lexCmp a b (min a.size b.size) 0 (by omega),
    List.drop_zero, List.drop_zero]

theorem compareBytes_self (a : ByteArray) : compareBytes a a = 0 := by
  rw [compareBytes_eq_lexCmp, lexCmp_self]

theorem compareBytes_neg (a b : ByteArray) :
    compareBytes b a = - compareBytes a b := by
  rw [compareBytes_eq_lexCmp, compareBytes_eq_lexCmp, lexCmp_neg]

theorem compareBytes_eq_zero_iff {a b : ByteArray} :
    compareBytes a b = 0 ↔ a = b := by
  constructor
  · intro h
    rw [compareBytes_eq_lexCmp] at h
    have hlist : a.data.toList = b.data.toList := lexCmp_eq_zero h
    have hdata : a.data = b.data := Array.toList_inj.mp hlist
    exact congrArg ByteArray.mk hdata
  · intro h; rw [h]; exact compareBytes_self b

theorem compareBytes_le_trans {a b c : ByteArray}
    (h1 : compareBytes a b ≤ 0) (h2 : compareBytes b c ≤ 0) :
    compareBytes a c ≤ 0 := by
  rw [compareBytes_eq_lexCmp] at h1 h2 ⊢
  exact lexCmp_le_trans h1 h2

-- LinOrder instance
@[instance_reducible]
def compareLinOrder : LinOrder ByteArray where
  lt := fun a b => compareBytes a b < 0
  le := fun a b => compareBytes a b ≤ 0
  ltB := fun a b => decide (compareBytes a b < 0)
  leB := fun a b => decide (compareBytes a b ≤ 0)
  ltB_iff := by
    intro a b
    exact decide_eq_true_iff
  leB_iff := by
    intro a b
    exact decide_eq_true_iff
  le_refl := by
    intro a
    show compareBytes a a ≤ 0
    rw [compareBytes_self]
    decide
  le_trans := by
    intro a b c h1 h2
    exact compareBytes_le_trans h1 h2
  le_antisymm := by
    intro a b h1 h2
    have hn := compareBytes_neg a b
    have hz : compareBytes a b = 0 := by omega
    exact compareBytes_eq_zero_iff.mp hz
  le_total := by
    intro a b
    have hn := compareBytes_neg a b
    by_cases h : compareBytes a b ≤ 0
    · exact Or.inl h
    · exact Or.inr (by omega)
  lt_iff := by
    intro a b
    have hn := compareBytes_neg a b
    constructor
    · intro h
      refine ⟨by omega, fun h2 => by omega⟩
    · intro h
      omega

theorem keyLt_compareLinOrder (a b : ByteArray) :
    KeyLt a b ↔ compareLinOrder.lt a b := Iff.rfl

theorem keyLe_compareLinOrder (a b : ByteArray) :
    KeyLe a b ↔ compareLinOrder.le a b := Iff.rfl

end JomoDB.Proofs

import JomoDB

namespace JomoDB.Proofs

/-!
Byte-level codec facts: UInt split/join identities, load/store round
trips on `ByteArray`, and the `Array UInt8` push-builder facts used by
the WAL record codec. Everything is proved from Lean core lemmas only
(no `sorry`, no extra axioms).
-/

-- ------------------------------------------------------------------
-- Nat helpers (testBit route)
-- ------------------------------------------------------------------

/-- Join a low part `x` (below `2^k`) with a high part `y` shifted by
`k`: the bitwise or is the arithmetic sum. -/
theorem nat_join {k x y : Nat} (hx : x < 2 ^ k) :
    x ||| (y <<< k) = x + 2 ^ k * y := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.add_comm x (2 ^ k * y), Nat.testBit_two_pow_mul_add _ hx]
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · simp [hi, show ¬ (i ≥ k) by omega]
  · have hx2 : x.testBit i = false :=
      Nat.testBit_lt_two_pow (by
        have h2 := Nat.pow_le_pow_right (show 0 < 2 by omega) (show k ≤ i by omega)
        omega)
    simp [hi, hx2, show i ≥ k by omega]

/-- Masking with `2^k - 1` is reduction mod `2^k`. -/
theorem nat_and_mask (n k : Nat) : n &&& (2 ^ k - 1) = n % 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Bool.and_comm]

-- ------------------------------------------------------------------
-- (a) UInt split/join identities
-- ------------------------------------------------------------------

theorem u16_join_toNat (x y : UInt8) :
    (x.toUInt16 ||| (y.toUInt16 <<< 8)).toNat = x.toNat + 256 * y.toNat := by
  have h8 : (8 : UInt16).toNat = 8 := rfl
  have hy : y.toNat < 256 := UInt8.toNat_lt y
  have hmod : (y.toNat <<< 8) % 65536 = y.toNat <<< 8 := by
    apply Nat.mod_eq_of_lt
    have e : y.toNat <<< 8 = 256 * y.toNat := by
      rw [Nat.shiftLeft_eq, show (2 ^ 8 : Nat) = 256 from rfl, Nat.mul_comm]
    omega
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, h8]
  rw [show (2 ^ 16 : Nat) = 65536 from rfl, hmod]
  have hx : x.toNat < 2 ^ 8 := UInt8.toNat_lt x
  exact nat_join hx

theorem u16_join_lo (x y : UInt8) :
    (x.toUInt16 ||| (y.toUInt16 <<< 8)).toUInt8 = x := by
  apply UInt8.toNat_inj.mp
  simp only [UInt16.toNat_toUInt8, u16_join_toNat]
  have hx : x.toNat < 256 := UInt8.toNat_lt x
  omega

theorem u16_join_hi (x y : UInt8) :
    ((x.toUInt16 ||| (y.toUInt16 <<< 8)) >>> 8).toUInt8 = y := by
  apply UInt8.toNat_inj.mp
  simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, u16_join_toNat]
  have h8 : (8 : UInt16).toNat = 8 := rfl
  rw [h8]
  have hx : x.toNat < 256 := UInt8.toNat_lt x
  have hy : y.toNat < 256 := UInt8.toNat_lt y
  have e : (x.toNat + 256 * y.toNat) >>> 8 = (x.toNat + 256 * y.toNat) / 256 :=
    Nat.shiftRight_eq_div_pow _ _
  rw [e]; omega

theorem u16_split_join (v : UInt16) :
    (v &&& 0xFF).toUInt8.toUInt16 |||
      (((v >>> 8) &&& 0xFF).toUInt8.toUInt16 <<< 8) = v := by
  apply UInt16.toNat_inj.mp
  have h255 : (255 : UInt16).toNat = 255 := rfl
  have h8 : (8 : UInt16).toNat = 8 := rfl
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16,
    UInt16.toNat_toUInt8, UInt16.toNat_and, UInt16.toNat_shiftRight, h255, h8]
  rw [show (8 % 16 : Nat) = 8 from rfl, show (2 ^ 8 : Nat) = 256 from rfl,
    show (2 ^ 16 : Nat) = 65536 from rfl]
  have hm1 : v.toNat &&& 255 = v.toNat % 256 := nat_and_mask v.toNat 8
  have hm2 : (v.toNat >>> 8) &&& 255 = (v.toNat >>> 8) % 256 :=
    nat_and_mask _ 8
  have hsr : v.toNat >>> 8 = v.toNat / 256 := Nat.shiftRight_eq_div_pow _ _
  rw [hm1, hm2, hsr]
  simp only [Nat.mod_mod]
  have hv : v.toNat < 65536 := UInt16.toNat_lt v
  have hB : (v.toNat / 256) % 256 < 256 := Nat.mod_lt _ (by omega)
  have hmod : (((v.toNat / 256) % 256) <<< 8) % 65536 =
      ((v.toNat / 256) % 256) <<< 8 := by
    apply Nat.mod_eq_of_lt
    have e : ((v.toNat / 256) % 256) <<< 8 = 256 * ((v.toNat / 256) % 256) := by
      rw [Nat.shiftLeft_eq, show (2 ^ 8 : Nat) = 256 from rfl, Nat.mul_comm]
    omega
  rw [hmod]
  have hjoin : v.toNat % 256 ||| (((v.toNat / 256) % 256) <<< 8) =
      v.toNat % 256 + 256 * ((v.toNat / 256) % 256) :=
    nat_join (k := 8) (Nat.mod_lt _ (by omega))
  rw [hjoin]
  have hdiv : v.toNat / 256 < 256 := by omega
  rw [Nat.mod_eq_of_lt hdiv]
  have hd := Nat.div_add_mod v.toNat 256
  omega

theorem u32_join_toNat (x y : UInt16) :
    (x.toUInt32 ||| (y.toUInt32 <<< 16)).toNat = x.toNat + 65536 * y.toNat := by
  have h16 : (16 : UInt32).toNat = 16 := rfl
  have hy : y.toNat < 65536 := UInt16.toNat_lt y
  have hmod : (y.toNat <<< 16) % 4294967296 = y.toNat <<< 16 := by
    apply Nat.mod_eq_of_lt
    have e : y.toNat <<< 16 = 65536 * y.toNat := by
      rw [Nat.shiftLeft_eq, show (2 ^ 16 : Nat) = 65536 from rfl, Nat.mul_comm]
    omega
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt16.toNat_toUInt32, h16]
  rw [show (2 ^ 32 : Nat) = 4294967296 from rfl, hmod]
  have hx : x.toNat < 2 ^ 16 := UInt16.toNat_lt x
  exact nat_join hx

theorem u32_join_lo (x y : UInt16) :
    (x.toUInt32 ||| (y.toUInt32 <<< 16)).toUInt16 = x := by
  apply UInt16.toNat_inj.mp
  simp only [UInt32.toNat_toUInt16, u32_join_toNat]
  have hx : x.toNat < 65536 := UInt16.toNat_lt x
  omega

theorem u32_join_hi (x y : UInt16) :
    ((x.toUInt32 ||| (y.toUInt32 <<< 16)) >>> 16).toUInt16 = y := by
  apply UInt16.toNat_inj.mp
  simp only [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight, u32_join_toNat]
  have h16 : (16 : UInt32).toNat = 16 := rfl
  rw [h16]
  have hx : x.toNat < 65536 := UInt16.toNat_lt x
  have hy : y.toNat < 65536 := UInt16.toNat_lt y
  have e : (x.toNat + 65536 * y.toNat) >>> 16 =
      (x.toNat + 65536 * y.toNat) / 65536 := Nat.shiftRight_eq_div_pow _ _
  rw [e]; omega

theorem u32_split_join (v : UInt32) :
    (v &&& 0xFFFF).toUInt16.toUInt32 |||
      (((v >>> 16) &&& 0xFFFF).toUInt16.toUInt32 <<< 16) = v := by
  apply UInt32.toNat_inj.mp
  have hm : (65535 : UInt32).toNat = 65535 := rfl
  have h16 : (16 : UInt32).toNat = 16 := rfl
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt16.toNat_toUInt32,
    UInt32.toNat_toUInt16, UInt32.toNat_and, UInt32.toNat_shiftRight, hm, h16]
  rw [show (16 % 32 : Nat) = 16 from rfl, show (2 ^ 16 : Nat) = 65536 from rfl,
    show (2 ^ 32 : Nat) = 4294967296 from rfl]
  have hm1 : v.toNat &&& 65535 = v.toNat % 65536 := nat_and_mask v.toNat 16
  have hm2 : (v.toNat >>> 16) &&& 65535 = (v.toNat >>> 16) % 65536 :=
    nat_and_mask _ 16
  have hsr : v.toNat >>> 16 = v.toNat / 65536 := Nat.shiftRight_eq_div_pow _ _
  rw [hm1, hm2, hsr]
  simp only [Nat.mod_mod]
  have hv : v.toNat < 4294967296 := UInt32.toNat_lt v
  have hmod : (((v.toNat / 65536) % 65536) <<< 16) % 4294967296 =
      ((v.toNat / 65536) % 65536) <<< 16 := by
    apply Nat.mod_eq_of_lt
    have e : ((v.toNat / 65536) % 65536) <<< 16 =
        65536 * ((v.toNat / 65536) % 65536) := by
      rw [Nat.shiftLeft_eq, show (2 ^ 16 : Nat) = 65536 from rfl, Nat.mul_comm]
    have hB : (v.toNat / 65536) % 65536 < 65536 := Nat.mod_lt _ (by omega)
    omega
  rw [hmod]
  have hjoin : v.toNat % 65536 ||| (((v.toNat / 65536) % 65536) <<< 16) =
      v.toNat % 65536 + 65536 * ((v.toNat / 65536) % 65536) :=
    nat_join (k := 16) (Nat.mod_lt _ (by omega))
  rw [hjoin]
  have hdiv : v.toNat / 65536 < 65536 := by omega
  rw [Nat.mod_eq_of_lt hdiv]
  have hd := Nat.div_add_mod v.toNat 65536
  omega

theorem u64_join_toNat (x y : UInt32) :
    (x.toUInt64 ||| (y.toUInt64 <<< 32)).toNat =
      x.toNat + 4294967296 * y.toNat := by
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hy : y.toNat < 4294967296 := UInt32.toNat_lt y
  have hmod : (y.toNat <<< 32) % 18446744073709551616 = y.toNat <<< 32 := by
    apply Nat.mod_eq_of_lt
    have e : y.toNat <<< 32 = 4294967296 * y.toNat := by
      rw [Nat.shiftLeft_eq, show (2 ^ 32 : Nat) = 4294967296 from rfl, Nat.mul_comm]
    omega
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, h32]
  rw [show (2 ^ 64 : Nat) = 18446744073709551616 from rfl, hmod]
  have hx : x.toNat < 2 ^ 32 := UInt32.toNat_lt x
  exact nat_join hx

theorem u64_join_lo (x y : UInt32) :
    (x.toUInt64 ||| (y.toUInt64 <<< 32)).toUInt32 = x := by
  apply UInt32.toNat_inj.mp
  simp only [UInt64.toNat_toUInt32, u64_join_toNat]
  have hx : x.toNat < 4294967296 := UInt32.toNat_lt x
  omega

theorem u64_join_hi (x y : UInt32) :
    ((x.toUInt64 ||| (y.toUInt64 <<< 32)) >>> 32).toUInt32 = y := by
  apply UInt32.toNat_inj.mp
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, u64_join_toNat]
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [h32]
  have hx : x.toNat < 4294967296 := UInt32.toNat_lt x
  have hy : y.toNat < 4294967296 := UInt32.toNat_lt y
  have e : (x.toNat + 4294967296 * y.toNat) >>> 32 =
      (x.toNat + 4294967296 * y.toNat) / 4294967296 :=
    Nat.shiftRight_eq_div_pow _ _
  rw [e]; omega

theorem u64_split_join (v : UInt64) :
    (v &&& 0xFFFFFFFF).toUInt32.toUInt64 |||
      (((v >>> 32) &&& 0xFFFFFFFF).toUInt32.toUInt64 <<< 32) = v := by
  apply UInt64.toNat_inj.mp
  have hm : (4294967295 : UInt64).toNat = 4294967295 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    UInt64.toNat_toUInt32, UInt64.toNat_and, UInt64.toNat_shiftRight, hm, h32]
  rw [show (32 % 64 : Nat) = 32 from rfl, show (2 ^ 32 : Nat) = 4294967296 from rfl,
    show (2 ^ 64 : Nat) = 18446744073709551616 from rfl]
  have hm1 : v.toNat &&& 4294967295 = v.toNat % 4294967296 :=
    nat_and_mask v.toNat 32
  have hm2 : (v.toNat >>> 32) &&& 4294967295 =
      (v.toNat >>> 32) % 4294967296 := nat_and_mask _ 32
  have hsr : v.toNat >>> 32 = v.toNat / 4294967296 :=
    Nat.shiftRight_eq_div_pow _ _
  rw [hm1, hm2, hsr]
  simp only [Nat.mod_mod]
  have hv : v.toNat < 18446744073709551616 := UInt64.toNat_lt v
  have hmod : (((v.toNat / 4294967296) % 4294967296) <<< 32) %
        18446744073709551616 =
      ((v.toNat / 4294967296) % 4294967296) <<< 32 := by
    apply Nat.mod_eq_of_lt
    have e : ((v.toNat / 4294967296) % 4294967296) <<< 32 =
        4294967296 * ((v.toNat / 4294967296) % 4294967296) := by
      rw [Nat.shiftLeft_eq, show (2 ^ 32 : Nat) = 4294967296 from rfl, Nat.mul_comm]
    have hB : (v.toNat / 4294967296) % 4294967296 < 4294967296 :=
      Nat.mod_lt _ (by omega)
    omega
  rw [hmod]
  have hjoin : v.toNat % 4294967296 |||
        (((v.toNat / 4294967296) % 4294967296) <<< 32) =
      v.toNat % 4294967296 + 4294967296 * ((v.toNat / 4294967296) % 4294967296) :=
    nat_join (k := 32) (Nat.mod_lt _ (by omega))
  rw [hjoin]
  have hdiv : v.toNat / 4294967296 < 4294967296 := by omega
  rw [Nat.mod_eq_of_lt hdiv]
  have hd := Nat.div_add_mod v.toNat 4294967296
  omega


-- ------------------------------------------------------------------
-- (b) Load/store round trips on ByteArray
-- ------------------------------------------------------------------

theorem size_storeU16 (img : ByteArray) (off : Nat) (v : UInt16) :
    (storeU16 img off v).size = img.size := by
  simp only [storeU16, ByteArray.size_set!]

theorem size_storeU32 (img : ByteArray) (off : Nat) (v : UInt32) :
    (storeU32 img off v).size = img.size := by
  simp only [storeU32, storeU16, ByteArray.size_set!]

theorem size_storeU64 (img : ByteArray) (off : Nat) (v : UInt64) :
    (storeU64 img off v).size = img.size := by
  simp only [storeU64, storeU32, storeU16, ByteArray.size_set!]

theorem getElem!_storeU16_ne (img : ByteArray) (off : Nat) (v : UInt16)
    (j : Nat) (h1 : j ≠ off) (h2 : j ≠ off + 1) :
    (storeU16 img off v)[j]! = img[j]! := by
  have h1' : off ≠ j := Ne.symm h1
  have h2' : off + 1 ≠ j := Ne.symm h2
  show ((img.set! off (v &&& 0xFF).toUInt8).set! (off + 1)
    ((v >>> 8) &&& 0xFF).toUInt8)[j]! = img[j]!
  rw [ByteArray.getElem!_set!_ne _ _ _ _ h2', ByteArray.getElem!_set!_ne _ _ _ _ h1']

theorem getElem!_storeU32_ne (img : ByteArray) (off : Nat) (v : UInt32)
    (j : Nat) (h : j < off ∨ off + 4 ≤ j) :
    (storeU32 img off v)[j]! = img[j]! := by
  have e1 : (storeU32 img off v)[j]! =
      (storeU16 img off (v &&& 0xFFFF).toUInt16)[j]! :=
    getElem!_storeU16_ne (storeU16 img off (v &&& 0xFFFF).toUInt16) (off + 2)
      ((v >>> 16) &&& 0xFFFF).toUInt16 j (by omega) (by omega)
  rw [e1]
  exact getElem!_storeU16_ne img off _ j (by omega) (by omega)

theorem getElem!_storeU64_ne (img : ByteArray) (off : Nat) (v : UInt64)
    (j : Nat) (h : j < off ∨ off + 8 ≤ j) :
    (storeU64 img off v)[j]! = img[j]! := by
  have hunfold : storeU64 img off v =
      storeU32 (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32) (off + 4)
        ((v >>> 32) &&& 0xFFFFFFFF).toUInt32 := rfl
  rw [hunfold]
  have e1 : (storeU32 (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32)
        (off + 4) ((v >>> 32) &&& 0xFFFFFFFF).toUInt32)[j]! =
      (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32)[j]! :=
    getElem!_storeU32_ne (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32)
      (off + 4) ((v >>> 32) &&& 0xFFFFFFFF).toUInt32 j (by omega)
  rw [e1]
  exact getElem!_storeU32_ne img off _ j (by omega)

theorem loadU16_storeU16 (img : ByteArray) (off : Nat) (v : UInt16)
    (h : off + 2 ≤ img.size) : loadU16 (storeU16 img off v) off = v := by
  have h1 : off < img.size := by omega
  have h2 : off + 1 < img.size := by omega
  have hne : off + 1 ≠ off := by omega
  have b0 : (storeU16 img off v)[off]! = (v &&& 0xFF).toUInt8 := by
    show ((img.set! off (v &&& 0xFF).toUInt8).set! (off + 1)
      ((v >>> 8) &&& 0xFF).toUInt8)[off]! = (v &&& 0xFF).toUInt8
    rw [ByteArray.getElem!_set!_ne _ _ _ _ hne,
      ByteArray.getElem!_set!_self _ _ _ h1]
  have b1 : (storeU16 img off v)[off + 1]! = ((v >>> 8) &&& 0xFF).toUInt8 := by
    show ((img.set! off (v &&& 0xFF).toUInt8).set! (off + 1)
      ((v >>> 8) &&& 0xFF).toUInt8)[off + 1]! = ((v >>> 8) &&& 0xFF).toUInt8
    exact ByteArray.getElem!_set!_self _ _ _
      (show off + 1 < (img.set! off (v &&& 0xFF).toUInt8).size by
        rw [ByteArray.size_set!]; omega)
  unfold loadU16
  rw [b0, b1]
  exact u16_split_join v

theorem loadU16_storeU16_ne (img : ByteArray) (off off₂ : Nat) (v : UInt16)
    (h : off + 2 ≤ off₂ ∨ off₂ + 2 ≤ off) :
    loadU16 (storeU16 img off₂ v) off = loadU16 img off := by
  have e0 : (storeU16 img off₂ v)[off]! = img[off]! :=
    getElem!_storeU16_ne img off₂ v off (by omega) (by omega)
  have e1 : (storeU16 img off₂ v)[off + 1]! = img[off + 1]! :=
    getElem!_storeU16_ne img off₂ v (off + 1) (by omega) (by omega)
  unfold loadU16
  rw [e0, e1]

theorem loadU16_storeU32_ne (img : ByteArray) (off off₂ : Nat) (v : UInt32)
    (h : off + 2 ≤ off₂ ∨ off₂ + 4 ≤ off) :
    loadU16 (storeU32 img off₂ v) off = loadU16 img off := by
  have e0 : (storeU32 img off₂ v)[off]! = img[off]! :=
    getElem!_storeU32_ne img off₂ v off (by omega)
  have e1 : (storeU32 img off₂ v)[off + 1]! = img[off + 1]! :=
    getElem!_storeU32_ne img off₂ v (off + 1) (by omega)
  unfold loadU16
  rw [e0, e1]

theorem loadU16_storeU32_lo (img : ByteArray) (off : Nat) (v : UInt32)
    (h : off + 4 ≤ img.size) :
    loadU16 (storeU32 img off v) off = (v &&& 0xFFFF).toUInt16 := by
  have step : loadU16 (storeU32 img off v) off =
      loadU16 (storeU16 img off (v &&& 0xFFFF).toUInt16) off :=
    loadU16_storeU16_ne _ _ _ _ (by omega)
  rw [step]
  exact loadU16_storeU16 _ _ _ (by omega)

theorem loadU16_storeU32_hi (img : ByteArray) (off : Nat) (v : UInt32)
    (h : off + 4 ≤ img.size) :
    loadU16 (storeU32 img off v) (off + 2) = ((v >>> 16) &&& 0xFFFF).toUInt16 := by
  have e : loadU16 (storeU32 img off v) (off + 2) =
      loadU16 (storeU16 (storeU16 img off (v &&& 0xFFFF).toUInt16) (off + 2)
        ((v >>> 16) &&& 0xFFFF).toUInt16) (off + 2) := rfl
  have hs1 : (storeU16 img off (v &&& 0xFFFF).toUInt16).size = img.size :=
    size_storeU16 _ _ _
  have hs2 : (storeU16 (storeU16 img off (v &&& 0xFFFF).toUInt16) (off + 2)
      ((v >>> 16) &&& 0xFFFF).toUInt16).size =
      (storeU16 img off (v &&& 0xFFFF).toUInt16).size := size_storeU16 _ _ _
  rw [e]
  exact loadU16_storeU16 _ _ _ (by omega)

theorem loadU32_storeU32 (img : ByteArray) (off : Nat) (v : UInt32)
    (h : off + 4 ≤ img.size) : loadU32 (storeU32 img off v) off = v := by
  have e0 := loadU16_storeU32_lo img off v h
  have e2 := loadU16_storeU32_hi img off v h
  unfold loadU32
  rw [e0, e2]
  exact u32_split_join v

theorem loadU32_storeU32_ne (img : ByteArray) (off off₂ : Nat) (v : UInt32)
    (h : off + 4 ≤ off₂ ∨ off₂ + 4 ≤ off) :
    loadU32 (storeU32 img off₂ v) off = loadU32 img off := by
  have e0 : loadU16 (storeU32 img off₂ v) off = loadU16 img off :=
    loadU16_storeU32_ne img off off₂ v (by omega)
  have e2 : loadU16 (storeU32 img off₂ v) (off + 2) = loadU16 img (off + 2) :=
    loadU16_storeU32_ne img (off + 2) off₂ v (by omega)
  unfold loadU32
  rw [e0, e2]

theorem loadU32_storeU64_lo (img : ByteArray) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ img.size) :
    loadU32 (storeU64 img off v) off = (v &&& 0xFFFFFFFF).toUInt32 := by
  have step : loadU32 (storeU64 img off v) off =
      loadU32 (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32) off :=
    loadU32_storeU32_ne _ _ _ _ (by omega)
  rw [step]
  exact loadU32_storeU32 _ _ _ (by omega)

theorem loadU32_storeU64_hi (img : ByteArray) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ img.size) :
    loadU32 (storeU64 img off v) (off + 4) =
      ((v >>> 32) &&& 0xFFFFFFFF).toUInt32 := by
  have e : loadU32 (storeU64 img off v) (off + 4) =
      loadU32 (storeU32 (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32)
        (off + 4) ((v >>> 32) &&& 0xFFFFFFFF).toUInt32) (off + 4) := rfl
  have hs1 : (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32).size = img.size :=
    size_storeU32 _ _ _
  have hs2 : (storeU32 (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32) (off + 4)
      ((v >>> 32) &&& 0xFFFFFFFF).toUInt32).size =
      (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32).size := size_storeU32 _ _ _
  rw [e]
  exact loadU32_storeU32 _ _ _ (by omega)

theorem loadU64_storeU64 (img : ByteArray) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ img.size) : loadU64 (storeU64 img off v) off = v := by
  have e0 := loadU32_storeU64_lo img off v h
  have e4 := loadU32_storeU64_hi img off v h
  unfold loadU64
  rw [e0, e4]
  exact u64_split_join v



-- ------------------------------------------------------------------
-- (c) Push-builder facts (Array UInt8 builders from LogRecord.lean)
-- ------------------------------------------------------------------

theorem pushU16_eq (a : Array UInt8) (v : UInt16) :
    pushU16 a v = (a.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8 :=
  rfl

theorem pushU32_eq (a : Array UInt8) (v : UInt32) :
    pushU32 a v = pushU16 (pushU16 a (v &&& 0xFFFF).toUInt16)
      ((v >>> 16) &&& 0xFFFF).toUInt16 :=
  rfl

theorem pushU64_eq (a : Array UInt8) (v : UInt64) :
    pushU64 a v = pushU32 (pushU32 a (v &&& 0xFFFFFFFF).toUInt32)
      ((v >>> 32) &&& 0xFFFFFFFF).toUInt32 :=
  rfl

/-- The `pushBytes` loop, after unfolding the range `forIn` into a
`List.foldl` over `List.range`. -/
theorem foldl_push_range (data : ByteArray) (a : Array UInt8) :
    ∀ n, n ≤ data.size →
      List.foldl (fun acc i => acc.push data[i]!) a (List.range n) =
        a ++ data.data.extract 0 n := by
  intro n
  induction n generalizing a with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hks : k < data.size := hk
    rw [List.range_succ, List.foldl_append, ih a (by omega),
      List.foldl_cons, List.foldl_nil]
    have e : data.data.extract 0 (k + 1) =
        (data.data.extract 0 k).push data[k]! := by
      have h1 : data.data.extract 0 (k + 1) =
          (data.data.extract 0 k).push data.data[k] :=
        Array.extract_succ_right (by omega) hks
      rw [h1]
      congr 1
      rw [getElem!_pos data k hks]
      rfl
    rw [e, Array.push_eq_append, Array.push_eq_append, Array.append_assoc]

theorem pushBytes_eq_append (a : Array UInt8) (data : ByteArray) :
    pushBytes a data = a ++ data.data := by
  have key : pushBytes a data =
      List.foldl (fun acc i => acc.push data[i]!) a (List.range data.size) := by
    unfold pushBytes
    simp only [Std.Legacy.Range.forIn_eq_forIn_range',
      List.forIn_pure_yield_eq_foldl]
    have hr : List.range' 0 [:data.size].size = List.range data.size := by
      rw [List.range'_eq_map_range]
      simp
    rw [hr]
    rfl
  rw [key, foldl_push_range data a data.size (Nat.le_refl _)]
  congr 1
  simp

theorem size_pushU16 (a : Array UInt8) (v : UInt16) :
    (pushU16 a v).size = a.size + 2 := by
  rw [pushU16_eq, Array.size_push, Array.size_push]

theorem size_pushU32 (a : Array UInt8) (v : UInt32) :
    (pushU32 a v).size = a.size + 4 := by
  rw [pushU32_eq, size_pushU16, size_pushU16]

theorem size_pushU64 (a : Array UInt8) (v : UInt64) :
    (pushU64 a v).size = a.size + 8 := by
  rw [pushU64_eq, size_pushU32, size_pushU32]

theorem size_pushBytes (a : Array UInt8) (d : ByteArray) :
    (pushBytes a d).size = a.size + d.size := by
  rw [pushBytes_eq_append, Array.size_append]
  rfl

theorem getElem!_pushU16_lt (a : Array UInt8) (v : UInt16) (i : Nat)
    (hi : i < a.size) : (pushU16 a v)[i]! = a[i]! := by
  rw [pushU16_eq]
  have hlt : i < ((a.push (v &&& 0xFF).toUInt8).push
      ((v >>> 8) &&& 0xFF).toUInt8).size := by
    rw [Array.size_push, Array.size_push]; omega
  rw [getElem!_pos ((a.push (v &&& 0xFF).toUInt8).push
      ((v >>> 8) &&& 0xFF).toUInt8) i hlt, getElem!_pos a i hi]
  exact (Array.getElem_push_lt (show i < (a.push (v &&& 0xFF).toUInt8).size by
    rw [Array.size_push]; omega)).trans (Array.getElem_push_lt hi)

theorem getElem!_pushU32_lt (a : Array UInt8) (v : UInt32) (i : Nat)
    (hi : i < a.size) : (pushU32 a v)[i]! = a[i]! := by
  rw [pushU32_eq,
    getElem!_pushU16_lt _ _ _ (show i < (pushU16 a (v &&& 0xFFFF).toUInt16).size by
      rw [size_pushU16]; omega),
    getElem!_pushU16_lt _ _ _ hi]

theorem getElem!_pushU64_lt (a : Array UInt8) (v : UInt64) (i : Nat)
    (hi : i < a.size) : (pushU64 a v)[i]! = a[i]! := by
  rw [pushU64_eq,
    getElem!_pushU32_lt _ _ _ (show i < (pushU32 a (v &&& 0xFFFFFFFF).toUInt32).size by
      rw [size_pushU32]; omega),
    getElem!_pushU32_lt _ _ _ hi]

theorem getElem!_pushBytes_lt (a : Array UInt8) (d : ByteArray) (i : Nat)
    (hi : i < a.size) : (pushBytes a d)[i]! = a[i]! := by
  rw [pushBytes_eq_append]
  have hlt : i < (a ++ d.data).size := by
    rw [Array.size_append]; omega
  rw [getElem!_pos (a ++ d.data) i hlt, getElem!_pos a i hi]
  exact Array.getElem_append_left hi

theorem getElem!_pushU16_fst (a : Array UInt8) (v : UInt16) :
    (pushU16 a v)[a.size]! = (v &&& 0xFF).toUInt8 := by
  rw [pushU16_eq]
  have hlt : a.size < ((a.push (v &&& 0xFF).toUInt8).push
      ((v >>> 8) &&& 0xFF).toUInt8).size := by
    rw [Array.size_push, Array.size_push]; omega
  rw [getElem!_pos ((a.push (v &&& 0xFF).toUInt8).push
    ((v >>> 8) &&& 0xFF).toUInt8) a.size hlt]
  exact (Array.getElem_push_lt (show a.size < (a.push (v &&& 0xFF).toUInt8).size by
    rw [Array.size_push]; omega)).trans Array.getElem_push_eq

theorem getElem!_pushU16_snd (a : Array UInt8) (v : UInt16) :
    (pushU16 a v)[a.size + 1]! = ((v >>> 8) &&& 0xFF).toUInt8 := by
  rw [pushU16_eq]
  have hlt : a.size + 1 < ((a.push (v &&& 0xFF).toUInt8).push
      ((v >>> 8) &&& 0xFF).toUInt8).size := by
    rw [Array.size_push, Array.size_push]; omega
  rw [getElem!_pos ((a.push (v &&& 0xFF).toUInt8).push
    ((v >>> 8) &&& 0xFF).toUInt8) (a.size + 1) hlt]
  have e : ((a.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8)[a.size + 1] =
      ((a.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8)[(a.push (v &&& 0xFF).toUInt8).size] := by
    congr 1
    rw [Array.size_push]
  rw [e]
  exact Array.getElem_push_eq

theorem pushImage_none (a : Array UInt8) : pushImage a none = a.push 0 := rfl

theorem pushImage_some (a : Array UInt8) (v : ByteArray) :
    pushImage a (some v) =
      pushBytes (pushU16 (a.push 1) v.size.toUInt16) v := rfl

theorem size_pushImage_none (a : Array UInt8) :
    (pushImage a none).size = a.size + 1 := by
  rw [pushImage_none, Array.size_push]

theorem size_pushImage_some (a : Array UInt8) (v : ByteArray) :
    (pushImage a (some v)).size = a.size + v.size + 3 := by
  rw [pushImage_some, size_pushBytes, size_pushU16, Array.size_push]
  omega

theorem getElem!_pushImage_lt (a : Array UInt8) (img : Option ByteArray)
    (i : Nat) (hi : i < a.size) : (pushImage a img)[i]! = a[i]! := by
  cases img with
  | none =>
    rw [pushImage_none]
    have hlt : i < (a.push 0).size := by rw [Array.size_push]; omega
    rw [getElem!_pos (a.push 0) i hlt, getElem!_pos a i hi]
    exact Array.getElem_push_lt hi
  | some v =>
    rw [pushImage_some,
      getElem!_pushBytes_lt _ _ _ (show i < (pushU16 (a.push 1) v.size.toUInt16).size by
        rw [size_pushU16, Array.size_push]; omega),
      getElem!_pushU16_lt _ _ _ (show i < (a.push 1).size by
        rw [Array.size_push]; omega)]
    have hlt : i < (a.push 1).size := by rw [Array.size_push]; omega
    rw [getElem!_pos (a.push 1) i hlt, getElem!_pos a i hi]
    exact Array.getElem_push_lt hi

-- ------------------------------------------------------------------
-- (d) ByteArray append/extract bridges and load readback
-- ------------------------------------------------------------------

theorem mk_getElem! (a : Array UInt8) (i : Nat) :
    (⟨a⟩ : ByteArray)[i]! = a[i]! := by
  by_cases h : i < a.size
  · rw [getElem!_pos (⟨a⟩ : ByteArray) i h, getElem!_pos a i h]
    rfl
  · rw [getElem!_neg (⟨a⟩ : ByteArray) i (by exact h), getElem!_neg a i h]

theorem loadU16_pushU16 (a : Array UInt8) (v : UInt16) :
    loadU16 ⟨pushU16 a v⟩ a.size = v := by
  unfold loadU16
  rw [mk_getElem!, mk_getElem!, getElem!_pushU16_fst, getElem!_pushU16_snd]
  exact u16_split_join v

theorem loadU16_pushU32_lo (a : Array UInt8) (v : UInt32) :
    loadU16 ⟨pushU32 a v⟩ a.size = (v &&& 0xFFFF).toUInt16 := by
  unfold loadU16
  rw [mk_getElem!, mk_getElem!, pushU32_eq,
    getElem!_pushU16_lt _ _ _ (show a.size < (pushU16 a (v &&& 0xFFFF).toUInt16).size by
      rw [size_pushU16]; omega),
    getElem!_pushU16_lt _ _ _ (show a.size + 1 <
      (pushU16 a (v &&& 0xFFFF).toUInt16).size by rw [size_pushU16]; omega),
    getElem!_pushU16_fst, getElem!_pushU16_snd]
  exact u16_split_join _

theorem loadU16_pushU32_hi (a : Array UInt8) (v : UInt32) :
    loadU16 ⟨pushU32 a v⟩ (a.size + 2) = ((v >>> 16) &&& 0xFFFF).toUInt16 := by
  have hsz : (pushU16 a (v &&& 0xFFFF).toUInt16).size = a.size + 2 :=
    size_pushU16 _ _
  rw [← hsz, pushU32_eq]
  exact loadU16_pushU16 _ _

theorem loadU32_pushU32 (a : Array UInt8) (v : UInt32) :
    loadU32 ⟨pushU32 a v⟩ a.size = v := by
  unfold loadU32
  rw [loadU16_pushU32_lo, loadU16_pushU32_hi]
  exact u32_split_join v

theorem loadU16_pushU64_prefix (a : Array UInt8) (v : UInt64) (off : Nat)
    (h : off + 2 ≤ a.size + 4) :
    loadU16 ⟨pushU64 a v⟩ off =
      loadU16 ⟨pushU32 a (v &&& 0xFFFFFFFF).toUInt32⟩ off := by
  unfold loadU16
  rw [mk_getElem!, mk_getElem!, mk_getElem!, mk_getElem!, pushU64_eq,
    getElem!_pushU32_lt _ _ _ (show off < (pushU32 a (v &&& 0xFFFFFFFF).toUInt32).size by
      rw [size_pushU32]; omega),
    getElem!_pushU32_lt _ _ _ (show off + 1 <
      (pushU32 a (v &&& 0xFFFFFFFF).toUInt32).size by rw [size_pushU32]; omega)]

theorem loadU32_pushU64_lo (a : Array UInt8) (v : UInt64) :
    loadU32 ⟨pushU64 a v⟩ a.size = (v &&& 0xFFFFFFFF).toUInt32 := by
  unfold loadU32
  rw [loadU16_pushU64_prefix a v a.size (by omega),
    loadU16_pushU64_prefix a v (a.size + 2) (by omega)]
  exact loadU32_pushU32 _ _

theorem loadU32_pushU64_hi (a : Array UInt8) (v : UInt64) :
    loadU32 ⟨pushU64 a v⟩ (a.size + 4) =
      ((v >>> 32) &&& 0xFFFFFFFF).toUInt32 := by
  have hsz : (pushU32 a (v &&& 0xFFFFFFFF).toUInt32).size = a.size + 4 :=
    size_pushU32 _ _
  rw [← hsz, pushU64_eq]
  exact loadU32_pushU32 _ _

theorem loadU64_pushU64 (a : Array UInt8) (v : UInt64) :
    loadU64 ⟨pushU64 a v⟩ a.size = v := by
  unfold loadU64
  rw [loadU32_pushU64_lo, loadU32_pushU64_hi]
  exact u64_split_join v

theorem loadU16_of_pushBytes (a : Array UInt8) (d : ByteArray) (off : Nat)
    (h : off + 2 ≤ a.size) :
    loadU16 ⟨pushBytes a d⟩ off = loadU16 ⟨a⟩ off := by
  unfold loadU16
  rw [mk_getElem!, mk_getElem!, mk_getElem!, mk_getElem!,
    getElem!_pushBytes_lt _ _ _ (by omega), getElem!_pushBytes_lt _ _ _ (by omega)]

theorem loadU32_of_pushBytes (a : Array UInt8) (d : ByteArray) (off : Nat)
    (h : off + 4 ≤ a.size) :
    loadU32 ⟨pushBytes a d⟩ off = loadU32 ⟨a⟩ off := by
  unfold loadU32
  rw [loadU16_of_pushBytes a d off (by omega),
    loadU16_of_pushBytes a d (off + 2) (by omega)]

theorem loadU64_of_pushBytes (a : Array UInt8) (d : ByteArray) (off : Nat)
    (h : off + 8 ≤ a.size) :
    loadU64 ⟨pushBytes a d⟩ off = loadU64 ⟨a⟩ off := by
  unfold loadU64
  rw [loadU32_of_pushBytes a d off (by omega),
    loadU32_of_pushBytes a d (off + 4) (by omega)]

theorem getElem!_append_left (b₁ b₂ : ByteArray) (i : Nat) (hi : i < b₁.size) :
    (b₁ ++ b₂)[i]! = b₁[i]! := by
  have hlt : i < (b₁ ++ b₂).size := by
    rw [ByteArray.size_append]; omega
  rw [getElem!_pos (b₁ ++ b₂) i hlt, getElem!_pos b₁ i hi]
  exact ByteArray.getElem_append_left hi

theorem getElem!_append_right (b₁ b₂ : ByteArray) (j : Nat)
    (hj : b₁.size ≤ j) (hj2 : j - b₁.size < b₂.size) :
    (b₁ ++ b₂)[j]! = b₂[j - b₁.size]! := by
  have hlt : j < (b₁ ++ b₂).size := by
    rw [ByteArray.size_append]; omega
  rw [getElem!_pos (b₁ ++ b₂) j hlt, getElem!_pos b₂ (j - b₁.size) hj2,
    ByteArray.getElem_append_right hj]

theorem loadU16_append_left (b₁ b₂ : ByteArray) (off : Nat)
    (h : off + 2 ≤ b₁.size) :
    loadU16 (b₁ ++ b₂) off = loadU16 b₁ off := by
  unfold loadU16
  rw [getElem!_append_left _ _ _ (by omega), getElem!_append_left _ _ _ (by omega)]

theorem loadU16_append_right (b₁ b₂ : ByteArray) (i : Nat)
    (hi : i + 2 ≤ b₂.size) :
    loadU16 (b₁ ++ b₂) (b₁.size + i) = loadU16 b₂ i := by
  unfold loadU16
  rw [getElem!_append_right _ _ _ (by omega) (by omega),
    getElem!_append_right _ _ _ (by omega) (by omega),
    show b₁.size + i + 1 - b₁.size = i + 1 by omega]
  simp only [Nat.add_sub_cancel_left]

theorem loadU32_append_right_gen (b₁ b₂ : ByteArray) (i : Nat)
    (hi : i + 4 ≤ b₂.size) :
    loadU32 (b₁ ++ b₂) (b₁.size + i) = loadU32 b₂ i := by
  unfold loadU32
  rw [show b₁.size + i + 2 = b₁.size + (i + 2) from rfl,
    loadU16_append_right b₁ b₂ i (by omega),
    loadU16_append_right b₁ b₂ (i + 2) (by omega)]

theorem loadU32_append_right (b₁ b₂ : ByteArray) (h : 4 ≤ b₂.size) :
    loadU32 (b₁ ++ b₂) b₁.size = loadU32 b₂ 0 := by
  have e := loadU32_append_right_gen b₁ b₂ 0 h
  simpa using e


end JomoDB.Proofs

import JomoDB
import Proofs.Bytes
import Proofs.Crc
import Init.Internal.Order.While

namespace JomoDB.Proofs

/-!
Page codec facts: meta page encode/decode round trip, tree page
checksum sealing, and `TreePage.init` accessor round trips. Built on
the load/store facts of `Proofs.Bytes` and the CRC congruence facts
of `Proofs.Crc`, plus a local characterization of `copyRange`.
-/

-- ------------------------------------------------------------------
-- ByteArray extensionality and extract readback
-- ------------------------------------------------------------------

theorem byteArray_ext_of_getElem! {a b : ByteArray} (hsize : a.size = b.size)
    (h : ∀ i, i < a.size → a[i]! = b[i]!) : a = b := by
  apply ByteArray.ext
  apply Array.ext hsize
  intro i hi₁ hi₂
  have hh := h i hi₁
  rw [getElem!_pos a i hi₁, getElem!_pos b i hi₂] at hh
  exact hh

theorem extract_getElem! {b : ByteArray} {s e i : Nat}
    (h : i < (b.extract s e).size) : (b.extract s e)[i]! = b[s + i]! := by
  have hb : s + i < b.size := by
    rw [ByteArray.size_extract] at h
    omega
  rw [getElem!_pos (b.extract s e) i h, getElem!_pos b (s + i) hb]
  exact ByteArray.getElem_extract h

theorem extract_eq_of_getElem! {a b : ByteArray} {s e : Nat}
    (ha : e ≤ a.size) (hb : e ≤ b.size)
    (h : ∀ i, s ≤ i → i < e → a[i]! = b[i]!) :
    a.extract s e = b.extract s e := by
  apply byteArray_ext_of_getElem!
  · rw [ByteArray.size_extract, ByteArray.size_extract]
    omega
  · intro i hi
    rw [ByteArray.size_extract] at hi
    rw [extract_getElem! (show i < (a.extract s e).size by
          rw [ByteArray.size_extract]; omega),
      extract_getElem! (show i < (b.extract s e).size by
          rw [ByteArray.size_extract]; omega)]
    exact h (s + i) (by omega) (by omega)

-- ------------------------------------------------------------------
-- copyRange characterization (forIn → foldl, then induction)
-- ------------------------------------------------------------------

theorem copyRange_eq_foldl (src : ByteArray) (sOff : Nat) (dst : ByteArray)
    (dOff len : Nat) :
    copyRange src sOff dst dOff len =
      List.foldl (fun acc i => acc.set! (dOff + i) src[sOff + i]!) dst
        (List.range len) := by
  unfold copyRange
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  have hr : List.range' 0 [:len].size = List.range len := by
    rw [List.range'_eq_map_range]
    simp
  rw [hr]
  rfl

private theorem foldl_copy_size (src : ByteArray) (sOff dOff : Nat) :
    ∀ (n : Nat) (dst : ByteArray),
      (List.foldl (fun acc i => acc.set! (dOff + i) src[sOff + i]!) dst
        (List.range n)).size = dst.size := by
  intro n
  induction n with
  | zero => intro dst; rfl
  | succ k ih =>
    intro dst
    rw [List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ByteArray.size_set!, ih]

theorem size_copyRange (src : ByteArray) (sOff : Nat) (dst : ByteArray)
    (dOff len : Nat) : (copyRange src sOff dst dOff len).size = dst.size := by
  rw [copyRange_eq_foldl]
  exact foldl_copy_size src sOff dOff len dst

private theorem foldl_copy_getElem!_out (src : ByteArray) (sOff dOff : Nat) :
    ∀ (n : Nat) (dst : ByteArray) (j : Nat),
      (j < dOff ∨ dOff + n ≤ j) →
      (List.foldl (fun acc i => acc.set! (dOff + i) src[sOff + i]!) dst
        (List.range n))[j]! = dst[j]! := by
  intro n
  induction n with
  | zero => intro dst j _; rfl
  | succ k ih =>
    intro dst j hj
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ByteArray.getElem!_set!_ne _ _ _ _ (show dOff + k ≠ j by omega)]
    exact ih dst j (by omega)

theorem copyRange_getElem!_out (src : ByteArray) (sOff : Nat)
    (dst : ByteArray) (dOff len j : Nat) (h : j < dOff ∨ dOff + len ≤ j) :
    (copyRange src sOff dst dOff len)[j]! = dst[j]! := by
  rw [copyRange_eq_foldl]
  exact foldl_copy_getElem!_out src sOff dOff len dst j h

private theorem foldl_copy_getElem!_in (src : ByteArray) (sOff dOff : Nat) :
    ∀ (n : Nat) (dst : ByteArray) (t : Nat), t < n → dOff + t < dst.size →
      (List.foldl (fun acc i => acc.set! (dOff + i) src[sOff + i]!) dst
        (List.range n))[dOff + t]! = src[sOff + t]! := by
  intro n
  induction n with
  | zero => intro dst t ht _; omega
  | succ k ih =>
    intro dst t ht hsize
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases htk : t = k
    · rw [htk]
      rw [ByteArray.getElem!_set!_self _ _ _
        (show dOff + k < (List.foldl (fun acc i => acc.set! (dOff + i)
          src[sOff + i]!) dst (List.range k)).size by
          rw [foldl_copy_size]; omega)]
    · rw [ByteArray.getElem!_set!_ne _ _ _ _ (show dOff + k ≠ dOff + t by omega)]
      exact ih dst t (by omega) hsize

theorem copyRange_getElem!_in (src : ByteArray) (sOff : Nat)
    (dst : ByteArray) (dOff len t : Nat) (ht : t < len)
    (hsize : dOff + t < dst.size) :
    (copyRange src sOff dst dOff len)[dOff + t]! = src[sOff + t]! := by
  rw [copyRange_eq_foldl]
  exact foldl_copy_getElem!_in src sOff dOff len dst t ht hsize

-- ------------------------------------------------------------------
-- Load congruence from pointwise byte agreement, and the derived
-- non-interference lemmas for stores / set! / copyRange at disjoint
-- offsets.
-- ------------------------------------------------------------------

theorem loadU16_congr (a b : ByteArray) (off : Nat)
    (h : ∀ j, off ≤ j → j < off + 2 → a[j]! = b[j]!) :
    loadU16 a off = loadU16 b off := by
  unfold loadU16
  rw [h off (by omega) (by omega), h (off + 1) (by omega) (by omega)]

theorem loadU32_congr (a b : ByteArray) (off : Nat)
    (h : ∀ j, off ≤ j → j < off + 4 → a[j]! = b[j]!) :
    loadU32 a off = loadU32 b off := by
  unfold loadU32
  rw [loadU16_congr a b off (fun j h1 h2 => h j h1 (by omega)),
    loadU16_congr a b (off + 2) (fun j h1 h2 => h j (by omega) (by omega))]

theorem loadU64_congr (a b : ByteArray) (off : Nat)
    (h : ∀ j, off ≤ j → j < off + 8 → a[j]! = b[j]!) :
    loadU64 a off = loadU64 b off := by
  unfold loadU64
  rw [loadU32_congr a b off (fun j h1 h2 => h j h1 (by omega)),
    loadU32_congr a b (off + 4) (fun j h1 h2 => h j (by omega) (by omega))]

theorem loadU16_set!_ne (img : ByteArray) (off i : Nat) (v : UInt8)
    (h : i < off ∨ off + 2 ≤ i) : loadU16 (img.set! i v) off = loadU16 img off :=
  loadU16_congr _ _ _ (fun j h1 h2 =>
    ByteArray.getElem!_set!_ne img i j v (by omega))

theorem loadU32_set!_ne (img : ByteArray) (off i : Nat) (v : UInt8)
    (h : i < off ∨ off + 4 ≤ i) : loadU32 (img.set! i v) off = loadU32 img off :=
  loadU32_congr _ _ _ (fun j h1 h2 =>
    ByteArray.getElem!_set!_ne img i j v (by omega))

theorem loadU64_set!_ne (img : ByteArray) (off i : Nat) (v : UInt8)
    (h : i < off ∨ off + 8 ≤ i) : loadU64 (img.set! i v) off = loadU64 img off :=
  loadU64_congr _ _ _ (fun j h1 h2 =>
    ByteArray.getElem!_set!_ne img i j v (by omega))

theorem loadU32_storeU16_ne (img : ByteArray) (off off₂ : Nat) (v : UInt16)
    (h : off + 4 ≤ off₂ ∨ off₂ + 2 ≤ off) :
    loadU32 (storeU16 img off₂ v) off = loadU32 img off :=
  loadU32_congr _ _ _ (fun j h1 h2 =>
    getElem!_storeU16_ne img off₂ v j (by omega) (by omega))

theorem loadU64_storeU16_ne (img : ByteArray) (off off₂ : Nat) (v : UInt16)
    (h : off + 8 ≤ off₂ ∨ off₂ + 2 ≤ off) :
    loadU64 (storeU16 img off₂ v) off = loadU64 img off :=
  loadU64_congr _ _ _ (fun j h1 h2 =>
    getElem!_storeU16_ne img off₂ v j (by omega) (by omega))

theorem loadU16_storeU64_ne (img : ByteArray) (off off₂ : Nat) (v : UInt64)
    (h : off + 2 ≤ off₂ ∨ off₂ + 8 ≤ off) :
    loadU16 (storeU64 img off₂ v) off = loadU16 img off :=
  loadU16_congr _ _ _ (fun j h1 h2 =>
    getElem!_storeU64_ne img off₂ v j (by omega))

theorem loadU32_storeU64_ne (img : ByteArray) (off off₂ : Nat) (v : UInt64)
    (h : off + 4 ≤ off₂ ∨ off₂ + 8 ≤ off) :
    loadU32 (storeU64 img off₂ v) off = loadU32 img off :=
  loadU32_congr _ _ _ (fun j h1 h2 =>
    getElem!_storeU64_ne img off₂ v j (by omega))

theorem loadU64_storeU32_ne (img : ByteArray) (off off₂ : Nat) (v : UInt32)
    (h : off + 8 ≤ off₂ ∨ off₂ + 4 ≤ off) :
    loadU64 (storeU32 img off₂ v) off = loadU64 img off :=
  loadU64_congr _ _ _ (fun j h1 h2 =>
    getElem!_storeU32_ne img off₂ v j (by omega))

theorem loadU64_storeU64_ne (img : ByteArray) (off off₂ : Nat) (v : UInt64)
    (h : off + 8 ≤ off₂ ∨ off₂ + 8 ≤ off) :
    loadU64 (storeU64 img off₂ v) off = loadU64 img off :=
  loadU64_congr _ _ _ (fun j h1 h2 =>
    getElem!_storeU64_ne img off₂ v j (by omega))

theorem loadU16_copyRange_ne (src : ByteArray) (sOff : Nat) (dst : ByteArray)
    (dOff len off : Nat) (h : off + 2 ≤ dOff ∨ dOff + len ≤ off) :
    loadU16 (copyRange src sOff dst dOff len) off = loadU16 dst off :=
  loadU16_congr _ _ _ (fun j h1 h2 =>
    copyRange_getElem!_out src sOff dst dOff len j (by omega))

theorem loadU32_copyRange_ne (src : ByteArray) (sOff : Nat) (dst : ByteArray)
    (dOff len off : Nat) (h : off + 4 ≤ dOff ∨ dOff + len ≤ off) :
    loadU32 (copyRange src sOff dst dOff len) off = loadU32 dst off :=
  loadU32_congr _ _ _ (fun j h1 h2 =>
    copyRange_getElem!_out src sOff dst dOff len j (by omega))

theorem loadU64_copyRange_ne (src : ByteArray) (sOff : Nat) (dst : ByteArray)
    (dOff len off : Nat) (h : off + 8 ≤ dOff ∨ dOff + len ≤ off) :
    loadU64 (copyRange src sOff dst dOff len) off = loadU64 dst off :=
  loadU64_congr _ _ _ (fun j h1 h2 =>
    copyRange_getElem!_out src sOff dst dOff len j (by omega))

-- ------------------------------------------------------------------
-- zeroPage facts
-- ------------------------------------------------------------------

theorem size_zeroPage : zeroPage.size = pageSize := by
  show (Array.replicate pageSize (0 : UInt8)).size = pageSize
  rw [Array.size_replicate]

theorem zeroPage_getElem! (i : Nat) : zeroPage[i]! = 0 := by
  unfold zeroPage
  rw [mk_getElem!]
  by_cases h : i < pageSize
  · rw [getElem!_pos (Array.replicate pageSize (0 : UInt8)) i
      (show i < (Array.replicate pageSize (0 : UInt8)).size by
        rw [Array.size_replicate]; exact h),
      Array.getElem_replicate (show i < (Array.replicate pageSize
        (0 : UInt8)).size by rw [Array.size_replicate]; exact h)]
  · rw [getElem!_neg (Array.replicate pageSize (0 : UInt8)) i
      (show ¬ i < (Array.replicate pageSize (0 : UInt8)).size by
        rw [Array.size_replicate]; exact h)]
    rfl

theorem loadU16_zeroPage (off : Nat) : loadU16 zeroPage off = 0 := by
  unfold loadU16
  rw [zeroPage_getElem!, zeroPage_getElem!]
  rfl

theorem loadU32_zeroPage (off : Nat) : loadU32 zeroPage off = 0 := by
  unfold loadU32
  rw [loadU16_zeroPage, loadU16_zeroPage]
  rfl

theorem loadU64_zeroPage (off : Nat) : loadU64 zeroPage off = 0 := by
  unfold loadU64
  rw [loadU32_zeroPage, loadU32_zeroPage]
  rfl

-- ------------------------------------------------------------------
-- Deliverable 2: checksum sealing verifies
-- ------------------------------------------------------------------

/-- `pageChecksum` depends only on the bytes outside the checksum
field: the three spans are `[0, offChecksum)`, four zero bytes, and
`[offChecksum + 4, pageSize)`. -/
theorem pageChecksum_congr (a b : ByteArray)
    (h1 : ∀ i, i < offChecksum → a[0 + i]! = b[0 + i]!)
    (h2 : ∀ i, i < pageSize - (offChecksum + 4) →
      a[offChecksum + 4 + i]! = b[offChecksum + 4 + i]!) :
    pageChecksum a = pageChecksum b := by
  have key : ∀ x : ByteArray, pageChecksum x =
      (((Crc32c.fresh.updateRange x 0 offChecksum).updateRange
        ⟨#[0, 0, 0, 0]⟩ 0 4).updateRange x (offChecksum + 4)
        (pageSize - (offChecksum + 4))).value := fun _ => rfl
  rw [key a, key b,
    Crc32c.updateRange_congr Crc32c.fresh a b 0 offChecksum h1,
    Crc32c.updateRange_congr _ a b (offChecksum + 4)
      (pageSize - (offChecksum + 4)) h2]

theorem TreePage.verifyChecksum_sealChecksum (img : ByteArray)
    (h : img.size = pageSize) :
    TreePage.verifyChecksum (TreePage.sealChecksum img) = true := by
  have hoc : offChecksum = 28 := rfl
  have h4096 : img.size = 4096 := by
    rw [h]; rfl
  have hload : loadU32 (TreePage.sealChecksum img) offChecksum =
      pageChecksum img := by
    unfold TreePage.sealChecksum
    exact loadU32_storeU32 img offChecksum _ (by omega)
  have hchk : pageChecksum (TreePage.sealChecksum img) = pageChecksum img := by
    apply pageChecksum_congr
    · intro i _
      unfold TreePage.sealChecksum
      exact getElem!_storeU32_ne img offChecksum _ (0 + i) (by omega)
    · intro i _
      unfold TreePage.sealChecksum
      exact getElem!_storeU32_ne img offChecksum _ (offChecksum + 4 + i)
        (by omega)
  unfold TreePage.verifyChecksum
  rw [hload, hchk]
  exact beq_iff_eq.mpr rfl

-- ------------------------------------------------------------------
-- Deliverable 1: meta page encode/decode round trip
-- ------------------------------------------------------------------

theorem decodeMetaPage_encodeMetaPage (mp : MetaPage) :
    decodeMetaPage (encodeMetaPage mp) = .ok mp := by
  obtain ⟨root, cnt, tx, ver⟩ := mp
  have hmco : metaChecksumOff = 4084 := rfl
  have hps : pageSize = 4096 := rfl
  let S1 : ByteArray := copyRange "JomoDB01".toByteArray 0 zeroPage 0 8
  have hS1def : S1 = copyRange "JomoDB01".toByteArray 0 zeroPage 0 8 := rfl
  let S2 : ByteArray := storeU32 S1 8 1
  have hS2def : S2 = storeU32 S1 8 1 := rfl
  let S3 : ByteArray := storeU32 S2 12 pageSize.toUInt32
  have hS3def : S3 = storeU32 S2 12 pageSize.toUInt32 := rfl
  let S4 : ByteArray := storeU64 S3 16 root
  have hS4def : S4 = storeU64 S3 16 root := rfl
  let S5 : ByteArray := storeU64 S4 24 cnt
  have hS5def : S5 = storeU64 S4 24 cnt := rfl
  let S6 : ByteArray := storeU64 S5 32 tx
  have hS6def : S6 = storeU64 S5 32 tx := rfl
  let S7 : ByteArray := storeU64 S6 40 ver
  have hS7def : S7 = storeU64 S6 40 ver := rfl
  let S8 : ByteArray :=
    storeU32 S7 metaChecksumOff (crc32c (S7.extract 0 metaChecksumOff))
  have hS8def : S8 =
    storeU32 S7 metaChecksumOff (crc32c (S7.extract 0 metaChecksumOff)) := rfl
  have henc : encodeMetaPage ⟨root, cnt, tx, ver⟩ = S8 := rfl
  have hS1 : S1.size = pageSize := by
    rw [hS1def, size_copyRange]; exact size_zeroPage
  have hS2 : S2.size = pageSize := by
    rw [hS2def, size_storeU32]; exact hS1
  have hS3 : S3.size = pageSize := by
    rw [hS3def, size_storeU32]; exact hS2
  have hS4 : S4.size = pageSize := by
    rw [hS4def, size_storeU64]; exact hS3
  have hS5 : S5.size = pageSize := by
    rw [hS5def, size_storeU64]; exact hS4
  have hS6 : S6.size = pageSize := by
    rw [hS6def, size_storeU64]; exact hS5
  have hS7 : S7.size = pageSize := by
    rw [hS7def, size_storeU64]; exact hS6
  have hS8 : S8.size = pageSize := by
    rw [hS8def, size_storeU32]; exact hS7
  -- The checksum check passes: the stored crc is the crc of the
  -- pre-seal image, and sealing does not change bytes [0, 4084).
  have hstored : loadU32 S8 metaChecksumOff =
      crc32c (S7.extract 0 metaChecksumOff) := by
    rw [hS8def]
    exact loadU32_storeU32 S7 metaChecksumOff _ (by omega)
  have hextract : S8.extract 0 metaChecksumOff =
      S7.extract 0 metaChecksumOff := by
    apply extract_eq_of_getElem! (by omega) (by omega)
    intro i _ _
    rw [hS8def]
    exact getElem!_storeU32_ne S7 metaChecksumOff _ i (by omega)
  have hcheck : loadU32 (encodeMetaPage ⟨root, cnt, tx, ver⟩)
      metaChecksumOff =
      crc32c ((encodeMetaPage ⟨root, cnt, tx, ver⟩).extract
        0 metaChecksumOff) := by
    rw [henc, hextract]
    exact hstored
  -- Magic readback.
  have hb : ∀ j, j < 8 → S8[j]! = "JomoDB01".toByteArray[j]! := by
    intro j hj
    calc S8[j]! = S7[j]! := by
          rw [hS8def]
          exact getElem!_storeU32_ne S7 metaChecksumOff _ j (by omega)
      _ = S6[j]! := by
          rw [hS7def]
          exact getElem!_storeU64_ne S6 40 ver j (by omega)
      _ = S5[j]! := by
          rw [hS6def]
          exact getElem!_storeU64_ne S5 32 tx j (by omega)
      _ = S4[j]! := by
          rw [hS5def]
          exact getElem!_storeU64_ne S4 24 cnt j (by omega)
      _ = S3[j]! := by
          rw [hS4def]
          exact getElem!_storeU64_ne S3 16 root j (by omega)
      _ = S2[j]! := by
          rw [hS3def]
          exact getElem!_storeU32_ne S2 12 pageSize.toUInt32 j (by omega)
      _ = S1[j]! := by
          rw [hS2def]
          exact getElem!_storeU32_ne S1 8 1 j (by omega)
      _ = "JomoDB01".toByteArray[j]! := by
          rw [hS1def]
          simpa only [Nat.zero_add] using copyRange_getElem!_in
            "JomoDB01".toByteArray 0 zeroPage 0 8 j hj
            (by rw [size_zeroPage]; omega)
  have hmagic : (encodeMetaPage ⟨root, cnt, tx, ver⟩).extract 0 8 =
      "JomoDB01".toByteArray := by
    rw [henc]
    apply byteArray_ext_of_getElem!
    · rw [ByteArray.size_extract, hS8]
      have hmag : "JomoDB01".toByteArray.size = 8 := rfl
      omega
    · intro i hi
      rw [ByteArray.size_extract, hS8, hps] at hi
      have hi8 : i < 8 := by omega
      rw [extract_getElem! (show i < (S8.extract 0 8).size by
        rw [ByteArray.size_extract, hS8, hps]; omega)]
      simpa only [Nat.zero_add] using hb (0 + i) (by omega)
  -- Version and page-size readbacks.
  have hver : loadU32 (encodeMetaPage ⟨root, cnt, tx, ver⟩) 8 = 1 := by
    rw [henc]
    calc loadU32 S8 8 = loadU32 S7 8 := by
          rw [hS8def]
          exact loadU32_storeU32_ne S7 8 metaChecksumOff _ (by omega)
      _ = loadU32 S6 8 := by
          rw [hS7def]
          exact loadU32_storeU64_ne S6 8 40 ver (by omega)
      _ = loadU32 S5 8 := by
          rw [hS6def]
          exact loadU32_storeU64_ne S5 8 32 tx (by omega)
      _ = loadU32 S4 8 := by
          rw [hS5def]
          exact loadU32_storeU64_ne S4 8 24 cnt (by omega)
      _ = loadU32 S3 8 := by
          rw [hS4def]
          exact loadU32_storeU64_ne S3 8 16 root (by omega)
      _ = loadU32 S2 8 := by
          rw [hS3def]
          exact loadU32_storeU32_ne S2 8 12 pageSize.toUInt32 (by omega)
      _ = 1 := by
          rw [hS2def]
          exact loadU32_storeU32 S1 8 1 (by omega)
  have hpsize : loadU32 (encodeMetaPage ⟨root, cnt, tx, ver⟩) 12 =
      pageSize.toUInt32 := by
    rw [henc]
    calc loadU32 S8 12 = loadU32 S7 12 := by
          rw [hS8def]
          exact loadU32_storeU32_ne S7 12 metaChecksumOff _ (by omega)
      _ = loadU32 S6 12 := by
          rw [hS7def]
          exact loadU32_storeU64_ne S6 12 40 ver (by omega)
      _ = loadU32 S5 12 := by
          rw [hS6def]
          exact loadU32_storeU64_ne S5 12 32 tx (by omega)
      _ = loadU32 S4 12 := by
          rw [hS5def]
          exact loadU32_storeU64_ne S4 12 24 cnt (by omega)
      _ = loadU32 S3 12 := by
          rw [hS4def]
          exact loadU32_storeU64_ne S3 12 16 root (by omega)
      _ = pageSize.toUInt32 := by
          rw [hS3def]
          exact loadU32_storeU32 S2 12 pageSize.toUInt32 (by omega)
  -- Field readbacks.
  have hroot : loadU64 (encodeMetaPage ⟨root, cnt, tx, ver⟩) 16 = root := by
    rw [henc]
    calc loadU64 S8 16 = loadU64 S7 16 := by
          rw [hS8def]
          exact loadU64_storeU32_ne S7 16 metaChecksumOff _ (by omega)
      _ = loadU64 S6 16 := by
          rw [hS7def]
          exact loadU64_storeU64_ne S6 16 40 ver (by omega)
      _ = loadU64 S5 16 := by
          rw [hS6def]
          exact loadU64_storeU64_ne S5 16 32 tx (by omega)
      _ = loadU64 S4 16 := by
          rw [hS5def]
          exact loadU64_storeU64_ne S4 16 24 cnt (by omega)
      _ = root := by
          rw [hS4def]
          exact loadU64_storeU64 S3 16 root (by omega)
  have hcnt : loadU64 (encodeMetaPage ⟨root, cnt, tx, ver⟩) 24 = cnt := by
    rw [henc]
    calc loadU64 S8 24 = loadU64 S7 24 := by
          rw [hS8def]
          exact loadU64_storeU32_ne S7 24 metaChecksumOff _ (by omega)
      _ = loadU64 S6 24 := by
          rw [hS7def]
          exact loadU64_storeU64_ne S6 24 40 ver (by omega)
      _ = loadU64 S5 24 := by
          rw [hS6def]
          exact loadU64_storeU64_ne S5 24 32 tx (by omega)
      _ = cnt := by
          rw [hS5def]
          exact loadU64_storeU64 S4 24 cnt (by omega)
  have htx : loadU64 (encodeMetaPage ⟨root, cnt, tx, ver⟩) 32 = tx := by
    rw [henc]
    calc loadU64 S8 32 = loadU64 S7 32 := by
          rw [hS8def]
          exact loadU64_storeU32_ne S7 32 metaChecksumOff _ (by omega)
      _ = loadU64 S6 32 := by
          rw [hS7def]
          exact loadU64_storeU64_ne S6 32 40 ver (by omega)
      _ = tx := by
          rw [hS6def]
          exact loadU64_storeU64 S5 32 tx (by omega)
  have hver2 : loadU64 (encodeMetaPage ⟨root, cnt, tx, ver⟩) 40 = ver := by
    rw [henc]
    calc loadU64 S8 40 = loadU64 S7 40 := by
          rw [hS8def]
          exact loadU64_storeU32_ne S7 40 metaChecksumOff _ (by omega)
      _ = ver := by
          rw [hS7def]
          exact loadU64_storeU64 S6 40 ver (by omega)
  -- Assemble: every check in `decodeMetaPage` passes.
  have hc1 : ¬ ((loadU32 (encodeMetaPage ⟨root, cnt, tx, ver⟩)
      metaChecksumOff !=
      crc32c ((encodeMetaPage ⟨root, cnt, tx, ver⟩).extract
        0 metaChecksumOff)) = true) := by
    rw [hcheck]; simp
  have hc2 : ¬ (((encodeMetaPage ⟨root, cnt, tx, ver⟩).extract 0 8 !=
      "JomoDB01".toByteArray) = true) := by
    rw [hmagic]; simp
  have hc3 : ¬ ((loadU32 (encodeMetaPage ⟨root, cnt, tx, ver⟩) 8 != 1) =
      true) := by
    rw [hver]; simp
  have hc4 : ¬ ((loadU32 (encodeMetaPage ⟨root, cnt, tx, ver⟩) 12 !=
      pageSize.toUInt32) = true) := by
    rw [hpsize]; simp
  unfold decodeMetaPage
  dsimp only
  rw [if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4,
    hroot, hcnt, htx, hver2]

-- ------------------------------------------------------------------
-- Deliverable 3: TreePage.init accessor round trips
-- ------------------------------------------------------------------

theorem PageType.ofByte_toByte (t : PageType) :
    PageType.ofByte t.toByte = t := by
  cases t <;> rfl

theorem init_type (t : PageType) (lvl : UInt16) (hk : ByteArray)
    (hhk : hk.size ≤ maxKeySize) :
    TreePage.type (TreePage.init t lvl hk) = t := by
  let I1 : ByteArray := zeroPage.set! offType t.toByte
  have hI1def : I1 = zeroPage.set! offType t.toByte := rfl
  let I2 : ByteArray := I1.set! offFlags flagInitialized
  have hI2def : I2 = I1.set! offFlags flagInitialized := rfl
  let I3 : ByteArray := storeU16 I2 offLevel lvl
  have hI3def : I3 = storeU16 I2 offLevel lvl := rfl
  let I4 : ByteArray := storeU16 I3 offCellCount 0
  have hI4def : I4 = storeU16 I3 offCellCount 0 := rfl
  let I5 : ByteArray := storeU16 I4 offContentStart pageSize.toUInt16
  have hI5def : I5 = storeU16 I4 offContentStart pageSize.toUInt16 := rfl
  let I6 : ByteArray := storeU16 I5 offHighKeyLen hk.size.toUInt16
  have hI6def : I6 = storeU16 I5 offHighKeyLen hk.size.toUInt16 := rfl
  let I7 : ByteArray := copyRange hk 0 I6 headerSize hk.size
  have hI7def : I7 = copyRange hk 0 I6 headerSize hk.size := rfl
  have hinit : TreePage.init t lvl hk = I7 := rfl
  have hOffType : offType = 0 := rfl
  have hOffFlags : offFlags = 1 := rfl
  have hOffLevel : offLevel = 2 := rfl
  have hOffCellCount : offCellCount = 4 := rfl
  have hOffContentStart : offContentStart = 6 := rfl
  have hOffPageLsn : offPageLsn = 8 := rfl
  have hOffRightLink : offRightLink = 16 := rfl
  have hOffHighKeyLen : offHighKeyLen = 24 := rfl
  have hHeaderSize : headerSize = 64 := rfl
  have hps : pageSize = 4096 := rfl
  have hbyte : I7[offType]! = t.toByte := by
    calc I7[offType]! = I6[offType]! := by
          rw [hI7def]
          exact copyRange_getElem!_out hk 0 I6 headerSize hk.size offType
            (by omega)
      _ = I5[offType]! := by
          rw [hI6def]
          exact getElem!_storeU16_ne I5 offHighKeyLen hk.size.toUInt16
            offType (by omega) (by omega)
      _ = I4[offType]! := by
          rw [hI5def]
          exact getElem!_storeU16_ne I4 offContentStart pageSize.toUInt16
            offType (by omega) (by omega)
      _ = I3[offType]! := by
          rw [hI4def]
          exact getElem!_storeU16_ne I3 offCellCount 0 offType
            (by omega) (by omega)
      _ = I2[offType]! := by
          rw [hI3def]
          exact getElem!_storeU16_ne I2 offLevel lvl offType
            (by omega) (by omega)
      _ = I1[offType]! := by
          rw [hI2def]
          exact ByteArray.getElem!_set!_ne I1 offFlags offType
            flagInitialized (by omega)
      _ = t.toByte := by
          rw [hI1def]
          exact ByteArray.getElem!_set!_self zeroPage offType t.toByte
            (by rw [size_zeroPage]; omega)
  unfold TreePage.type
  rw [hinit, hbyte]
  exact PageType.ofByte_toByte t

theorem init_level (t : PageType) (lvl : UInt16) (hk : ByteArray)
    (hhk : hk.size ≤ maxKeySize) :
    TreePage.level (TreePage.init t lvl hk) = lvl := by
  let I1 : ByteArray := zeroPage.set! offType t.toByte
  have hI1def : I1 = zeroPage.set! offType t.toByte := rfl
  let I2 : ByteArray := I1.set! offFlags flagInitialized
  have hI2def : I2 = I1.set! offFlags flagInitialized := rfl
  let I3 : ByteArray := storeU16 I2 offLevel lvl
  have hI3def : I3 = storeU16 I2 offLevel lvl := rfl
  let I4 : ByteArray := storeU16 I3 offCellCount 0
  have hI4def : I4 = storeU16 I3 offCellCount 0 := rfl
  let I5 : ByteArray := storeU16 I4 offContentStart pageSize.toUInt16
  have hI5def : I5 = storeU16 I4 offContentStart pageSize.toUInt16 := rfl
  let I6 : ByteArray := storeU16 I5 offHighKeyLen hk.size.toUInt16
  have hI6def : I6 = storeU16 I5 offHighKeyLen hk.size.toUInt16 := rfl
  let I7 : ByteArray := copyRange hk 0 I6 headerSize hk.size
  have hI7def : I7 = copyRange hk 0 I6 headerSize hk.size := rfl
  have hinit : TreePage.init t lvl hk = I7 := rfl
  have hOffType : offType = 0 := rfl
  have hOffFlags : offFlags = 1 := rfl
  have hOffLevel : offLevel = 2 := rfl
  have hOffCellCount : offCellCount = 4 := rfl
  have hOffContentStart : offContentStart = 6 := rfl
  have hOffPageLsn : offPageLsn = 8 := rfl
  have hOffRightLink : offRightLink = 16 := rfl
  have hOffHighKeyLen : offHighKeyLen = 24 := rfl
  have hHeaderSize : headerSize = 64 := rfl
  have hps : pageSize = 4096 := rfl
  have hI2 : I2.size = pageSize := by
    rw [hI2def, ByteArray.size_set!, hI1def, ByteArray.size_set!]
    exact size_zeroPage
  have hI3 : I3.size = pageSize := by
    rw [hI3def, size_storeU16]; exact hI2
  have hI4 : I4.size = pageSize := by
    rw [hI4def, size_storeU16]; exact hI3
  have hI5 : I5.size = pageSize := by
    rw [hI5def, size_storeU16]; exact hI4
  have hI6 : I6.size = pageSize := by
    rw [hI6def, size_storeU16]; exact hI5
  have hI7 : I7.size = pageSize := by
    rw [hI7def, size_copyRange]; exact hI6
  have hload : loadU16 I7 offLevel = lvl := by
    calc loadU16 I7 offLevel = loadU16 I6 offLevel := by
          rw [hI7def]
          exact loadU16_copyRange_ne hk 0 I6 headerSize hk.size offLevel
            (by omega)
      _ = loadU16 I5 offLevel := by
          rw [hI6def]
          exact loadU16_storeU16_ne I5 offLevel offHighKeyLen
            hk.size.toUInt16 (by omega)
      _ = loadU16 I4 offLevel := by
          rw [hI5def]
          exact loadU16_storeU16_ne I4 offLevel offContentStart
            pageSize.toUInt16 (by omega)
      _ = loadU16 I3 offLevel := by
          rw [hI4def]
          exact loadU16_storeU16_ne I3 offLevel offCellCount 0 (by omega)
      _ = lvl := by
          rw [hI3def]
          exact loadU16_storeU16 I2 offLevel lvl (by omega)
  unfold TreePage.level
  rw [hinit]
  exact hload

theorem init_cellCount (t : PageType) (lvl : UInt16) (hk : ByteArray)
    (hhk : hk.size ≤ maxKeySize) :
    TreePage.cellCount (TreePage.init t lvl hk) = 0 := by
  let I1 : ByteArray := zeroPage.set! offType t.toByte
  have hI1def : I1 = zeroPage.set! offType t.toByte := rfl
  let I2 : ByteArray := I1.set! offFlags flagInitialized
  have hI2def : I2 = I1.set! offFlags flagInitialized := rfl
  let I3 : ByteArray := storeU16 I2 offLevel lvl
  have hI3def : I3 = storeU16 I2 offLevel lvl := rfl
  let I4 : ByteArray := storeU16 I3 offCellCount 0
  have hI4def : I4 = storeU16 I3 offCellCount 0 := rfl
  let I5 : ByteArray := storeU16 I4 offContentStart pageSize.toUInt16
  have hI5def : I5 = storeU16 I4 offContentStart pageSize.toUInt16 := rfl
  let I6 : ByteArray := storeU16 I5 offHighKeyLen hk.size.toUInt16
  have hI6def : I6 = storeU16 I5 offHighKeyLen hk.size.toUInt16 := rfl
  let I7 : ByteArray := copyRange hk 0 I6 headerSize hk.size
  have hI7def : I7 = copyRange hk 0 I6 headerSize hk.size := rfl
  have hinit : TreePage.init t lvl hk = I7 := rfl
  have hOffType : offType = 0 := rfl
  have hOffFlags : offFlags = 1 := rfl
  have hOffLevel : offLevel = 2 := rfl
  have hOffCellCount : offCellCount = 4 := rfl
  have hOffContentStart : offContentStart = 6 := rfl
  have hOffPageLsn : offPageLsn = 8 := rfl
  have hOffRightLink : offRightLink = 16 := rfl
  have hOffHighKeyLen : offHighKeyLen = 24 := rfl
  have hHeaderSize : headerSize = 64 := rfl
  have hps : pageSize = 4096 := rfl
  have hI2 : I2.size = pageSize := by
    rw [hI2def, ByteArray.size_set!, hI1def, ByteArray.size_set!]
    exact size_zeroPage
  have hI3 : I3.size = pageSize := by
    rw [hI3def, size_storeU16]; exact hI2
  have hI4 : I4.size = pageSize := by
    rw [hI4def, size_storeU16]; exact hI3
  have hI5 : I5.size = pageSize := by
    rw [hI5def, size_storeU16]; exact hI4
  have hI6 : I6.size = pageSize := by
    rw [hI6def, size_storeU16]; exact hI5
  have hI7 : I7.size = pageSize := by
    rw [hI7def, size_copyRange]; exact hI6
  have hload : loadU16 I7 offCellCount = 0 := by
    calc loadU16 I7 offCellCount = loadU16 I6 offCellCount := by
          rw [hI7def]
          exact loadU16_copyRange_ne hk 0 I6 headerSize hk.size offCellCount
            (by omega)
      _ = loadU16 I5 offCellCount := by
          rw [hI6def]
          exact loadU16_storeU16_ne I5 offCellCount offHighKeyLen
            hk.size.toUInt16 (by omega)
      _ = loadU16 I4 offCellCount := by
          rw [hI5def]
          exact loadU16_storeU16_ne I4 offCellCount offContentStart
            pageSize.toUInt16 (by omega)
      _ = 0 := by
          rw [hI4def]
          exact loadU16_storeU16 I3 offCellCount 0 (by omega)
  unfold TreePage.cellCount
  rw [hinit]
  exact congrArg UInt16.toNat hload

theorem init_contentStart (t : PageType) (lvl : UInt16) (hk : ByteArray)
    (hhk : hk.size ≤ maxKeySize) :
    TreePage.contentStart (TreePage.init t lvl hk) = pageSize := by
  let I1 : ByteArray := zeroPage.set! offType t.toByte
  have hI1def : I1 = zeroPage.set! offType t.toByte := rfl
  let I2 : ByteArray := I1.set! offFlags flagInitialized
  have hI2def : I2 = I1.set! offFlags flagInitialized := rfl
  let I3 : ByteArray := storeU16 I2 offLevel lvl
  have hI3def : I3 = storeU16 I2 offLevel lvl := rfl
  let I4 : ByteArray := storeU16 I3 offCellCount 0
  have hI4def : I4 = storeU16 I3 offCellCount 0 := rfl
  let I5 : ByteArray := storeU16 I4 offContentStart pageSize.toUInt16
  have hI5def : I5 = storeU16 I4 offContentStart pageSize.toUInt16 := rfl
  let I6 : ByteArray := storeU16 I5 offHighKeyLen hk.size.toUInt16
  have hI6def : I6 = storeU16 I5 offHighKeyLen hk.size.toUInt16 := rfl
  let I7 : ByteArray := copyRange hk 0 I6 headerSize hk.size
  have hI7def : I7 = copyRange hk 0 I6 headerSize hk.size := rfl
  have hinit : TreePage.init t lvl hk = I7 := rfl
  have hOffType : offType = 0 := rfl
  have hOffFlags : offFlags = 1 := rfl
  have hOffLevel : offLevel = 2 := rfl
  have hOffCellCount : offCellCount = 4 := rfl
  have hOffContentStart : offContentStart = 6 := rfl
  have hOffPageLsn : offPageLsn = 8 := rfl
  have hOffRightLink : offRightLink = 16 := rfl
  have hOffHighKeyLen : offHighKeyLen = 24 := rfl
  have hHeaderSize : headerSize = 64 := rfl
  have hps : pageSize = 4096 := rfl
  have hI2 : I2.size = pageSize := by
    rw [hI2def, ByteArray.size_set!, hI1def, ByteArray.size_set!]
    exact size_zeroPage
  have hI3 : I3.size = pageSize := by
    rw [hI3def, size_storeU16]; exact hI2
  have hI4 : I4.size = pageSize := by
    rw [hI4def, size_storeU16]; exact hI3
  have hI5 : I5.size = pageSize := by
    rw [hI5def, size_storeU16]; exact hI4
  have hI6 : I6.size = pageSize := by
    rw [hI6def, size_storeU16]; exact hI5
  have hI7 : I7.size = pageSize := by
    rw [hI7def, size_copyRange]; exact hI6
  have hload : loadU16 I7 offContentStart = pageSize.toUInt16 := by
    calc loadU16 I7 offContentStart = loadU16 I6 offContentStart := by
          rw [hI7def]
          exact loadU16_copyRange_ne hk 0 I6 headerSize hk.size
            offContentStart (by omega)
      _ = loadU16 I5 offContentStart := by
          rw [hI6def]
          exact loadU16_storeU16_ne I5 offContentStart offHighKeyLen
            hk.size.toUInt16 (by omega)
      _ = pageSize.toUInt16 := by
          rw [hI5def]
          exact loadU16_storeU16 I4 offContentStart pageSize.toUInt16
            (by omega)
  unfold TreePage.contentStart
  rw [hinit]
  exact congrArg UInt16.toNat hload

theorem init_pageLsn (t : PageType) (lvl : UInt16) (hk : ByteArray)
    (hhk : hk.size ≤ maxKeySize) :
    TreePage.pageLsn (TreePage.init t lvl hk) = 0 := by
  let I1 : ByteArray := zeroPage.set! offType t.toByte
  have hI1def : I1 = zeroPage.set! offType t.toByte := rfl
  let I2 : ByteArray := I1.set! offFlags flagInitialized
  have hI2def : I2 = I1.set! offFlags flagInitialized := rfl
  let I3 : ByteArray := storeU16 I2 offLevel lvl
  have hI3def : I3 = storeU16 I2 offLevel lvl := rfl
  let I4 : ByteArray := storeU16 I3 offCellCount 0
  have hI4def : I4 = storeU16 I3 offCellCount 0 := rfl
  let I5 : ByteArray := storeU16 I4 offContentStart pageSize.toUInt16
  have hI5def : I5 = storeU16 I4 offContentStart pageSize.toUInt16 := rfl
  let I6 : ByteArray := storeU16 I5 offHighKeyLen hk.size.toUInt16
  have hI6def : I6 = storeU16 I5 offHighKeyLen hk.size.toUInt16 := rfl
  let I7 : ByteArray := copyRange hk 0 I6 headerSize hk.size
  have hI7def : I7 = copyRange hk 0 I6 headerSize hk.size := rfl
  have hinit : TreePage.init t lvl hk = I7 := rfl
  have hOffType : offType = 0 := rfl
  have hOffFlags : offFlags = 1 := rfl
  have hOffLevel : offLevel = 2 := rfl
  have hOffCellCount : offCellCount = 4 := rfl
  have hOffContentStart : offContentStart = 6 := rfl
  have hOffPageLsn : offPageLsn = 8 := rfl
  have hOffRightLink : offRightLink = 16 := rfl
  have hOffHighKeyLen : offHighKeyLen = 24 := rfl
  have hHeaderSize : headerSize = 64 := rfl
  have hps : pageSize = 4096 := rfl
  have hload : loadU64 I7 offPageLsn = 0 := by
    calc loadU64 I7 offPageLsn = loadU64 I6 offPageLsn := by
          rw [hI7def]
          exact loadU64_copyRange_ne hk 0 I6 headerSize hk.size offPageLsn
            (by omega)
      _ = loadU64 I5 offPageLsn := by
          rw [hI6def]
          exact loadU64_storeU16_ne I5 offPageLsn offHighKeyLen
            hk.size.toUInt16 (by omega)
      _ = loadU64 I4 offPageLsn := by
          rw [hI5def]
          exact loadU64_storeU16_ne I4 offPageLsn offContentStart
            pageSize.toUInt16 (by omega)
      _ = loadU64 I3 offPageLsn := by
          rw [hI4def]
          exact loadU64_storeU16_ne I3 offPageLsn offCellCount 0 (by omega)
      _ = loadU64 I2 offPageLsn := by
          rw [hI3def]
          exact loadU64_storeU16_ne I2 offPageLsn offLevel lvl (by omega)
      _ = loadU64 I1 offPageLsn := by
          rw [hI2def]
          exact loadU64_set!_ne I1 offPageLsn offFlags flagInitialized
            (by omega)
      _ = loadU64 zeroPage offPageLsn := by
          rw [hI1def]
          exact loadU64_set!_ne zeroPage offPageLsn offType t.toByte
            (by omega)
      _ = 0 := loadU64_zeroPage offPageLsn
  unfold TreePage.pageLsn
  rw [hinit]
  exact hload

theorem init_rightLink (t : PageType) (lvl : UInt16) (hk : ByteArray)
    (hhk : hk.size ≤ maxKeySize) :
    TreePage.rightLink (TreePage.init t lvl hk) = 0 := by
  let I1 : ByteArray := zeroPage.set! offType t.toByte
  have hI1def : I1 = zeroPage.set! offType t.toByte := rfl
  let I2 : ByteArray := I1.set! offFlags flagInitialized
  have hI2def : I2 = I1.set! offFlags flagInitialized := rfl
  let I3 : ByteArray := storeU16 I2 offLevel lvl
  have hI3def : I3 = storeU16 I2 offLevel lvl := rfl
  let I4 : ByteArray := storeU16 I3 offCellCount 0
  have hI4def : I4 = storeU16 I3 offCellCount 0 := rfl
  let I5 : ByteArray := storeU16 I4 offContentStart pageSize.toUInt16
  have hI5def : I5 = storeU16 I4 offContentStart pageSize.toUInt16 := rfl
  let I6 : ByteArray := storeU16 I5 offHighKeyLen hk.size.toUInt16
  have hI6def : I6 = storeU16 I5 offHighKeyLen hk.size.toUInt16 := rfl
  let I7 : ByteArray := copyRange hk 0 I6 headerSize hk.size
  have hI7def : I7 = copyRange hk 0 I6 headerSize hk.size := rfl
  have hinit : TreePage.init t lvl hk = I7 := rfl
  have hOffType : offType = 0 := rfl
  have hOffFlags : offFlags = 1 := rfl
  have hOffLevel : offLevel = 2 := rfl
  have hOffCellCount : offCellCount = 4 := rfl
  have hOffContentStart : offContentStart = 6 := rfl
  have hOffPageLsn : offPageLsn = 8 := rfl
  have hOffRightLink : offRightLink = 16 := rfl
  have hOffHighKeyLen : offHighKeyLen = 24 := rfl
  have hHeaderSize : headerSize = 64 := rfl
  have hps : pageSize = 4096 := rfl
  have hload : loadU64 I7 offRightLink = 0 := by
    calc loadU64 I7 offRightLink = loadU64 I6 offRightLink := by
          rw [hI7def]
          exact loadU64_copyRange_ne hk 0 I6 headerSize hk.size offRightLink
            (by omega)
      _ = loadU64 I5 offRightLink := by
          rw [hI6def]
          exact loadU64_storeU16_ne I5 offRightLink offHighKeyLen
            hk.size.toUInt16 (by omega)
      _ = loadU64 I4 offRightLink := by
          rw [hI5def]
          exact loadU64_storeU16_ne I4 offRightLink offContentStart
            pageSize.toUInt16 (by omega)
      _ = loadU64 I3 offRightLink := by
          rw [hI4def]
          exact loadU64_storeU16_ne I3 offRightLink offCellCount 0 (by omega)
      _ = loadU64 I2 offRightLink := by
          rw [hI3def]
          exact loadU64_storeU16_ne I2 offRightLink offLevel lvl (by omega)
      _ = loadU64 I1 offRightLink := by
          rw [hI2def]
          exact loadU64_set!_ne I1 offRightLink offFlags flagInitialized
            (by omega)
      _ = loadU64 zeroPage offRightLink := by
          rw [hI1def]
          exact loadU64_set!_ne zeroPage offRightLink offType t.toByte
            (by omega)
      _ = 0 := loadU64_zeroPage offRightLink
  unfold TreePage.rightLink
  rw [hinit]
  exact hload

theorem init_highKeyLength (t : PageType) (lvl : UInt16) (hk : ByteArray)
    (hhk : hk.size ≤ maxKeySize) :
    TreePage.highKeyLength (TreePage.init t lvl hk) = hk.size := by
  let I1 : ByteArray := zeroPage.set! offType t.toByte
  have hI1def : I1 = zeroPage.set! offType t.toByte := rfl
  let I2 : ByteArray := I1.set! offFlags flagInitialized
  have hI2def : I2 = I1.set! offFlags flagInitialized := rfl
  let I3 : ByteArray := storeU16 I2 offLevel lvl
  have hI3def : I3 = storeU16 I2 offLevel lvl := rfl
  let I4 : ByteArray := storeU16 I3 offCellCount 0
  have hI4def : I4 = storeU16 I3 offCellCount 0 := rfl
  let I5 : ByteArray := storeU16 I4 offContentStart pageSize.toUInt16
  have hI5def : I5 = storeU16 I4 offContentStart pageSize.toUInt16 := rfl
  let I6 : ByteArray := storeU16 I5 offHighKeyLen hk.size.toUInt16
  have hI6def : I6 = storeU16 I5 offHighKeyLen hk.size.toUInt16 := rfl
  let I7 : ByteArray := copyRange hk 0 I6 headerSize hk.size
  have hI7def : I7 = copyRange hk 0 I6 headerSize hk.size := rfl
  have hinit : TreePage.init t lvl hk = I7 := rfl
  have hOffType : offType = 0 := rfl
  have hOffFlags : offFlags = 1 := rfl
  have hOffLevel : offLevel = 2 := rfl
  have hOffCellCount : offCellCount = 4 := rfl
  have hOffContentStart : offContentStart = 6 := rfl
  have hOffPageLsn : offPageLsn = 8 := rfl
  have hOffRightLink : offRightLink = 16 := rfl
  have hOffHighKeyLen : offHighKeyLen = 24 := rfl
  have hHeaderSize : headerSize = 64 := rfl
  have hps : pageSize = 4096 := rfl
  have hI2 : I2.size = pageSize := by
    rw [hI2def, ByteArray.size_set!, hI1def, ByteArray.size_set!]
    exact size_zeroPage
  have hI3 : I3.size = pageSize := by
    rw [hI3def, size_storeU16]; exact hI2
  have hI4 : I4.size = pageSize := by
    rw [hI4def, size_storeU16]; exact hI3
  have hI5 : I5.size = pageSize := by
    rw [hI5def, size_storeU16]; exact hI4
  have hI6 : I6.size = pageSize := by
    rw [hI6def, size_storeU16]; exact hI5
  have hI7 : I7.size = pageSize := by
    rw [hI7def, size_copyRange]; exact hI6
  have hmk : maxKeySize = 1024 := rfl
  have hload : loadU16 I7 offHighKeyLen = hk.size.toUInt16 := by
    calc loadU16 I7 offHighKeyLen = loadU16 I6 offHighKeyLen := by
          rw [hI7def]
          exact loadU16_copyRange_ne hk 0 I6 headerSize hk.size
            offHighKeyLen (by omega)
      _ = hk.size.toUInt16 := by
          rw [hI6def]
          exact loadU16_storeU16 I5 offHighKeyLen hk.size.toUInt16
            (by omega)
  have htonat : (hk.size.toUInt16).toNat = hk.size := by
    rw [show hk.size.toUInt16.toNat = hk.size % 65536 from rfl]
    omega
  unfold TreePage.highKeyLength
  rw [hinit, hload]
  exact htonat

theorem init_highKey (t : PageType) (lvl : UInt16) (hk : ByteArray)
    (hhk : hk.size ≤ maxKeySize) :
    TreePage.highKey (TreePage.init t lvl hk) = hk := by
  let I1 : ByteArray := zeroPage.set! offType t.toByte
  have hI1def : I1 = zeroPage.set! offType t.toByte := rfl
  let I2 : ByteArray := I1.set! offFlags flagInitialized
  have hI2def : I2 = I1.set! offFlags flagInitialized := rfl
  let I3 : ByteArray := storeU16 I2 offLevel lvl
  have hI3def : I3 = storeU16 I2 offLevel lvl := rfl
  let I4 : ByteArray := storeU16 I3 offCellCount 0
  have hI4def : I4 = storeU16 I3 offCellCount 0 := rfl
  let I5 : ByteArray := storeU16 I4 offContentStart pageSize.toUInt16
  have hI5def : I5 = storeU16 I4 offContentStart pageSize.toUInt16 := rfl
  let I6 : ByteArray := storeU16 I5 offHighKeyLen hk.size.toUInt16
  have hI6def : I6 = storeU16 I5 offHighKeyLen hk.size.toUInt16 := rfl
  let I7 : ByteArray := copyRange hk 0 I6 headerSize hk.size
  have hI7def : I7 = copyRange hk 0 I6 headerSize hk.size := rfl
  have hinit : TreePage.init t lvl hk = I7 := rfl
  have hOffType : offType = 0 := rfl
  have hOffFlags : offFlags = 1 := rfl
  have hOffLevel : offLevel = 2 := rfl
  have hOffCellCount : offCellCount = 4 := rfl
  have hOffContentStart : offContentStart = 6 := rfl
  have hOffPageLsn : offPageLsn = 8 := rfl
  have hOffRightLink : offRightLink = 16 := rfl
  have hOffHighKeyLen : offHighKeyLen = 24 := rfl
  have hHeaderSize : headerSize = 64 := rfl
  have hps : pageSize = 4096 := rfl
  have hI2 : I2.size = pageSize := by
    rw [hI2def, ByteArray.size_set!, hI1def, ByteArray.size_set!]
    exact size_zeroPage
  have hI3 : I3.size = pageSize := by
    rw [hI3def, size_storeU16]; exact hI2
  have hI4 : I4.size = pageSize := by
    rw [hI4def, size_storeU16]; exact hI3
  have hI5 : I5.size = pageSize := by
    rw [hI5def, size_storeU16]; exact hI4
  have hI6 : I6.size = pageSize := by
    rw [hI6def, size_storeU16]; exact hI5
  have hI7 : I7.size = pageSize := by
    rw [hI7def, size_copyRange]; exact hI6
  have hmk : maxKeySize = 1024 := rfl
  have hlen : TreePage.highKeyLength (TreePage.init t lvl hk) = hk.size :=
    init_highKeyLength t lvl hk hhk
  unfold TreePage.highKey
  rw [hlen, hinit]
  apply byteArray_ext_of_getElem!
  · rw [ByteArray.size_extract, hI7]
    omega
  · intro i hi
    rw [ByteArray.size_extract, hI7] at hi
    have hi2 : i < hk.size := by omega
    rw [extract_getElem! (show i < (I7.extract headerSize
      (headerSize + hk.size)).size by
        rw [ByteArray.size_extract, hI7]; omega)]
    rw [hI7def]
    simpa only [Nat.zero_add] using copyRange_getElem!_in hk 0 I6
      headerSize hk.size i hi2 (by omega)

-- ------------------------------------------------------------------
-- Cell-level round trips (Stage 1 leftover, done in round 2)
--
-- The slot-shift loops inside `insertCell` / `eraseCell` are
-- `Lean.Loop.forIn` loops (the elaboration of `while`).  They are
-- characterized here by structural recursions (`insertShift`,
-- `eraseShift`) proved equal to the loops by one-step unfolding
-- (`Lean.Loop.forIn_eq_of_monadTail`, which needs the import
-- below) plus induction on the loop variable / fuel.
--
-- Scope, stated once: the insert theorems of this section cover
-- the branch of `insertCell` that does NOT compact first — the
-- precondition is that the new cell fits in the existing free
-- gap (`content.size + slotSize ≤ freeSpace img`).  The
-- compact-first branch and the general-`cellCount` compact
-- theorem are proved in the round-3 section further below
-- (`compact_roundtrip`, `insertLeafCell_roundtrip_compact`,
-- `insertInternalCell_roundtrip_compact`); the round-2 compact
-- theorem here is the `cellCount ≤ 1` case.
-- ------------------------------------------------------------------

theorem u16_toNat_lt (v : UInt16) : v.toNat < 65536 := v.toBitVec.isLt

theorem toNat_toUInt16_of_le_pageSize {x : Nat} (h : x ≤ pageSize) :
    x.toUInt16.toNat = x := by
  have hps : pageSize = 4096 := rfl
  rw [show x.toUInt16.toNat = x % 65536 from rfl]
  omega

theorem TreePage.cellCount_lt (img : ByteArray) :
    TreePage.cellCount img < 65536 :=
  u16_toNat_lt _

theorem TreePage.slotOffset_lt (img : ByteArray) (t : Nat) :
    TreePage.slotOffset img t < 65536 :=
  u16_toNat_lt _

theorem TreePage.slotsBegin_ge (img : ByteArray) :
    headerSize ≤ TreePage.slotsBegin img := by
  unfold TreePage.slotsBegin
  omega

theorem slotSize_mul (t : Nat) : slotSize * t = 2 * t := rfl

/-- The format invariants the cell-level proofs need: the page is
a full 4 KiB image, the slot array ends at or before
`contentStart`, and every live cell lies inside the content area.
`TreePage.init` produces pages satisfying these (proved below),
and they are the hypotheses Stage 2 should maintain. -/
structure TreePage.CellInv (img : ByteArray) : Prop where
  size_eq : img.size = pageSize
  slots_le : TreePage.slotsBegin img + slotSize * TreePage.cellCount img ≤
    TreePage.contentStart img
  content_le : TreePage.contentStart img ≤ pageSize
  cells_in : ∀ i, i < TreePage.cellCount img →
    TreePage.contentStart img ≤ TreePage.slotOffset img i ∧
    TreePage.slotOffset img i +
      TreePage.cellSizeAt img (TreePage.slotOffset img i) ≤ pageSize

theorem TreePage.cellSizeAt_ge (img : ByteArray) (off : Nat) :
    4 ≤ TreePage.cellSizeAt img off := by
  have h1 : leafCellOverhead = 4 := rfl
  have h2 : internalCellOverhead = 10 := rfl
  show 4 ≤ (if TreePage.type img == PageType.leaf then
      leafCellOverhead + (loadU16 img off).toNat +
        (loadU16 img (off + 2)).toNat
    else internalCellOverhead + (loadU16 img off).toNat)
  split <;> omega

-- ------------------------------------------------------------------
-- writeSlot / header-store non-interference
-- ------------------------------------------------------------------

theorem TreePage.size_writeSlot (img : PageImage) (s o : Nat) :
    (TreePage.writeSlot img s o).size = img.size :=
  size_storeU16 _ _ _

theorem TreePage.slotsBegin_writeSlot (img : PageImage) (s o : Nat) :
    TreePage.slotsBegin (TreePage.writeSlot img s o) =
      TreePage.slotsBegin img := by
  unfold TreePage.slotsBegin TreePage.highKeyLength TreePage.writeSlot
  congr 1
  exact congrArg UInt16.toNat (loadU16_storeU16_ne img offHighKeyLen
    (TreePage.slotsBegin img + slotSize * s) o.toUInt16 (by
      have e1 : offHighKeyLen = 24 := rfl
      have e2 : headerSize = 64 := rfl
      have h := TreePage.slotsBegin_ge img
      omega))

theorem TreePage.cellCount_writeSlot (img : PageImage) (s o : Nat) :
    TreePage.cellCount (TreePage.writeSlot img s o) =
      TreePage.cellCount img := by
  unfold TreePage.cellCount TreePage.writeSlot
  congr 1
  exact loadU16_storeU16_ne img offCellCount
    (TreePage.slotsBegin img + slotSize * s) o.toUInt16 (by
      have e1 : offCellCount = 4 := rfl
      have e2 : headerSize = 64 := rfl
      have h := TreePage.slotsBegin_ge img
      omega)

theorem TreePage.contentStart_writeSlot (img : PageImage) (s o : Nat) :
    TreePage.contentStart (TreePage.writeSlot img s o) =
      TreePage.contentStart img := by
  unfold TreePage.contentStart TreePage.writeSlot
  congr 1
  exact loadU16_storeU16_ne img offContentStart
    (TreePage.slotsBegin img + slotSize * s) o.toUInt16 (by
      have e1 : offContentStart = 6 := rfl
      have e2 : headerSize = 64 := rfl
      have h := TreePage.slotsBegin_ge img
      omega)

theorem TreePage.type_writeSlot (img : PageImage) (s o : Nat) :
    TreePage.type (TreePage.writeSlot img s o) = TreePage.type img := by
  unfold TreePage.type TreePage.writeSlot
  congr 1
  exact getElem!_storeU16_ne img (TreePage.slotsBegin img + slotSize * s)
    o.toUInt16 offType (by
      have e1 : offType = 0 := rfl
      have e2 : headerSize = 64 := rfl
      have h := TreePage.slotsBegin_ge img
      omega) (by
      have e1 : offType = 0 := rfl
      have e2 : headerSize = 64 := rfl
      have h := TreePage.slotsBegin_ge img
      omega)

theorem TreePage.slotOffset_writeSlot_self (img : PageImage) (s o : Nat)
    (h : TreePage.slotsBegin img + slotSize * s + 2 ≤ img.size) :
    TreePage.slotOffset (TreePage.writeSlot img s o) s =
      o.toUInt16.toNat := by
  unfold TreePage.slotOffset
  rw [TreePage.slotsBegin_writeSlot]
  unfold TreePage.writeSlot
  congr 1
  exact loadU16_storeU16 img (TreePage.slotsBegin img + slotSize * s)
    o.toUInt16 (by omega)

theorem TreePage.slotOffset_writeSlot_ne (img : PageImage) (s o t : Nat)
    (h : t ≠ s) :
    TreePage.slotOffset (TreePage.writeSlot img s o) t =
      TreePage.slotOffset img t := by
  unfold TreePage.slotOffset
  rw [TreePage.slotsBegin_writeSlot]
  congr 1
  exact loadU16_storeU16_ne img
    (TreePage.slotsBegin img + slotSize * t)
    (TreePage.slotsBegin img + slotSize * s) o.toUInt16 (by
      simp only [slotSize_mul]
      omega)

theorem getElem!_writeSlot_out (img : PageImage) (s o j : Nat)
    (h : j < TreePage.slotsBegin img + slotSize * s ∨
      TreePage.slotsBegin img + slotSize * s + 2 ≤ j) :
    (TreePage.writeSlot img s o)[j]! = img[j]! :=
  getElem!_storeU16_ne img (TreePage.slotsBegin img + slotSize * s)
    o.toUInt16 j (by omega) (by omega)

theorem TreePage.slotOffset_storeU16_of_le (img : PageImage) (off : Nat)
    (v : UInt16) (t : Nat)
    (h1 : offHighKeyLen + 2 ≤ off ∨ off + 2 ≤ offHighKeyLen)
    (h2 : off + 2 ≤ TreePage.slotsBegin img + slotSize * t) :
    TreePage.slotOffset (storeU16 img off v) t =
      TreePage.slotOffset img t := by
  have hsb : TreePage.slotsBegin (storeU16 img off v) =
      TreePage.slotsBegin img := by
    unfold TreePage.slotsBegin TreePage.highKeyLength
    congr 1
    exact congrArg UInt16.toNat (loadU16_storeU16_ne img offHighKeyLen
      off v h1)
  unfold TreePage.slotOffset
  rw [hsb]
  congr 1
  exact loadU16_congr _ _ _ (fun j hj1 hj2 =>
    getElem!_storeU16_ne img off v j (by omega) (by omega))

theorem TreePage.slotOffset_storeU16_count (img : PageImage) (v : UInt16)
    (t : Nat) :
    TreePage.slotOffset (storeU16 img offCellCount v) t =
      TreePage.slotOffset img t :=
  TreePage.slotOffset_storeU16_of_le img offCellCount v t (by
    have e1 : offCellCount = 4 := rfl
    have e2 : offHighKeyLen = 24 := rfl
    omega) (by
    have e1 : offCellCount = 4 := rfl
    have e2 : headerSize = 64 := rfl
    have h := TreePage.slotsBegin_ge img
    omega)

theorem TreePage.slotOffset_storeU16_cstart (img : PageImage) (v : UInt16)
    (t : Nat) :
    TreePage.slotOffset (storeU16 img offContentStart v) t =
      TreePage.slotOffset img t :=
  TreePage.slotOffset_storeU16_of_le img offContentStart v t (by
    have e1 : offContentStart = 6 := rfl
    have e2 : offHighKeyLen = 24 := rfl
    omega) (by
    have e1 : offContentStart = 6 := rfl
    have e2 : headerSize = 64 := rfl
    have h := TreePage.slotsBegin_ge img
    omega)

theorem TreePage.type_storeU16_header (img : PageImage) (off : Nat)
    (v : UInt16) (h : 1 ≤ off) :
    TreePage.type (storeU16 img off v) = TreePage.type img := by
  unfold TreePage.type
  congr 1
  exact getElem!_storeU16_ne img off v offType (by
    have e1 : offType = 0 := rfl
    omega) (by
    have e1 : offType = 0 := rfl
    omega)

theorem TreePage.cellCount_storeU16_cstart (img : PageImage) (v : UInt16) :
    TreePage.cellCount (storeU16 img offContentStart v) =
      TreePage.cellCount img := by
  unfold TreePage.cellCount
  congr 1
  exact loadU16_storeU16_ne img offCellCount
    offContentStart v (by
      have e1 : offCellCount = 4 := rfl
      have e2 : offContentStart = 6 := rfl
      omega)

theorem TreePage.contentStart_storeU16_count (img : PageImage)
    (v : UInt16) :
    TreePage.contentStart (storeU16 img offCellCount v) =
      TreePage.contentStart img := by
  unfold TreePage.contentStart
  congr 1
  exact loadU16_storeU16_ne img offContentStart
    offCellCount v (by
      have e1 : offCellCount = 4 := rfl
      have e2 : offContentStart = 6 := rfl
      omega)

-- ------------------------------------------------------------------
-- Cell congruence: equal slot offset, equal cell size and equal
-- bytes over the cell range give equal observable cells.
-- ------------------------------------------------------------------

theorem TreePage.cellContent_eq_of_bytes {a b : ByteArray} {s₁ s₂ : Nat}
    {off sz : Nat}
    (hoff : TreePage.slotOffset a s₁ = off)
    (hsz : TreePage.cellSizeAt a off = sz)
    (hszb : TreePage.cellSizeAt b off = sz)
    (hoffb : TreePage.slotOffset b s₂ = off)
    (ha : off + sz ≤ a.size) (hb : off + sz ≤ b.size)
    (hbytes : ∀ j, off ≤ j → j < off + sz → a[j]! = b[j]!) :
    TreePage.cellContent a s₁ = TreePage.cellContent b s₂ := by
  show a.extract (TreePage.slotOffset a s₁)
      (TreePage.slotOffset a s₁ + TreePage.cellSizeAt a (TreePage.slotOffset a s₁)) =
    b.extract (TreePage.slotOffset b s₂)
      (TreePage.slotOffset b s₂ + TreePage.cellSizeAt b (TreePage.slotOffset b s₂))
  rw [hoff, hoffb, hsz, hszb]
  exact extract_eq_of_getElem! ha hb hbytes

theorem TreePage.leafCell_eq_of_cellContent_eq {a b : ByteArray}
    {s₁ s₂ : Nat}
    (h : TreePage.cellContent a s₁ = TreePage.cellContent b s₂) :
    TreePage.leafCell a s₁ = TreePage.leafCell b s₂ := by
  unfold TreePage.leafCell
  rw [h]

theorem TreePage.internalCell_eq_of_cellContent_eq {a b : ByteArray}
    {s₁ s₂ : Nat}
    (h : TreePage.cellContent a s₁ = TreePage.cellContent b s₂) :
    TreePage.internalCell a s₁ = TreePage.internalCell b s₂ := by
  unfold TreePage.internalCell
  rw [h]

theorem TreePage.cellSizeAt_eq_of_bytes {a b : ByteArray} {off : Nat}
    (htype : TreePage.type a = TreePage.type b)
    (h0 : loadU16 a off = loadU16 b off)
    (h2 : loadU16 a (off + 2) = loadU16 b (off + 2)) :
    TreePage.cellSizeAt a off = TreePage.cellSizeAt b off := by
  unfold TreePage.cellSizeAt
  rw [htype, h0, h2]

-- ------------------------------------------------------------------
-- CellInv holds for pages produced by TreePage.init
-- ------------------------------------------------------------------

theorem TreePage.size_init (t : PageType) (lvl : UInt16) (hk : ByteArray) :
    (TreePage.init t lvl hk).size = pageSize := by
  let I1 : ByteArray := zeroPage.set! offType t.toByte
  let I2 : ByteArray := I1.set! offFlags flagInitialized
  let I3 : ByteArray := storeU16 I2 offLevel lvl
  let I4 : ByteArray := storeU16 I3 offCellCount 0
  let I5 : ByteArray := storeU16 I4 offContentStart pageSize.toUInt16
  let I6 : ByteArray := storeU16 I5 offHighKeyLen hk.size.toUInt16
  have hinit : TreePage.init t lvl hk = copyRange hk 0 I6 headerSize
    hk.size := rfl
  rw [hinit, size_copyRange, size_storeU16, size_storeU16, size_storeU16,
    size_storeU16, ByteArray.size_set!, ByteArray.size_set!]
  exact size_zeroPage

theorem TreePage.slotsBegin_init (t : PageType) (lvl : UInt16)
    (hk : ByteArray) (hhk : hk.size ≤ maxKeySize) :
    TreePage.slotsBegin (TreePage.init t lvl hk) = headerSize + hk.size := by
  unfold TreePage.slotsBegin
  rw [init_highKeyLength t lvl hk hhk]

theorem TreePage.cellInv_init (t : PageType) (lvl : UInt16)
    (hk : ByteArray) (hhk : hk.size ≤ maxKeySize) :
    TreePage.CellInv (TreePage.init t lvl hk) where
  size_eq := TreePage.size_init t lvl hk
  slots_le := by
    rw [TreePage.slotsBegin_init t lvl hk hhk,
      init_cellCount t lvl hk hhk, init_contentStart t lvl hk hhk]
    have hm : maxKeySize = 1024 := rfl
    have hh : headerSize = 64 := rfl
    have hp : pageSize = 4096 := rfl
    omega
  content_le := by
    have h := init_contentStart t lvl hk hhk
    omega
  cells_in := by
    intro i hi
    rw [init_cellCount t lvl hk hhk] at hi
    omega

-- ------------------------------------------------------------------
-- The insert slot-shift loop, as a structural recursion
-- ------------------------------------------------------------------

/-- Structural recursion mirroring `insertCell`'s slot-shift loop:
state `i` is the loop variable; while `i > pos` it writes slot `i`
from slot `i - 1` and decrements. -/
def insertShift (pos : Nat) : Nat → PageImage → Nat × PageImage
  | 0, out => (0, out)
  | i + 1, out =>
    if i + 1 > pos then
      insertShift pos i (TreePage.writeSlot out (i + 1)
        (TreePage.slotOffset out i))
    else (i + 1, out)

theorem loop_insertShift (pos : Nat) (i : Nat) (out : PageImage) :
    (forIn ({} : Lean.Loop) (i, out)
        (fun (_ : Unit) (__s : Nat × PageImage) =>
          if __s.1 > pos then
            pure (ForInStep.yield (__s.1 - 1,
              TreePage.writeSlot __s.2 __s.1
                (TreePage.slotOffset __s.2 (__s.1 - 1))))
          else pure (ForInStep.done (__s.1, __s.2))) :
        Id (Nat × PageImage))
      = insertShift pos i out := by
  show (Lean.Loop.forIn {} (i, out)
        (fun (_ : Unit) (__s : Nat × PageImage) =>
          if __s.1 > pos then
            pure (ForInStep.yield (__s.1 - 1,
              TreePage.writeSlot __s.2 __s.1
                (TreePage.slotOffset __s.2 (__s.1 - 1))))
          else pure (ForInStep.done (__s.1, __s.2))) :
        Id (Nat × PageImage))
      = insertShift pos i out
  induction i generalizing out with
  | zero =>
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp
    rfl
  | succ i ih =>
    rw [Lean.Loop.forIn_eq_of_monadTail]
    by_cases h : i + 1 > pos
    · have e : insertShift pos (i + 1) out =
          insertShift pos i (TreePage.writeSlot out (i + 1)
            (TreePage.slotOffset out i)) := by
        simp only [insertShift, h, ↓reduceIte]
      rw [e]
      simp only [h, ↓reduceIte]
      exact ih _
    · have e : insertShift pos (i + 1) out = (i + 1, out) := by
        simp only [insertShift, h, ↓reduceIte]
      rw [e]
      simp only [h, ↓reduceIte]
      rfl

/-- The explicit result of `insertCell` on the no-compaction
branch: copy the content at the new content start, shift slots
above `pos` up by one (`insertShift`), write slot `pos`, then
update the two header fields. -/
def insertFinal (img : PageImage) (pos : Nat) (content : ByteArray) :
    PageImage :=
  storeU16 (storeU16
    (TreePage.writeSlot
      (insertShift pos
        (TreePage.cellCount (copyRange content 0 img
          (TreePage.contentStart img - content.size) content.size))
        (copyRange content 0 img
          (TreePage.contentStart img - content.size) content.size)).2
      pos (TreePage.contentStart img - content.size))
    offCellCount
    (TreePage.cellCount (copyRange content 0 img
      (TreePage.contentStart img - content.size) content.size)
      + 1).toUInt16)
    offContentStart (TreePage.contentStart img - content.size).toUInt16

theorem insertCell_eq_of_free (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hfree : ¬ (content.size + slotSize > TreePage.freeSpace img)) :
    TreePage.insertCell img pos content = some (insertFinal img pos content) := by
  unfold TreePage.insertCell
  simp only [hfree, ↓reduceIte]
  rw [loop_insertShift]
  rfl

-- ------------------------------------------------------------------
-- The erase slot-shift loop, as a structural recursion on fuel
-- (`count - i` at loop entry)
-- ------------------------------------------------------------------

/-- Structural recursion mirroring `eraseCell`'s slot-shift loop:
while `i + 1 < count` it writes slot `i` from slot `i + 1` and
increments; the first argument is fuel. -/
def eraseShift (count : Nat) : Nat → PageImage → Nat → PageImage × Nat
  | 0, out, i => (out, i)
  | n + 1, out, i =>
    if i + 1 < count then
      eraseShift count n (TreePage.writeSlot out i
        (TreePage.slotOffset out (i + 1))) (i + 1)
    else (out, i)

theorem loop_eraseShift (count : Nat) (n : Nat) (out : PageImage)
    (i : Nat) (h : count - i = n) :
    (forIn ({} : Lean.Loop) (out, i)
        (fun (_ : Unit) (__s : PageImage × Nat) =>
          if __s.2 + 1 < count then
            pure (ForInStep.yield (TreePage.writeSlot __s.1 __s.2
              (TreePage.slotOffset __s.1 (__s.2 + 1)), __s.2 + 1))
          else pure (ForInStep.done (__s.1, __s.2))) :
        Id (PageImage × Nat))
      = eraseShift count n out i := by
  show (Lean.Loop.forIn {} (out, i)
        (fun (_ : Unit) (__s : PageImage × Nat) =>
          if __s.2 + 1 < count then
            pure (ForInStep.yield (TreePage.writeSlot __s.1 __s.2
              (TreePage.slotOffset __s.1 (__s.2 + 1)), __s.2 + 1))
          else pure (ForInStep.done (__s.1, __s.2))) :
        Id (PageImage × Nat))
      = eraseShift count n out i
  induction n generalizing out i with
  | zero =>
    have hi : ¬ (i + 1 < count) := by omega
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp only [hi, ↓reduceIte]
    rfl
  | succ n ih =>
    rw [Lean.Loop.forIn_eq_of_monadTail]
    by_cases hc : i + 1 < count
    · have e : eraseShift count (n + 1) out i =
          eraseShift count n (TreePage.writeSlot out i
            (TreePage.slotOffset out (i + 1))) (i + 1) := by
        simp only [eraseShift, hc, ↓reduceIte]
      rw [e]
      simp only [hc, ↓reduceIte]
      exact ih _ _ (by omega)
    · have e : eraseShift count (n + 1) out i = (out, i) := by
        simp only [eraseShift, hc, ↓reduceIte]
      rw [e]
      simp only [hc, ↓reduceIte]
      rfl

/-- The explicit result of `eraseCell`: shift slots above `pos`
down by one (`eraseShift`), then decrement the cell count.  The
erased cell's content bytes are left in place as a hole. -/
def eraseFinal (img : PageImage) (pos : Nat) : PageImage :=
  storeU16 (eraseShift (TreePage.cellCount img)
    (TreePage.cellCount img - pos) img pos).1
    offCellCount (TreePage.cellCount img - 1).toUInt16

theorem eraseCell_eq (img : PageImage) (pos : Nat) :
    TreePage.eraseCell img pos = eraseFinal img pos := by
  unfold TreePage.eraseCell
  dsimp only
  rw [loop_eraseShift (TreePage.cellCount img)
    (TreePage.cellCount img - pos) img pos rfl]
  rfl

-- ------------------------------------------------------------------
-- insertShift specifications
-- ------------------------------------------------------------------

theorem toNat_toUInt16_of_lt {x : Nat} (h : x < 65536) :
    x.toUInt16.toNat = x := by
  rw [show x.toUInt16.toNat = x % 65536 from rfl]
  omega

theorem size_insertShift (pos : Nat) : ∀ (i : Nat) (out : PageImage),
    (insertShift pos i out).2.size = out.size := by
  intro i
  induction i with
  | zero => intro out; rfl
  | succ i ih =>
    intro out
    by_cases h : i + 1 > pos
    · have e : insertShift pos (i + 1) out =
          insertShift pos i (TreePage.writeSlot out (i + 1)
            (TreePage.slotOffset out i)) := by
        simp only [insertShift, h, ↓reduceIte]
      rw [e, ih, TreePage.size_writeSlot]
    · have e : insertShift pos (i + 1) out = (i + 1, out) := by
        simp only [insertShift, h, ↓reduceIte]
      rw [e]

theorem slotsBegin_insertShift (pos : Nat) :
    ∀ (i : Nat) (out : PageImage),
    TreePage.slotsBegin (insertShift pos i out).2 =
      TreePage.slotsBegin out := by
  intro i
  induction i with
  | zero => intro out; rfl
  | succ i ih =>
    intro out
    by_cases h : i + 1 > pos
    · have e : insertShift pos (i + 1) out =
          insertShift pos i (TreePage.writeSlot out (i + 1)
            (TreePage.slotOffset out i)) := by
        simp only [insertShift, h, ↓reduceIte]
      rw [e, ih, TreePage.slotsBegin_writeSlot]
    · have e : insertShift pos (i + 1) out = (i + 1, out) := by
        simp only [insertShift, h, ↓reduceIte]
      rw [e]

theorem getElem!_insertShift_out (pos : Nat) :
    ∀ (i : Nat) (out : PageImage) (j : Nat),
    (j < TreePage.slotsBegin out + 2 * (pos + 1) ∨
      TreePage.slotsBegin out + 2 * (i + 1) ≤ j) →
    (insertShift pos i out).2[j]! = out[j]! := by
  intro i
  induction i with
  | zero => intro out j _; rfl
  | succ i ih =>
    intro out j hj
    by_cases h : i + 1 > pos
    · have e : insertShift pos (i + 1) out =
          insertShift pos i (TreePage.writeSlot out (i + 1)
            (TreePage.slotOffset out i)) := by
        simp only [insertShift, h, ↓reduceIte]
      rw [e]
      have hj' : j < TreePage.slotsBegin (TreePage.writeSlot out (i + 1)
            (TreePage.slotOffset out i)) + 2 * (pos + 1) ∨
          TreePage.slotsBegin (TreePage.writeSlot out (i + 1)
            (TreePage.slotOffset out i)) + 2 * (i + 1) ≤ j := by
        rw [TreePage.slotsBegin_writeSlot]
        rcases hj with hl | hr
        · exact Or.inl hl
        · exact Or.inr (by omega)
      rw [ih _ _ hj']
      exact getElem!_writeSlot_out out (i + 1) (TreePage.slotOffset out i)
        j (by
          simp only [slotSize_mul]
          rcases hj with hl | hr
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))
    · have e : insertShift pos (i + 1) out = (i + 1, out) := by
        simp only [insertShift, h, ↓reduceIte]
      rw [e]

theorem slotOffset_insertShift (pos : Nat) :
    ∀ (i : Nat) (out : PageImage) (t : Nat),
    (∀ s, s ≤ i → TreePage.slotsBegin out + 2 * s + 2 ≤ out.size) →
    TreePage.slotOffset (insertShift pos i out).2 t =
      if pos < t ∧ t ≤ i then TreePage.slotOffset out (t - 1)
      else TreePage.slotOffset out t := by
  intro i
  induction i with
  | zero =>
    intro out t _
    show TreePage.slotOffset out t = _
    rw [if_neg (by omega)]
  | succ i ih =>
    intro out t hsz
    by_cases h : i + 1 > pos
    · have e : insertShift pos (i + 1) out =
          insertShift pos i (TreePage.writeSlot out (i + 1)
            (TreePage.slotOffset out i)) := by
        simp only [insertShift, h, ↓reduceIte]
      rw [e, ih _ _ (fun s hs => by
        rw [TreePage.slotsBegin_writeSlot, TreePage.size_writeSlot]
        exact hsz s (by omega))]
      have hslot : ∀ s, TreePage.slotOffset
            (TreePage.writeSlot out (i + 1) (TreePage.slotOffset out i)) s =
          if s = i + 1 then TreePage.slotOffset out i
          else TreePage.slotOffset out s := by
        intro s
        by_cases hs : s = i + 1
        · rw [if_pos hs, hs,
            TreePage.slotOffset_writeSlot_self out (i + 1)
              (TreePage.slotOffset out i) (hsz (i + 1) (by omega)),
            toNat_toUInt16_of_lt (TreePage.slotOffset_lt out i)]
        · rw [if_neg hs]
          exact TreePage.slotOffset_writeSlot_ne out (i + 1)
            (TreePage.slotOffset out i) s hs
      by_cases ht1 : pos < t ∧ t ≤ i
      · rw [if_pos ht1, if_pos (show pos < t ∧ t ≤ i + 1 by omega),
          hslot (t - 1), if_neg (by omega)]
      · by_cases ht2 : pos < t ∧ t ≤ i + 1
        · rw [if_neg ht1, if_pos ht2, hslot t,
            if_pos (show t = i + 1 by omega),
            show t - 1 = i by omega]
        · rw [if_neg ht1, if_neg ht2, hslot t, if_neg (by omega)]
    · have e : insertShift pos (i + 1) out = (i + 1, out) := by
        simp only [insertShift, h, ↓reduceIte]
      rw [e]
      show TreePage.slotOffset out t = _
      rw [if_neg (by omega)]

theorem TreePage.type_insertShift (pos i : Nat) (out : PageImage) :
    TreePage.type (insertShift pos i out).2 = TreePage.type out := by
  unfold TreePage.type
  congr 1
  exact getElem!_insertShift_out pos i out offType (Or.inl (by
    have e1 : offType = 0 := rfl
    have e2 : headerSize = 64 := rfl
    have h := TreePage.slotsBegin_ge out
    omega))

theorem TreePage.cellCount_insertShift (pos i : Nat) (out : PageImage) :
    TreePage.cellCount (insertShift pos i out).2 =
      TreePage.cellCount out := by
  unfold TreePage.cellCount
  congr 1
  exact loadU16_congr _ _ _ (fun j hj1 hj2 =>
    getElem!_insertShift_out pos i out j (Or.inl (by
      have e1 : offCellCount = 4 := rfl
      have e2 : headerSize = 64 := rfl
      have h := TreePage.slotsBegin_ge out
      omega)))

theorem TreePage.contentStart_insertShift (pos i : Nat)
    (out : PageImage) :
    TreePage.contentStart (insertShift pos i out).2 =
      TreePage.contentStart out := by
  unfold TreePage.contentStart
  congr 1
  exact loadU16_congr _ _ _ (fun j hj1 hj2 =>
    getElem!_insertShift_out pos i out j (Or.inl (by
      have e1 : offContentStart = 6 := rfl
      have e2 : headerSize = 64 := rfl
      have h := TreePage.slotsBegin_ge out
      omega)))

-- ------------------------------------------------------------------
-- insertFinal master lemmas (no-compaction branch)
-- ------------------------------------------------------------------

theorem insert_ns_ge (img : PageImage) (content : ByteArray)
    (hinv : TreePage.CellInv img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img) :
    TreePage.slotsBegin img + 2 * (TreePage.cellCount img + 1) ≤
      TreePage.contentStart img - content.size := by
  have h1 := hinv.slots_le
  have hs : slotSize = 2 := rfl
  unfold TreePage.freeSpace at hfree
  simp only [slotSize_mul] at hfree h1
  omega

theorem insert_content_size_le (img : PageImage) (content : ByteArray)
    (hinv : TreePage.CellInv img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img) :
    content.size ≤ TreePage.contentStart img := by
  have h1 := hinv.slots_le
  have hs : slotSize = 2 := rfl
  unfold TreePage.freeSpace at hfree
  simp only [slotSize_mul] at hfree h1
  omega

theorem cellCount_img1 (img : PageImage) (content : ByteArray)
    (hns : headerSize ≤ TreePage.contentStart img - content.size) :
    TreePage.cellCount (copyRange content 0 img
      (TreePage.contentStart img - content.size) content.size) =
      TreePage.cellCount img := by
  show (loadU16 (copyRange content 0 img
      (TreePage.contentStart img - content.size) content.size)
      offCellCount).toNat = (loadU16 img offCellCount).toNat
  congr 1
  exact loadU16_copyRange_ne content 0 img
    (TreePage.contentStart img - content.size) content.size offCellCount
    (Or.inl (by
      have e1 : offCellCount = 4 := rfl
      have e2 : headerSize = 64 := rfl
      omega))

theorem contentStart_img1 (img : PageImage) (content : ByteArray)
    (hns : headerSize ≤ TreePage.contentStart img - content.size) :
    TreePage.contentStart (copyRange content 0 img
      (TreePage.contentStart img - content.size) content.size) =
      TreePage.contentStart img := by
  show (loadU16 (copyRange content 0 img
      (TreePage.contentStart img - content.size) content.size)
      offContentStart).toNat = (loadU16 img offContentStart).toNat
  congr 1
  exact loadU16_copyRange_ne content 0 img
    (TreePage.contentStart img - content.size) content.size offContentStart
    (Or.inl (by
      have e1 : offContentStart = 6 := rfl
      have e2 : headerSize = 64 := rfl
      omega))

theorem slotsBegin_img1 (img : PageImage) (content : ByteArray)
    (hns : headerSize ≤ TreePage.contentStart img - content.size) :
    TreePage.slotsBegin (copyRange content 0 img
      (TreePage.contentStart img - content.size) content.size) =
      TreePage.slotsBegin img := by
  unfold TreePage.slotsBegin TreePage.highKeyLength
  congr 1
  exact congrArg UInt16.toNat (loadU16_copyRange_ne content 0 img
    (TreePage.contentStart img - content.size) content.size offHighKeyLen
    (Or.inl (by
      have e1 : offHighKeyLen = 24 := rfl
      have e2 : headerSize = 64 := rfl
      omega)))

theorem type_img1 (img : PageImage) (content : ByteArray)
    (hns : headerSize ≤ TreePage.contentStart img - content.size) :
    TreePage.type (copyRange content 0 img
      (TreePage.contentStart img - content.size) content.size) =
      TreePage.type img := by
  unfold TreePage.type
  congr 1
  exact copyRange_getElem!_out content 0 img
    (TreePage.contentStart img - content.size) content.size offType
    (Or.inl (by
      have e1 : offType = 0 := rfl
      have e2 : headerSize = 64 := rfl
      omega))

theorem size_img1 (img : PageImage) (content : ByteArray)
    (hinv : TreePage.CellInv img) :
    (copyRange content 0 img
      (TreePage.contentStart img - content.size) content.size).size =
      pageSize := by
  rw [size_copyRange]
  exact hinv.size_eq

theorem slotOffset_img1 (img : PageImage) (content : ByteArray) (s : Nat)
    (h : TreePage.slotsBegin img + 2 * s + 2 ≤
      TreePage.contentStart img - content.size) :
    TreePage.slotOffset (copyRange content 0 img
      (TreePage.contentStart img - content.size) content.size) s =
      TreePage.slotOffset img s := by
  have hns : headerSize ≤ TreePage.contentStart img - content.size := by
    have hge := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  unfold TreePage.slotOffset
  rw [slotsBegin_img1 img content hns]
  congr 1
  exact loadU16_copyRange_ne content 0 img
    (TreePage.contentStart img - content.size) content.size
    (TreePage.slotsBegin img + slotSize * s) (Or.inl (by
      simp only [slotSize_mul]
      omega))

theorem slotOffset_insertFinal (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img)
    (t : Nat) (ht : t ≤ TreePage.cellCount img) :
    TreePage.slotOffset (insertFinal img pos content) t =
      if t = pos then TreePage.contentStart img - content.size
      else if pos < t ∧ t ≤ TreePage.cellCount img then
        TreePage.slotOffset img (t - 1)
      else TreePage.slotOffset img t := by
  have hns := insert_ns_ge img content hinv hfree
  have hns64 : headerSize ≤ TreePage.contentStart img - content.size := by
    have hge := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hcc := cellCount_img1 img content hns64
  have hsb1 := slotsBegin_img1 img content hns64
  have hsize1 := size_img1 img content hinv
  have hcle := hinv.content_le
  unfold insertFinal
  rw [TreePage.slotOffset_storeU16_cstart,
    TreePage.slotOffset_storeU16_count]
  by_cases htpos : t = pos
  · rw [htpos, if_pos rfl,
      TreePage.slotOffset_writeSlot_self _ _ _
        (by
          rw [slotsBegin_insertShift, hsb1, size_insertShift, hsize1]
          simp only [slotSize_mul]
          omega),
      toNat_toUInt16_of_le_pageSize (by omega)]
  · rw [if_neg htpos,
      TreePage.slotOffset_writeSlot_ne _ _ _ _ htpos,
      slotOffset_insertShift pos _ _ _
        (fun s hs => by
          rw [hsb1, hsize1]
          have hs2 : s ≤ TreePage.cellCount img := by
            rw [← hcc]; exact hs
          omega),
      hcc]
    by_cases hc : pos < t ∧ t ≤ TreePage.cellCount img
    · rw [if_pos hc, if_pos hc,
        slotOffset_img1 img content (t - 1) (by omega)]
    · rw [if_neg hc, if_neg hc,
        slotOffset_img1 img content t (by omega)]

theorem size_insertFinal (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) :
    (insertFinal img pos content).size = pageSize := by
  unfold insertFinal
  rw [size_storeU16, size_storeU16, TreePage.size_writeSlot,
    size_insertShift, size_img1 img content hinv]

theorem type_insertFinal (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img) :
    TreePage.type (insertFinal img pos content) = TreePage.type img := by
  have hns := insert_ns_ge img content hinv hfree
  have hns64 : headerSize ≤ TreePage.contentStart img - content.size := by
    have hge := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  unfold insertFinal
  rw [TreePage.type_storeU16_header _ _ _ (by
      have e1 : offContentStart = 6 := rfl
      omega),
    TreePage.type_storeU16_header _ _ _ (by
      have e1 : offCellCount = 4 := rfl
      omega),
    TreePage.type_writeSlot, TreePage.type_insertShift,
    type_img1 img content hns64]

theorem TreePage.cellCount_storeU16_self (img : PageImage) (v : UInt16)
    (h : offCellCount + 2 ≤ img.size) :
    TreePage.cellCount (storeU16 img offCellCount v) = v.toNat := by
  unfold TreePage.cellCount
  rw [loadU16_storeU16 _ _ _ h]

theorem TreePage.contentStart_storeU16_self (img : PageImage) (v : UInt16)
    (h : offContentStart + 2 ≤ img.size) :
    TreePage.contentStart (storeU16 img offContentStart v) = v.toNat := by
  unfold TreePage.contentStart
  rw [loadU16_storeU16 _ _ _ h]

theorem cellCount_insertFinal (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img)
    (hcount : TreePage.cellCount img + 1 < 65536) :
    TreePage.cellCount (insertFinal img pos content) =
      TreePage.cellCount img + 1 := by
  have hns := insert_ns_ge img content hinv hfree
  have hns64 : headerSize ≤ TreePage.contentStart img - content.size := by
    have hge := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hcc := cellCount_img1 img content hns64
  unfold insertFinal
  rw [TreePage.cellCount_storeU16_cstart,
    TreePage.cellCount_storeU16_self _ _ (by
      rw [TreePage.size_writeSlot, size_insertShift,
        size_img1 img content hinv]
      have hp : pageSize = 4096 := rfl
      have e1 : offCellCount = 4 := rfl
      omega), hcc,
    toNat_toUInt16_of_lt (by omega)]

theorem contentStart_insertFinal (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) :
    TreePage.contentStart (insertFinal img pos content) =
      TreePage.contentStart img - content.size := by
  unfold insertFinal
  rw [TreePage.contentStart_storeU16_self _ _ (by
      rw [size_storeU16, TreePage.size_writeSlot, size_insertShift,
        size_img1 img content hinv]
      have hp : pageSize = 4096 := rfl
      have e1 : offContentStart = 6 := rfl
      omega),
    toNat_toUInt16_of_le_pageSize (by
      have hcle := hinv.content_le
      omega)]

theorem getElem!_insertFinal_content (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img)
    (j : Nat) (hj : TreePage.contentStart img ≤ j) :
    (insertFinal img pos content)[j]! = img[j]! := by
  have hns := insert_ns_ge img content hinv hfree
  have hns64 : headerSize ≤ TreePage.contentStart img - content.size := by
    have hge := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hcc := cellCount_img1 img content hns64
  have hsb1 := slotsBegin_img1 img content hns64
  have hsbS : TreePage.slotsBegin (insertShift pos
      (TreePage.cellCount (copyRange content 0 img
        (TreePage.contentStart img - content.size) content.size))
      (copyRange content 0 img
        (TreePage.contentStart img - content.size) content.size)).2 =
      TreePage.slotsBegin img := by
    rw [slotsBegin_insertShift, hsb1]
  have hcs64 : 64 ≤ TreePage.contentStart img := by
    have h1 := hinv.slots_le
    have h2 := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have eoc : offContentStart = 6 := rfl
  have ecc : offCellCount = 4 := rfl
  have hcs : (TreePage.contentStart img - content.size) + content.size =
      TreePage.contentStart img := by
    have hle := insert_content_size_le img content hinv hfree
    omega
  unfold insertFinal
  rw [getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_writeSlot_out _ _ _ _ (by
      simp only [slotSize_mul]
      omega),
    getElem!_insertShift_out _ _ _ _ (Or.inr (by omega)),
    copyRange_getElem!_out _ _ _ _ _ _ (Or.inr (by omega))]

theorem loadU16_insertFinal (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img)
    (o : Nat) (ho : TreePage.contentStart img ≤ o) :
    loadU16 (insertFinal img pos content) o = loadU16 img o := by
  unfold loadU16
  rw [getElem!_insertFinal_content img pos content hinv hpos hfree o ho,
    getElem!_insertFinal_content img pos content hinv hpos hfree (o + 1)
      (Nat.le_succ_of_le ho)]

theorem getElem!_insertFinal_new (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img)
    (j : Nat) (hj1 : TreePage.contentStart img - content.size ≤ j)
    (hj2 : j < TreePage.contentStart img) :
    (insertFinal img pos content)[j]! = content[j -
      (TreePage.contentStart img - content.size)]! := by
  have hns := insert_ns_ge img content hinv hfree
  have hns64 : headerSize ≤ TreePage.contentStart img - content.size := by
    have hge := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hcc := cellCount_img1 img content hns64
  have hsb1 := slotsBegin_img1 img content hns64
  have hsbS : TreePage.slotsBegin (insertShift pos
      (TreePage.cellCount (copyRange content 0 img
        (TreePage.contentStart img - content.size) content.size))
      (copyRange content 0 img
        (TreePage.contentStart img - content.size) content.size)).2 =
      TreePage.slotsBegin img := by
    rw [slotsBegin_insertShift, hsb1]
  have hsize : img.size = pageSize := hinv.size_eq
  have hcle := hinv.content_le
  have hsb64 : 64 ≤ TreePage.slotsBegin img := by
    have h := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hcs64 : 64 ≤ TreePage.contentStart img := by
    have h1 := hinv.slots_le
    have h2 := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have eoc : offContentStart = 6 := rfl
  have ecc : offCellCount = 4 := rfl
  have hcs : (TreePage.contentStart img - content.size) + content.size =
      TreePage.contentStart img := by
    have hle := insert_content_size_le img content hinv hfree
    omega
  unfold insertFinal
  rw [getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_writeSlot_out _ _ _ _ (by
      simp only [slotSize_mul]
      omega),
    getElem!_insertShift_out _ _ _ _ (Or.inr (by omega))]
  rw (occs := .pos [1]) [show j = (TreePage.contentStart img - content.size) +
    (j - (TreePage.contentStart img - content.size)) from by omega]
  rw [copyRange_getElem!_in content 0 img
    (TreePage.contentStart img - content.size) content.size
    (j - (TreePage.contentStart img - content.size)) (by omega) (by omega)]
  simp only [Nat.zero_add]

theorem loadU16_insertFinal_ns (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img)
    (h4 : 4 ≤ content.size) :
    loadU16 (insertFinal img pos content)
        (TreePage.contentStart img - content.size) = loadU16 content 0 ∧
    loadU16 (insertFinal img pos content)
        (TreePage.contentStart img - content.size + 2) =
      loadU16 content 2 := by
  have hcs : (TreePage.contentStart img - content.size) + content.size =
      TreePage.contentStart img := by
    have hle := insert_content_size_le img content hinv hfree
    omega
  constructor
  · unfold loadU16
    rw [getElem!_insertFinal_new img pos content hinv hpos hfree _
        (by omega) (by omega),
      getElem!_insertFinal_new img pos content hinv hpos hfree _
        (by omega) (by omega)]
    simp only [Nat.sub_self, Nat.zero_add]
    rw [show TreePage.contentStart img - content.size + 1 -
        (TreePage.contentStart img - content.size) = 1 by omega]
  · unfold loadU16
    rw [getElem!_insertFinal_new img pos content hinv hpos hfree _
        (by omega) (by omega),
      getElem!_insertFinal_new img pos content hinv hpos hfree _
        (by omega) (by omega)]
    rw [show TreePage.contentStart img - content.size + 2 -
        (TreePage.contentStart img - content.size) = 2 by omega,
      show TreePage.contentStart img - content.size + 2 + 1 -
        (TreePage.contentStart img - content.size) = 3 by omega]

theorem TreePage.cellSizeAt_leaf (img : ByteArray) (off : Nat)
    (h : TreePage.type img = PageType.leaf) :
    TreePage.cellSizeAt img off = leafCellOverhead +
      (loadU16 img off).toNat + (loadU16 img (off + 2)).toNat := by
  show (if (TreePage.type img == PageType.leaf) = true then
      leafCellOverhead + (loadU16 img off).toNat +
        (loadU16 img (off + 2)).toNat
    else internalCellOverhead + (loadU16 img off).toNat) = _
  rw [h, if_pos (show ((PageType.leaf == PageType.leaf) = true) from rfl)]

theorem TreePage.cellSizeAt_internal (img : ByteArray) (off : Nat)
    (h : TreePage.type img = PageType.internal) :
    TreePage.cellSizeAt img off = internalCellOverhead +
      (loadU16 img off).toNat := by
  show (if (TreePage.type img == PageType.leaf) = true then
      leafCellOverhead + (loadU16 img off).toNat +
        (loadU16 img (off + 2)).toNat
    else internalCellOverhead + (loadU16 img off).toNat) = _
  rw [h, if_neg (by decide)]

theorem cellContent_insertFinal_pos (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img)
    (hsz : TreePage.cellSizeAt (insertFinal img pos content)
      (TreePage.contentStart img - content.size) = content.size) :
    TreePage.cellContent (insertFinal img pos content) pos = content := by
  have hslot := slotOffset_insertFinal img pos content hinv hpos hfree
    pos hpos
  rw [if_pos rfl] at hslot
  have hcs : (TreePage.contentStart img - content.size) + content.size =
      TreePage.contentStart img := by
    have hle := insert_content_size_le img content hinv hfree
    omega
  have hcle := hinv.content_le
  show (insertFinal img pos content).extract
      (TreePage.slotOffset (insertFinal img pos content) pos)
      (TreePage.slotOffset (insertFinal img pos content) pos +
        TreePage.cellSizeAt (insertFinal img pos content)
          (TreePage.slotOffset (insertFinal img pos content) pos)) =
      content
  rw [hslot, hsz]
  apply byteArray_ext_of_getElem!
  · rw [ByteArray.size_extract, size_insertFinal img pos content hinv]
    omega
  · intro i hi
    rw [ByteArray.size_extract, size_insertFinal img pos content hinv]
      at hi
    rw [extract_getElem! (show i < ((insertFinal img pos content).extract
        (TreePage.contentStart img - content.size)
        (TreePage.contentStart img - content.size + content.size)).size by
          rw [ByteArray.size_extract,
            size_insertFinal img pos content hinv]; omega),
      getElem!_insertFinal_new img pos content hinv hpos hfree _
        (by omega) (by omega),
      show TreePage.contentStart img - content.size + i -
        (TreePage.contentStart img - content.size) = i by omega]

theorem cellContent_insertFinal_of_slot (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img)
    (t s : Nat)
    (hslot : TreePage.slotOffset (insertFinal img pos content) t =
      TreePage.slotOffset img s)
    (hs : s < TreePage.cellCount img) :
    TreePage.cellContent (insertFinal img pos content) t =
      TreePage.cellContent img s := by
  obtain ⟨hcs_off, hbound⟩ := hinv.cells_in s hs
  have hszF : TreePage.cellSizeAt (insertFinal img pos content)
      (TreePage.slotOffset img s) =
      TreePage.cellSizeAt img (TreePage.slotOffset img s) :=
    TreePage.cellSizeAt_eq_of_bytes
      (type_insertFinal img pos content hinv hfree)
      (loadU16_insertFinal img pos content hinv hpos hfree _ hcs_off)
      (loadU16_insertFinal img pos content hinv hpos hfree _
        (Nat.le_trans hcs_off (Nat.le_add_right _ _)))
  show (insertFinal img pos content).extract
      (TreePage.slotOffset (insertFinal img pos content) t)
      (TreePage.slotOffset (insertFinal img pos content) t +
        TreePage.cellSizeAt (insertFinal img pos content)
          (TreePage.slotOffset (insertFinal img pos content) t)) =
    img.extract (TreePage.slotOffset img s)
      (TreePage.slotOffset img s +
        TreePage.cellSizeAt img (TreePage.slotOffset img s))
  rw [hslot, hszF]
  have hs1 : ((insertFinal img pos content).extract
      (TreePage.slotOffset img s) (TreePage.slotOffset img s +
        TreePage.cellSizeAt img (TreePage.slotOffset img s))).size =
      min (TreePage.slotOffset img s +
        TreePage.cellSizeAt img (TreePage.slotOffset img s)) pageSize -
        TreePage.slotOffset img s := by
    rw [ByteArray.size_extract, size_insertFinal img pos content hinv]
  have hs2 : (img.extract (TreePage.slotOffset img s)
      (TreePage.slotOffset img s +
        TreePage.cellSizeAt img (TreePage.slotOffset img s))).size =
      min (TreePage.slotOffset img s +
        TreePage.cellSizeAt img (TreePage.slotOffset img s)) pageSize -
        TreePage.slotOffset img s := by
    rw [ByteArray.size_extract, hinv.size_eq]
  apply byteArray_ext_of_getElem!
  · rw [hs1, hs2]
  · intro i hi
    have hi2 : i < (img.extract (TreePage.slotOffset img s)
        (TreePage.slotOffset img s +
          TreePage.cellSizeAt img (TreePage.slotOffset img s))).size := by
      omega
    rw [extract_getElem! hi, extract_getElem! hi2,
      getElem!_insertFinal_content img pos content hinv hpos hfree
        (TreePage.slotOffset img s + i)
        (Nat.le_trans hcs_off (Nat.le_add_right _ _))]


theorem cellContent_insertFinal_old (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (hfree : content.size + slotSize ≤ TreePage.freeSpace img)
    (t : Nat) (ht : t ≤ TreePage.cellCount img) (htp : t ≠ pos) :
    TreePage.cellContent (insertFinal img pos content) t =
      TreePage.cellContent img
        (if pos < t ∧ t ≤ TreePage.cellCount img then t - 1 else t) := by
  have hslt : (if pos < t ∧ t ≤ TreePage.cellCount img then t - 1
      else t) < TreePage.cellCount img := by
    split <;> omega
  have hslot : TreePage.slotOffset (insertFinal img pos content) t =
      TreePage.slotOffset img
        (if pos < t ∧ t ≤ TreePage.cellCount img then t - 1 else t) := by
    have h := slotOffset_insertFinal img pos content hinv hpos hfree t ht
    rw [if_neg htp] at h
    by_cases hc : pos < t ∧ t ≤ TreePage.cellCount img
    · rw [if_pos hc]
      rwa [if_pos hc] at h
    · rw [if_neg hc]
      rwa [if_neg hc] at h
  exact cellContent_insertFinal_of_slot img pos content hinv hpos hfree
    t _ hslot hslt

-- ------------------------------------------------------------------
-- The cell contents built by insertLeafCell / insertInternalCell
-- ------------------------------------------------------------------

/-- The exact content bytes `insertLeafCell` builds for a cell
(defeq to the body of `insertLeafCell`, see
`insertLeafCell_eq_insertCell`). -/
def leafContent (key value : ByteArray) : ByteArray :=
  let content := ⟨Array.replicate
    (leafCellOverhead + key.size + value.size) 0⟩
  let content := storeU16 content 0 key.size.toUInt16
  let content := storeU16 content 2 value.size.toUInt16
  let content := copyRange key 0 content leafCellOverhead key.size
  copyRange value 0 content (leafCellOverhead + key.size) value.size

theorem insertLeafCell_eq_insertCell (img : PageImage) (pos : Nat)
    (key value : ByteArray) :
    TreePage.insertLeafCell img pos key value =
      TreePage.insertCell img pos (leafContent key value) := rfl

/-- The exact content bytes `insertInternalCell` builds. -/
def internalContent (key : ByteArray) (child : PageId) : ByteArray :=
  let content := ⟨Array.replicate (internalCellOverhead + key.size) 0⟩
  let content := storeU16 content 0 key.size.toUInt16
  let content := storeU64 content 2 child
  copyRange key 0 content internalCellOverhead key.size

theorem insertInternalCell_eq_insertCell (img : PageImage) (pos : Nat)
    (key : ByteArray) (child : PageId) :
    TreePage.insertInternalCell img pos key child =
      TreePage.insertCell img pos (internalContent key child) := rfl

theorem size_leafContent (key value : ByteArray) :
    (leafContent key value).size =
      leafCellOverhead + key.size + value.size := by
  unfold leafContent
  dsimp only
  rw [size_copyRange, size_copyRange, size_storeU16, size_storeU16]
  exact Array.size_replicate

theorem loadU16_leafContent_zero (key value : ByteArray) :
    loadU16 (leafContent key value) 0 = key.size.toUInt16 := by
  have hlo : leafCellOverhead = 4 := rfl
  unfold leafContent
  dsimp only
  rw [loadU16_copyRange_ne _ _ _ _ _ _ (Or.inl (by omega)),
    loadU16_copyRange_ne _ _ _ _ _ _ (Or.inl (by omega)),
    loadU16_storeU16_ne _ _ _ _ (Or.inl (by omega)),
    loadU16_storeU16 _ _ _ (by
      show 0 + 2 ≤ (⟨Array.replicate (leafCellOverhead + key.size +
        value.size) (0 : UInt8)⟩ : ByteArray).size
      have hs : (⟨Array.replicate (leafCellOverhead + key.size +
        value.size) (0 : UInt8)⟩ : ByteArray).size =
          leafCellOverhead + key.size + value.size :=
        Array.size_replicate
      omega)]

theorem loadU16_leafContent_two (key value : ByteArray) :
    loadU16 (leafContent key value) 2 = value.size.toUInt16 := by
  have hlo : leafCellOverhead = 4 := rfl
  unfold leafContent
  dsimp only
  rw [loadU16_copyRange_ne _ _ _ _ _ _ (Or.inl (by omega)),
    loadU16_copyRange_ne _ _ _ _ _ _ (Or.inl (by omega)),
    loadU16_storeU16 _ _ _ (by
      show 2 + 2 ≤ (storeU16 ⟨Array.replicate (leafCellOverhead +
        key.size + value.size) (0 : UInt8)⟩ 0 key.size.toUInt16).size
      rw [size_storeU16]
      have hs : (⟨Array.replicate (leafCellOverhead + key.size +
        value.size) (0 : UInt8)⟩ : ByteArray).size =
          leafCellOverhead + key.size + value.size :=
        Array.size_replicate
      omega)]

theorem extract_leafContent_key (key value : ByteArray) :
    (leafContent key value).extract leafCellOverhead
      (leafCellOverhead + key.size) = key := by
  have hlo : leafCellOverhead = 4 := rfl
  have hsize := size_leafContent key value
  apply byteArray_ext_of_getElem!
  · rw [ByteArray.size_extract, hsize]; omega
  · intro i hi
    rw [ByteArray.size_extract, hsize] at hi
    rw [extract_getElem! (show i < ((leafContent key value).extract
      leafCellOverhead (leafCellOverhead + key.size)).size by
        rw [ByteArray.size_extract, hsize]; omega)]
    unfold leafContent
    dsimp only
    rw [copyRange_getElem!_out _ _ _ _ _ _ (Or.inl (by omega)),
      copyRange_getElem!_in key 0 _ _ _ i (by omega) (by
        rw [size_storeU16, size_storeU16]
        have hs : (⟨Array.replicate (leafCellOverhead + key.size +
          value.size) (0 : UInt8)⟩ : ByteArray).size =
            leafCellOverhead + key.size + value.size :=
          Array.size_replicate
        omega)]
    simp only [Nat.zero_add]

theorem extract_leafContent_value (key value : ByteArray) :
    (leafContent key value).extract (leafCellOverhead + key.size)
      (leafCellOverhead + key.size + value.size) = value := by
  have hlo : leafCellOverhead = 4 := rfl
  have hsize := size_leafContent key value
  apply byteArray_ext_of_getElem!
  · rw [ByteArray.size_extract, hsize]; omega
  · intro i hi
    rw [ByteArray.size_extract, hsize] at hi
    rw [extract_getElem! (show i < ((leafContent key value).extract
      (leafCellOverhead + key.size)
      (leafCellOverhead + key.size + value.size)).size by
        rw [ByteArray.size_extract, hsize]; omega)]
    unfold leafContent
    dsimp only
    rw [copyRange_getElem!_in value 0 _ _ _ i (by omega) (by
      rw [size_copyRange, size_storeU16, size_storeU16]
      have hs : (⟨Array.replicate (leafCellOverhead + key.size +
        value.size) (0 : UInt8)⟩ : ByteArray).size =
          leafCellOverhead + key.size + value.size :=
        Array.size_replicate
      omega)]
    simp only [Nat.zero_add]

theorem size_internalContent (key : ByteArray) (child : PageId) :
    (internalContent key child).size =
      internalCellOverhead + key.size := by
  unfold internalContent
  dsimp only
  rw [size_copyRange, size_storeU64, size_storeU16]
  exact Array.size_replicate

theorem loadU16_internalContent_zero (key : ByteArray) (child : PageId) :
    loadU16 (internalContent key child) 0 = key.size.toUInt16 := by
  have hio : internalCellOverhead = 10 := rfl
  unfold internalContent
  dsimp only
  rw [loadU16_copyRange_ne _ _ _ _ _ _ (Or.inl (by omega)),
    loadU16_storeU64_ne _ _ _ _ (Or.inl (by omega)),
    loadU16_storeU16 _ _ _ (by
      show 0 + 2 ≤ (⟨Array.replicate (internalCellOverhead + key.size)
        (0 : UInt8)⟩ : ByteArray).size
      have hs : (⟨Array.replicate (internalCellOverhead + key.size)
        (0 : UInt8)⟩ : ByteArray).size =
          internalCellOverhead + key.size := Array.size_replicate
      omega)]

theorem loadU64_internalContent_two (key : ByteArray) (child : PageId) :
    loadU64 (internalContent key child) 2 = child := by
  have hio : internalCellOverhead = 10 := rfl
  unfold internalContent
  dsimp only
  rw [loadU64_copyRange_ne _ _ _ _ _ _ (Or.inl (by omega)),
    loadU64_storeU64 _ _ _ (by
      show 2 + 8 ≤ (storeU16 ⟨Array.replicate (internalCellOverhead +
        key.size) (0 : UInt8)⟩ 0 key.size.toUInt16).size
      rw [size_storeU16]
      have hs : (⟨Array.replicate (internalCellOverhead + key.size)
        (0 : UInt8)⟩ : ByteArray).size =
          internalCellOverhead + key.size := Array.size_replicate
      omega)]

theorem extract_internalContent_key (key : ByteArray) (child : PageId) :
    (internalContent key child).extract internalCellOverhead
      (internalCellOverhead + key.size) = key := by
  have hio : internalCellOverhead = 10 := rfl
  have hsize := size_internalContent key child
  apply byteArray_ext_of_getElem!
  · rw [ByteArray.size_extract, hsize]; omega
  · intro i hi
    rw [ByteArray.size_extract, hsize] at hi
    rw [extract_getElem! (show i < ((internalContent key child).extract
      internalCellOverhead (internalCellOverhead + key.size)).size by
        rw [ByteArray.size_extract, hsize]; omega)]
    unfold internalContent
    dsimp only
    rw [copyRange_getElem!_in key 0 _ _ _ i (by omega) (by
      rw [size_storeU64, size_storeU16]
      have hs : (⟨Array.replicate (internalCellOverhead + key.size)
        (0 : UInt8)⟩ : ByteArray).size =
          internalCellOverhead + key.size := Array.size_replicate
      omega)]
    simp only [Nat.zero_add]

theorem TreePage.leafCell_key (a : ByteArray) (s : Nat) :
    (TreePage.leafCell a s).key =
      (TreePage.cellContent a s).extract leafCellOverhead
        (leafCellOverhead + (loadU16 (TreePage.cellContent a s) 0).toNat) :=
  rfl

theorem TreePage.leafCell_value (a : ByteArray) (s : Nat) :
    (TreePage.leafCell a s).value =
      (TreePage.cellContent a s).extract
        (leafCellOverhead + (loadU16 (TreePage.cellContent a s) 0).toNat)
        (leafCellOverhead + (loadU16 (TreePage.cellContent a s) 0).toNat +
          (loadU16 (TreePage.cellContent a s) 2).toNat) := rfl

theorem TreePage.internalCell_key (a : ByteArray) (s : Nat) :
    (TreePage.internalCell a s).key =
      (TreePage.cellContent a s).extract internalCellOverhead
        (internalCellOverhead +
          (loadU16 (TreePage.cellContent a s) 0).toNat) := rfl

theorem TreePage.internalCell_child (a : ByteArray) (s : Nat) :
    (TreePage.internalCell a s).child =
      loadU64 (TreePage.cellContent a s) 2 := rfl

-- ------------------------------------------------------------------
-- (a)+(b): insertLeafCell / leafCell round trip and preservation
-- ------------------------------------------------------------------

theorem insertLeafCell_roundtrip (img : PageImage) (pos : Nat)
    (key value : ByteArray)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.leaf)
    (hpos : pos ≤ TreePage.cellCount img)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : key.size < 65536) (hv : value.size < 65536)
    (hfree : (leafContent key value).size + slotSize ≤
      TreePage.freeSpace img) :
    TreePage.insertLeafCell img pos key value =
        some (insertFinal img pos (leafContent key value)) ∧
    TreePage.cellCount (insertFinal img pos (leafContent key value)) =
        TreePage.cellCount img + 1 ∧
    (TreePage.leafCell (insertFinal img pos (leafContent key value))
      pos).key = key ∧
    (TreePage.leafCell (insertFinal img pos (leafContent key value))
      pos).value = value ∧
    (∀ t, t < pos → TreePage.leafCell
        (insertFinal img pos (leafContent key value)) t =
      TreePage.leafCell img t) ∧
    (∀ t, pos < t → t ≤ TreePage.cellCount img → TreePage.leafCell
        (insertFinal img pos (leafContent key value)) t =
      TreePage.leafCell img (t - 1)) := by
  have hsz : TreePage.cellSizeAt
      (insertFinal img pos (leafContent key value))
      (TreePage.contentStart img - (leafContent key value).size) =
      (leafContent key value).size := by
    obtain ⟨hl0, hl2⟩ := loadU16_insertFinal_ns img pos
      (leafContent key value) hinv hpos hfree (by
        have hlo : leafCellOverhead = 4 := rfl
        rw [size_leafContent]; omega)
    rw [loadU16_leafContent_zero] at hl0
    rw [loadU16_leafContent_two] at hl2
    rw [TreePage.cellSizeAt_leaf _ _
      (by rw [type_insertFinal img pos _ hinv hfree]; exact htype),
      hl0, hl2, toNat_toUInt16_of_lt hk, toNat_toUInt16_of_lt hv,
      size_leafContent]
  have hcc := cellContent_insertFinal_pos img pos (leafContent key value)
    hinv hpos hfree hsz
  refine ⟨?_, cellCount_insertFinal img pos _ hinv hfree hcount, ?_, ?_,
    ?_, ?_⟩
  · rw [insertLeafCell_eq_insertCell]
    exact insertCell_eq_of_free img pos _ (by omega)
  · rw [TreePage.leafCell_key, hcc, loadU16_leafContent_zero,
      toNat_toUInt16_of_lt hk]
    exact extract_leafContent_key key value
  · rw [TreePage.leafCell_value, hcc, loadU16_leafContent_zero,
      loadU16_leafContent_two, toNat_toUInt16_of_lt hk,
      toNat_toUInt16_of_lt hv]
    exact extract_leafContent_value key value
  · intro t ht
    apply TreePage.leafCell_eq_of_cellContent_eq
    have h := cellContent_insertFinal_old img pos (leafContent key value)
      hinv hpos hfree t (by omega) (by omega)
    rwa [if_neg (by omega)] at h
  · intro t ht1 ht2
    apply TreePage.leafCell_eq_of_cellContent_eq
    have h := cellContent_insertFinal_old img pos (leafContent key value)
      hinv hpos hfree t ht2 (by omega)
    rwa [if_pos ⟨ht1, ht2⟩] at h

-- ------------------------------------------------------------------
-- (c): insertInternalCell / internalCell round trip and preservation
-- ------------------------------------------------------------------

theorem insertInternalCell_roundtrip (img : PageImage) (pos : Nat)
    (key : ByteArray) (child : PageId)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.internal)
    (hpos : pos ≤ TreePage.cellCount img)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : key.size < 65536)
    (hfree : (internalContent key child).size + slotSize ≤
      TreePage.freeSpace img) :
    TreePage.insertInternalCell img pos key child =
        some (insertFinal img pos (internalContent key child)) ∧
    TreePage.cellCount (insertFinal img pos (internalContent key child)) =
        TreePage.cellCount img + 1 ∧
    (TreePage.internalCell (insertFinal img pos
      (internalContent key child)) pos).key = key ∧
    (TreePage.internalCell (insertFinal img pos
      (internalContent key child)) pos).child = child ∧
    (∀ t, t < pos → TreePage.internalCell
        (insertFinal img pos (internalContent key child)) t =
      TreePage.internalCell img t) ∧
    (∀ t, pos < t → t ≤ TreePage.cellCount img → TreePage.internalCell
        (insertFinal img pos (internalContent key child)) t =
      TreePage.internalCell img (t - 1)) := by
  have hsz : TreePage.cellSizeAt
      (insertFinal img pos (internalContent key child))
      (TreePage.contentStart img - (internalContent key child).size) =
      (internalContent key child).size := by
    obtain ⟨hl0, -⟩ := loadU16_insertFinal_ns img pos
      (internalContent key child) hinv hpos hfree (by
        have hio : internalCellOverhead = 10 := rfl
        rw [size_internalContent]; omega)
    rw [loadU16_internalContent_zero] at hl0
    rw [TreePage.cellSizeAt_internal _ _
      (by rw [type_insertFinal img pos _ hinv hfree]; exact htype),
      hl0, toNat_toUInt16_of_lt hk, size_internalContent]
  have hcc := cellContent_insertFinal_pos img pos
    (internalContent key child) hinv hpos hfree hsz
  refine ⟨?_, cellCount_insertFinal img pos _ hinv hfree hcount, ?_, ?_,
    ?_, ?_⟩
  · rw [insertInternalCell_eq_insertCell]
    exact insertCell_eq_of_free img pos _ (by omega)
  · rw [TreePage.internalCell_key, hcc, loadU16_internalContent_zero,
      toNat_toUInt16_of_lt hk]
    exact extract_internalContent_key key child
  · rw [TreePage.internalCell_child, hcc]
    exact loadU64_internalContent_two key child
  · intro t ht
    apply TreePage.internalCell_eq_of_cellContent_eq
    have h := cellContent_insertFinal_old img pos
      (internalContent key child) hinv hpos hfree t (by omega) (by omega)
    rwa [if_neg (by omega)] at h
  · intro t ht1 ht2
    apply TreePage.internalCell_eq_of_cellContent_eq
    have h := cellContent_insertFinal_old img pos
      (internalContent key child) hinv hpos hfree t ht2 (by omega)
    rwa [if_pos ⟨ht1, ht2⟩] at h

-- ------------------------------------------------------------------
-- eraseShift specifications
-- ------------------------------------------------------------------

theorem size_eraseShift (count : Nat) : ∀ (n : Nat) (out : PageImage)
    (i : Nat), (eraseShift count n out i).1.size = out.size := by
  intro n
  induction n with
  | zero => intro out i; rfl
  | succ n ih =>
    intro out i
    by_cases h : i + 1 < count
    · have e : eraseShift count (n + 1) out i =
          eraseShift count n (TreePage.writeSlot out i
            (TreePage.slotOffset out (i + 1))) (i + 1) := by
        simp only [eraseShift, h, ↓reduceIte]
      rw [e, ih, TreePage.size_writeSlot]
    · have e : eraseShift count (n + 1) out i = (out, i) := by
        simp only [eraseShift, h, ↓reduceIte]
      rw [e]

theorem slotsBegin_eraseShift (count : Nat) : ∀ (n : Nat)
    (out : PageImage) (i : Nat),
    TreePage.slotsBegin (eraseShift count n out i).1 =
      TreePage.slotsBegin out := by
  intro n
  induction n with
  | zero => intro out i; rfl
  | succ n ih =>
    intro out i
    by_cases h : i + 1 < count
    · have e : eraseShift count (n + 1) out i =
          eraseShift count n (TreePage.writeSlot out i
            (TreePage.slotOffset out (i + 1))) (i + 1) := by
        simp only [eraseShift, h, ↓reduceIte]
      rw [e, ih, TreePage.slotsBegin_writeSlot]
    · have e : eraseShift count (n + 1) out i = (out, i) := by
        simp only [eraseShift, h, ↓reduceIte]
      rw [e]

theorem getElem!_eraseShift_out (count : Nat) :
    ∀ (n : Nat) (out : PageImage) (i j : Nat),
    (j < TreePage.slotsBegin out + 2 * i ∨
      TreePage.slotsBegin out + 2 * (count - 1) ≤ j) →
    (eraseShift count n out i).1[j]! = out[j]! := by
  intro n
  induction n with
  | zero => intro out i j _; rfl
  | succ n ih =>
    intro out i j hj
    by_cases h : i + 1 < count
    · have e : eraseShift count (n + 1) out i =
          eraseShift count n (TreePage.writeSlot out i
            (TreePage.slotOffset out (i + 1))) (i + 1) := by
        simp only [eraseShift, h, ↓reduceIte]
      rw [e]
      have hj' : j < TreePage.slotsBegin (TreePage.writeSlot out i
              (TreePage.slotOffset out (i + 1))) + 2 * (i + 1) ∨
          TreePage.slotsBegin (TreePage.writeSlot out i
              (TreePage.slotOffset out (i + 1))) + 2 * (count - 1) ≤
            j := by
        rw [TreePage.slotsBegin_writeSlot]
        rcases hj with hl | hr
        · exact Or.inl (by omega)
        · exact Or.inr hr
      rw [ih _ _ _ hj']
      apply getElem!_writeSlot_out
      simp only [slotSize_mul]
      rcases hj with hl | hr
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · have e : eraseShift count (n + 1) out i = (out, i) := by
        simp only [eraseShift, h, ↓reduceIte]
      rw [e]

theorem slotOffset_eraseShift (count : Nat) :
    ∀ (n : Nat) (out : PageImage) (i t : Nat), i + n = count →
    (∀ s, s < count → TreePage.slotsBegin out + 2 * s + 2 ≤
      out.size) →
    TreePage.slotOffset (eraseShift count n out i).1 t =
      if i ≤ t ∧ t + 1 < count then TreePage.slotOffset out (t + 1)
      else TreePage.slotOffset out t := by
  intro n
  induction n with
  | zero =>
    intro out i t _ _
    show TreePage.slotOffset out t = _
    rw [if_neg (by omega)]
  | succ n ih =>
    intro out i t hi hsz
    by_cases h : i + 1 < count
    · have e : eraseShift count (n + 1) out i =
          eraseShift count n (TreePage.writeSlot out i
            (TreePage.slotOffset out (i + 1))) (i + 1) := by
        simp only [eraseShift, h, ↓reduceIte]
      rw [e, ih _ _ _ (by omega) (fun s hs => by
        rw [TreePage.slotsBegin_writeSlot, TreePage.size_writeSlot]
        exact hsz s hs)]
      have hslot : ∀ s, TreePage.slotOffset
            (TreePage.writeSlot out i (TreePage.slotOffset out (i + 1)))
              s =
          if s = i then TreePage.slotOffset out (i + 1)
          else TreePage.slotOffset out s := by
        intro s
        by_cases hs : s = i
        · rw [if_pos hs, hs,
            TreePage.slotOffset_writeSlot_self out i
              (TreePage.slotOffset out (i + 1)) (hsz i (by omega)),
            toNat_toUInt16_of_lt (TreePage.slotOffset_lt out (i + 1))]
        · rw [if_neg hs]
          exact TreePage.slotOffset_writeSlot_ne out i
            (TreePage.slotOffset out (i + 1)) s hs
      by_cases ht1 : i + 1 ≤ t ∧ t + 1 < count
      · rw [if_pos ht1, if_pos (show i ≤ t ∧ t + 1 < count by omega),
          hslot (t + 1), if_neg (by omega)]
      · by_cases ht2 : i ≤ t ∧ t + 1 < count
        · rw [if_neg ht1, if_pos ht2, hslot t,
            if_pos (show t = i by omega),
            show t + 1 = i + 1 by omega]
        · rw [if_neg ht1, if_neg ht2, hslot t, if_neg (by omega)]
    · have e : eraseShift count (n + 1) out i = (out, i) := by
        simp only [eraseShift, h, ↓reduceIte]
      rw [e]
      show TreePage.slotOffset out t = _
      rw [if_neg (by omega)]

theorem TreePage.type_eraseShift (count n : Nat) (out : PageImage)
    (i : Nat) :
    TreePage.type (eraseShift count n out i).1 = TreePage.type out := by
  unfold TreePage.type
  congr 1
  exact getElem!_eraseShift_out count n out i offType (Or.inl (by
    have e1 : offType = 0 := rfl
    have e2 : headerSize = 64 := rfl
    have h := TreePage.slotsBegin_ge out
    omega))

theorem TreePage.cellCount_eraseShift (count n : Nat) (out : PageImage)
    (i : Nat) :
    TreePage.cellCount (eraseShift count n out i).1 =
      TreePage.cellCount out := by
  unfold TreePage.cellCount
  congr 1
  exact loadU16_congr _ _ _ (fun j hj1 hj2 =>
    getElem!_eraseShift_out count n out i j (Or.inl (by
      have e1 : offCellCount = 4 := rfl
      have e2 : headerSize = 64 := rfl
      have h := TreePage.slotsBegin_ge out
      omega)))

theorem TreePage.contentStart_eraseShift (count n : Nat)
    (out : PageImage) (i : Nat) :
    TreePage.contentStart (eraseShift count n out i).1 =
      TreePage.contentStart out := by
  unfold TreePage.contentStart
  congr 1
  exact loadU16_congr _ _ _ (fun j hj1 hj2 =>
    getElem!_eraseShift_out count n out i j (Or.inl (by
      have e1 : offContentStart = 6 := rfl
      have e2 : headerSize = 64 := rfl
      have h := TreePage.slotsBegin_ge out
      omega)))

-- ------------------------------------------------------------------
-- eraseFinal master lemmas
-- ------------------------------------------------------------------

theorem size_eraseFinal (img : PageImage) (pos : Nat)
    (hinv : TreePage.CellInv img) :
    (eraseFinal img pos).size = pageSize := by
  unfold eraseFinal
  rw [size_storeU16, size_eraseShift, hinv.size_eq]

theorem type_eraseFinal (img : PageImage) (pos : Nat)
    (hinv : TreePage.CellInv img) :
    TreePage.type (eraseFinal img pos) = TreePage.type img := by
  unfold eraseFinal
  rw [TreePage.type_storeU16_header _ _ _ (by
      have e1 : offCellCount = 4 := rfl
      omega),
    TreePage.type_eraseShift]

theorem cellCount_eraseFinal (img : PageImage) (pos : Nat)
    (hinv : TreePage.CellInv img) :
    TreePage.cellCount (eraseFinal img pos) =
      TreePage.cellCount img - 1 := by
  have hsz : offCellCount + 2 ≤ (eraseShift (TreePage.cellCount img)
      (TreePage.cellCount img - pos) img pos).1.size := by
    rw [size_eraseShift, hinv.size_eq]
    have e1 : offCellCount = 4 := rfl
    have e2 : pageSize = 4096 := rfl
    omega
  unfold eraseFinal
  rw [TreePage.cellCount_storeU16_self _ _ hsz,
    show (TreePage.cellCount img - 1).toUInt16.toNat =
      (TreePage.cellCount img - 1) % 65536 from rfl]
  have hlt := TreePage.cellCount_lt img
  omega

theorem slotOffset_eraseFinal (img : PageImage) (pos : Nat)
    (hinv : TreePage.CellInv img) (hpos : pos ≤ TreePage.cellCount img)
    (t : Nat) :
    TreePage.slotOffset (eraseFinal img pos) t =
      if pos ≤ t ∧ t + 1 < TreePage.cellCount img then
        TreePage.slotOffset img (t + 1)
      else TreePage.slotOffset img t := by
  have hsz : ∀ s, s < TreePage.cellCount img →
      TreePage.slotsBegin img + 2 * s + 2 ≤ img.size := by
    intro s hs
    have h1 := hinv.slots_le
    have h2 := hinv.content_le
    simp only [slotSize_mul] at h1
    rw [hinv.size_eq]
    omega
  unfold eraseFinal
  rw [TreePage.slotOffset_storeU16_count]
  exact slotOffset_eraseShift (TreePage.cellCount img)
    (TreePage.cellCount img - pos) img pos t (by omega) hsz

theorem getElem!_eraseFinal_content (img : PageImage) (pos : Nat)
    (hinv : TreePage.CellInv img)
    (j : Nat) (hj : TreePage.contentStart img ≤ j) :
    (eraseFinal img pos)[j]! = img[j]! := by
  have hcc : TreePage.slotsBegin img + 2 * TreePage.cellCount img ≤
      TreePage.contentStart img := by
    have h1 := hinv.slots_le
    simp only [slotSize_mul] at h1
    exact h1
  have h64 : 64 ≤ TreePage.contentStart img := by
    have h1 := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  show (storeU16 (eraseShift (TreePage.cellCount img)
      (TreePage.cellCount img - pos) img pos).1
      offCellCount (TreePage.cellCount img - 1).toUInt16)[j]! = img[j]!
  rw [getElem!_storeU16_ne _ _ _ _ (by
      have e1 : offCellCount = 4 := rfl
      omega) (by
      have e1 : offCellCount = 4 := rfl
      omega)]
  apply getElem!_eraseShift_out
  right
  omega

theorem loadU16_eraseFinal (img : PageImage) (pos : Nat)
    (hinv : TreePage.CellInv img)
    (o : Nat) (ho : TreePage.contentStart img ≤ o) :
    loadU16 (eraseFinal img pos) o = loadU16 img o := by
  unfold loadU16
  rw [getElem!_eraseFinal_content img pos hinv o ho,
    getElem!_eraseFinal_content img pos hinv (o + 1)
      (Nat.le_succ_of_le ho)]

theorem cellContent_eraseFinal_of_slot (img : PageImage) (pos : Nat)
    (hinv : TreePage.CellInv img)
    (t s : Nat)
    (hslot : TreePage.slotOffset (eraseFinal img pos) t =
      TreePage.slotOffset img s)
    (hs : s < TreePage.cellCount img) :
    TreePage.cellContent (eraseFinal img pos) t =
      TreePage.cellContent img s := by
  obtain ⟨hcs_off, hbound⟩ := hinv.cells_in s hs
  have hszF : TreePage.cellSizeAt (eraseFinal img pos)
      (TreePage.slotOffset img s) =
      TreePage.cellSizeAt img (TreePage.slotOffset img s) :=
    TreePage.cellSizeAt_eq_of_bytes
      (type_eraseFinal img pos hinv)
      (loadU16_eraseFinal img pos hinv _ hcs_off)
      (loadU16_eraseFinal img pos hinv _
        (Nat.le_trans hcs_off (Nat.le_add_right _ _)))
  show (eraseFinal img pos).extract
      (TreePage.slotOffset (eraseFinal img pos) t)
      (TreePage.slotOffset (eraseFinal img pos) t +
        TreePage.cellSizeAt (eraseFinal img pos)
          (TreePage.slotOffset (eraseFinal img pos) t)) =
    img.extract (TreePage.slotOffset img s)
      (TreePage.slotOffset img s +
        TreePage.cellSizeAt img (TreePage.slotOffset img s))
  rw [hslot, hszF]
  have hs1 : ((eraseFinal img pos).extract
      (TreePage.slotOffset img s) (TreePage.slotOffset img s +
        TreePage.cellSizeAt img (TreePage.slotOffset img s))).size =
      min (TreePage.slotOffset img s +
        TreePage.cellSizeAt img (TreePage.slotOffset img s)) pageSize -
        TreePage.slotOffset img s := by
    rw [ByteArray.size_extract, size_eraseFinal img pos hinv]
  have hs2 : (img.extract (TreePage.slotOffset img s)
      (TreePage.slotOffset img s +
        TreePage.cellSizeAt img (TreePage.slotOffset img s))).size =
      min (TreePage.slotOffset img s +
        TreePage.cellSizeAt img (TreePage.slotOffset img s)) pageSize -
        TreePage.slotOffset img s := by
    rw [ByteArray.size_extract, hinv.size_eq]
  apply byteArray_ext_of_getElem!
  · rw [hs1, hs2]
  · intro i hi
    have hi2 : i < (img.extract (TreePage.slotOffset img s)
        (TreePage.slotOffset img s +
          TreePage.cellSizeAt img (TreePage.slotOffset img s))).size := by
      omega
    rw [extract_getElem! hi, extract_getElem! hi2,
      getElem!_eraseFinal_content img pos hinv
        (TreePage.slotOffset img s + i)
        (Nat.le_trans hcs_off (Nat.le_add_right _ _))]

-- ------------------------------------------------------------------
-- (d): eraseCell removes exactly the cell at pos
-- ------------------------------------------------------------------

theorem eraseCell_roundtrip (img : PageImage) (pos : Nat)
    (hinv : TreePage.CellInv img) (hpos : pos < TreePage.cellCount img) :
    TreePage.eraseCell img pos = eraseFinal img pos ∧
    TreePage.cellCount (eraseFinal img pos) =
      TreePage.cellCount img - 1 ∧
    (∀ t, t < pos → TreePage.leafCell (eraseFinal img pos) t =
      TreePage.leafCell img t) ∧
    (∀ t, pos ≤ t → t + 1 < TreePage.cellCount img →
      TreePage.leafCell (eraseFinal img pos) t =
        TreePage.leafCell img (t + 1)) ∧
    (∀ t, t < pos → TreePage.internalCell (eraseFinal img pos) t =
      TreePage.internalCell img t) ∧
    (∀ t, pos ≤ t → t + 1 < TreePage.cellCount img →
      TreePage.internalCell (eraseFinal img pos) t =
        TreePage.internalCell img (t + 1)) := by
  have hple : pos ≤ TreePage.cellCount img := by omega
  refine ⟨eraseCell_eq img pos, cellCount_eraseFinal img pos hinv,
    ?_, ?_, ?_, ?_⟩
  · intro t ht
    apply TreePage.leafCell_eq_of_cellContent_eq
    apply cellContent_eraseFinal_of_slot img pos hinv
    · have h := slotOffset_eraseFinal img pos hinv hple t
      rwa [if_neg (by omega)] at h
    · omega
  · intro t ht1 ht2
    apply TreePage.leafCell_eq_of_cellContent_eq
    apply cellContent_eraseFinal_of_slot img pos hinv
    · have h := slotOffset_eraseFinal img pos hinv hple t
      rwa [if_pos ⟨ht1, ht2⟩] at h
    · exact ht2
  · intro t ht
    apply TreePage.internalCell_eq_of_cellContent_eq
    apply cellContent_eraseFinal_of_slot img pos hinv
    · have h := slotOffset_eraseFinal img pos hinv hple t
      rwa [if_neg (by omega)] at h
    · omega
  · intro t ht1 ht2
    apply TreePage.internalCell_eq_of_cellContent_eq
    apply cellContent_eraseFinal_of_slot img pos hinv
    · have h := slotOffset_eraseFinal img pos hinv hple t
      rwa [if_pos ⟨ht1, ht2⟩] at h
    · exact ht2

-- ------------------------------------------------------------------
-- (e): compact, for pages with at most one cell.  The two range
-- loops are evaluated explicitly for cellCount = 0 and = 1.
-- ------------------------------------------------------------------

theorem compact_eq_of_count_zero (img : PageImage)
    (hcount : TreePage.cellCount img = 0) :
    TreePage.compact img =
      storeU16 (copyRange zeroPage pageSize img pageSize
        (pageSize - pageSize)) offContentStart pageSize.toUInt16 := by
  unfold TreePage.compact
  rw [hcount]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  have hr : List.range' 0 [:0].size = ([] : List Nat) := by
    rw [List.range'_eq_map_range]
    simp
  rw [hr]
  simp

theorem compact_eq_of_count_one (img : PageImage)
    (hcount : TreePage.cellCount img = 1) :
    TreePage.compact img =
      storeU16 (TreePage.writeSlot
        (copyRange (copyRange img (TreePage.slotOffset img 0) zeroPage
            (pageSize - TreePage.cellSizeAt img (TreePage.slotOffset img 0))
            (TreePage.cellSizeAt img (TreePage.slotOffset img 0)))
          (pageSize - TreePage.cellSizeAt img (TreePage.slotOffset img 0))
          img
          (pageSize - TreePage.cellSizeAt img (TreePage.slotOffset img 0))
          (pageSize - (pageSize -
            TreePage.cellSizeAt img (TreePage.slotOffset img 0))))
        0 (pageSize - TreePage.cellSizeAt img (TreePage.slotOffset img 0)))
      offContentStart
      (pageSize - TreePage.cellSizeAt img (TreePage.slotOffset img 0)).toUInt16 := by
  unfold TreePage.compact
  rw [hcount]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  have hr : List.range' 0 [:1].size = ([0] : List Nat) := by
    rw [List.range'_eq_map_range]
    simp
  rw [hr]
  simp

/-- slotsBegin of the partially built page inside `compact` (one
cell): the header bytes are copied from `img` unchanged. -/
theorem slotsBegin_copyRange_compact (img : PageImage) (off sz w : Nat)
    (hw : 26 ≤ w) :
    TreePage.slotsBegin (copyRange (copyRange img off zeroPage w sz)
      w img w (pageSize - w)) = TreePage.slotsBegin img := by
  have e24 : offHighKeyLen = 24 := rfl
  unfold TreePage.slotsBegin TreePage.highKeyLength
  congr 1
  congr 1
  unfold loadU16
  rw [copyRange_getElem!_out _ _ _ _ _ _ (Or.inl (by omega)),
    copyRange_getElem!_out _ _ _ _ _ _ (Or.inl (by omega))]

theorem getElem!_compact_one_out (img : PageImage)
    (hinv : TreePage.CellInv img) (hcount : TreePage.cellCount img = 1)
    (j : Nat)
    (hjw : j < pageSize -
      TreePage.cellSizeAt img (TreePage.slotOffset img 0))
    (hjs : j < TreePage.slotsBegin img) (hj6 : j ≠ 6) (hj7 : j ≠ 7) :
    (TreePage.compact img)[j]! = img[j]! := by
  obtain ⟨hcs_off, hbound⟩ := hinv.cells_in 0 (by omega)
  have hsb64 : 64 ≤ TreePage.slotsBegin img := by
    have h := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hsc : TreePage.slotsBegin img ≤ TreePage.contentStart img := by
    have h1 := hinv.slots_le
    rw [hcount] at h1
    simp only [slotSize_mul] at h1
    omega
  have e6 : offContentStart = 6 := rfl
  rw [compact_eq_of_count_one img hcount,
    getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_writeSlot_out _ _ _ _ (Or.inl (by
      rw [slotsBegin_copyRange_compact img _ _ _ (by omega)]
      simp only [slotSize_mul]
      omega)),
    copyRange_getElem!_out _ _ _ _ _ _ (Or.inl hjw)]

theorem getElem!_compact_one_in (img : PageImage)
    (hinv : TreePage.CellInv img) (hcount : TreePage.cellCount img = 1)
    (i : Nat)
    (hi : i < TreePage.cellSizeAt img (TreePage.slotOffset img 0)) :
    (TreePage.compact img)[pageSize -
        TreePage.cellSizeAt img (TreePage.slotOffset img 0) + i]! =
      img[TreePage.slotOffset img 0 + i]! := by
  obtain ⟨hcs_off, hbound⟩ := hinv.cells_in 0 (by omega)
  have hsb64 : 64 ≤ TreePage.slotsBegin img := by
    have h := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hsb2 : TreePage.slotsBegin img + 2 ≤ TreePage.contentStart img := by
    have h1 := hinv.slots_le
    rw [hcount] at h1
    simp only [slotSize_mul] at h1
    omega
  have hw64 : 64 ≤ pageSize -
      TreePage.cellSizeAt img (TreePage.slotOffset img 0) := by omega
  have e6 : offContentStart = 6 := rfl
  rw [compact_eq_of_count_one img hcount,
    getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
    getElem!_writeSlot_out _ _ _ _ (Or.inr (by
      rw [slotsBegin_copyRange_compact img _ _ _ (by omega)]
      simp only [slotSize_mul]
      omega)),
    copyRange_getElem!_in _ _ _ _ _ _ (by omega) (by
      rw [hinv.size_eq]
      omega),
    copyRange_getElem!_in _ _ _ _ _ _ hi (by
      rw [size_zeroPage]
      omega)]

theorem loadU16_compact_one_hdr (img : PageImage)
    (hinv : TreePage.CellInv img) (hcount : TreePage.cellCount img = 1)
    (o : Nat)
    (ho : o + 1 < pageSize -
      TreePage.cellSizeAt img (TreePage.slotOffset img 0))
    (ho6 : o ≠ 6 ∧ o + 1 ≠ 6) (ho7 : o ≠ 7 ∧ o + 1 ≠ 7)
    (hos : o + 1 < TreePage.slotsBegin img) :
    loadU16 (TreePage.compact img) o = loadU16 img o := by
  unfold loadU16
  rw [getElem!_compact_one_out img hinv hcount o (by omega) (by omega)
      ho6.1 ho7.1,
    getElem!_compact_one_out img hinv hcount (o + 1) ho (by omega)
      ho6.2 ho7.2]

theorem size_compact_one (img : PageImage) (hinv : TreePage.CellInv img)
    (hcount : TreePage.cellCount img = 1) :
    (TreePage.compact img).size = pageSize := by
  rw [compact_eq_of_count_one img hcount, size_storeU16,
    TreePage.size_writeSlot, size_copyRange, hinv.size_eq]

theorem type_compact_one (img : PageImage) (hinv : TreePage.CellInv img)
    (hcount : TreePage.cellCount img = 1) :
    TreePage.type (TreePage.compact img) = TreePage.type img := by
  obtain ⟨hcs_off, hbound⟩ := hinv.cells_in 0 (by omega)
  have hsb64 : 64 ≤ TreePage.slotsBegin img := by
    have h := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hsc : TreePage.slotsBegin img ≤ TreePage.contentStart img := by
    have h1 := hinv.slots_le
    rw [hcount] at h1
    simp only [slotSize_mul] at h1
    omega
  have hw64 : 64 ≤ pageSize -
      TreePage.cellSizeAt img (TreePage.slotOffset img 0) := by omega
  unfold TreePage.type
  congr 1
  exact getElem!_compact_one_out img hinv hcount 0 (by omega) (by omega)
    (by omega) (by omega)

theorem cellCount_compact_one (img : PageImage)
    (hinv : TreePage.CellInv img) (hcount : TreePage.cellCount img = 1) :
    TreePage.cellCount (TreePage.compact img) = 1 := by
  obtain ⟨hcs_off, hbound⟩ := hinv.cells_in 0 (by omega)
  have hsb64 : 64 ≤ TreePage.slotsBegin img := by
    have h := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hsc : TreePage.slotsBegin img ≤ TreePage.contentStart img := by
    have h1 := hinv.slots_le
    rw [hcount] at h1
    simp only [slotSize_mul] at h1
    omega
  have hw64 : 64 ≤ pageSize -
      TreePage.cellSizeAt img (TreePage.slotOffset img 0) := by omega
  have e4 : offCellCount = 4 := rfl
  have hl : loadU16 (TreePage.compact img) offCellCount =
      loadU16 img offCellCount :=
    loadU16_compact_one_hdr img hinv hcount offCellCount (by omega)
      (by omega) (by omega) (by omega)
  have hcc : TreePage.cellCount (TreePage.compact img) =
      TreePage.cellCount img := by
    unfold TreePage.cellCount
    rw [hl]
  rw [hcc, hcount]

theorem slotsBegin_compact_one (img : PageImage)
    (hinv : TreePage.CellInv img) (hcount : TreePage.cellCount img = 1) :
    TreePage.slotsBegin (TreePage.compact img) =
      TreePage.slotsBegin img := by
  obtain ⟨hcs_off, hbound⟩ := hinv.cells_in 0 (by omega)
  have hsb64 : 64 ≤ TreePage.slotsBegin img := by
    have h := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hsc : TreePage.slotsBegin img ≤ TreePage.contentStart img := by
    have h1 := hinv.slots_le
    rw [hcount] at h1
    simp only [slotSize_mul] at h1
    omega
  have hw64 : 64 ≤ pageSize -
      TreePage.cellSizeAt img (TreePage.slotOffset img 0) := by omega
  have e24 : offHighKeyLen = 24 := rfl
  have hl : loadU16 (TreePage.compact img) offHighKeyLen =
      loadU16 img offHighKeyLen :=
    loadU16_compact_one_hdr img hinv hcount offHighKeyLen (by omega)
      (by omega) (by omega) (by omega)
  unfold TreePage.slotsBegin TreePage.highKeyLength
  rw [hl]

theorem slotOffset_compact_one (img : PageImage)
    (hinv : TreePage.CellInv img) (hcount : TreePage.cellCount img = 1) :
    TreePage.slotOffset (TreePage.compact img) 0 =
      pageSize - TreePage.cellSizeAt img (TreePage.slotOffset img 0) := by
  obtain ⟨hcs_off, hbound⟩ := hinv.cells_in 0 (by omega)
  have hsc : TreePage.slotsBegin img ≤ TreePage.contentStart img := by
    have h1 := hinv.slots_le
    rw [hcount] at h1
    simp only [slotSize_mul] at h1
    omega
  rw [compact_eq_of_count_one img hcount,
    TreePage.slotOffset_storeU16_cstart]
  refine Eq.trans (TreePage.slotOffset_writeSlot_self _ _ _ ?_) ?_
  · rw [slotsBegin_copyRange_compact img _ _ _ (by
        have h := TreePage.slotsBegin_ge img
        have e2 : headerSize = 64 := rfl
        omega),
      size_copyRange, hinv.size_eq]
    have h1 := hinv.slots_le
    have h2 := hinv.content_le
    rw [hcount] at h1
    simp only [slotSize_mul] at h1
    simp only [slotSize_mul]
    omega
  · exact toNat_toUInt16_of_lt (by
      have ep : pageSize = 4096 := rfl
      omega)

theorem loadU16_compact_one_in0 (img : PageImage)
    (hinv : TreePage.CellInv img) (hcount : TreePage.cellCount img = 1) :
    loadU16 (TreePage.compact img)
        (pageSize - TreePage.cellSizeAt img (TreePage.slotOffset img 0)) =
      loadU16 img (TreePage.slotOffset img 0) := by
  have hsz4 : 4 ≤ TreePage.cellSizeAt img (TreePage.slotOffset img 0) :=
    TreePage.cellSizeAt_ge img _
  have h0 := getElem!_compact_one_in img hinv hcount 0 (by omega)
  have h1 := getElem!_compact_one_in img hinv hcount 1 (by omega)
  rw [show pageSize - TreePage.cellSizeAt img (TreePage.slotOffset img 0)
        + 0 = pageSize -
          TreePage.cellSizeAt img (TreePage.slotOffset img 0) from
      by omega,
    show TreePage.slotOffset img 0 + 0 = TreePage.slotOffset img 0 from
      by omega] at h0
  unfold loadU16
  rw [h0, h1]

theorem loadU16_compact_one_in2 (img : PageImage)
    (hinv : TreePage.CellInv img) (hcount : TreePage.cellCount img = 1) :
    loadU16 (TreePage.compact img)
        (pageSize - TreePage.cellSizeAt img (TreePage.slotOffset img 0)
          + 2) =
      loadU16 img (TreePage.slotOffset img 0 + 2) := by
  have hsz4 : 4 ≤ TreePage.cellSizeAt img (TreePage.slotOffset img 0) :=
    TreePage.cellSizeAt_ge img _
  unfold loadU16
  rw [show pageSize - TreePage.cellSizeAt img (TreePage.slotOffset img 0)
        + 2 + 1 = pageSize -
          TreePage.cellSizeAt img (TreePage.slotOffset img 0) + 3 from
      by omega,
    show TreePage.slotOffset img 0 + 2 + 1 = TreePage.slotOffset img 0 + 3
      from by omega,
    getElem!_compact_one_in img hinv hcount 2 (by omega),
    getElem!_compact_one_in img hinv hcount 3 (by omega)]

/-- Two-offset variant of `TreePage.cellSizeAt_eq_of_bytes`, for
cells that moved (as under `compact`). -/
theorem TreePage.cellSizeAt_eq_of_bytes2 {a b : ByteArray}
    {offa offb : Nat}
    (htype : TreePage.type a = TreePage.type b)
    (h0 : loadU16 a offa = loadU16 b offb)
    (h2 : loadU16 a (offa + 2) = loadU16 b (offb + 2)) :
    TreePage.cellSizeAt a offa = TreePage.cellSizeAt b offb := by
  unfold TreePage.cellSizeAt
  rw [htype, h0, h2]

theorem cellSizeAt_compact_one (img : PageImage)
    (hinv : TreePage.CellInv img) (hcount : TreePage.cellCount img = 1) :
    TreePage.cellSizeAt (TreePage.compact img)
        (pageSize - TreePage.cellSizeAt img (TreePage.slotOffset img 0)) =
      TreePage.cellSizeAt img (TreePage.slotOffset img 0) :=
  TreePage.cellSizeAt_eq_of_bytes2
    (type_compact_one img hinv hcount)
    (loadU16_compact_one_in0 img hinv hcount)
    (loadU16_compact_one_in2 img hinv hcount)

theorem cellContent_compact_one (img : PageImage)
    (hinv : TreePage.CellInv img) (hcount : TreePage.cellCount img = 1) :
    TreePage.cellContent (TreePage.compact img) 0 =
      TreePage.cellContent img 0 := by
  obtain ⟨hcs_off, hbound⟩ := hinv.cells_in 0 (by omega)
  show (TreePage.compact img).extract
      (TreePage.slotOffset (TreePage.compact img) 0)
      (TreePage.slotOffset (TreePage.compact img) 0 +
        TreePage.cellSizeAt (TreePage.compact img)
          (TreePage.slotOffset (TreePage.compact img) 0)) =
    img.extract (TreePage.slotOffset img 0)
      (TreePage.slotOffset img 0 +
        TreePage.cellSizeAt img (TreePage.slotOffset img 0))
  rw [slotOffset_compact_one img hinv hcount,
    cellSizeAt_compact_one img hinv hcount]
  have hs1 : ((TreePage.compact img).extract
      (pageSize - TreePage.cellSizeAt img (TreePage.slotOffset img 0))
      (pageSize - TreePage.cellSizeAt img (TreePage.slotOffset img 0) +
        TreePage.cellSizeAt img (TreePage.slotOffset img 0))).size =
      TreePage.cellSizeAt img (TreePage.slotOffset img 0) := by
    rw [ByteArray.size_extract, size_compact_one img hinv hcount]
    omega
  have hs2 : (img.extract (TreePage.slotOffset img 0)
      (TreePage.slotOffset img 0 +
        TreePage.cellSizeAt img (TreePage.slotOffset img 0))).size =
      TreePage.cellSizeAt img (TreePage.slotOffset img 0) := by
    rw [ByteArray.size_extract, hinv.size_eq]
    omega
  apply byteArray_ext_of_getElem!
  · rw [hs1, hs2]
  · intro i hi
    have hi2 : i < (img.extract (TreePage.slotOffset img 0)
        (TreePage.slotOffset img 0 +
          TreePage.cellSizeAt img (TreePage.slotOffset img 0))).size := by
      omega
    rw [extract_getElem! hi, extract_getElem! hi2,
      getElem!_compact_one_in img hinv hcount i (by omega)]

/-- (e), strongest proved form: `compact` preserves the cell count
and every observable cell on pages with at most one cell. -/
theorem compact_roundtrip_le_one (img : PageImage)
    (hinv : TreePage.CellInv img)
    (hcount : TreePage.cellCount img ≤ 1) :
    TreePage.cellCount (TreePage.compact img) =
      TreePage.cellCount img ∧
    (∀ t, t < TreePage.cellCount img →
      TreePage.leafCell (TreePage.compact img) t =
        TreePage.leafCell img t) ∧
    (∀ t, t < TreePage.cellCount img →
      TreePage.internalCell (TreePage.compact img) t =
        TreePage.internalCell img t) := by
  obtain h0 | h1 : TreePage.cellCount img = 0 ∨
      TreePage.cellCount img = 1 := by omega
  · have hcc : TreePage.cellCount (copyRange zeroPage pageSize img
        pageSize (pageSize - pageSize)) = TreePage.cellCount img := by
      have e4 : offCellCount = 4 := rfl
      have ep : pageSize = 4096 := rfl
      unfold TreePage.cellCount
      congr 1
      unfold loadU16
      rw [copyRange_getElem!_out _ _ _ _ _ _ (Or.inl (by omega)),
        copyRange_getElem!_out _ _ _ _ _ _ (Or.inl (by omega))]
    refine ⟨?_, fun t ht => (by omega : False).elim,
      fun t ht => (by omega : False).elim⟩
    rw [compact_eq_of_count_zero img h0,
      TreePage.cellCount_storeU16_cstart, hcc, h0]
  · refine ⟨?_, ?_, ?_⟩
    · rw [cellCount_compact_one img hinv h1, h1]
    · intro t ht
      have ht0 : t = 0 := by omega
      rw [ht0]
      apply TreePage.leafCell_eq_of_cellContent_eq
      exact cellContent_compact_one img hinv h1
    · intro t ht
      have ht0 : t = 0 := by omega
      rw [ht0]
      apply TreePage.internalCell_eq_of_cellContent_eq
      exact cellContent_compact_one img hinv h1

-- ------------------------------------------------------------------
-- Round 3: `compact` for general `cellCount`, and the compact-first
-- branch of `insertCell`.
--
-- `compact`'s copy loop is characterized by the structural
-- recursion `compactState` below (state after processing `k`
-- cells: the offsets array, the scratch page, and the write
-- cursor), proved equal to the loop's `List.foldl` form; the slot
-- rewrite loop is `compactSlots`.  The loop invariant is: after
-- `k` cells, the write cursor is `pageSize - cellPrefix img k`,
-- the offsets array's first `k` entries are the packed positions
-- of the first `k` cells, and the scratch page holds the first
-- `k` cells' bytes packed contiguously at the end of the page.
--
-- One genuine side condition beyond `CellInv` is needed, stated
-- as `hfit` in the theorems below: the live bytes fit alongside
-- the header and slot array,
--   `slotsBegin img + slotSize * cellCount img + cellPrefix img
--     (cellCount img) ≤ pageSize`.
-- `CellInv` alone does not bound the sum of the cell sizes (it
-- does not state that cells are disjoint), and if that sum
-- exceeded the page the write cursor (a Nat subtraction) would
-- saturate and the packed image would overwrite the header.
-- For pages the implementation actually builds the condition
-- holds: it is exactly the content of `TreePage.fits` for a
-- zero-size cell, and the compact-first insert branch below
-- derives it from `fits img content.size = true`.
-- ------------------------------------------------------------------

/-- Total size of the first `k` cells of `img` (the sum the copy
loop's write cursor subtracts from `pageSize`). -/
def cellPrefix (img : ByteArray) (k : Nat) : Nat :=
  ((List.range k).map
    (fun i => TreePage.cellSizeAt img (TreePage.slotOffset img i))).sum

theorem cellPrefix_zero (img : ByteArray) : cellPrefix img 0 = 0 := rfl

theorem cellPrefix_succ (img : ByteArray) (k : Nat) :
    cellPrefix img (k + 1) = cellPrefix img k +
      TreePage.cellSizeAt img (TreePage.slotOffset img k) := by
  unfold cellPrefix
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem cellPrefix_mono (img : ByteArray) {k n : Nat} (h : k ≤ n) :
    cellPrefix img k ≤ cellPrefix img n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [show k + (d + 1) = k + d + 1 from by omega, cellPrefix_succ]
    omega

/-- The state of `compact`'s copy loop after processing `k`
cells: `(newOffsets, scratch, write)`. -/
def compactState (img : PageImage) : Nat → Array Nat × ByteArray × Nat
  | 0 => (#[], zeroPage, pageSize)
  | k + 1 =>
    let s := compactState img k
    let w := s.2.2 -
      TreePage.cellSizeAt img (TreePage.slotOffset img k)
    (s.1.push w,
      copyRange img (TreePage.slotOffset img k) s.2.1 w
        (TreePage.cellSizeAt img (TreePage.slotOffset img k)), w)

theorem foldl_compactState (img : PageImage) (k : Nat) :
    List.foldl
      (fun b a => (b.1.push (b.2.2 -
          TreePage.cellSizeAt img (TreePage.slotOffset img a)),
        copyRange img (TreePage.slotOffset img a) b.2.1
          (b.2.2 - TreePage.cellSizeAt img (TreePage.slotOffset img a))
          (TreePage.cellSizeAt img (TreePage.slotOffset img a)),
        b.2.2 - TreePage.cellSizeAt img (TreePage.slotOffset img a)))
      (#[], zeroPage, pageSize) (List.range k) =
      compactState img k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rfl

/-- The result of `compact`'s slot-rewrite loop: write slot `k`
from `offs[k]!`, for `k` below the given bound, in order. -/
def compactSlots (base : PageImage) (offs : Array Nat) :
    Nat → PageImage
  | 0 => base
  | k + 1 => TreePage.writeSlot (compactSlots base offs k) k offs[k]!

theorem foldl_compactSlots (base : PageImage) (offs : Array Nat)
    (k : Nat) :
    List.foldl (fun b a => TreePage.writeSlot b a offs[a]!) base
        (List.range k) =
      compactSlots base offs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rfl

/-- `TreePage.compact`, unfolded: run the copy loop
(`compactState`), copy the packed suffix of the scratch page back
over the original image, rewrite the slots (`compactSlots`), and
store the new content start. -/
theorem compact_eq (img : PageImage) :
    TreePage.compact img =
      storeU16 (compactSlots
          (copyRange (compactState img (TreePage.cellCount img)).2.1
            (compactState img (TreePage.cellCount img)).2.2 img
            (compactState img (TreePage.cellCount img)).2.2
            (pageSize -
              (compactState img (TreePage.cellCount img)).2.2))
          (compactState img (TreePage.cellCount img)).1
          (TreePage.cellCount img))
        offContentStart
        (compactState img (TreePage.cellCount img)).2.2.toUInt16 := by
  unfold TreePage.compact
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  have hr : ∀ n : Nat, List.range' 0 [:n].size = List.range n := by
    intro n
    rw [List.range'_eq_map_range]
    simp
  rw [hr, foldl_compactState]
  show storeU16 (List.foldl
      (fun b a => TreePage.writeSlot b a
        (compactState img (TreePage.cellCount img)).1[a]!)
      (copyRange (compactState img (TreePage.cellCount img)).2.1
        (compactState img (TreePage.cellCount img)).2.2 img
        (compactState img (TreePage.cellCount img)).2.2
        (pageSize - (compactState img (TreePage.cellCount img)).2.2))
      (List.range (TreePage.cellCount img)))
    offContentStart
    (compactState img (TreePage.cellCount img)).2.2.toUInt16 = _
  rw [foldl_compactSlots]

theorem compactState_succ (img : PageImage) (k : Nat) :
    compactState img (k + 1) =
      ((compactState img k).1.push
          ((compactState img k).2.2 -
            TreePage.cellSizeAt img (TreePage.slotOffset img k)),
        copyRange img (TreePage.slotOffset img k)
          (compactState img k).2.1
          ((compactState img k).2.2 -
            TreePage.cellSizeAt img (TreePage.slotOffset img k))
          (TreePage.cellSizeAt img (TreePage.slotOffset img k)),
        (compactState img k).2.2 -
          TreePage.cellSizeAt img (TreePage.slotOffset img k)) := rfl

theorem array_push_get!_lt (a : Array Nat) (x : Nat) (i : Nat)
    (h : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by rw [Array.size_push]; omega),
    getElem!_pos a i h]
  exact Array.getElem_push_lt h

theorem array_push_get!_self (a : Array Nat) (x : Nat) :
    (a.push x)[a.size]! = x := by
  rw [getElem!_pos _ _ (by rw [Array.size_push]; omega)]
  simp

/-- Loop invariant, write cursor: after `k` cells the cursor is
`pageSize` minus the total size of those cells (no saturation,
given the prefix fits the page). -/
theorem compactState_write (img : PageImage) : ∀ k,
    cellPrefix img k ≤ pageSize →
    (compactState img k).2.2 = pageSize - cellPrefix img k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    have hPk : cellPrefix img k ≤ pageSize :=
      Nat.le_trans (cellPrefix_mono img (Nat.le_succ k)) h
    have hw := ih hPk
    rw [compactState_succ, cellPrefix_succ]
    show (compactState img k).2.2 -
        TreePage.cellSizeAt img (TreePage.slotOffset img k) =
      pageSize - (cellPrefix img k +
        TreePage.cellSizeAt img (TreePage.slotOffset img k))
    rw [hw]
    have e := cellPrefix_succ img k
    omega

theorem compactState_scratch_size (img : PageImage) : ∀ k,
    (compactState img k).2.1.size = pageSize := by
  intro k
  induction k with
  | zero => exact size_zeroPage
  | succ k ih =>
    rw [compactState_succ]
    show (copyRange img (TreePage.slotOffset img k)
      (compactState img k).2.1 _ _).size = pageSize
    rw [size_copyRange]
    exact ih

theorem compactState_offsets_size (img : PageImage) : ∀ k,
    (compactState img k).1.size = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [compactState_succ]
    show ((compactState img k).1.push _).size = k + 1
    rw [Array.size_push, ih]

/-- Loop invariant, offsets: entry `t` of the offsets array is
the packed position of cell `t`. -/
theorem compactState_offsets_get! (img : PageImage) : ∀ k,
    cellPrefix img k ≤ pageSize → ∀ t, t < k →
    (compactState img k).1[t]! = pageSize - cellPrefix img (t + 1) := by
  intro k
  induction k with
  | zero => intro _ t ht; omega
  | succ k ih =>
    intro h t ht
    have hPk : cellPrefix img k ≤ pageSize :=
      Nat.le_trans (cellPrefix_mono img (Nat.le_succ k)) h
    have hw : (compactState img k).2.2 -
        TreePage.cellSizeAt img (TreePage.slotOffset img k) =
        pageSize - cellPrefix img (k + 1) := by
      rw [compactState_write img k hPk, cellPrefix_succ]
      have e := cellPrefix_succ img k
      omega
    rw [compactState_succ]
    show ((compactState img k).1.push _)[t]! =
      pageSize - cellPrefix img (t + 1)
    by_cases htk : t = k
    · have hsz := compactState_offsets_size img k
      have hself := array_push_get!_self (compactState img k).1
        ((compactState img k).2.2 -
          TreePage.cellSizeAt img (TreePage.slotOffset img k))
      rw [hsz] at hself
      rw [htk]
      exact hself.trans hw
    · have ht' : t < k := by omega
      rw [array_push_get!_lt _ _ _ (by
        rw [compactState_offsets_size img k]; exact ht')]
      exact ih hPk t ht'

/-- Loop invariant, scratch contents: the scratch page holds the
first `k` cells' bytes packed contiguously against the end of
the page, in slot order. -/
theorem compactState_scratch_get! (img : PageImage) : ∀ k,
    cellPrefix img k ≤ pageSize → ∀ t, t < k → ∀ i,
    i < TreePage.cellSizeAt img (TreePage.slotOffset img t) →
    (compactState img k).2.1[pageSize - cellPrefix img (t + 1) + i]! =
      img[TreePage.slotOffset img t + i]! := by
  intro k
  induction k with
  | zero => intro _ t ht; omega
  | succ k ih =>
    intro h t ht i hi
    have hPk : cellPrefix img k ≤ pageSize :=
      Nat.le_trans (cellPrefix_mono img (Nat.le_succ k)) h
    have hw : (compactState img k).2.2 -
        TreePage.cellSizeAt img (TreePage.slotOffset img k) =
        pageSize - cellPrefix img (k + 1) := by
      rw [compactState_write img k hPk, cellPrefix_succ]
      have e := cellPrefix_succ img k
      omega
    rw [compactState_succ]
    show (copyRange img (TreePage.slotOffset img k)
        (compactState img k).2.1
        ((compactState img k).2.2 -
          TreePage.cellSizeAt img (TreePage.slotOffset img k))
        (TreePage.cellSizeAt img (TreePage.slotOffset img k)))[pageSize - cellPrefix img (t + 1) + i]! =
      img[TreePage.slotOffset img t + i]!
    rw [hw]
    by_cases htk : t = k
    · rw [htk] at hi
      rw [htk]
      exact copyRange_getElem!_in img (TreePage.slotOffset img k)
        (compactState img k).2.1 (pageSize - cellPrefix img (k + 1))
        (TreePage.cellSizeAt img (TreePage.slotOffset img k)) i hi
        (by
          have e := cellPrefix_succ img k
          rw [compactState_scratch_size img k]
          omega)
    · have ht' : t < k := by omega
      have hmono : cellPrefix img (t + 1) ≤ cellPrefix img k :=
        cellPrefix_mono img (by omega)
      rw [copyRange_getElem!_out img (TreePage.slotOffset img k)
        (compactState img k).2.1 (pageSize - cellPrefix img (k + 1))
        (TreePage.cellSizeAt img (TreePage.slotOffset img k))
        (pageSize - cellPrefix img (t + 1) + i) (Or.inr (by
          have e := cellPrefix_succ img k
          omega))]
      exact ih hPk t ht' i hi

-- ------------------------------------------------------------------
-- compactSlots specifications
-- ------------------------------------------------------------------

theorem compactSlots_succ (base : PageImage) (offs : Array Nat)
    (k : Nat) :
    compactSlots base offs (k + 1) =
      TreePage.writeSlot (compactSlots base offs k) k offs[k]! := rfl

theorem slotsBegin_compactSlots (base : PageImage) (offs : Array Nat) :
    ∀ k, TreePage.slotsBegin (compactSlots base offs k) =
      TreePage.slotsBegin base := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [compactSlots_succ, TreePage.slotsBegin_writeSlot]
    exact ih

theorem size_compactSlots (base : PageImage) (offs : Array Nat) :
    ∀ k, (compactSlots base offs k).size = base.size := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [compactSlots_succ, TreePage.size_writeSlot]
    exact ih

theorem cellCount_compactSlots (base : PageImage) (offs : Array Nat) :
    ∀ k, TreePage.cellCount (compactSlots base offs k) =
      TreePage.cellCount base := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [compactSlots_succ, TreePage.cellCount_writeSlot]
    exact ih

theorem getElem!_compactSlots_out (base : PageImage) (offs : Array Nat) :
    ∀ k, ∀ j, (j < TreePage.slotsBegin base ∨
        TreePage.slotsBegin base + 2 * k ≤ j) →
      (compactSlots base offs k)[j]! = base[j]! := by
  intro k
  induction k with
  | zero => intro j _; rfl
  | succ k ih =>
    intro j hj
    rw [compactSlots_succ]
    have hsb : TreePage.slotsBegin (compactSlots base offs k) =
        TreePage.slotsBegin base := slotsBegin_compactSlots base offs k
    rw [getElem!_writeSlot_out _ _ _ _ (by
      rw [hsb]
      simp only [slotSize_mul]
      rcases hj with hl | hr
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))]
    apply ih
    rcases hj with hl | hr
    · exact Or.inl hl
    · exact Or.inr (by omega)

theorem slotOffset_compactSlots (base : PageImage) (offs : Array Nat) :
    ∀ k, (∀ s, s < k → TreePage.slotsBegin base + 2 * s + 2 ≤
        base.size) →
      ∀ t, t < k → offs[t]! < 65536 →
      TreePage.slotOffset (compactSlots base offs k) t = offs[t]! := by
  intro k
  induction k with
  | zero => intro _ t ht; omega
  | succ k ih =>
    intro hsz t ht hoff
    rw [compactSlots_succ]
    by_cases htk : t = k
    · have hself := TreePage.slotOffset_writeSlot_self
        (compactSlots base offs k) k offs[k]! (by
          rw [slotsBegin_compactSlots, size_compactSlots]
          exact hsz k (by omega))
      rw [htk, hself]
      exact toNat_toUInt16_of_lt (by
        rw [← htk]
        exact hoff)
    · have ht' : t < k := by omega
      rw [TreePage.slotOffset_writeSlot_ne _ _ _ _ htk]
      exact ih (fun s hs => hsz s (by omega)) t ht' hoff

-- ------------------------------------------------------------------
-- The general compact theorem.  Throughout, `W` abbreviates
-- `pageSize - cellPrefix img (cellCount img)`, the final write
-- cursor: the packed cells occupy `[W, pageSize)`.
-- ------------------------------------------------------------------

/-- Master characterization of `compact` for general `cellCount`,
under `CellInv` plus the fit condition `hfit` (live bytes fit
alongside header and slots). -/
theorem compact_master (img : PageImage)
    (hinv : TreePage.CellInv img)
    (hfit : TreePage.slotsBegin img + slotSize * TreePage.cellCount img +
      cellPrefix img (TreePage.cellCount img) ≤ pageSize) :
    (TreePage.compact img).size = pageSize ∧
    TreePage.type (TreePage.compact img) = TreePage.type img ∧
    TreePage.cellCount (TreePage.compact img) =
      TreePage.cellCount img ∧
    TreePage.slotsBegin (TreePage.compact img) =
      TreePage.slotsBegin img ∧
    TreePage.contentStart (TreePage.compact img) =
      pageSize - cellPrefix img (TreePage.cellCount img) ∧
    (∀ t, t < TreePage.cellCount img →
      TreePage.slotOffset (TreePage.compact img) t =
        pageSize - cellPrefix img (t + 1)) ∧
    (∀ t, t < TreePage.cellCount img → ∀ i,
      i < TreePage.cellSizeAt img (TreePage.slotOffset img t) →
      (TreePage.compact img)[pageSize - cellPrefix img (t + 1) + i]! =
        img[TreePage.slotOffset img t + i]!) := by
  have e6 : offContentStart = 6 := rfl
  have ep : pageSize = 4096 := rfl
  have hcle : TreePage.contentStart img ≤ pageSize := hinv.content_le
  have hPn : cellPrefix img (TreePage.cellCount img) ≤ pageSize := by
    have h1 : slotSize * (TreePage.cellCount img) = 2 * (TreePage.cellCount img) := slotSize_mul (TreePage.cellCount img)
    omega
  have hW : (compactState img (TreePage.cellCount img)).2.2 = (pageSize - cellPrefix img (TreePage.cellCount img)) :=
    compactState_write img (TreePage.cellCount img) hPn
  have hWge : TreePage.slotsBegin img + 2 * (TreePage.cellCount img) ≤ (pageSize - cellPrefix img (TreePage.cellCount img)) := by
    have h1 : slotSize * (TreePage.cellCount img) = 2 * (TreePage.cellCount img) := slotSize_mul (TreePage.cellCount img)
    omega
  have hsb64 : 64 ≤ TreePage.slotsBegin img := by
    have h := TreePage.slotsBegin_ge img
    have e2 : headerSize = 64 := rfl
    omega
  have hsle : TreePage.slotsBegin img + 2 * (TreePage.cellCount img) ≤
      TreePage.contentStart img := by
    have h1 := hinv.slots_le
    simp only [slotSize_mul] at h1
    omega
  -- The compacted page, in the unfolded form of `compact_eq`.
  have hcompact : TreePage.compact img =
      storeU16 (compactSlots
          (copyRange (compactState img (TreePage.cellCount img)).2.1 (pageSize - cellPrefix img (TreePage.cellCount img)) img (pageSize - cellPrefix img (TreePage.cellCount img)) (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img))))
          (compactState img (TreePage.cellCount img)).1 (TreePage.cellCount img))
        offContentStart (pageSize - cellPrefix img (TreePage.cellCount img)).toUInt16 := by
    have h := compact_eq img
    rw [hW] at h
    exact h
  -- Facts about the base page `out0` (packed suffix copied back).
  have hsize0 : (copyRange (compactState img (TreePage.cellCount img)).2.1 (pageSize - cellPrefix img (TreePage.cellCount img)) img (pageSize - cellPrefix img (TreePage.cellCount img))
      (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img)))).size = pageSize := by
    rw [size_copyRange]
    exact hinv.size_eq
  have hload0 : ∀ o, o + 2 ≤ (pageSize - cellPrefix img (TreePage.cellCount img)) → loadU16 (copyRange
        (compactState img (TreePage.cellCount img)).2.1 (pageSize - cellPrefix img (TreePage.cellCount img)) img (pageSize - cellPrefix img (TreePage.cellCount img)) (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img)))) o =
      loadU16 img o := fun o ho =>
    loadU16_copyRange_ne _ _ _ _ _ _ (Or.inl ho)
  have hsb0 : TreePage.slotsBegin (copyRange (compactState img (TreePage.cellCount img)).2.1
        (pageSize - cellPrefix img (TreePage.cellCount img)) img (pageSize - cellPrefix img (TreePage.cellCount img)) (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img)))) = TreePage.slotsBegin img := by
    unfold TreePage.slotsBegin TreePage.highKeyLength
    congr 1
    congr 1
    exact hload0 offHighKeyLen (by
      have e : offHighKeyLen = 24 := rfl
      omega)
  have hcc0 : TreePage.cellCount (copyRange (compactState img (TreePage.cellCount img)).2.1
        (pageSize - cellPrefix img (TreePage.cellCount img)) img (pageSize - cellPrefix img (TreePage.cellCount img)) (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img)))) = (TreePage.cellCount img) := by
    show (loadU16 (copyRange (compactState img (TreePage.cellCount img)).2.1
        (pageSize - cellPrefix img (TreePage.cellCount img)) img
        (pageSize - cellPrefix img (TreePage.cellCount img))
        (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img))))
        offCellCount).toNat =
      (loadU16 img offCellCount).toNat
    congr 1
    exact hload0 offCellCount (by
      have e : offCellCount = 4 := rfl
      omega)
  have hget0ge : ∀ j, (pageSize - cellPrefix img (TreePage.cellCount img)) ≤ j → j < pageSize →
      (copyRange (compactState img (TreePage.cellCount img)).2.1 (pageSize - cellPrefix img (TreePage.cellCount img)) img (pageSize - cellPrefix img (TreePage.cellCount img))
        (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img))))[j]! = (compactState img (TreePage.cellCount img)).2.1[j]! := by
    intro j hj1 hj2
    have hji : (pageSize - cellPrefix img (TreePage.cellCount img)) + (j - (pageSize - cellPrefix img (TreePage.cellCount img))) = j := by omega
    have h := copyRange_getElem!_in (compactState img (TreePage.cellCount img)).2.1 (pageSize - cellPrefix img (TreePage.cellCount img)) img (pageSize - cellPrefix img (TreePage.cellCount img))
      (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img))) (j - (pageSize - cellPrefix img (TreePage.cellCount img))) (by omega) (by
        rw [hinv.size_eq]
        omega)
    rwa [hji] at h
  -- Facts about the slot-rewritten page.
  have hsbF : TreePage.slotsBegin (compactSlots
        (copyRange (compactState img (TreePage.cellCount img)).2.1 (pageSize - cellPrefix img (TreePage.cellCount img)) img (pageSize - cellPrefix img (TreePage.cellCount img)) (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img))))
        (compactState img (TreePage.cellCount img)).1 (TreePage.cellCount img)) = TreePage.slotsBegin img := by
    rw [slotsBegin_compactSlots, hsb0]
  have hsizeF : (compactSlots
        (copyRange (compactState img (TreePage.cellCount img)).2.1 (pageSize - cellPrefix img (TreePage.cellCount img)) img (pageSize - cellPrefix img (TreePage.cellCount img)) (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img))))
        (compactState img (TreePage.cellCount img)).1 (TreePage.cellCount img)).size = pageSize := by
    rw [size_compactSlots]
    exact hsize0
  have hgetF : ∀ j, j < TreePage.slotsBegin img ∨ (pageSize - cellPrefix img (TreePage.cellCount img)) ≤ j →
      (compactSlots
        (copyRange (compactState img (TreePage.cellCount img)).2.1 (pageSize - cellPrefix img (TreePage.cellCount img)) img (pageSize - cellPrefix img (TreePage.cellCount img)) (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img))))
        (compactState img (TreePage.cellCount img)).1 (TreePage.cellCount img))[j]! =
      (copyRange (compactState img (TreePage.cellCount img)).2.1 (pageSize - cellPrefix img (TreePage.cellCount img)) img (pageSize - cellPrefix img (TreePage.cellCount img))
        (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img))))[j]! := by
    intro j hj
    apply getElem!_compactSlots_out
    rw [hsb0]
    rcases hj with hl | hr
    · exact Or.inl hl
    · exact Or.inr (by omega)
  have hloadF : ∀ o, o + 2 ≤ TreePage.slotsBegin img →
      loadU16 (compactSlots
          (copyRange (compactState img (TreePage.cellCount img)).2.1 (pageSize - cellPrefix img (TreePage.cellCount img)) img (pageSize - cellPrefix img (TreePage.cellCount img)) (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img))))
          (compactState img (TreePage.cellCount img)).1 (TreePage.cellCount img)) o = loadU16 img o := by
    intro o ho
    apply loadU16_congr
    intro j hj1 hj2
    rw [hgetF j (Or.inl (by omega))]
    exact copyRange_getElem!_out _ _ _ _ _ _ (Or.inl (by omega))
  have hslotF : ∀ t, t < (TreePage.cellCount img) →
      TreePage.slotOffset (compactSlots
          (copyRange (compactState img (TreePage.cellCount img)).2.1 (pageSize - cellPrefix img (TreePage.cellCount img)) img (pageSize - cellPrefix img (TreePage.cellCount img)) (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img))))
          (compactState img (TreePage.cellCount img)).1 (TreePage.cellCount img)) t =
        pageSize - cellPrefix img (t + 1) := by
    intro t ht
    have h1 := slotOffset_compactSlots
      (copyRange (compactState img (TreePage.cellCount img)).2.1 (pageSize - cellPrefix img (TreePage.cellCount img)) img (pageSize - cellPrefix img (TreePage.cellCount img)) (pageSize - (pageSize - cellPrefix img (TreePage.cellCount img))))
      (compactState img (TreePage.cellCount img)).1 (TreePage.cellCount img) (fun s hs => by
        rw [hsb0, hsize0]
        omega) t ht (by
          rw [compactState_offsets_get! img (TreePage.cellCount img) hPn t ht]
          omega)
    rw [h1, compactState_offsets_get! img (TreePage.cellCount img) hPn t ht]
  -- Assemble.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcompact, size_storeU16]
    exact hsizeF
  · rw [hcompact, TreePage.type_storeU16_header _ offContentStart _ (by omega)]
    unfold TreePage.type
    congr 1
    rw [hgetF offType (Or.inl (by
      have e1 : offType = 0 := rfl
      omega))]
    exact copyRange_getElem!_out _ _ _ _ _ _ (Or.inl (by
      have e1 : offType = 0 := rfl
      omega))
  · rw [hcompact, TreePage.cellCount_storeU16_cstart,
      cellCount_compactSlots, hcc0]
  · rw [hcompact]
    unfold TreePage.slotsBegin TreePage.highKeyLength
    congr 1
    congr 1
    rw [loadU16_storeU16_ne _ _ _ _ (by
      have e1 : offHighKeyLen = 24 := rfl
      omega)]
    exact hloadF offHighKeyLen (by
      have e : offHighKeyLen = 24 := rfl
      omega)
  · rw [hcompact, TreePage.contentStart_storeU16_self _ _ (by
      rw [hsizeF]
      omega)]
    exact toNat_toUInt16_of_lt (by omega)
  · intro t ht
    rw [hcompact, TreePage.slotOffset_storeU16_cstart]
    exact hslotF t ht
  · intro t ht i hi
    obtain ⟨hcs_off, hbound⟩ := hinv.cells_in t ht
    have hpt : cellPrefix img (t + 1) ≤ cellPrefix img (TreePage.cellCount img) :=
      cellPrefix_mono img (by omega)
    have hp : pageSize - cellPrefix img (t + 1) + i < pageSize := by
      have e := cellPrefix_succ img t
      omega
    have hge : (pageSize - cellPrefix img (TreePage.cellCount img)) ≤ pageSize - cellPrefix img (t + 1) + i := by omega
    rw [hcompact,
      getElem!_storeU16_ne _ _ _ _ (by omega) (by omega),
      hgetF _ (Or.inr hge), hget0ge _ hge hp]
    exact compactState_scratch_get! img (TreePage.cellCount img) hPn t ht i hi

theorem cellSizeAt_compact_gen (img : PageImage)
    (hinv : TreePage.CellInv img)
    (hfit : TreePage.slotsBegin img + slotSize * TreePage.cellCount img +
      cellPrefix img (TreePage.cellCount img) ≤ pageSize)
    (t : Nat) (ht : t < TreePage.cellCount img) :
    TreePage.cellSizeAt (TreePage.compact img)
        (pageSize - cellPrefix img (t + 1)) =
      TreePage.cellSizeAt img (TreePage.slotOffset img t) := by
  have hm := compact_master img hinv hfit
  have hsz4 : 4 ≤ TreePage.cellSizeAt img (TreePage.slotOffset img t) :=
    TreePage.cellSizeAt_ge img _
  have hl0 : loadU16 (TreePage.compact img)
        (pageSize - cellPrefix img (t + 1)) =
      loadU16 img (TreePage.slotOffset img t) := by
    unfold loadU16
    have h0 := hm.2.2.2.2.2.2 t ht 0 (by omega)
    have h1 := hm.2.2.2.2.2.2 t ht 1 (by omega)
    rw [show pageSize - cellPrefix img (t + 1) + 0 =
          pageSize - cellPrefix img (t + 1) from by omega,
      show TreePage.slotOffset img t + 0 =
          TreePage.slotOffset img t from by omega] at h0
    rw [h0, h1]
  have hl2 : loadU16 (TreePage.compact img)
        (pageSize - cellPrefix img (t + 1) + 2) =
      loadU16 img (TreePage.slotOffset img t + 2) := by
    unfold loadU16
    rw [show pageSize - cellPrefix img (t + 1) + 2 + 1 =
          pageSize - cellPrefix img (t + 1) + 3 from by omega,
      show TreePage.slotOffset img t + 2 + 1 =
          TreePage.slotOffset img t + 3 from by omega,
      hm.2.2.2.2.2.2 t ht 2 (by omega),
      hm.2.2.2.2.2.2 t ht 3 (by omega)]
  exact TreePage.cellSizeAt_eq_of_bytes2 hm.2.1 hl0 hl2

theorem cellContent_compact_gen (img : PageImage)
    (hinv : TreePage.CellInv img)
    (hfit : TreePage.slotsBegin img + slotSize * TreePage.cellCount img +
      cellPrefix img (TreePage.cellCount img) ≤ pageSize)
    (t : Nat) (ht : t < TreePage.cellCount img) :
    TreePage.cellContent (TreePage.compact img) t =
      TreePage.cellContent img t := by
  have hm := compact_master img hinv hfit
  obtain ⟨hcs_off, hbound⟩ := hinv.cells_in t ht
  have hPn : cellPrefix img (TreePage.cellCount img) ≤ pageSize := by
    have h1 : slotSize * TreePage.cellCount img =
        2 * TreePage.cellCount img := slotSize_mul _
    omega
  have hpt : cellPrefix img (t + 1) ≤
      cellPrefix img (TreePage.cellCount img) :=
    cellPrefix_mono img (by omega)
  show (TreePage.compact img).extract
      (TreePage.slotOffset (TreePage.compact img) t)
      (TreePage.slotOffset (TreePage.compact img) t +
        TreePage.cellSizeAt (TreePage.compact img)
          (TreePage.slotOffset (TreePage.compact img) t)) =
    img.extract (TreePage.slotOffset img t)
      (TreePage.slotOffset img t +
        TreePage.cellSizeAt img (TreePage.slotOffset img t))
  rw [hm.2.2.2.2.2.1 t ht, cellSizeAt_compact_gen img hinv hfit t ht]
  have hs1 : ((TreePage.compact img).extract
      (pageSize - cellPrefix img (t + 1))
      (pageSize - cellPrefix img (t + 1) +
        TreePage.cellSizeAt img (TreePage.slotOffset img t))).size =
      TreePage.cellSizeAt img (TreePage.slotOffset img t) := by
    rw [ByteArray.size_extract, hm.1]
    have e := cellPrefix_succ img t
    omega
  have hs2 : (img.extract (TreePage.slotOffset img t)
      (TreePage.slotOffset img t +
        TreePage.cellSizeAt img (TreePage.slotOffset img t))).size =
      TreePage.cellSizeAt img (TreePage.slotOffset img t) := by
    rw [ByteArray.size_extract, hinv.size_eq]
    omega
  apply byteArray_ext_of_getElem!
  · rw [hs1, hs2]
  · intro i hi
    have hi2 : i < (img.extract (TreePage.slotOffset img t)
        (TreePage.slotOffset img t +
          TreePage.cellSizeAt img (TreePage.slotOffset img t))).size := by
      omega
    rw [extract_getElem! hi, extract_getElem! hi2]
    exact hm.2.2.2.2.2.2 t ht i (by omega)

/-- (a) General compact round trip: for a page satisfying
`CellInv` whose live bytes fit alongside header and slots,
`compact` preserves the cell count and every observable cell,
and the result again satisfies `CellInv`.  This generalizes
`compact_roundtrip_le_one` (which needed no fit condition
because with at most one cell it follows from `CellInv`). -/
theorem compact_roundtrip (img : PageImage)
    (hinv : TreePage.CellInv img)
    (hfit : TreePage.slotsBegin img + slotSize * TreePage.cellCount img +
      cellPrefix img (TreePage.cellCount img) ≤ pageSize) :
    TreePage.cellCount (TreePage.compact img) =
      TreePage.cellCount img ∧
    (∀ t, t < TreePage.cellCount img →
      TreePage.leafCell (TreePage.compact img) t =
        TreePage.leafCell img t) ∧
    (∀ t, t < TreePage.cellCount img →
      TreePage.internalCell (TreePage.compact img) t =
        TreePage.internalCell img t) ∧
    TreePage.CellInv (TreePage.compact img) ∧
    TreePage.contentStart (TreePage.compact img) =
      pageSize - cellPrefix img (TreePage.cellCount img) := by
  have hm := compact_master img hinv hfit
  have hPn : cellPrefix img (TreePage.cellCount img) ≤ pageSize := by
    have h1 : slotSize * TreePage.cellCount img =
        2 * TreePage.cellCount img := slotSize_mul _
    omega
  refine ⟨hm.2.2.1, ?_, ?_, ?_, hm.2.2.2.2.1⟩
  · intro t ht
    apply TreePage.leafCell_eq_of_cellContent_eq
    exact cellContent_compact_gen img hinv hfit t ht
  · intro t ht
    apply TreePage.internalCell_eq_of_cellContent_eq
    exact cellContent_compact_gen img hinv hfit t ht
  · refine ⟨hm.1, ?_, by omega, ?_⟩
    · rw [hm.2.2.2.1, hm.2.2.1, hm.2.2.2.2.1]
      omega
    · intro t ht
      have ht' : t < TreePage.cellCount img := hm.2.2.1 ▸ ht
      have hpt : cellPrefix img (t + 1) ≤
          cellPrefix img (TreePage.cellCount img) :=
        cellPrefix_mono img (by omega)
      have hpt0 : cellPrefix img t ≤
          cellPrefix img (TreePage.cellCount img) :=
        cellPrefix_mono img (by omega)
      have e := cellPrefix_succ img t
      refine ⟨?_, ?_⟩
      · rw [hm.2.2.2.2.1, hm.2.2.2.2.2.1 t ht']
        omega
      · rw [hm.2.2.2.2.2.1 t ht',
          cellSizeAt_compact_gen img hinv hfit t ht']
        omega

-- ------------------------------------------------------------------
-- (b): the compact-first branch of `insertCell`.
-- ------------------------------------------------------------------

theorem foldl_add_range (f : Nat → Nat) : ∀ k,
    List.foldl (fun acc i => acc + f i) 0 (List.range k) =
      ((List.range k).map f).sum := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, List.map_append,
      List.sum_append]
    simp

/-- `liveContentBytes` is exactly the prefix sum over all cells:
the total the compact loop packs. -/
theorem liveContentBytes_eq_cellPrefix (img : PageImage) :
    TreePage.liveContentBytes img =
      cellPrefix img (TreePage.cellCount img) := by
  unfold TreePage.liveContentBytes
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  have hr : ∀ n : Nat, List.range' 0 [:n].size = List.range n := by
    intro n
    rw [List.range'_eq_map_range]
    simp
  rw [hr]
  show List.foldl
      (fun b a => b + TreePage.cellSizeAt img
        (TreePage.slotOffset img a)) 0
      (List.range (TreePage.cellCount img)) =
    ((List.range (TreePage.cellCount img)).map
      (fun i => TreePage.cellSizeAt img
        (TreePage.slotOffset img i))).sum
  exact foldl_add_range _ (TreePage.cellCount img)

/-- From `fits img content.size = true`: the compacted page
satisfies the fit condition of the general compact theorem, and
the content fits the compacted page's free gap. -/
theorem fits_compact_facts (img : PageImage) (content : ByteArray)
    (hinv : TreePage.CellInv img)
    (hfits : TreePage.fits img content.size = true) :
    (TreePage.slotsBegin img + slotSize * TreePage.cellCount img +
      cellPrefix img (TreePage.cellCount img) ≤ pageSize) ∧
    content.size + slotSize ≤
      TreePage.freeSpace (TreePage.compact img) := by
  have hused : headerSize + TreePage.highKeyLength img +
      slotSize * (TreePage.cellCount img + 1) +
      TreePage.liveContentBytes img + content.size ≤ pageSize := by
    have h := hfits
    unfold TreePage.fits at h
    dsimp only at h
    exact of_decide_eq_true h
  rw [liveContentBytes_eq_cellPrefix] at hused
  have hsb : TreePage.slotsBegin img =
      headerSize + TreePage.highKeyLength img := rfl
  have hmul : slotSize * (TreePage.cellCount img + 1) =
      slotSize * TreePage.cellCount img + slotSize := by
    have a := slotSize_mul (TreePage.cellCount img + 1)
    have b := slotSize_mul (TreePage.cellCount img)
    have c : slotSize = 2 := rfl
    omega
  have hfit : TreePage.slotsBegin img +
      slotSize * TreePage.cellCount img +
      cellPrefix img (TreePage.cellCount img) ≤ pageSize := by omega
  refine ⟨hfit, ?_⟩
  have hm := compact_master img hinv hfit
  unfold TreePage.freeSpace
  rw [hm.2.2.2.2.1, hm.2.2.2.1, hm.2.2.1]
  omega

/-- On the compact-first branch (free gap too small, but `fits`
holds), `insertCell` on `img` is `insertCell` on the compacted
page. -/
theorem insertCell_eq_insertCell_compact (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hgap : content.size + slotSize > TreePage.freeSpace img)
    (hfits : TreePage.fits img content.size = true)
    (hfreeC : ¬ (content.size + slotSize >
      TreePage.freeSpace (TreePage.compact img))) :
    TreePage.insertCell img pos content =
      TreePage.insertCell (TreePage.compact img) pos content := by
  unfold TreePage.insertCell
  rw [if_pos hgap,
    if_neg (show ¬ (!TreePage.fits img content.size) = true by
      simp [hfits]),
    if_neg hfreeC]

/-- The compact-first branch of `insertCell`, in the same
explicit form as the no-compaction branch (`insertCell_eq_of_free`):
the result is `insertFinal` applied to the compacted page. -/
theorem insertCell_compact_first_eq (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (hinv : TreePage.CellInv img)
    (hgap : content.size + slotSize > TreePage.freeSpace img)
    (hfits : TreePage.fits img content.size = true) :
    TreePage.insertCell img pos content =
      some (insertFinal (TreePage.compact img) pos content) := by
  obtain ⟨hfit, hfree⟩ := fits_compact_facts img content hinv hfits
  have hfreeC : ¬ (content.size + slotSize >
      TreePage.freeSpace (TreePage.compact img)) := by omega
  rw [insertCell_eq_insertCell_compact img pos content hgap hfits hfreeC]
  exact insertCell_eq_of_free (TreePage.compact img) pos content hfreeC

/-- (b) Compact-first `insertLeafCell` round trip: same shape as
`insertLeafCell_roundtrip`, but on the branch where the free gap
is too small and `insertCell` compacts first.  The preservation
clauses are stated against the original page (via
`compact_roundtrip`). -/
theorem insertLeafCell_roundtrip_compact (img : PageImage) (pos : Nat)
    (key value : ByteArray)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.leaf)
    (hpos : pos ≤ TreePage.cellCount img)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : key.size < 65536) (hv : value.size < 65536)
    (hgap : (leafContent key value).size + slotSize >
      TreePage.freeSpace img)
    (hfits : TreePage.fits img (leafContent key value).size = true) :
    TreePage.insertLeafCell img pos key value =
        some (insertFinal (TreePage.compact img) pos
          (leafContent key value)) ∧
    TreePage.cellCount (insertFinal (TreePage.compact img) pos
        (leafContent key value)) =
        TreePage.cellCount img + 1 ∧
    (TreePage.leafCell (insertFinal (TreePage.compact img) pos
      (leafContent key value)) pos).key = key ∧
    (TreePage.leafCell (insertFinal (TreePage.compact img) pos
      (leafContent key value)) pos).value = value ∧
    (∀ t, t < pos → TreePage.leafCell
        (insertFinal (TreePage.compact img) pos
          (leafContent key value)) t =
      TreePage.leafCell img t) ∧
    (∀ t, pos < t → t ≤ TreePage.cellCount img → TreePage.leafCell
        (insertFinal (TreePage.compact img) pos
          (leafContent key value)) t =
      TreePage.leafCell img (t - 1)) := by
  obtain ⟨hfit, hfree⟩ := fits_compact_facts img
    (leafContent key value) hinv hfits
  have hrt := compact_roundtrip img hinv hfit
  have hm := compact_master img hinv hfit
  have hfreeC : ¬ ((leafContent key value).size + slotSize >
      TreePage.freeSpace (TreePage.compact img)) := by omega
  have hR := insertLeafCell_roundtrip (TreePage.compact img) pos
    key value hrt.2.2.2.1 (by rw [hm.2.1]; exact htype)
    (by rw [hm.2.2.1]; exact hpos)
    (by rw [hm.2.2.1]; exact hcount) hk hv hfree
  refine ⟨?_, ?_, hR.2.2.1, hR.2.2.2.1, ?_, ?_⟩
  · rw [insertLeafCell_eq_insertCell,
      insertCell_eq_insertCell_compact img pos _ hgap hfits hfreeC,
      ← insertLeafCell_eq_insertCell]
    exact hR.1
  · rw [hR.2.1, hm.2.2.1]
  · intro t ht
    exact (hR.2.2.2.2.1 t ht).trans (hrt.2.1 t (by omega))
  · intro t ht1 ht2
    exact (hR.2.2.2.2.2 t ht1 (by rw [hm.2.2.1]; exact ht2)).trans
      (hrt.2.1 (t - 1) (by omega))

/-- (b) Compact-first `insertInternalCell` round trip: the
internal analogue of `insertLeafCell_roundtrip_compact`. -/
theorem insertInternalCell_roundtrip_compact (img : PageImage)
    (pos : Nat) (key : ByteArray) (child : PageId)
    (hinv : TreePage.CellInv img)
    (htype : TreePage.type img = PageType.internal)
    (hpos : pos ≤ TreePage.cellCount img)
    (hcount : TreePage.cellCount img + 1 < 65536)
    (hk : key.size < 65536)
    (hgap : (internalContent key child).size + slotSize >
      TreePage.freeSpace img)
    (hfits : TreePage.fits img (internalContent key child).size =
      true) :
    TreePage.insertInternalCell img pos key child =
        some (insertFinal (TreePage.compact img) pos
          (internalContent key child)) ∧
    TreePage.cellCount (insertFinal (TreePage.compact img) pos
        (internalContent key child)) =
        TreePage.cellCount img + 1 ∧
    (TreePage.internalCell (insertFinal (TreePage.compact img) pos
      (internalContent key child)) pos).key = key ∧
    (TreePage.internalCell (insertFinal (TreePage.compact img) pos
      (internalContent key child)) pos).child = child ∧
    (∀ t, t < pos → TreePage.internalCell
        (insertFinal (TreePage.compact img) pos
          (internalContent key child)) t =
      TreePage.internalCell img t) ∧
    (∀ t, pos < t → t ≤ TreePage.cellCount img →
      TreePage.internalCell
        (insertFinal (TreePage.compact img) pos
          (internalContent key child)) t =
      TreePage.internalCell img (t - 1)) := by
  obtain ⟨hfit, hfree⟩ := fits_compact_facts img
    (internalContent key child) hinv hfits
  have hrt := compact_roundtrip img hinv hfit
  have hm := compact_master img hinv hfit
  have hfreeC : ¬ ((internalContent key child).size + slotSize >
      TreePage.freeSpace (TreePage.compact img)) := by omega
  have hR := insertInternalCell_roundtrip (TreePage.compact img) pos
    key child hrt.2.2.2.1 (by rw [hm.2.1]; exact htype)
    (by rw [hm.2.2.1]; exact hpos)
    (by rw [hm.2.2.1]; exact hcount) hk hfree
  refine ⟨?_, ?_, hR.2.2.1, hR.2.2.2.1, ?_, ?_⟩
  · rw [insertInternalCell_eq_insertCell,
      insertCell_eq_insertCell_compact img pos _ hgap hfits hfreeC,
      ← insertInternalCell_eq_insertCell]
    exact hR.1
  · rw [hR.2.1, hm.2.2.1]
  · intro t ht
    exact (hR.2.2.2.2.1 t ht).trans (hrt.2.2.1 t (by omega))
  · intro t ht1 ht2
    exact (hR.2.2.2.2.2 t ht1 (by rw [hm.2.2.1]; exact ht2)).trans
      (hrt.2.2.1 (t - 1) (by omega))

-- ------------------------------------------------------------------
-- Falsification: the unrestricted insert round trip is false —
-- `insertLeafCell` returns `none` when the cell does not fit even
-- after compaction.  Concrete counterexample on an empty init page.
-- ------------------------------------------------------------------

theorem liveContentBytes_init (t : PageType) (lvl : UInt16)
    (hk : ByteArray) (hhk : hk.size ≤ maxKeySize) :
    TreePage.liveContentBytes (TreePage.init t lvl hk) = 0 := by
  unfold TreePage.liveContentBytes
  rw [init_cellCount t lvl hk hhk]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  have hr : List.range' 0 [:0].size = ([] : List Nat) := by
    rw [List.range'_eq_map_range]
    simp
  rw [hr]
  simp

theorem fits_init_oversize :
    TreePage.fits (TreePage.init .leaf 0 ⟨#[]⟩) 5004 = false := by
  have h0 : (⟨#[]⟩ : ByteArray).size = 0 := rfl
  unfold TreePage.fits
  rw [init_highKeyLength .leaf 0 ⟨#[]⟩ (by omega), h0,
    liveContentBytes_init .leaf 0 ⟨#[]⟩ (by omega),
    init_cellCount .leaf 0 ⟨#[]⟩ (by omega)]
  rfl

theorem freeSpace_init_leaf :
    TreePage.freeSpace (TreePage.init .leaf 0 ⟨#[]⟩) = 4032 := by
  have h0 : (⟨#[]⟩ : ByteArray).size = 0 := rfl
  have e64 : headerSize = 64 := rfl
  have es : slotSize = 2 := rfl
  have ep : pageSize = 4096 := rfl
  unfold TreePage.freeSpace
  rw [init_contentStart .leaf 0 ⟨#[]⟩ (by omega),
    TreePage.slotsBegin_init .leaf 0 ⟨#[]⟩ (by omega), h0,
    init_cellCount .leaf 0 ⟨#[]⟩ (by omega)]
  omega

theorem insertCell_eq_none (img : PageImage) (pos : Nat)
    (content : ByteArray)
    (h1 : content.size + slotSize > TreePage.freeSpace img)
    (h2 : TreePage.fits img content.size = false) :
    TreePage.insertCell img pos content = none := by
  unfold TreePage.insertCell
  rw [if_pos h1, if_pos (show (!TreePage.fits img content.size) = true
    by simp [h2])]
  rfl

/-- Counterexample to the unrestricted form of (a): a 5000-byte
value does not fit an empty 4096-byte page, so the insert returns
`none` rather than a page whose slot `pos` holds the value. -/
theorem insertLeafCell_oversize_none :
    TreePage.insertLeafCell (TreePage.init .leaf 0 ⟨#[]⟩) 0 ⟨#[]⟩
        ⟨Array.replicate 5000 7⟩ = none := by
  have hbig : (⟨Array.replicate 5000 7⟩ : ByteArray).size = 5000 :=
    Array.size_replicate
  have h0 : (⟨#[]⟩ : ByteArray).size = 0 := rfl
  rw [insertLeafCell_eq_insertCell]
  apply insertCell_eq_none
  · rw [freeSpace_init_leaf, size_leafContent, h0, hbig]
    have hlo : leafCellOverhead = 4 := rfl
    have es : slotSize = 2 := rfl
    omega
  · rw [size_leafContent, h0, hbig]
    exact fits_init_oversize

end JomoDB.Proofs

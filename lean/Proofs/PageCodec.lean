import JomoDB
import Proofs.Bytes
import Proofs.Crc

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

end JomoDB.Proofs

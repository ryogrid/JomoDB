import JomoDB
import Proofs.Bytes

namespace JomoDB.Proofs

/-!
The WAL record codec round trip: `decodeLogRecord (encodeLogRecord r)`
returns the *normalization* of `r` (the fields the format actually
carries), provided `r` is well-formed (its u16 length fields do not
truncate and the key-length check passes). Everything is proved from
Lean core lemmas and `Proofs.Bytes`.
-/

-- ------------------------------------------------------------------
-- Congruence / stability helpers for the little-endian loads
-- ------------------------------------------------------------------

/-- Byte-level congruence for `loadU16`, in the `∀ i < 2` form. -/
theorem loadU16_congr_all {b₁ b₂ : ByteArray} {o₁ o₂ : Nat}
    (h : ∀ i, i < 2 → b₁[o₁ + i]! = b₂[o₂ + i]!) :
    loadU16 b₁ o₁ = loadU16 b₂ o₂ := by
  have h0 : b₁[o₁]! = b₂[o₂]! := h 0 (by omega)
  have h1 : b₁[o₁ + 1]! = b₂[o₂ + 1]! := h 1 (by omega)
  unfold loadU16
  rw [h0, h1]

/-- Byte-level congruence for `loadU32`, in the `∀ i < 4` form. -/
theorem loadU32_congr_all {b₁ b₂ : ByteArray} {o₁ o₂ : Nat}
    (h : ∀ i, i < 4 → b₁[o₁ + i]! = b₂[o₂ + i]!) :
    loadU32 b₁ o₁ = loadU32 b₂ o₂ := by
  have h0 : b₁[o₁]! = b₂[o₂]! := h 0 (by omega)
  have h1 : b₁[o₁ + 1]! = b₂[o₂ + 1]! := h 1 (by omega)
  have h2 : b₁[o₁ + 2]! = b₂[o₂ + 2]! := h 2 (by omega)
  have h3 : b₁[o₁ + 2 + 1]! = b₂[o₂ + 2 + 1]! := h 3 (by omega)
  unfold loadU32 loadU16
  rw [h0, h1, h2, h3]

/-- Byte-level congruence for `loadU64`, in the `∀ i < 8` form. -/
theorem loadU64_congr_all {b₁ b₂ : ByteArray} {o₁ o₂ : Nat}
    (h : ∀ i, i < 8 → b₁[o₁ + i]! = b₂[o₂ + i]!) :
    loadU64 b₁ o₁ = loadU64 b₂ o₂ := by
  have h0 : b₁[o₁]! = b₂[o₂]! := h 0 (by omega)
  have h1 : b₁[o₁ + 1]! = b₂[o₂ + 1]! := h 1 (by omega)
  have h2 : b₁[o₁ + 2]! = b₂[o₂ + 2]! := h 2 (by omega)
  have h3 : b₁[o₁ + 2 + 1]! = b₂[o₂ + 2 + 1]! := h 3 (by omega)
  have h4 : b₁[o₁ + 4]! = b₂[o₂ + 4]! := h 4 (by omega)
  have h5 : b₁[o₁ + 4 + 1]! = b₂[o₂ + 4 + 1]! := h 5 (by omega)
  have h6 : b₁[o₁ + 4 + 2]! = b₂[o₂ + 4 + 2]! := h 6 (by omega)
  have h7 : b₁[o₁ + 4 + 2 + 1]! = b₂[o₂ + 4 + 2 + 1]! := h 7 (by omega)
  unfold loadU64 loadU32 loadU16
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Loads from `⟨a'⟩` agree with loads from `⟨a⟩` on the prefix of `a`
whenever `a'` agrees with `a` there. -/
theorem loadU16_mk_stab {a a' : Array UInt8}
    (h : ∀ i, i < a.size → a'[i]! = a[i]!) (off : Nat) (ho : off + 2 ≤ a.size) :
    loadU16 ⟨a'⟩ off = loadU16 ⟨a⟩ off :=
  loadU16_congr_all (fun i hi => by
    rw [mk_getElem!, mk_getElem!]
    exact h (off + i) (by omega))

theorem loadU32_mk_stab {a a' : Array UInt8}
    (h : ∀ i, i < a.size → a'[i]! = a[i]!) (off : Nat) (ho : off + 4 ≤ a.size) :
    loadU32 ⟨a'⟩ off = loadU32 ⟨a⟩ off :=
  loadU32_congr_all (fun i hi => by
    rw [mk_getElem!, mk_getElem!]
    exact h (off + i) (by omega))

theorem loadU64_mk_stab {a a' : Array UInt8}
    (h : ∀ i, i < a.size → a'[i]! = a[i]!) (off : Nat) (ho : off + 8 ≤ a.size) :
    loadU64 ⟨a'⟩ off = loadU64 ⟨a⟩ off :=
  loadU64_congr_all (fun i hi => by
    rw [mk_getElem!, mk_getElem!]
    exact h (off + i) (by omega))

theorem loadU32_append_left (b₁ b₂ : ByteArray) (off : Nat)
    (h : off + 4 ≤ b₁.size) :
    loadU32 (b₁ ++ b₂) off = loadU32 b₁ off := by
  unfold loadU32
  rw [loadU16_append_left _ _ _ (by omega), loadU16_append_left _ _ _ (by omega)]

theorem loadU64_append_left (b₁ b₂ : ByteArray) (off : Nat)
    (h : off + 8 ≤ b₁.size) :
    loadU64 (b₁ ++ b₂) off = loadU64 b₁ off := by
  unfold loadU64
  rw [loadU32_append_left _ _ _ (by omega), loadU32_append_left _ _ _ (by omega)]

/-- The header `storeU32` at offset 0 does not disturb loads at
offset ≥ 4. -/
theorem loadU64_storeU32_hdr (b : ByteArray) (v : UInt32) (off : Nat)
    (h : 4 ≤ off) :
    loadU64 (storeU32 b 0 v) off = loadU64 b off := by
  unfold loadU64
  rw [loadU32_storeU32_ne _ _ _ _ (by omega),
    loadU32_storeU32_ne _ _ _ _ (by omega)]

/-- Bytes of an `extract` are bytes of the original, shifted. -/
theorem getElem!_extract_add (b : ByteArray) (s e i : Nat)
    (h : i < (b.extract s e).size) :
    (b.extract s e)[i]! = b[s + i]! := by
  have h' : s + i < b.size := by rw [ByteArray.size_extract] at h; omega
  rw [getElem!_pos (b.extract s e) i h, ByteArray.getElem_extract h,
    getElem!_pos b (s + i) h']

/-- ByteArray extensionality through `getElem!`. -/
theorem byteArray_ext_getElem! (x y : ByteArray) (hs : x.size = y.size)
    (h : ∀ i, i < x.size → x[i]! = y[i]!) : x = y := by
  apply ByteArray.ext
  apply Array.ext hs
  intro i hi1 hi2
  have e := h i hi1
  rw [getElem!_pos x i hi1, getElem!_pos y i hi2] at e
  exact e

theorem ofByte_toByte (t : LogRecordType) :
    LogRecordType.ofByte (LogRecordType.toByte t) = some t := by
  cases t <;> rfl

-- ------------------------------------------------------------------
-- Definitions: normalization, well-formedness, canonicity
-- ------------------------------------------------------------------

/-- The record that `decodeLogRecord` actually returns for an encoding
of `r`: only the fields the wire format carries survive. Checkpoint
keeps `checkpointLsn`; Update keeps `key`/`before`/`after` and drops
`checkpointLsn` to the default `0`; Commit/Abort keep only
type/`txId`/`prevLsn`. -/
def normalize (r : LogRecord) : LogRecord :=
  match r.type with
  | .Checkpoint =>
    { type := .Checkpoint, txId := r.txId, prevLsn := r.prevLsn,
      checkpointLsn := r.checkpointLsn }
  | .Commit => { type := .Commit, txId := r.txId, prevLsn := r.prevLsn }
  | .Abort => { type := .Abort, txId := r.txId, prevLsn := r.prevLsn }
  | .Update =>
    { type := .Update, txId := r.txId, prevLsn := r.prevLsn,
      key := r.key, before := r.before, after := r.after }

/-- The conditions under which the format's u16 length fields do not
truncate and decode's key-length check passes. Only Update records
carry variable-length data, so only they are constrained. -/
def WellFormed (r : LogRecord) : Prop :=
  match r.type with
  | .Update =>
    1 ≤ r.key.size ∧ r.key.size ≤ maxKeySize ∧
      (∀ b, r.before = some b → b.size < 65536) ∧
      (∀ b, r.after = some b → b.size < 65536)
  | _ => True

/-- A record is canonical when it is a fixed point of `normalize`,
i.e. it carries no fields the format would drop. -/
def Canonical (r : LogRecord) : Prop := normalize r = r

-- ------------------------------------------------------------------
-- The round trip for non-Update records
-- ------------------------------------------------------------------

theorem decode_encode_ne_update (r : LogRecord) (h : WellFormed r)
    (hne : r.type ≠ .Update) :
    decodeLogRecord (encodeLogRecord r) =
      .ok { record := normalize r, totalLength := (encodeLogRecord r).size } := by
  cases r with
  | mk ty tx prev key bef aft ck =>
    cases ty with
    | Update => exact absurd rfl hne
    | Commit =>
      let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Commit)
      have hB : B = (pushU32 #[] 0).push (LogRecordType.toByte .Commit) := rfl
      let H : Array UInt8 := pushU64 (pushU64 B tx) prev
      have hH : H = pushU64 (pushU64 B tx) prev := rfl
      let A : Array UInt8 := H
      have hA : A = H := rfl
      let sb : ByteArray := storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32
      have hsb : sb = storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 := rfl
      let cb : ByteArray := storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb)
      have hcb : cb = storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb) := rfl
      have hEnc : encodeLogRecord { type := .Commit, txId := tx, prevLsn := prev, key := key, before := bef, after := aft, checkpointLsn := ck } = sb ++ cb := rfl
      have hBsize : B.size = 5 := by rw [hB]; simp [size_pushU32, Array.size_push]
      have h13 : (pushU64 B tx).size = 13 := by rw [size_pushU64, hBsize]
      have hHsize : H.size = 21 := by rw [hH, size_pushU64, size_pushU64, hBsize]
      have hAsize : A.size = 21 := by rw [hA]; exact hHsize
      have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
      have hrep : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
      have hsb_size : sb.size = (⟨A⟩ : ByteArray).size := by
        rw [hsb]; exact size_storeU32 _ _ _
      have hsbA : sb.size = A.size := hsb_size.trans hAsz
      have hcb_size : cb.size = (⟨Array.replicate 4 0⟩ : ByteArray).size := by
        rw [hcb]; exact size_storeU32 _ _ _
      have hWsize : (sb ++ cb).size = A.size + 4 := by
        rw [ByteArray.size_append, hsb_size, hcb_size, hAsz, hrep, hAsize]
      have htotal : (loadU32 (sb ++ cb) 0).toNat = A.size + 4 := by
        have hl : loadU32 (sb ++ cb) 0 = (A.size + 4).toUInt32 := by
          rw [loadU32_append_left _ _ _ (by omega), hsb]
          exact loadU32_storeU32 _ _ _ (by omega)
        rw [hl]
        exact UInt32.toNat_ofNat_of_lt' (by rw [hAsize]; decide)
      have hwhole : (sb ++ cb).extract 0 (A.size + 4) = sb ++ cb := by
        rw [← hWsize]; exact ByteArray.extract_zero_size
      have hsub4 : A.size + 4 - 4 = A.size := by omega
      have hX : (sb ++ cb).extract 0 A.size = sb := by
        rw [← hsbA]
        exact ByteArray.extract_append_size_left.trans ByteArray.extract_zero_size
      have hY : loadU32 (sb ++ cb) A.size = crc32c sb := by
        rw [← hsbA, loadU32_append_right _ _ (by omega), hcb]
        exact loadU32_storeU32 _ _ _ (by omega)
      have hB4 : B[4]! = LogRecordType.toByte .Commit := by
        rw [hB]
        have h4 : (pushU32 #[] 0).size = 4 := by simp [size_pushU32]
        rw [getElem!_pos _ _ (by rw [Array.size_push, h4]; omega)]
        have hpe : ((pushU32 #[] 0).push (LogRecordType.toByte .Commit))[(pushU32 #[] 0).size] = LogRecordType.toByte .Commit := Array.getElem_push_eq
        exact hpe
      have h4byte : (sb ++ cb)[4]! = LogRecordType.toByte .Commit := by
        rw [getElem!_append_left _ _ _ (by omega), hsb,
          getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!, hA, hH,
          getElem!_pushU64_lt _ _ _ (by omega),
          getElem!_pushU64_lt _ _ _ (by omega)]
        exact hB4
      have htx : loadU64 (sb ++ cb) 5 = tx := by
        rw [loadU64_append_left _ _ _ (by omega), hsb,
          loadU64_storeU32_hdr _ _ _ (by omega), hA, hH]
        have step1 : loadU64 ⟨pushU64 (pushU64 B tx) prev⟩ 5 =
            loadU64 ⟨pushU64 B tx⟩ 5 :=
          loadU64_mk_stab (fun i hi => getElem!_pushU64_lt _ _ i hi) 5 (by omega)
        rw [step1, ← hBsize]
        exact loadU64_pushU64 B tx
      have hprev : loadU64 (sb ++ cb) 13 = prev := by
        rw [loadU64_append_left _ _ _ (by omega), hsb,
          loadU64_storeU32_hdr _ _ _ (by omega), hA, hH, ← h13]
        exact loadU64_pushU64 _ _
      have hdb_size : ((sb ++ cb).extract 21 A.size).size = A.size - 21 := by
        rw [ByteArray.size_extract, hWsize, Nat.min_eq_left (by omega)]
      have hdb0 : ((sb ++ cb).extract 21 A.size).size = 0 := by
        rw [hdb_size, hAsize]
      rw [hEnc]
      unfold decodeLogRecord
      simp only [hWsize, htotal, hwhole, hsub4, hX, hY,
        show logRecordHeaderSize = 21 from rfl]
      rw [ite_eq_right (by have hmin : logRecordMinSize = 25 := rfl; omega),
        ite_eq_right (by
          have e1 : decide (A.size + 4 < logRecordMinSize) = false := by
            rw [decide_eq_false_iff_not]
            have hmin : logRecordMinSize = 25 := rfl; omega
          have e2 : decide (A.size + 4 > A.size + 4) = false := by
            rw [decide_eq_false_iff_not]; omega
          rw [e1, e2]; decide),
        ite_eq_right (by simp)]
      simp only [h4byte, ofByte_toByte]
      rw [ite_eq_left (by rw [hdb0]; decide)]
      simp only [htx, hprev]
      rfl
    | Abort =>
      let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Abort)
      have hB : B = (pushU32 #[] 0).push (LogRecordType.toByte .Abort) := rfl
      let H : Array UInt8 := pushU64 (pushU64 B tx) prev
      have hH : H = pushU64 (pushU64 B tx) prev := rfl
      let A : Array UInt8 := H
      have hA : A = H := rfl
      let sb : ByteArray := storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32
      have hsb : sb = storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 := rfl
      let cb : ByteArray := storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb)
      have hcb : cb = storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb) := rfl
      have hEnc : encodeLogRecord { type := .Abort, txId := tx, prevLsn := prev, key := key, before := bef, after := aft, checkpointLsn := ck } = sb ++ cb := rfl
      have hBsize : B.size = 5 := by rw [hB]; simp [size_pushU32, Array.size_push]
      have h13 : (pushU64 B tx).size = 13 := by rw [size_pushU64, hBsize]
      have hHsize : H.size = 21 := by rw [hH, size_pushU64, size_pushU64, hBsize]
      have hAsize : A.size = 21 := by rw [hA]; exact hHsize
      have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
      have hrep : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
      have hsb_size : sb.size = (⟨A⟩ : ByteArray).size := by
        rw [hsb]; exact size_storeU32 _ _ _
      have hsbA : sb.size = A.size := hsb_size.trans hAsz
      have hcb_size : cb.size = (⟨Array.replicate 4 0⟩ : ByteArray).size := by
        rw [hcb]; exact size_storeU32 _ _ _
      have hWsize : (sb ++ cb).size = A.size + 4 := by
        rw [ByteArray.size_append, hsb_size, hcb_size, hAsz, hrep, hAsize]
      have htotal : (loadU32 (sb ++ cb) 0).toNat = A.size + 4 := by
        have hl : loadU32 (sb ++ cb) 0 = (A.size + 4).toUInt32 := by
          rw [loadU32_append_left _ _ _ (by omega), hsb]
          exact loadU32_storeU32 _ _ _ (by omega)
        rw [hl]
        exact UInt32.toNat_ofNat_of_lt' (by rw [hAsize]; decide)
      have hwhole : (sb ++ cb).extract 0 (A.size + 4) = sb ++ cb := by
        rw [← hWsize]; exact ByteArray.extract_zero_size
      have hsub4 : A.size + 4 - 4 = A.size := by omega
      have hX : (sb ++ cb).extract 0 A.size = sb := by
        rw [← hsbA]
        exact ByteArray.extract_append_size_left.trans ByteArray.extract_zero_size
      have hY : loadU32 (sb ++ cb) A.size = crc32c sb := by
        rw [← hsbA, loadU32_append_right _ _ (by omega), hcb]
        exact loadU32_storeU32 _ _ _ (by omega)
      have hB4 : B[4]! = LogRecordType.toByte .Abort := by
        rw [hB]
        have h4 : (pushU32 #[] 0).size = 4 := by simp [size_pushU32]
        rw [getElem!_pos _ _ (by rw [Array.size_push, h4]; omega)]
        have hpe : ((pushU32 #[] 0).push (LogRecordType.toByte .Abort))[(pushU32 #[] 0).size] = LogRecordType.toByte .Abort := Array.getElem_push_eq
        exact hpe
      have h4byte : (sb ++ cb)[4]! = LogRecordType.toByte .Abort := by
        rw [getElem!_append_left _ _ _ (by omega), hsb,
          getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!, hA, hH,
          getElem!_pushU64_lt _ _ _ (by omega),
          getElem!_pushU64_lt _ _ _ (by omega)]
        exact hB4
      have htx : loadU64 (sb ++ cb) 5 = tx := by
        rw [loadU64_append_left _ _ _ (by omega), hsb,
          loadU64_storeU32_hdr _ _ _ (by omega), hA, hH]
        have step1 : loadU64 ⟨pushU64 (pushU64 B tx) prev⟩ 5 =
            loadU64 ⟨pushU64 B tx⟩ 5 :=
          loadU64_mk_stab (fun i hi => getElem!_pushU64_lt _ _ i hi) 5 (by omega)
        rw [step1, ← hBsize]
        exact loadU64_pushU64 B tx
      have hprev : loadU64 (sb ++ cb) 13 = prev := by
        rw [loadU64_append_left _ _ _ (by omega), hsb,
          loadU64_storeU32_hdr _ _ _ (by omega), hA, hH, ← h13]
        exact loadU64_pushU64 _ _
      have hdb_size : ((sb ++ cb).extract 21 A.size).size = A.size - 21 := by
        rw [ByteArray.size_extract, hWsize, Nat.min_eq_left (by omega)]
      have hdb0 : ((sb ++ cb).extract 21 A.size).size = 0 := by
        rw [hdb_size, hAsize]
      rw [hEnc]
      unfold decodeLogRecord
      simp only [hWsize, htotal, hwhole, hsub4, hX, hY,
        show logRecordHeaderSize = 21 from rfl]
      rw [ite_eq_right (by have hmin : logRecordMinSize = 25 := rfl; omega),
        ite_eq_right (by
          have e1 : decide (A.size + 4 < logRecordMinSize) = false := by
            rw [decide_eq_false_iff_not]
            have hmin : logRecordMinSize = 25 := rfl; omega
          have e2 : decide (A.size + 4 > A.size + 4) = false := by
            rw [decide_eq_false_iff_not]; omega
          rw [e1, e2]; decide),
        ite_eq_right (by simp)]
      simp only [h4byte, ofByte_toByte]
      rw [ite_eq_left (by rw [hdb0]; decide)]
      simp only [htx, hprev]
      rfl
    | Checkpoint =>
      let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Checkpoint)
      have hB : B = (pushU32 #[] 0).push (LogRecordType.toByte .Checkpoint) := rfl
      let H : Array UInt8 := pushU64 (pushU64 B tx) prev
      have hH : H = pushU64 (pushU64 B tx) prev := rfl
      let A : Array UInt8 := pushU64 H ck
      have hA : A = pushU64 H ck := rfl
      let sb : ByteArray := storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32
      have hsb : sb = storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 := rfl
      let cb : ByteArray := storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb)
      have hcb : cb = storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb) := rfl
      have hEnc : encodeLogRecord { type := .Checkpoint, txId := tx, prevLsn := prev, key := key, before := bef, after := aft, checkpointLsn := ck } = sb ++ cb := rfl
      have hBsize : B.size = 5 := by rw [hB]; simp [size_pushU32, Array.size_push]
      have h13 : (pushU64 B tx).size = 13 := by rw [size_pushU64, hBsize]
      have hHsize : H.size = 21 := by rw [hH, size_pushU64, size_pushU64, hBsize]
      have hAsize : A.size = 29 := by rw [hA, size_pushU64, hHsize]
      have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
      have hrep : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
      have hsb_size : sb.size = (⟨A⟩ : ByteArray).size := by
        rw [hsb]; exact size_storeU32 _ _ _
      have hsbA : sb.size = A.size := hsb_size.trans hAsz
      have hcb_size : cb.size = (⟨Array.replicate 4 0⟩ : ByteArray).size := by
        rw [hcb]; exact size_storeU32 _ _ _
      have hWsize : (sb ++ cb).size = A.size + 4 := by
        rw [ByteArray.size_append, hsb_size, hcb_size, hAsz, hrep, hAsize]
      have htotal : (loadU32 (sb ++ cb) 0).toNat = A.size + 4 := by
        have hl : loadU32 (sb ++ cb) 0 = (A.size + 4).toUInt32 := by
          rw [loadU32_append_left _ _ _ (by omega), hsb]
          exact loadU32_storeU32 _ _ _ (by omega)
        rw [hl]
        exact UInt32.toNat_ofNat_of_lt' (by rw [hAsize]; decide)
      have hwhole : (sb ++ cb).extract 0 (A.size + 4) = sb ++ cb := by
        rw [← hWsize]; exact ByteArray.extract_zero_size
      have hsub4 : A.size + 4 - 4 = A.size := by omega
      have hX : (sb ++ cb).extract 0 A.size = sb := by
        rw [← hsbA]
        exact ByteArray.extract_append_size_left.trans ByteArray.extract_zero_size
      have hY : loadU32 (sb ++ cb) A.size = crc32c sb := by
        rw [← hsbA, loadU32_append_right _ _ (by omega), hcb]
        exact loadU32_storeU32 _ _ _ (by omega)
      have hB4 : B[4]! = LogRecordType.toByte .Checkpoint := by
        rw [hB]
        have h4 : (pushU32 #[] 0).size = 4 := by simp [size_pushU32]
        rw [getElem!_pos _ _ (by rw [Array.size_push, h4]; omega)]
        have hpe : ((pushU32 #[] 0).push (LogRecordType.toByte .Checkpoint))[(pushU32 #[] 0).size] = LogRecordType.toByte .Checkpoint := Array.getElem_push_eq
        exact hpe
      have h4byte : (sb ++ cb)[4]! = LogRecordType.toByte .Checkpoint := by
        rw [getElem!_append_left _ _ _ (by omega), hsb,
          getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!, hA,
          getElem!_pushU64_lt _ _ _ (by omega), hH,
          getElem!_pushU64_lt _ _ _ (by omega),
          getElem!_pushU64_lt _ _ _ (by omega)]
        exact hB4
      have htx : loadU64 (sb ++ cb) 5 = tx := by
        rw [loadU64_append_left _ _ _ (by omega), hsb,
          loadU64_storeU32_hdr _ _ _ (by omega), hA]
        have step0 : loadU64 ⟨pushU64 H ck⟩ 5 = loadU64 ⟨H⟩ 5 :=
          loadU64_mk_stab (fun i hi => getElem!_pushU64_lt _ _ i hi) 5 (by omega)
        rw [step0, hH]
        have step1 : loadU64 ⟨pushU64 (pushU64 B tx) prev⟩ 5 =
            loadU64 ⟨pushU64 B tx⟩ 5 :=
          loadU64_mk_stab (fun i hi => getElem!_pushU64_lt _ _ i hi) 5 (by omega)
        rw [step1, ← hBsize]
        exact loadU64_pushU64 B tx
      have hprev : loadU64 (sb ++ cb) 13 = prev := by
        rw [loadU64_append_left _ _ _ (by omega), hsb,
          loadU64_storeU32_hdr _ _ _ (by omega), hA]
        have step0 : loadU64 ⟨pushU64 H ck⟩ 13 = loadU64 ⟨H⟩ 13 :=
          loadU64_mk_stab (fun i hi => getElem!_pushU64_lt _ _ i hi) 13 (by omega)
        rw [step0, hH, ← h13]
        exact loadU64_pushU64 _ _
      have hdb_size : ((sb ++ cb).extract 21 A.size).size = A.size - 21 := by
        rw [ByteArray.size_extract, hWsize, Nat.min_eq_left (by omega)]
      have hdb8 : ((sb ++ cb).extract 21 A.size).size = 8 := by
        rw [hdb_size, hAsize]
      have hdb_byte : ∀ j, j < ((sb ++ cb).extract 21 A.size).size →
          ((sb ++ cb).extract 21 A.size)[j]! = A[21 + j]! := by
        intro j hj
        rw [getElem!_extract_add _ _ _ _ hj, getElem!_append_left _ _ _ (by omega),
          hsb, getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!]
      have hload_ck : loadU64 ((sb ++ cb).extract 21 A.size) 0 = ck := by
        have hc : loadU64 ((sb ++ cb).extract 21 A.size) 0 =
            loadU64 ⟨pushU64 H ck⟩ 21 :=
          loadU64_congr_all (fun i hi => by
            simp only [Nat.zero_add]
            rw [hdb_byte i (by omega), hA, mk_getElem!])
        rw [hc, ← hHsize]
        exact loadU64_pushU64 H ck
      have hru : readU64 ((sb ++ cb).extract 21 A.size) 0 = some (ck, 0 + 8) := by
        unfold readU64
        rw [ite_eq_right (by rw [hdb8]; omega), hload_ck]
      rw [hEnc]
      unfold decodeLogRecord
      simp only [hWsize, htotal, hwhole, hsub4, hX, hY,
        show logRecordHeaderSize = 21 from rfl]
      rw [ite_eq_right (by have hmin : logRecordMinSize = 25 := rfl; omega),
        ite_eq_right (by
          have e1 : decide (A.size + 4 < logRecordMinSize) = false := by
            rw [decide_eq_false_iff_not]
            have hmin : logRecordMinSize = 25 := rfl; omega
          have e2 : decide (A.size + 4 > A.size + 4) = false := by
            rw [decide_eq_false_iff_not]; omega
          rw [e1, e2]; decide),
        ite_eq_right (by simp)]
      simp only [h4byte, ofByte_toByte, hru]
      rw [ite_eq_left (by rw [hdb8]; decide)]
      simp only [htx, hprev]
      rfl

-- ------------------------------------------------------------------
-- Reader evaluation lemmas (for the Update body parse)
-- ------------------------------------------------------------------

theorem bind_option {α β : Type} (a : Option α) (f : α → Option β) :
    Bind.bind a f = Option.bind a f := rfl

theorem getElem!_append_right_arr (xs ys : Array UInt8) (j : Nat)
    (h1 : xs.size ≤ j) (h2 : j - xs.size < ys.size) :
    (xs ++ ys)[j]! = ys[j - xs.size]! := by
  have hj : j < (xs ++ ys).size := by rw [Array.size_append]; omega
  rw [getElem!_pos (xs ++ ys) j hj, getElem!_pos ys (j - xs.size) h2,
    Array.getElem_append_right h1]

theorem readTake_eq (db : ByteArray) (p n : Nat) (d : ByteArray)
    (h1 : p + n ≤ db.size) (ht : db.extract p (p + n) = d) :
    readTake db p n = some (d, p + n) := by
  unfold readTake
  rw [ite_eq_right (by omega), ht]

theorem readImage_eq_none (db : ByteArray) (p : Nat)
    (h1 : p + 1 ≤ db.size) (hk : db[p]! = 0) :
    readImage db p = some (none, p + 1) := by
  have hru8 : readU8 db p = some (0, p + 1) := by
    unfold readU8
    rw [ite_eq_right (by omega), hk]
  simp only [readImage, hru8, bind_option, Option.bind_some]
  rw [ite_eq_left (by decide)]
  rfl

theorem readImage_eq_some (db : ByteArray) (p : Nat) (v : ByteArray)
    (h1 : p + 1 ≤ db.size) (hk : db[p]! = 1)
    (h2 : p + 1 + 2 ≤ db.size) (hl : loadU16 db (p + 1) = v.size.toUInt16)
    (hv : v.size < 65536)
    (h3 : p + 1 + 2 + v.size ≤ db.size)
    (ht : db.extract (p + 1 + 2) (p + 1 + 2 + v.size) = v) :
    readImage db p = some (some v, p + 1 + 2 + v.size) := by
  have hvl : v.size.toUInt16.toNat = v.size :=
    UInt16.toNat_ofNat_of_lt' (by show v.size < 65536; exact hv)
  have hru8 : readU8 db p = some (1, p + 1) := by
    unfold readU8
    rw [ite_eq_right (by omega), hk]
  have hru16 : readU16 db (p + 1) = some (v.size.toUInt16, p + 1 + 2) := by
    unfold readU16
    rw [ite_eq_right (by omega), hl]
  have hrt : readTake db (p + 1 + 2) v.size = some (v, p + 1 + 2 + v.size) :=
    readTake_eq db (p + 1 + 2) v.size v h3 ht
  simp only [readImage, hru8, bind_option, Option.bind_some, hru16, hvl, hrt]
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  rfl

-- ------------------------------------------------------------------
-- Headline theorem: the codec round trip
-- ------------------------------------------------------------------

/-- Decoding an encoded record returns its normalization, with the
encoded size as total length, for every well-formed record. -/
theorem decode_encode (r : LogRecord) (h : WellFormed r) :
    decodeLogRecord (encodeLogRecord r) =
      .ok { record := normalize r, totalLength := (encodeLogRecord r).size } := by
  cases r with
  | mk ty tx prev key bef aft ck =>
    cases ty with
    | Commit => exact decode_encode_ne_update _ h (by show LogRecordType.Commit ≠ LogRecordType.Update; decide)
    | Abort => exact decode_encode_ne_update _ h (by show LogRecordType.Abort ≠ LogRecordType.Update; decide)
    | Checkpoint => exact decode_encode_ne_update _ h (by show LogRecordType.Checkpoint ≠ LogRecordType.Update; decide)
    | Update =>
      cases bef with
      | none =>
        cases aft with
        | none =>

            have hmk : maxKeySize = 1024 := rfl
            have hks1 : 1 ≤ key.size := h.1
            have hks2 : key.size ≤ maxKeySize := h.2.1

            have hklen : key.size.toUInt16.toNat = key.size :=
              UInt16.toNat_ofNat_of_lt' (by show key.size < 65536; omega)
            have hk0 : (key.size.toUInt16 == 0) = false := by
              by_cases hv : key.size.toUInt16 = 0
              · have hzv : key.size.toUInt16.toNat = 0 := by rw [hv]; rfl
                rw [hklen] at hzv; omega
              · simp [hv]
            have hdec : decide (key.size > maxKeySize) = false := by
              rw [decide_eq_false_iff_not]; omega
            let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Update)
            have hB : B = (pushU32 #[] 0).push (LogRecordType.toByte .Update) := rfl
            let H : Array UInt8 := pushU64 (pushU64 B tx) prev
            have hH : H = pushU64 (pushU64 B tx) prev := rfl
            let X : Array UInt8 := pushU16 H key.size.toUInt16
            have hX : X = pushU16 H key.size.toUInt16 := rfl
            let Ab : Array UInt8 := pushBytes X key
            have hAb : Ab = pushBytes X key := rfl
            have hBsize : B.size = 5 := by rw [hB]; simp [size_pushU32, Array.size_push]
            have h13 : (pushU64 B tx).size = 13 := by rw [size_pushU64, hBsize]
            have hHsize : H.size = 21 := by rw [hH, size_pushU64, size_pushU64, hBsize]
            have hXsize : X.size = 23 := by rw [hX, size_pushU16, hHsize]
            have hAbsize : Ab.size = 23 + key.size := by rw [hAb, size_pushBytes, hXsize]
            let AbB : Array UInt8 := pushImage Ab none
            have hAbB : AbB = pushImage Ab none := rfl
            let A : Array UInt8 := pushImage AbB none
            have hA : A = pushImage AbB none := rfl
            have hAbBsize : AbB.size = 24 + key.size := by
              rw [hAbB, size_pushImage_none, hAbsize]; omega
            have hAsize : A.size = 25 + key.size := by
              rw [hA, size_pushImage_none, hAbBsize]; omega
            let sb : ByteArray := storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32
            have hsb : sb = storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 := rfl
            let cb : ByteArray := storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb)
            have hcb : cb = storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb) := rfl
            have hEnc : encodeLogRecord { type := .Update, txId := tx, prevLsn := prev, key := key, before := none, after := none, checkpointLsn := ck } = sb ++ cb := rfl
            have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
            have hrep : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
            have hsb_size : sb.size = (⟨A⟩ : ByteArray).size := by
              rw [hsb]; exact size_storeU32 _ _ _
            have hsbA : sb.size = A.size := hsb_size.trans hAsz
            have hcb_size : cb.size = (⟨Array.replicate 4 0⟩ : ByteArray).size := by
              rw [hcb]; exact size_storeU32 _ _ _
            have hWsize : (sb ++ cb).size = A.size + 4 := by
              rw [ByteArray.size_append, hsb_size, hcb_size, hAsz, hrep, hAsize]
            have htotal : (loadU32 (sb ++ cb) 0).toNat = A.size + 4 := by
              have hl : loadU32 (sb ++ cb) 0 = (A.size + 4).toUInt32 := by
                rw [loadU32_append_left _ _ _ (by omega), hsb]
                exact loadU32_storeU32 _ _ _ (by omega)
              rw [hl]
              exact UInt32.toNat_ofNat_of_lt' (by have h32 : UInt32.size = 4294967296 := rfl; omega)
            have hwhole : (sb ++ cb).extract 0 (A.size + 4) = sb ++ cb := by
              rw [← hWsize]; exact ByteArray.extract_zero_size
            have hsub4 : A.size + 4 - 4 = A.size := by omega
            have hXcrc : (sb ++ cb).extract 0 A.size = sb := by
              rw [← hsbA]
              exact ByteArray.extract_append_size_left.trans ByteArray.extract_zero_size
            have hY : loadU32 (sb ++ cb) A.size = crc32c sb := by
              rw [← hsbA, loadU32_append_right _ _ (by omega), hcb]
              exact loadU32_storeU32 _ _ _ (by omega)
            have hB4 : B[4]! = LogRecordType.toByte .Update := by
              rw [hB]
              have h4 : (pushU32 #[] 0).size = 4 := by simp [size_pushU32]
              rw [getElem!_pos _ _ (by rw [Array.size_push, h4]; omega)]
              have hpe : ((pushU32 #[] 0).push (LogRecordType.toByte .Update))[(pushU32 #[] 0).size] = LogRecordType.toByte .Update :=
                Array.getElem_push_eq
              exact hpe
            have h4byte : (sb ++ cb)[4]! = LogRecordType.toByte .Update := by
              rw [getElem!_append_left _ _ _ (by omega), hsb,
                getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!, hA,
                getElem!_pushImage_lt _ _ _ (by omega),
                getElem!_pushImage_lt _ _ _ (by omega),
                getElem!_pushBytes_lt _ _ _ (by omega),
                getElem!_pushU16_lt _ _ _ (by omega), hH,
                getElem!_pushU64_lt _ _ _ (by omega),
                getElem!_pushU64_lt _ _ _ (by omega)]
              exact hB4
            have htx : loadU64 (sb ++ cb) 5 = tx := by
              rw [loadU64_append_left _ _ _ (by omega), hsb,
                loadU64_storeU32_hdr _ _ _ (by omega), hA]
              have step0 : loadU64 ⟨pushImage AbB none⟩ 5 = loadU64 ⟨AbB⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 5 (by omega)
              have step1 : loadU64 ⟨pushImage Ab none⟩ 5 = loadU64 ⟨Ab⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 5 (by omega)
              have step2 : loadU64 ⟨pushBytes X key⟩ 5 = loadU64 ⟨X⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushBytes_lt _ _ i hi) 5 (by omega)
              have step3 : loadU64 ⟨pushU16 H key.size.toUInt16⟩ 5 = loadU64 ⟨H⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushU16_lt _ _ i hi) 5 (by omega)
              rw [step0, hAbB, step1, hAb, step2, hX, step3, hH]
              have step4 : loadU64 ⟨pushU64 (pushU64 B tx) prev⟩ 5 =
                  loadU64 ⟨pushU64 B tx⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushU64_lt _ _ i hi) 5 (by omega)
              rw [step4, ← hBsize]
              exact loadU64_pushU64 B tx
            have hprev : loadU64 (sb ++ cb) 13 = prev := by
              rw [loadU64_append_left _ _ _ (by omega), hsb,
                loadU64_storeU32_hdr _ _ _ (by omega), hA]
              have step0 : loadU64 ⟨pushImage AbB none⟩ 13 = loadU64 ⟨AbB⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 13 (by omega)
              have step1 : loadU64 ⟨pushImage Ab none⟩ 13 = loadU64 ⟨Ab⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 13 (by omega)
              have step2 : loadU64 ⟨pushBytes X key⟩ 13 = loadU64 ⟨X⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushBytes_lt _ _ i hi) 13 (by omega)
              have step3 : loadU64 ⟨pushU16 H key.size.toUInt16⟩ 13 = loadU64 ⟨H⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushU16_lt _ _ i hi) 13 (by omega)
              rw [step0, hAbB, step1, hAb, step2, hX, step3, hH, ← h13]
              exact loadU64_pushU64 _ _
            have hdb_size : ((sb ++ cb).extract 21 A.size).size = A.size - 21 := by
              rw [ByteArray.size_extract, hWsize, Nat.min_eq_left (by omega)]
            have hdb_byte : ∀ j, j < ((sb ++ cb).extract 21 A.size).size →
                ((sb ++ cb).extract 21 A.size)[j]! = A[21 + j]! := by
              intro j hj
              rw [getElem!_extract_add _ _ _ _ hj, getElem!_append_left _ _ _ (by omega),
                hsb, getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!]
            have hload16 : loadU16 ((sb ++ cb).extract 21 A.size) 0 = key.size.toUInt16 := by
              have hc : loadU16 ((sb ++ cb).extract 21 A.size) 0 = loadU16 ⟨X⟩ 21 :=
                loadU16_congr_all (fun i hi => by
                  simp only [Nat.zero_add]
                  rw [hdb_byte i (by omega), hA,
                    getElem!_pushImage_lt _ _ _ (by omega),
                    getElem!_pushImage_lt _ _ _ (by omega),
                    getElem!_pushBytes_lt _ _ _ (by omega), mk_getElem!])
              rw [hc, ← hHsize]
              exact loadU16_pushU16 H key.size.toUInt16
            have hrU16 : readU16 ((sb ++ cb).extract 21 A.size) 0 =
                some (key.size.toUInt16, 0 + 2) := by
              unfold readU16
              rw [ite_eq_right (by omega), hload16]
            have htake_key : ((sb ++ cb).extract 21 A.size).extract (0 + 2) (0 + 2 + key.size) = key := by
              have hsz : (((sb ++ cb).extract 21 A.size).extract (0 + 2) (0 + 2 + key.size)).size = key.size := by
                rw [ByteArray.size_extract, Nat.min_eq_left (by omega)]; omega
              apply byteArray_ext_getElem!
              · exact hsz
              · intro i hi
                have hi2 : i < key.size := hsz ▸ hi
                rw [getElem!_extract_add _ _ _ _ hi, hdb_byte _ (by omega), hA,
                  getElem!_pushImage_lt _ _ _ (by omega),
                  getElem!_pushImage_lt _ _ _ (by omega), hAb, pushBytes_eq_append]
                have hkds : key.data.size = key.size := rfl
                rw [getElem!_append_right_arr _ _ _ (by omega) (by omega),
                  show 21 + (0 + 2 + i) - X.size = i by omega,
                  getElem!_pos key.data i (by omega), getElem!_pos key i hi2]
                rfl
            have hrTake : readTake ((sb ++ cb).extract 21 A.size) (0 + 2) key.size =
                some (key, 0 + 2 + key.size) :=
              readTake_eq _ _ _ _ (by omega) htake_key

            have hkindB : ((sb ++ cb).extract 21 A.size)[0 + 2 + key.size]! = 0 := by
              rw [hdb_byte _ (by omega), hA, getElem!_pushImage_lt _ _ _ (by omega), hAbB,
                pushImage_none]
              have hidx : 21 + (0 + 2 + key.size) = Ab.size := by omega
              rw [hidx, getElem!_pos (Ab.push 0) Ab.size (by rw [Array.size_push]; omega)]
              exact Array.getElem_push_eq
            have hrImgB : readImage ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size) =
                some (none, 0 + 2 + key.size + 1) :=
              readImage_eq_none _ _ (by omega) hkindB
            have hkindA : ((sb ++ cb).extract 21 A.size)[0 + 2 + key.size + 1]! = 0 := by
              rw [hdb_byte _ (by omega), hA, pushImage_none]
              have hidx : 21 + (0 + 2 + key.size + 1) = AbB.size := by omega
              rw [hidx, getElem!_pos (AbB.push 0) AbB.size (by rw [Array.size_push]; omega)]
              exact Array.getElem_push_eq
            have hrImgA : readImage ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size + 1) =
                some (none, 0 + 2 + key.size + 1 + 1) :=
              readImage_eq_none _ _ (by omega) hkindA
            have hpos : (0 + 2 + key.size + 1 + 1) = ((sb ++ cb).extract 21 A.size).size := by
              rw [hdb_size, hAsize]; omega
            rw [hEnc]
            unfold decodeLogRecord
            simp only [hWsize, htotal, hwhole, hsub4, hXcrc, hY,
              show logRecordHeaderSize = 21 from rfl]
            rw [ite_eq_right (by have hmin : logRecordMinSize = 25 := rfl; omega),
              ite_eq_right (by
                have e1 : decide (A.size + 4 < logRecordMinSize) = false := by
                  rw [decide_eq_false_iff_not]
                  have hmin : logRecordMinSize = 25 := rfl; omega
                have e2 : decide (A.size + 4 > A.size + 4) = false := by
                  rw [decide_eq_false_iff_not]; omega
                rw [e1, e2]; decide),
              ite_eq_right (by simp)]
            simp only [h4byte, ofByte_toByte]
            have hpure : ∀ x : LogRecord × Nat, (pure x : Option (LogRecord × Nat)) = some x :=
              fun x => rfl
            simp only [bind_option, Option.bind_some, hrU16, hk0, hklen, hdec, hrTake,
              hrImgB, hrImgA, hpure]
            rw [ite_eq_right (by decide)]
            dsimp only
            rw [ite_eq_left (by simp [hpos])]
            simp only [htx, hprev]
            rfl

        | some w =>

            have hmk : maxKeySize = 1024 := rfl
            have hks1 : 1 ≤ key.size := h.1
            have hks2 : key.size ≤ maxKeySize := h.2.1
            have hwlt : w.size < 65536 := h.2.2.2 w rfl
            have hklen : key.size.toUInt16.toNat = key.size :=
              UInt16.toNat_ofNat_of_lt' (by show key.size < 65536; omega)
            have hk0 : (key.size.toUInt16 == 0) = false := by
              by_cases hv : key.size.toUInt16 = 0
              · have hzv : key.size.toUInt16.toNat = 0 := by rw [hv]; rfl
                rw [hklen] at hzv; omega
              · simp [hv]
            have hdec : decide (key.size > maxKeySize) = false := by
              rw [decide_eq_false_iff_not]; omega
            let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Update)
            have hB : B = (pushU32 #[] 0).push (LogRecordType.toByte .Update) := rfl
            let H : Array UInt8 := pushU64 (pushU64 B tx) prev
            have hH : H = pushU64 (pushU64 B tx) prev := rfl
            let X : Array UInt8 := pushU16 H key.size.toUInt16
            have hX : X = pushU16 H key.size.toUInt16 := rfl
            let Ab : Array UInt8 := pushBytes X key
            have hAb : Ab = pushBytes X key := rfl
            have hBsize : B.size = 5 := by rw [hB]; simp [size_pushU32, Array.size_push]
            have h13 : (pushU64 B tx).size = 13 := by rw [size_pushU64, hBsize]
            have hHsize : H.size = 21 := by rw [hH, size_pushU64, size_pushU64, hBsize]
            have hXsize : X.size = 23 := by rw [hX, size_pushU16, hHsize]
            have hAbsize : Ab.size = 23 + key.size := by rw [hAb, size_pushBytes, hXsize]
            let AbB : Array UInt8 := pushImage Ab none
            have hAbB : AbB = pushImage Ab none := rfl
            let A : Array UInt8 := pushImage AbB (some w)
            have hA : A = pushImage AbB (some w) := rfl
            have hAbBsize : AbB.size = 24 + key.size := by
              rw [hAbB, size_pushImage_none, hAbsize]; omega
            have hAsize : A.size = 27 + key.size + w.size := by
              rw [hA, size_pushImage_some, hAbBsize]; omega
            let sb : ByteArray := storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32
            have hsb : sb = storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 := rfl
            let cb : ByteArray := storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb)
            have hcb : cb = storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb) := rfl
            have hEnc : encodeLogRecord { type := .Update, txId := tx, prevLsn := prev, key := key, before := none, after := (some w), checkpointLsn := ck } = sb ++ cb := rfl
            have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
            have hrep : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
            have hsb_size : sb.size = (⟨A⟩ : ByteArray).size := by
              rw [hsb]; exact size_storeU32 _ _ _
            have hsbA : sb.size = A.size := hsb_size.trans hAsz
            have hcb_size : cb.size = (⟨Array.replicate 4 0⟩ : ByteArray).size := by
              rw [hcb]; exact size_storeU32 _ _ _
            have hWsize : (sb ++ cb).size = A.size + 4 := by
              rw [ByteArray.size_append, hsb_size, hcb_size, hAsz, hrep, hAsize]
            have htotal : (loadU32 (sb ++ cb) 0).toNat = A.size + 4 := by
              have hl : loadU32 (sb ++ cb) 0 = (A.size + 4).toUInt32 := by
                rw [loadU32_append_left _ _ _ (by omega), hsb]
                exact loadU32_storeU32 _ _ _ (by omega)
              rw [hl]
              exact UInt32.toNat_ofNat_of_lt' (by have h32 : UInt32.size = 4294967296 := rfl; omega)
            have hwhole : (sb ++ cb).extract 0 (A.size + 4) = sb ++ cb := by
              rw [← hWsize]; exact ByteArray.extract_zero_size
            have hsub4 : A.size + 4 - 4 = A.size := by omega
            have hXcrc : (sb ++ cb).extract 0 A.size = sb := by
              rw [← hsbA]
              exact ByteArray.extract_append_size_left.trans ByteArray.extract_zero_size
            have hY : loadU32 (sb ++ cb) A.size = crc32c sb := by
              rw [← hsbA, loadU32_append_right _ _ (by omega), hcb]
              exact loadU32_storeU32 _ _ _ (by omega)
            have hB4 : B[4]! = LogRecordType.toByte .Update := by
              rw [hB]
              have h4 : (pushU32 #[] 0).size = 4 := by simp [size_pushU32]
              rw [getElem!_pos _ _ (by rw [Array.size_push, h4]; omega)]
              have hpe : ((pushU32 #[] 0).push (LogRecordType.toByte .Update))[(pushU32 #[] 0).size] = LogRecordType.toByte .Update :=
                Array.getElem_push_eq
              exact hpe
            have h4byte : (sb ++ cb)[4]! = LogRecordType.toByte .Update := by
              rw [getElem!_append_left _ _ _ (by omega), hsb,
                getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!, hA,
                getElem!_pushImage_lt _ _ _ (by omega),
                getElem!_pushImage_lt _ _ _ (by omega),
                getElem!_pushBytes_lt _ _ _ (by omega),
                getElem!_pushU16_lt _ _ _ (by omega), hH,
                getElem!_pushU64_lt _ _ _ (by omega),
                getElem!_pushU64_lt _ _ _ (by omega)]
              exact hB4
            have htx : loadU64 (sb ++ cb) 5 = tx := by
              rw [loadU64_append_left _ _ _ (by omega), hsb,
                loadU64_storeU32_hdr _ _ _ (by omega), hA]
              have step0 : loadU64 ⟨pushImage AbB (some w)⟩ 5 = loadU64 ⟨AbB⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 5 (by omega)
              have step1 : loadU64 ⟨pushImage Ab none⟩ 5 = loadU64 ⟨Ab⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 5 (by omega)
              have step2 : loadU64 ⟨pushBytes X key⟩ 5 = loadU64 ⟨X⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushBytes_lt _ _ i hi) 5 (by omega)
              have step3 : loadU64 ⟨pushU16 H key.size.toUInt16⟩ 5 = loadU64 ⟨H⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushU16_lt _ _ i hi) 5 (by omega)
              rw [step0, hAbB, step1, hAb, step2, hX, step3, hH]
              have step4 : loadU64 ⟨pushU64 (pushU64 B tx) prev⟩ 5 =
                  loadU64 ⟨pushU64 B tx⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushU64_lt _ _ i hi) 5 (by omega)
              rw [step4, ← hBsize]
              exact loadU64_pushU64 B tx
            have hprev : loadU64 (sb ++ cb) 13 = prev := by
              rw [loadU64_append_left _ _ _ (by omega), hsb,
                loadU64_storeU32_hdr _ _ _ (by omega), hA]
              have step0 : loadU64 ⟨pushImage AbB (some w)⟩ 13 = loadU64 ⟨AbB⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 13 (by omega)
              have step1 : loadU64 ⟨pushImage Ab none⟩ 13 = loadU64 ⟨Ab⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 13 (by omega)
              have step2 : loadU64 ⟨pushBytes X key⟩ 13 = loadU64 ⟨X⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushBytes_lt _ _ i hi) 13 (by omega)
              have step3 : loadU64 ⟨pushU16 H key.size.toUInt16⟩ 13 = loadU64 ⟨H⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushU16_lt _ _ i hi) 13 (by omega)
              rw [step0, hAbB, step1, hAb, step2, hX, step3, hH, ← h13]
              exact loadU64_pushU64 _ _
            have hdb_size : ((sb ++ cb).extract 21 A.size).size = A.size - 21 := by
              rw [ByteArray.size_extract, hWsize, Nat.min_eq_left (by omega)]
            have hdb_byte : ∀ j, j < ((sb ++ cb).extract 21 A.size).size →
                ((sb ++ cb).extract 21 A.size)[j]! = A[21 + j]! := by
              intro j hj
              rw [getElem!_extract_add _ _ _ _ hj, getElem!_append_left _ _ _ (by omega),
                hsb, getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!]
            have hload16 : loadU16 ((sb ++ cb).extract 21 A.size) 0 = key.size.toUInt16 := by
              have hc : loadU16 ((sb ++ cb).extract 21 A.size) 0 = loadU16 ⟨X⟩ 21 :=
                loadU16_congr_all (fun i hi => by
                  simp only [Nat.zero_add]
                  rw [hdb_byte i (by omega), hA,
                    getElem!_pushImage_lt _ _ _ (by omega),
                    getElem!_pushImage_lt _ _ _ (by omega),
                    getElem!_pushBytes_lt _ _ _ (by omega), mk_getElem!])
              rw [hc, ← hHsize]
              exact loadU16_pushU16 H key.size.toUInt16
            have hrU16 : readU16 ((sb ++ cb).extract 21 A.size) 0 =
                some (key.size.toUInt16, 0 + 2) := by
              unfold readU16
              rw [ite_eq_right (by omega), hload16]
            have htake_key : ((sb ++ cb).extract 21 A.size).extract (0 + 2) (0 + 2 + key.size) = key := by
              have hsz : (((sb ++ cb).extract 21 A.size).extract (0 + 2) (0 + 2 + key.size)).size = key.size := by
                rw [ByteArray.size_extract, Nat.min_eq_left (by omega)]; omega
              apply byteArray_ext_getElem!
              · exact hsz
              · intro i hi
                have hi2 : i < key.size := hsz ▸ hi
                rw [getElem!_extract_add _ _ _ _ hi, hdb_byte _ (by omega), hA,
                  getElem!_pushImage_lt _ _ _ (by omega),
                  getElem!_pushImage_lt _ _ _ (by omega), hAb, pushBytes_eq_append]
                have hkds : key.data.size = key.size := rfl
                rw [getElem!_append_right_arr _ _ _ (by omega) (by omega),
                  show 21 + (0 + 2 + i) - X.size = i by omega,
                  getElem!_pos key.data i (by omega), getElem!_pos key i hi2]
                rfl
            have hrTake : readTake ((sb ++ cb).extract 21 A.size) (0 + 2) key.size =
                some (key, 0 + 2 + key.size) :=
              readTake_eq _ _ _ _ (by omega) htake_key

            have hkindB : ((sb ++ cb).extract 21 A.size)[0 + 2 + key.size]! = 0 := by
              rw [hdb_byte _ (by omega), hA, getElem!_pushImage_lt _ _ _ (by omega), hAbB,
                pushImage_none]
              have hidx : 21 + (0 + 2 + key.size) = Ab.size := by omega
              rw [hidx, getElem!_pos (Ab.push 0) Ab.size (by rw [Array.size_push]; omega)]
              exact Array.getElem_push_eq
            have hrImgB : readImage ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size) =
                some (none, 0 + 2 + key.size + 1) :=
              readImage_eq_none _ _ (by omega) hkindB
            have hX2sizeA : (pushU16 (AbB.push 1) w.size.toUInt16).size = AbB.size + 3 := by
              rw [size_pushU16, Array.size_push]
            have hkindA : ((sb ++ cb).extract 21 A.size)[0 + 2 + key.size + 1]! = 1 := by
              rw [hdb_byte _ (by omega), hA, pushImage_some,
                getElem!_pushBytes_lt _ _ _ (by omega),
                getElem!_pushU16_lt _ _ _ (by rw [Array.size_push]; omega)]
              have hidx : 21 + (0 + 2 + key.size + 1) = AbB.size := by omega
              rw [hidx, getElem!_pos (AbB.push 1) AbB.size (by rw [Array.size_push]; omega)]
              exact Array.getElem_push_eq
            have hload16A : loadU16 ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size + 1 + 1) = w.size.toUInt16 := by
              have hc : loadU16 ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size + 1 + 1) =
                  loadU16 ⟨pushU16 (AbB.push 1) w.size.toUInt16⟩ (21 + (0 + 2 + key.size + 1 + 1)) :=
                loadU16_congr_all (fun i hi => by
                  rw [show (21 + (0 + 2 + key.size + 1 + 1)) + i = 21 + ((0 + 2 + key.size + 1 + 1) + i) by omega,
                    hdb_byte _ (by omega), hA, pushImage_some,
                    getElem!_pushBytes_lt _ _ _ (by omega), mk_getElem!])
              have hbase : (AbB.push 1).size = 21 + (0 + 2 + key.size + 1 + 1) := by
                rw [Array.size_push]; omega
              rw [hc, ← hbase]
              exact loadU16_pushU16 _ _
            have htakeA : ((sb ++ cb).extract 21 A.size).extract (0 + 2 + key.size + 1 + 1 + 2) (0 + 2 + key.size + 1 + 1 + 2 + w.size) = w := by
              have hsz : (((sb ++ cb).extract 21 A.size).extract (0 + 2 + key.size + 1 + 1 + 2) (0 + 2 + key.size + 1 + 1 + 2 + w.size)).size = w.size := by
                rw [ByteArray.size_extract, Nat.min_eq_left (by omega)]; omega
              apply byteArray_ext_getElem!
              · exact hsz
              · intro i hi
                have hi2 : i < w.size := hsz ▸ hi
                rw [getElem!_extract_add _ _ _ _ hi, hdb_byte _ (by omega), hA, pushImage_some,
                  pushBytes_eq_append]
                have hvds : w.data.size = w.size := rfl
                rw [getElem!_append_right_arr _ _ _ (by omega) (by omega),
                  show 21 + ((0 + 2 + key.size + 1 + 1 + 2) + i) - (pushU16 (AbB.push 1) w.size.toUInt16).size = i by omega,
                  getElem!_pos w.data i (by omega), getElem!_pos w i hi2]
                rfl
            have hrImgA : readImage ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size + 1) =
                some (some w, 0 + 2 + key.size + 1 + 1 + 2 + w.size) :=
              readImage_eq_some _ _ _ (by omega) hkindA (by omega) hload16A hwlt (by omega) htakeA
            have hpos : (0 + 2 + key.size + 1 + 1 + 2 + w.size) = ((sb ++ cb).extract 21 A.size).size := by
              rw [hdb_size, hAsize]; omega
            rw [hEnc]
            unfold decodeLogRecord
            simp only [hWsize, htotal, hwhole, hsub4, hXcrc, hY,
              show logRecordHeaderSize = 21 from rfl]
            rw [ite_eq_right (by have hmin : logRecordMinSize = 25 := rfl; omega),
              ite_eq_right (by
                have e1 : decide (A.size + 4 < logRecordMinSize) = false := by
                  rw [decide_eq_false_iff_not]
                  have hmin : logRecordMinSize = 25 := rfl; omega
                have e2 : decide (A.size + 4 > A.size + 4) = false := by
                  rw [decide_eq_false_iff_not]; omega
                rw [e1, e2]; decide),
              ite_eq_right (by simp)]
            simp only [h4byte, ofByte_toByte]
            have hpure : ∀ x : LogRecord × Nat, (pure x : Option (LogRecord × Nat)) = some x :=
              fun x => rfl
            simp only [bind_option, Option.bind_some, hrU16, hk0, hklen, hdec, hrTake,
              hrImgB, hrImgA, hpure]
            rw [ite_eq_right (by decide)]
            dsimp only
            rw [ite_eq_left (by simp [hpos])]
            simp only [htx, hprev]
            rfl

      | some v =>
        cases aft with
        | none =>

            have hmk : maxKeySize = 1024 := rfl
            have hks1 : 1 ≤ key.size := h.1
            have hks2 : key.size ≤ maxKeySize := h.2.1
            have hvlt : v.size < 65536 := h.2.2.1 v rfl
            have hklen : key.size.toUInt16.toNat = key.size :=
              UInt16.toNat_ofNat_of_lt' (by show key.size < 65536; omega)
            have hk0 : (key.size.toUInt16 == 0) = false := by
              by_cases hv : key.size.toUInt16 = 0
              · have hzv : key.size.toUInt16.toNat = 0 := by rw [hv]; rfl
                rw [hklen] at hzv; omega
              · simp [hv]
            have hdec : decide (key.size > maxKeySize) = false := by
              rw [decide_eq_false_iff_not]; omega
            let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Update)
            have hB : B = (pushU32 #[] 0).push (LogRecordType.toByte .Update) := rfl
            let H : Array UInt8 := pushU64 (pushU64 B tx) prev
            have hH : H = pushU64 (pushU64 B tx) prev := rfl
            let X : Array UInt8 := pushU16 H key.size.toUInt16
            have hX : X = pushU16 H key.size.toUInt16 := rfl
            let Ab : Array UInt8 := pushBytes X key
            have hAb : Ab = pushBytes X key := rfl
            have hBsize : B.size = 5 := by rw [hB]; simp [size_pushU32, Array.size_push]
            have h13 : (pushU64 B tx).size = 13 := by rw [size_pushU64, hBsize]
            have hHsize : H.size = 21 := by rw [hH, size_pushU64, size_pushU64, hBsize]
            have hXsize : X.size = 23 := by rw [hX, size_pushU16, hHsize]
            have hAbsize : Ab.size = 23 + key.size := by rw [hAb, size_pushBytes, hXsize]
            let AbB : Array UInt8 := pushImage Ab (some v)
            have hAbB : AbB = pushImage Ab (some v) := rfl
            let A : Array UInt8 := pushImage AbB none
            have hA : A = pushImage AbB none := rfl
            have hAbBsize : AbB.size = 26 + key.size + v.size := by
              rw [hAbB, size_pushImage_some, hAbsize]; omega
            have hAsize : A.size = 27 + key.size + v.size := by
              rw [hA, size_pushImage_none, hAbBsize]; omega
            let sb : ByteArray := storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32
            have hsb : sb = storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 := rfl
            let cb : ByteArray := storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb)
            have hcb : cb = storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb) := rfl
            have hEnc : encodeLogRecord { type := .Update, txId := tx, prevLsn := prev, key := key, before := (some v), after := none, checkpointLsn := ck } = sb ++ cb := rfl
            have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
            have hrep : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
            have hsb_size : sb.size = (⟨A⟩ : ByteArray).size := by
              rw [hsb]; exact size_storeU32 _ _ _
            have hsbA : sb.size = A.size := hsb_size.trans hAsz
            have hcb_size : cb.size = (⟨Array.replicate 4 0⟩ : ByteArray).size := by
              rw [hcb]; exact size_storeU32 _ _ _
            have hWsize : (sb ++ cb).size = A.size + 4 := by
              rw [ByteArray.size_append, hsb_size, hcb_size, hAsz, hrep, hAsize]
            have htotal : (loadU32 (sb ++ cb) 0).toNat = A.size + 4 := by
              have hl : loadU32 (sb ++ cb) 0 = (A.size + 4).toUInt32 := by
                rw [loadU32_append_left _ _ _ (by omega), hsb]
                exact loadU32_storeU32 _ _ _ (by omega)
              rw [hl]
              exact UInt32.toNat_ofNat_of_lt' (by have h32 : UInt32.size = 4294967296 := rfl; omega)
            have hwhole : (sb ++ cb).extract 0 (A.size + 4) = sb ++ cb := by
              rw [← hWsize]; exact ByteArray.extract_zero_size
            have hsub4 : A.size + 4 - 4 = A.size := by omega
            have hXcrc : (sb ++ cb).extract 0 A.size = sb := by
              rw [← hsbA]
              exact ByteArray.extract_append_size_left.trans ByteArray.extract_zero_size
            have hY : loadU32 (sb ++ cb) A.size = crc32c sb := by
              rw [← hsbA, loadU32_append_right _ _ (by omega), hcb]
              exact loadU32_storeU32 _ _ _ (by omega)
            have hB4 : B[4]! = LogRecordType.toByte .Update := by
              rw [hB]
              have h4 : (pushU32 #[] 0).size = 4 := by simp [size_pushU32]
              rw [getElem!_pos _ _ (by rw [Array.size_push, h4]; omega)]
              have hpe : ((pushU32 #[] 0).push (LogRecordType.toByte .Update))[(pushU32 #[] 0).size] = LogRecordType.toByte .Update :=
                Array.getElem_push_eq
              exact hpe
            have h4byte : (sb ++ cb)[4]! = LogRecordType.toByte .Update := by
              rw [getElem!_append_left _ _ _ (by omega), hsb,
                getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!, hA,
                getElem!_pushImage_lt _ _ _ (by omega),
                getElem!_pushImage_lt _ _ _ (by omega),
                getElem!_pushBytes_lt _ _ _ (by omega),
                getElem!_pushU16_lt _ _ _ (by omega), hH,
                getElem!_pushU64_lt _ _ _ (by omega),
                getElem!_pushU64_lt _ _ _ (by omega)]
              exact hB4
            have htx : loadU64 (sb ++ cb) 5 = tx := by
              rw [loadU64_append_left _ _ _ (by omega), hsb,
                loadU64_storeU32_hdr _ _ _ (by omega), hA]
              have step0 : loadU64 ⟨pushImage AbB none⟩ 5 = loadU64 ⟨AbB⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 5 (by omega)
              have step1 : loadU64 ⟨pushImage Ab (some v)⟩ 5 = loadU64 ⟨Ab⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 5 (by omega)
              have step2 : loadU64 ⟨pushBytes X key⟩ 5 = loadU64 ⟨X⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushBytes_lt _ _ i hi) 5 (by omega)
              have step3 : loadU64 ⟨pushU16 H key.size.toUInt16⟩ 5 = loadU64 ⟨H⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushU16_lt _ _ i hi) 5 (by omega)
              rw [step0, hAbB, step1, hAb, step2, hX, step3, hH]
              have step4 : loadU64 ⟨pushU64 (pushU64 B tx) prev⟩ 5 =
                  loadU64 ⟨pushU64 B tx⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushU64_lt _ _ i hi) 5 (by omega)
              rw [step4, ← hBsize]
              exact loadU64_pushU64 B tx
            have hprev : loadU64 (sb ++ cb) 13 = prev := by
              rw [loadU64_append_left _ _ _ (by omega), hsb,
                loadU64_storeU32_hdr _ _ _ (by omega), hA]
              have step0 : loadU64 ⟨pushImage AbB none⟩ 13 = loadU64 ⟨AbB⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 13 (by omega)
              have step1 : loadU64 ⟨pushImage Ab (some v)⟩ 13 = loadU64 ⟨Ab⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 13 (by omega)
              have step2 : loadU64 ⟨pushBytes X key⟩ 13 = loadU64 ⟨X⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushBytes_lt _ _ i hi) 13 (by omega)
              have step3 : loadU64 ⟨pushU16 H key.size.toUInt16⟩ 13 = loadU64 ⟨H⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushU16_lt _ _ i hi) 13 (by omega)
              rw [step0, hAbB, step1, hAb, step2, hX, step3, hH, ← h13]
              exact loadU64_pushU64 _ _
            have hdb_size : ((sb ++ cb).extract 21 A.size).size = A.size - 21 := by
              rw [ByteArray.size_extract, hWsize, Nat.min_eq_left (by omega)]
            have hdb_byte : ∀ j, j < ((sb ++ cb).extract 21 A.size).size →
                ((sb ++ cb).extract 21 A.size)[j]! = A[21 + j]! := by
              intro j hj
              rw [getElem!_extract_add _ _ _ _ hj, getElem!_append_left _ _ _ (by omega),
                hsb, getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!]
            have hload16 : loadU16 ((sb ++ cb).extract 21 A.size) 0 = key.size.toUInt16 := by
              have hc : loadU16 ((sb ++ cb).extract 21 A.size) 0 = loadU16 ⟨X⟩ 21 :=
                loadU16_congr_all (fun i hi => by
                  simp only [Nat.zero_add]
                  rw [hdb_byte i (by omega), hA,
                    getElem!_pushImage_lt _ _ _ (by omega),
                    getElem!_pushImage_lt _ _ _ (by omega),
                    getElem!_pushBytes_lt _ _ _ (by omega), mk_getElem!])
              rw [hc, ← hHsize]
              exact loadU16_pushU16 H key.size.toUInt16
            have hrU16 : readU16 ((sb ++ cb).extract 21 A.size) 0 =
                some (key.size.toUInt16, 0 + 2) := by
              unfold readU16
              rw [ite_eq_right (by omega), hload16]
            have htake_key : ((sb ++ cb).extract 21 A.size).extract (0 + 2) (0 + 2 + key.size) = key := by
              have hsz : (((sb ++ cb).extract 21 A.size).extract (0 + 2) (0 + 2 + key.size)).size = key.size := by
                rw [ByteArray.size_extract, Nat.min_eq_left (by omega)]; omega
              apply byteArray_ext_getElem!
              · exact hsz
              · intro i hi
                have hi2 : i < key.size := hsz ▸ hi
                rw [getElem!_extract_add _ _ _ _ hi, hdb_byte _ (by omega), hA,
                  getElem!_pushImage_lt _ _ _ (by omega),
                  getElem!_pushImage_lt _ _ _ (by omega), hAb, pushBytes_eq_append]
                have hkds : key.data.size = key.size := rfl
                rw [getElem!_append_right_arr _ _ _ (by omega) (by omega),
                  show 21 + (0 + 2 + i) - X.size = i by omega,
                  getElem!_pos key.data i (by omega), getElem!_pos key i hi2]
                rfl
            have hrTake : readTake ((sb ++ cb).extract 21 A.size) (0 + 2) key.size =
                some (key, 0 + 2 + key.size) :=
              readTake_eq _ _ _ _ (by omega) htake_key

            have hX2sizeB : (pushU16 (Ab.push 1) v.size.toUInt16).size = Ab.size + 3 := by
              rw [size_pushU16, Array.size_push]
            have hkindB : ((sb ++ cb).extract 21 A.size)[0 + 2 + key.size]! = 1 := by
              rw [hdb_byte _ (by omega), hA, getElem!_pushImage_lt _ _ _ (by omega), hAbB, pushImage_some,
                getElem!_pushBytes_lt _ _ _ (by omega),
                getElem!_pushU16_lt _ _ _ (by rw [Array.size_push]; omega)]
              have hidx : 21 + (0 + 2 + key.size) = Ab.size := by omega
              rw [hidx, getElem!_pos (Ab.push 1) Ab.size (by rw [Array.size_push]; omega)]
              exact Array.getElem_push_eq
            have hload16B : loadU16 ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size + 1) = v.size.toUInt16 := by
              have hc : loadU16 ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size + 1) =
                  loadU16 ⟨pushU16 (Ab.push 1) v.size.toUInt16⟩ (21 + (0 + 2 + key.size + 1)) :=
                loadU16_congr_all (fun i hi => by
                  rw [show (21 + (0 + 2 + key.size + 1)) + i = 21 + ((0 + 2 + key.size + 1) + i) by omega,
                    hdb_byte _ (by omega), hA, getElem!_pushImage_lt _ _ _ (by omega), hAbB, pushImage_some,
                    getElem!_pushBytes_lt _ _ _ (by omega), mk_getElem!])
              have hbase : (Ab.push 1).size = 21 + (0 + 2 + key.size + 1) := by
                rw [Array.size_push]; omega
              rw [hc, ← hbase]
              exact loadU16_pushU16 _ _
            have htakeB : ((sb ++ cb).extract 21 A.size).extract (0 + 2 + key.size + 1 + 2) (0 + 2 + key.size + 1 + 2 + v.size) = v := by
              have hsz : (((sb ++ cb).extract 21 A.size).extract (0 + 2 + key.size + 1 + 2) (0 + 2 + key.size + 1 + 2 + v.size)).size = v.size := by
                rw [ByteArray.size_extract, Nat.min_eq_left (by omega)]; omega
              apply byteArray_ext_getElem!
              · exact hsz
              · intro i hi
                have hi2 : i < v.size := hsz ▸ hi
                rw [getElem!_extract_add _ _ _ _ hi, hdb_byte _ (by omega), hA, getElem!_pushImage_lt _ _ _ (by omega), hAbB, pushImage_some,
                  pushBytes_eq_append]
                have hvds : v.data.size = v.size := rfl
                rw [getElem!_append_right_arr _ _ _ (by omega) (by omega),
                  show 21 + ((0 + 2 + key.size + 1 + 2) + i) - (pushU16 (Ab.push 1) v.size.toUInt16).size = i by omega,
                  getElem!_pos v.data i (by omega), getElem!_pos v i hi2]
                rfl
            have hrImgB : readImage ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size) =
                some (some v, 0 + 2 + key.size + 1 + 2 + v.size) :=
              readImage_eq_some _ _ _ (by omega) hkindB (by omega) hload16B hvlt (by omega) htakeB
            have hkindA : ((sb ++ cb).extract 21 A.size)[0 + 2 + key.size + 1 + 2 + v.size]! = 0 := by
              rw [hdb_byte _ (by omega), hA, pushImage_none]
              have hidx : 21 + (0 + 2 + key.size + 1 + 2 + v.size) = AbB.size := by omega
              rw [hidx, getElem!_pos (AbB.push 0) AbB.size (by rw [Array.size_push]; omega)]
              exact Array.getElem_push_eq
            have hrImgA : readImage ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size + 1 + 2 + v.size) =
                some (none, 0 + 2 + key.size + 1 + 2 + v.size + 1) :=
              readImage_eq_none _ _ (by omega) hkindA
            have hpos : (0 + 2 + key.size + 1 + 2 + v.size + 1) = ((sb ++ cb).extract 21 A.size).size := by
              rw [hdb_size, hAsize]; omega
            rw [hEnc]
            unfold decodeLogRecord
            simp only [hWsize, htotal, hwhole, hsub4, hXcrc, hY,
              show logRecordHeaderSize = 21 from rfl]
            rw [ite_eq_right (by have hmin : logRecordMinSize = 25 := rfl; omega),
              ite_eq_right (by
                have e1 : decide (A.size + 4 < logRecordMinSize) = false := by
                  rw [decide_eq_false_iff_not]
                  have hmin : logRecordMinSize = 25 := rfl; omega
                have e2 : decide (A.size + 4 > A.size + 4) = false := by
                  rw [decide_eq_false_iff_not]; omega
                rw [e1, e2]; decide),
              ite_eq_right (by simp)]
            simp only [h4byte, ofByte_toByte]
            have hpure : ∀ x : LogRecord × Nat, (pure x : Option (LogRecord × Nat)) = some x :=
              fun x => rfl
            simp only [bind_option, Option.bind_some, hrU16, hk0, hklen, hdec, hrTake,
              hrImgB, hrImgA, hpure]
            rw [ite_eq_right (by decide)]
            dsimp only
            rw [ite_eq_left (by simp [hpos])]
            simp only [htx, hprev]
            rfl

        | some w =>

            have hmk : maxKeySize = 1024 := rfl
            have hks1 : 1 ≤ key.size := h.1
            have hks2 : key.size ≤ maxKeySize := h.2.1
            have hvlt : v.size < 65536 := h.2.2.1 v rfl
            have hwlt : w.size < 65536 := h.2.2.2 w rfl
            have hklen : key.size.toUInt16.toNat = key.size :=
              UInt16.toNat_ofNat_of_lt' (by show key.size < 65536; omega)
            have hk0 : (key.size.toUInt16 == 0) = false := by
              by_cases hv : key.size.toUInt16 = 0
              · have hzv : key.size.toUInt16.toNat = 0 := by rw [hv]; rfl
                rw [hklen] at hzv; omega
              · simp [hv]
            have hdec : decide (key.size > maxKeySize) = false := by
              rw [decide_eq_false_iff_not]; omega
            let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Update)
            have hB : B = (pushU32 #[] 0).push (LogRecordType.toByte .Update) := rfl
            let H : Array UInt8 := pushU64 (pushU64 B tx) prev
            have hH : H = pushU64 (pushU64 B tx) prev := rfl
            let X : Array UInt8 := pushU16 H key.size.toUInt16
            have hX : X = pushU16 H key.size.toUInt16 := rfl
            let Ab : Array UInt8 := pushBytes X key
            have hAb : Ab = pushBytes X key := rfl
            have hBsize : B.size = 5 := by rw [hB]; simp [size_pushU32, Array.size_push]
            have h13 : (pushU64 B tx).size = 13 := by rw [size_pushU64, hBsize]
            have hHsize : H.size = 21 := by rw [hH, size_pushU64, size_pushU64, hBsize]
            have hXsize : X.size = 23 := by rw [hX, size_pushU16, hHsize]
            have hAbsize : Ab.size = 23 + key.size := by rw [hAb, size_pushBytes, hXsize]
            let AbB : Array UInt8 := pushImage Ab (some v)
            have hAbB : AbB = pushImage Ab (some v) := rfl
            let A : Array UInt8 := pushImage AbB (some w)
            have hA : A = pushImage AbB (some w) := rfl
            have hAbBsize : AbB.size = 26 + key.size + v.size := by
              rw [hAbB, size_pushImage_some, hAbsize]; omega
            have hAsize : A.size = 29 + key.size + v.size + w.size := by
              rw [hA, size_pushImage_some, hAbBsize]; omega
            let sb : ByteArray := storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32
            have hsb : sb = storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 := rfl
            let cb : ByteArray := storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb)
            have hcb : cb = storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb) := rfl
            have hEnc : encodeLogRecord { type := .Update, txId := tx, prevLsn := prev, key := key, before := (some v), after := (some w), checkpointLsn := ck } = sb ++ cb := rfl
            have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
            have hrep : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
            have hsb_size : sb.size = (⟨A⟩ : ByteArray).size := by
              rw [hsb]; exact size_storeU32 _ _ _
            have hsbA : sb.size = A.size := hsb_size.trans hAsz
            have hcb_size : cb.size = (⟨Array.replicate 4 0⟩ : ByteArray).size := by
              rw [hcb]; exact size_storeU32 _ _ _
            have hWsize : (sb ++ cb).size = A.size + 4 := by
              rw [ByteArray.size_append, hsb_size, hcb_size, hAsz, hrep, hAsize]
            have htotal : (loadU32 (sb ++ cb) 0).toNat = A.size + 4 := by
              have hl : loadU32 (sb ++ cb) 0 = (A.size + 4).toUInt32 := by
                rw [loadU32_append_left _ _ _ (by omega), hsb]
                exact loadU32_storeU32 _ _ _ (by omega)
              rw [hl]
              exact UInt32.toNat_ofNat_of_lt' (by have h32 : UInt32.size = 4294967296 := rfl; omega)
            have hwhole : (sb ++ cb).extract 0 (A.size + 4) = sb ++ cb := by
              rw [← hWsize]; exact ByteArray.extract_zero_size
            have hsub4 : A.size + 4 - 4 = A.size := by omega
            have hXcrc : (sb ++ cb).extract 0 A.size = sb := by
              rw [← hsbA]
              exact ByteArray.extract_append_size_left.trans ByteArray.extract_zero_size
            have hY : loadU32 (sb ++ cb) A.size = crc32c sb := by
              rw [← hsbA, loadU32_append_right _ _ (by omega), hcb]
              exact loadU32_storeU32 _ _ _ (by omega)
            have hB4 : B[4]! = LogRecordType.toByte .Update := by
              rw [hB]
              have h4 : (pushU32 #[] 0).size = 4 := by simp [size_pushU32]
              rw [getElem!_pos _ _ (by rw [Array.size_push, h4]; omega)]
              have hpe : ((pushU32 #[] 0).push (LogRecordType.toByte .Update))[(pushU32 #[] 0).size] = LogRecordType.toByte .Update :=
                Array.getElem_push_eq
              exact hpe
            have h4byte : (sb ++ cb)[4]! = LogRecordType.toByte .Update := by
              rw [getElem!_append_left _ _ _ (by omega), hsb,
                getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!, hA,
                getElem!_pushImage_lt _ _ _ (by omega),
                getElem!_pushImage_lt _ _ _ (by omega),
                getElem!_pushBytes_lt _ _ _ (by omega),
                getElem!_pushU16_lt _ _ _ (by omega), hH,
                getElem!_pushU64_lt _ _ _ (by omega),
                getElem!_pushU64_lt _ _ _ (by omega)]
              exact hB4
            have htx : loadU64 (sb ++ cb) 5 = tx := by
              rw [loadU64_append_left _ _ _ (by omega), hsb,
                loadU64_storeU32_hdr _ _ _ (by omega), hA]
              have step0 : loadU64 ⟨pushImage AbB (some w)⟩ 5 = loadU64 ⟨AbB⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 5 (by omega)
              have step1 : loadU64 ⟨pushImage Ab (some v)⟩ 5 = loadU64 ⟨Ab⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 5 (by omega)
              have step2 : loadU64 ⟨pushBytes X key⟩ 5 = loadU64 ⟨X⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushBytes_lt _ _ i hi) 5 (by omega)
              have step3 : loadU64 ⟨pushU16 H key.size.toUInt16⟩ 5 = loadU64 ⟨H⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushU16_lt _ _ i hi) 5 (by omega)
              rw [step0, hAbB, step1, hAb, step2, hX, step3, hH]
              have step4 : loadU64 ⟨pushU64 (pushU64 B tx) prev⟩ 5 =
                  loadU64 ⟨pushU64 B tx⟩ 5 :=
                loadU64_mk_stab (fun i hi => getElem!_pushU64_lt _ _ i hi) 5 (by omega)
              rw [step4, ← hBsize]
              exact loadU64_pushU64 B tx
            have hprev : loadU64 (sb ++ cb) 13 = prev := by
              rw [loadU64_append_left _ _ _ (by omega), hsb,
                loadU64_storeU32_hdr _ _ _ (by omega), hA]
              have step0 : loadU64 ⟨pushImage AbB (some w)⟩ 13 = loadU64 ⟨AbB⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 13 (by omega)
              have step1 : loadU64 ⟨pushImage Ab (some v)⟩ 13 = loadU64 ⟨Ab⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 13 (by omega)
              have step2 : loadU64 ⟨pushBytes X key⟩ 13 = loadU64 ⟨X⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushBytes_lt _ _ i hi) 13 (by omega)
              have step3 : loadU64 ⟨pushU16 H key.size.toUInt16⟩ 13 = loadU64 ⟨H⟩ 13 :=
                loadU64_mk_stab (fun i hi => getElem!_pushU16_lt _ _ i hi) 13 (by omega)
              rw [step0, hAbB, step1, hAb, step2, hX, step3, hH, ← h13]
              exact loadU64_pushU64 _ _
            have hdb_size : ((sb ++ cb).extract 21 A.size).size = A.size - 21 := by
              rw [ByteArray.size_extract, hWsize, Nat.min_eq_left (by omega)]
            have hdb_byte : ∀ j, j < ((sb ++ cb).extract 21 A.size).size →
                ((sb ++ cb).extract 21 A.size)[j]! = A[21 + j]! := by
              intro j hj
              rw [getElem!_extract_add _ _ _ _ hj, getElem!_append_left _ _ _ (by omega),
                hsb, getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!]
            have hload16 : loadU16 ((sb ++ cb).extract 21 A.size) 0 = key.size.toUInt16 := by
              have hc : loadU16 ((sb ++ cb).extract 21 A.size) 0 = loadU16 ⟨X⟩ 21 :=
                loadU16_congr_all (fun i hi => by
                  simp only [Nat.zero_add]
                  rw [hdb_byte i (by omega), hA,
                    getElem!_pushImage_lt _ _ _ (by omega),
                    getElem!_pushImage_lt _ _ _ (by omega),
                    getElem!_pushBytes_lt _ _ _ (by omega), mk_getElem!])
              rw [hc, ← hHsize]
              exact loadU16_pushU16 H key.size.toUInt16
            have hrU16 : readU16 ((sb ++ cb).extract 21 A.size) 0 =
                some (key.size.toUInt16, 0 + 2) := by
              unfold readU16
              rw [ite_eq_right (by omega), hload16]
            have htake_key : ((sb ++ cb).extract 21 A.size).extract (0 + 2) (0 + 2 + key.size) = key := by
              have hsz : (((sb ++ cb).extract 21 A.size).extract (0 + 2) (0 + 2 + key.size)).size = key.size := by
                rw [ByteArray.size_extract, Nat.min_eq_left (by omega)]; omega
              apply byteArray_ext_getElem!
              · exact hsz
              · intro i hi
                have hi2 : i < key.size := hsz ▸ hi
                rw [getElem!_extract_add _ _ _ _ hi, hdb_byte _ (by omega), hA,
                  getElem!_pushImage_lt _ _ _ (by omega),
                  getElem!_pushImage_lt _ _ _ (by omega), hAb, pushBytes_eq_append]
                have hkds : key.data.size = key.size := rfl
                rw [getElem!_append_right_arr _ _ _ (by omega) (by omega),
                  show 21 + (0 + 2 + i) - X.size = i by omega,
                  getElem!_pos key.data i (by omega), getElem!_pos key i hi2]
                rfl
            have hrTake : readTake ((sb ++ cb).extract 21 A.size) (0 + 2) key.size =
                some (key, 0 + 2 + key.size) :=
              readTake_eq _ _ _ _ (by omega) htake_key

            have hX2sizeB : (pushU16 (Ab.push 1) v.size.toUInt16).size = Ab.size + 3 := by
              rw [size_pushU16, Array.size_push]
            have hkindB : ((sb ++ cb).extract 21 A.size)[0 + 2 + key.size]! = 1 := by
              rw [hdb_byte _ (by omega), hA, getElem!_pushImage_lt _ _ _ (by omega), hAbB, pushImage_some,
                getElem!_pushBytes_lt _ _ _ (by omega),
                getElem!_pushU16_lt _ _ _ (by rw [Array.size_push]; omega)]
              have hidx : 21 + (0 + 2 + key.size) = Ab.size := by omega
              rw [hidx, getElem!_pos (Ab.push 1) Ab.size (by rw [Array.size_push]; omega)]
              exact Array.getElem_push_eq
            have hload16B : loadU16 ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size + 1) = v.size.toUInt16 := by
              have hc : loadU16 ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size + 1) =
                  loadU16 ⟨pushU16 (Ab.push 1) v.size.toUInt16⟩ (21 + (0 + 2 + key.size + 1)) :=
                loadU16_congr_all (fun i hi => by
                  rw [show (21 + (0 + 2 + key.size + 1)) + i = 21 + ((0 + 2 + key.size + 1) + i) by omega,
                    hdb_byte _ (by omega), hA, getElem!_pushImage_lt _ _ _ (by omega), hAbB, pushImage_some,
                    getElem!_pushBytes_lt _ _ _ (by omega), mk_getElem!])
              have hbase : (Ab.push 1).size = 21 + (0 + 2 + key.size + 1) := by
                rw [Array.size_push]; omega
              rw [hc, ← hbase]
              exact loadU16_pushU16 _ _
            have htakeB : ((sb ++ cb).extract 21 A.size).extract (0 + 2 + key.size + 1 + 2) (0 + 2 + key.size + 1 + 2 + v.size) = v := by
              have hsz : (((sb ++ cb).extract 21 A.size).extract (0 + 2 + key.size + 1 + 2) (0 + 2 + key.size + 1 + 2 + v.size)).size = v.size := by
                rw [ByteArray.size_extract, Nat.min_eq_left (by omega)]; omega
              apply byteArray_ext_getElem!
              · exact hsz
              · intro i hi
                have hi2 : i < v.size := hsz ▸ hi
                rw [getElem!_extract_add _ _ _ _ hi, hdb_byte _ (by omega), hA, getElem!_pushImage_lt _ _ _ (by omega), hAbB, pushImage_some,
                  pushBytes_eq_append]
                have hvds : v.data.size = v.size := rfl
                rw [getElem!_append_right_arr _ _ _ (by omega) (by omega),
                  show 21 + ((0 + 2 + key.size + 1 + 2) + i) - (pushU16 (Ab.push 1) v.size.toUInt16).size = i by omega,
                  getElem!_pos v.data i (by omega), getElem!_pos v i hi2]
                rfl
            have hrImgB : readImage ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size) =
                some (some v, 0 + 2 + key.size + 1 + 2 + v.size) :=
              readImage_eq_some _ _ _ (by omega) hkindB (by omega) hload16B hvlt (by omega) htakeB
            have hX2sizeA : (pushU16 (AbB.push 1) w.size.toUInt16).size = AbB.size + 3 := by
              rw [size_pushU16, Array.size_push]
            have hkindA : ((sb ++ cb).extract 21 A.size)[0 + 2 + key.size + 1 + 2 + v.size]! = 1 := by
              rw [hdb_byte _ (by omega), hA, pushImage_some,
                getElem!_pushBytes_lt _ _ _ (by omega),
                getElem!_pushU16_lt _ _ _ (by rw [Array.size_push]; omega)]
              have hidx : 21 + (0 + 2 + key.size + 1 + 2 + v.size) = AbB.size := by omega
              rw [hidx, getElem!_pos (AbB.push 1) AbB.size (by rw [Array.size_push]; omega)]
              exact Array.getElem_push_eq
            have hload16A : loadU16 ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size + 1 + 2 + v.size + 1) = w.size.toUInt16 := by
              have hc : loadU16 ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size + 1 + 2 + v.size + 1) =
                  loadU16 ⟨pushU16 (AbB.push 1) w.size.toUInt16⟩ (21 + (0 + 2 + key.size + 1 + 2 + v.size + 1)) :=
                loadU16_congr_all (fun i hi => by
                  rw [show (21 + (0 + 2 + key.size + 1 + 2 + v.size + 1)) + i = 21 + ((0 + 2 + key.size + 1 + 2 + v.size + 1) + i) by omega,
                    hdb_byte _ (by omega), hA, pushImage_some,
                    getElem!_pushBytes_lt _ _ _ (by omega), mk_getElem!])
              have hbase : (AbB.push 1).size = 21 + (0 + 2 + key.size + 1 + 2 + v.size + 1) := by
                rw [Array.size_push]; omega
              rw [hc, ← hbase]
              exact loadU16_pushU16 _ _
            have htakeA : ((sb ++ cb).extract 21 A.size).extract (0 + 2 + key.size + 1 + 2 + v.size + 1 + 2) (0 + 2 + key.size + 1 + 2 + v.size + 1 + 2 + w.size) = w := by
              have hsz : (((sb ++ cb).extract 21 A.size).extract (0 + 2 + key.size + 1 + 2 + v.size + 1 + 2) (0 + 2 + key.size + 1 + 2 + v.size + 1 + 2 + w.size)).size = w.size := by
                rw [ByteArray.size_extract, Nat.min_eq_left (by omega)]; omega
              apply byteArray_ext_getElem!
              · exact hsz
              · intro i hi
                have hi2 : i < w.size := hsz ▸ hi
                rw [getElem!_extract_add _ _ _ _ hi, hdb_byte _ (by omega), hA, pushImage_some,
                  pushBytes_eq_append]
                have hvds : w.data.size = w.size := rfl
                rw [getElem!_append_right_arr _ _ _ (by omega) (by omega),
                  show 21 + ((0 + 2 + key.size + 1 + 2 + v.size + 1 + 2) + i) - (pushU16 (AbB.push 1) w.size.toUInt16).size = i by omega,
                  getElem!_pos w.data i (by omega), getElem!_pos w i hi2]
                rfl
            have hrImgA : readImage ((sb ++ cb).extract 21 A.size) (0 + 2 + key.size + 1 + 2 + v.size) =
                some (some w, 0 + 2 + key.size + 1 + 2 + v.size + 1 + 2 + w.size) :=
              readImage_eq_some _ _ _ (by omega) hkindA (by omega) hload16A hwlt (by omega) htakeA
            have hpos : (0 + 2 + key.size + 1 + 2 + v.size + 1 + 2 + w.size) = ((sb ++ cb).extract 21 A.size).size := by
              rw [hdb_size, hAsize]; omega
            rw [hEnc]
            unfold decodeLogRecord
            simp only [hWsize, htotal, hwhole, hsub4, hXcrc, hY,
              show logRecordHeaderSize = 21 from rfl]
            rw [ite_eq_right (by have hmin : logRecordMinSize = 25 := rfl; omega),
              ite_eq_right (by
                have e1 : decide (A.size + 4 < logRecordMinSize) = false := by
                  rw [decide_eq_false_iff_not]
                  have hmin : logRecordMinSize = 25 := rfl; omega
                have e2 : decide (A.size + 4 > A.size + 4) = false := by
                  rw [decide_eq_false_iff_not]; omega
                rw [e1, e2]; decide),
              ite_eq_right (by simp)]
            simp only [h4byte, ofByte_toByte]
            have hpure : ∀ x : LogRecord × Nat, (pure x : Option (LogRecord × Nat)) = some x :=
              fun x => rfl
            simp only [bind_option, Option.bind_some, hrU16, hk0, hklen, hdec, hrTake,
              hrImgB, hrImgA, hpure]
            rw [ite_eq_right (by decide)]
            dsimp only
            rw [ite_eq_left (by simp [hpos])]
            simp only [htx, hprev]
            rfl


/-- For canonical records the round trip is the identity on the
record itself. -/
theorem decode_encode_of_canonical (r : LogRecord) (h : WellFormed r)
    (hc : Canonical r) :
    decodeLogRecord (encodeLogRecord r) =
      .ok { record := r, totalLength := (encodeLogRecord r).size } := by
  have hc' : normalize r = r := hc
  have hde := decode_encode r h
  rw [hc'] at hde
  exact hde

/-- Executable counterexample for the falsification record in
TODO-PROOF.md: `decode ∘ encode` is NOT the identity on arbitrary
records. This Update record carries `checkpointLsn = 42`, a field
the wire format does not store for Update records, so decoding its
encoding cannot return the original record. -/
example :
    decodeLogRecord (encodeLogRecord
      { type := .Update, txId := 1, prevLsn := 0, key := ⟨#[1]⟩,
        before := none, after := some ⟨#[7]⟩, checkpointLsn := 42 }) ≠
      .ok { record :=
              { type := .Update, txId := 1, prevLsn := 0, key := ⟨#[1]⟩,
                before := none, after := some ⟨#[7]⟩, checkpointLsn := 42 },
            totalLength := (encodeLogRecord
              { type := .Update, txId := 1, prevLsn := 0, key := ⟨#[1]⟩,
                before := none, after := some ⟨#[7]⟩, checkpointLsn := 42 }).size } := by
  have hwf : WellFormed
      { type := .Update, txId := 1, prevLsn := 0, key := ⟨#[1]⟩,
        before := none, after := some ⟨#[7]⟩, checkpointLsn := 42 } := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro b hb; simp at hb
    · intro b hb
      rw [← Option.some.inj hb]; decide
  have hde := decode_encode
    { type := .Update, txId := 1, prevLsn := 0, key := ⟨#[1]⟩,
      before := none, after := some ⟨#[7]⟩, checkpointLsn := 42 } hwf
  rw [hde]
  intro hcon
  injection hcon with h
  have hrec := congrArg DecodedRecord.record h
  have hlsn := congrArg LogRecord.checkpointLsn hrec
  rw [show (normalize
      { type := .Update, txId := 1, prevLsn := 0, key := ⟨#[1]⟩,
        before := none, after := some ⟨#[7]⟩,
        checkpointLsn := 42 }).checkpointLsn = 0 from rfl] at hlsn
  exact absurd hlsn (by decide)

end JomoDB.Proofs

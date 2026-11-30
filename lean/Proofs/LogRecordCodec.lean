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

-- ------------------------------------------------------------------
-- The converse: encoding a decoded record reproduces the prefix
-- ------------------------------------------------------------------

/-!
The decode converse: if `decodeLogRecord bs = .ok d`, then
re-encoding `d.record` reproduces exactly the consumed prefix
`bs.extract 0 d.totalLength`. The proof is byte-level: a byte of a
`ByteArray` is determined by the little-endian load covering it
(the `byte_eq_of_load*` family), so the header bytes of the
re-encoding agree with the original because both sides load the
same `txId`/`prevLsn`/total length, the type byte agrees by the
`ofByte`/`toByte` inverse, the body bytes agree segment by segment
with the parse that `decodeLogRecord` performed, and the trailing
CRC agrees because the prefixes agree and decode verified it.
-/

/-- The stored type byte is determined by the decoded type:
`ofByte` is a left inverse of `toByte` on its range. -/
theorem ofByte_eq_some {b : UInt8} {ty : LogRecordType}
    (h : LogRecordType.ofByte b = some ty) : b = ty.toByte := by
  unfold LogRecordType.ofByte at h
  split at h
  · cases ty <;> simp [LogRecordType.toByte] at h ⊢
  · cases ty <;> simp [LogRecordType.toByte] at h ⊢
  · cases ty <;> simp [LogRecordType.toByte] at h ⊢
  · cases ty <;> simp [LogRecordType.toByte] at h ⊢
  · simp at h

/-- Bytes of an `extract` starting at 0 are bytes of the original. -/
theorem getElem!_extract_zero (b : ByteArray) (e i : Nat)
    (h : i < (b.extract 0 e).size) :
    (b.extract 0 e)[i]! = b[i]! := by
  have e1 := getElem!_extract_add b 0 e i h
  rwa [Nat.zero_add] at e1

-- ------------------------------------------------------------------
-- A byte is determined by the load covering it
-- ------------------------------------------------------------------

theorem byte0_of_loadU16 (b : ByteArray) (off : Nat) :
    b[off]! = (loadU16 b off).toUInt8 := by
  unfold loadU16
  exact (u16_join_lo b[off]! b[off + 1]!).symm

theorem byte1_of_loadU16 (b : ByteArray) (off : Nat) :
    b[off + 1]! = (loadU16 b off >>> 8).toUInt8 := by
  unfold loadU16
  exact (u16_join_hi b[off]! b[off + 1]!).symm

/-- Equal `loadU16`s at (possibly different) offsets force the two
covered bytes to agree. -/
theorem byte_eq_of_loadU16_eq {x y : ByteArray} {ox oy : Nat}
    (h : loadU16 x ox = loadU16 y oy) {k : Nat} (hk : k < 2) :
    x[ox + k]! = y[oy + k]! := by
  have hk2 : k = 0 ∨ k = 1 := by omega
  rcases hk2 with rfl | rfl
  · simp only [Nat.add_zero]
    rw [byte0_of_loadU16, byte0_of_loadU16, h]
  · rw [show ox + 1 = ox + 1 from rfl, byte1_of_loadU16, byte1_of_loadU16, h]

theorem loadU16_of_loadU32_lo (b : ByteArray) (off : Nat) :
    loadU16 b off = (loadU32 b off).toUInt16 := by
  unfold loadU32
  exact (u32_join_lo _ _).symm

theorem loadU16_of_loadU32_hi (b : ByteArray) (off : Nat) :
    loadU16 b (off + 2) = (loadU32 b off >>> 16).toUInt16 := by
  unfold loadU32
  exact (u32_join_hi _ _).symm

theorem byte_eq_of_loadU32_eq {x y : ByteArray} {ox oy : Nat}
    (h : loadU32 x ox = loadU32 y oy) {k : Nat} (hk : k < 4) :
    x[ox + k]! = y[oy + k]! := by
  have hlo : loadU16 x ox = loadU16 y oy := by
    rw [loadU16_of_loadU32_lo, loadU16_of_loadU32_lo, h]
  have hhi : loadU16 x (ox + 2) = loadU16 y (oy + 2) := by
    rw [loadU16_of_loadU32_hi, loadU16_of_loadU32_hi, h]
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk4 with rfl | rfl | rfl | rfl
  · exact byte_eq_of_loadU16_eq hlo (k := 0) (by omega)
  · have e := byte_eq_of_loadU16_eq hlo (k := 1) (by omega)
    simpa using e
  · have e := byte_eq_of_loadU16_eq hhi (k := 0) (by omega)
    simpa using e
  · have e := byte_eq_of_loadU16_eq hhi (k := 1) (by omega)
    have e2 : ox + 2 + 1 = ox + 3 := by omega
    have e3 : oy + 2 + 1 = oy + 3 := by omega
    rw [e2, e3] at e
    exact e

theorem loadU32_of_loadU64_lo (b : ByteArray) (off : Nat) :
    loadU32 b off = (loadU64 b off).toUInt32 := by
  unfold loadU64
  exact (u64_join_lo _ _).symm

theorem loadU32_of_loadU64_hi (b : ByteArray) (off : Nat) :
    loadU32 b (off + 4) = (loadU64 b off >>> 32).toUInt32 := by
  unfold loadU64
  exact (u64_join_hi _ _).symm

theorem byte_eq_of_loadU64_eq {x y : ByteArray} {ox oy : Nat}
    (h : loadU64 x ox = loadU64 y oy) {k : Nat} (hk : k < 8) :
    x[ox + k]! = y[oy + k]! := by
  have hlo : loadU32 x ox = loadU32 y oy := by
    rw [loadU32_of_loadU64_lo, loadU32_of_loadU64_lo, h]
  have hhi : loadU32 x (ox + 4) = loadU32 y (oy + 4) := by
    rw [loadU32_of_loadU64_hi, loadU32_of_loadU64_hi, h]
  have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact byte_eq_of_loadU32_eq hlo (k := 0) (by omega)
  · have e := byte_eq_of_loadU32_eq hlo (k := 1) (by omega); simpa using e
  · have e := byte_eq_of_loadU32_eq hlo (k := 2) (by omega); simpa using e
  · have e := byte_eq_of_loadU32_eq hlo (k := 3) (by omega); simpa using e
  · have e := byte_eq_of_loadU32_eq hhi (k := 0) (by omega); simpa using e
  · have e := byte_eq_of_loadU32_eq hhi (k := 1) (by omega); simpa using e
  · have e := byte_eq_of_loadU32_eq hhi (k := 2) (by omega); simpa using e
  · have e := byte_eq_of_loadU32_eq hhi (k := 3) (by omega); simpa using e

-- ------------------------------------------------------------------
-- Reader inversion lemmas (what a successful reader call means)
-- ------------------------------------------------------------------

/-- Inversion for `Option.bind` (the `do` notation of the readers
and of the Update body parse). -/
theorem bind_eq_some {α β : Type} {a : Option α} {f : α → Option β} {y : β}
    (h : Bind.bind a f = some y) : ∃ x, a = some x ∧ f x = some y := by
  cases a with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

theorem readU8_eq_some_inv {body : ByteArray} {pos : Nat} {v : UInt8} {p : Nat}
    (h : readU8 body pos = some (v, p)) :
    p = pos + 1 ∧ v = body[pos]! ∧ pos + 1 ≤ body.size := by
  unfold readU8 at h
  split at h
  · cases h
  · rename_i hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨h2.symm, h1.symm, by omega⟩

theorem readU16_eq_some_inv {body : ByteArray} {pos : Nat} {v : UInt16} {p : Nat}
    (h : readU16 body pos = some (v, p)) :
    p = pos + 2 ∧ v = loadU16 body pos ∧ pos + 2 ≤ body.size := by
  unfold readU16 at h
  split at h
  · cases h
  · rename_i hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨h2.symm, h1.symm, by omega⟩

theorem readU64_eq_some_inv {body : ByteArray} {pos : Nat} {v : UInt64} {p : Nat}
    (h : readU64 body pos = some (v, p)) :
    p = pos + 8 ∧ v = loadU64 body pos ∧ pos + 8 ≤ body.size := by
  unfold readU64 at h
  split at h
  · cases h
  · rename_i hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨h2.symm, h1.symm, by omega⟩

theorem readTake_eq_some_inv {body : ByteArray} {pos n : Nat} {v : ByteArray} {p : Nat}
    (h : readTake body pos n = some (v, p)) :
    p = pos + n ∧ v = body.extract pos (pos + n) ∧ pos + n ≤ body.size := by
  unfold readTake at h
  split at h
  · cases h
  · rename_i hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨h2.symm, h1.symm, by omega⟩

/-- A successful `readImage` either read a `0` flag (a `none` image,
one byte) or a `1` flag followed by a u16 length and that many
bytes; in the second case the length field is exactly the image's
size re-encoded, and the image is the corresponding body extract. -/
theorem readImage_eq_some_inv {body : ByteArray} {pos : Nat}
    {img : Option ByteArray} {p : Nat}
    (h : readImage body pos = some (img, p)) :
    (img = none ∧ p = pos + 1 ∧ body[pos]! = 0 ∧ pos + 1 ≤ body.size) ∨
    (∃ v, img = some v ∧ body[pos]! = 1 ∧
      loadU16 body (pos + 1) = v.size.toUInt16 ∧
      v = body.extract (pos + 1 + 2) (pos + 1 + 2 + v.size) ∧
      p = pos + 1 + 2 + v.size ∧ pos + 1 + 2 + v.size ≤ body.size) := by
  unfold readImage at h
  obtain ⟨⟨kind, p1⟩, hr8, hrest⟩ := bind_eq_some h
  dsimp only at hrest
  obtain ⟨hp1, hkind, hle1⟩ := readU8_eq_some_inv hr8
  by_cases hk0 : (kind == 0) = true
  · rw [ite_eq_left hk0] at hrest
    change some (none, p1) = some (img, p) at hrest
    injection hrest with hrest
    simp only [Prod.mk.injEq] at hrest
    obtain ⟨himg, hp⟩ := hrest
    left
    refine ⟨himg.symm, ?_, ?_, hle1⟩
    · omega
    · rw [← hkind]; exact beq_iff_eq.mp hk0
  · rw [ite_eq_right hk0] at hrest
    by_cases hk1 : (kind != 1) = true
    · rw [ite_eq_left hk1] at hrest
      cases hrest
    · rw [ite_eq_right hk1] at hrest
      have hkind1 : kind = 1 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hk1)
      obtain ⟨⟨len, p2⟩, hr16, hrest2⟩ := bind_eq_some hrest
      dsimp only at hrest2
      obtain ⟨⟨val, p3⟩, hrT, hrest3⟩ := bind_eq_some hrest2
      dsimp only at hrest3
      change some (some val, p3) = some (img, p) at hrest3
      injection hrest3 with hrest3
      simp only [Prod.mk.injEq] at hrest3
      obtain ⟨himg, hp⟩ := hrest3
      obtain ⟨hp2, hlen, hle2⟩ := readU16_eq_some_inv hr16
      obtain ⟨hp3, hval, hle3⟩ := readTake_eq_some_inv hrT
      have hp2' : p2 = pos + 1 + 2 := by omega
      have hsz : val.size = len.toNat := by
        rw [hval, ByteArray.size_extract, Nat.min_eq_left (by omega)]
        omega
      have hval' : val = body.extract (pos + 1 + 2) (pos + 1 + 2 + val.size) := by
        rw [hp2', ← hsz] at hval
        exact hval
      right
      refine ⟨val, himg.symm, ?_, ?_, hval', ?_, ?_⟩
      · rw [← hkind]; exact hkind1
      · have hlen' : len = val.size.toUInt16 := by
          apply UInt16.toNat_inj.mp
          rw [hsz]
          exact (UInt16.toNat_ofNat_of_lt' (by
            have := UInt16.toNat_lt len; omega)).symm
        rw [← hlen', ← hp1, ← hlen]
      · omega
      · omega

-- ------------------------------------------------------------------
-- Assembly: a byte string whose loads, type byte, body bytes and
-- CRC match the encoding of `A` *is* that encoding
-- ------------------------------------------------------------------

/-- If `whole` has the size, total-length load, header loads, type
byte, body bytes and CRC of the encoding built from the array `A`,
then `whole` equals that encoding (`storeU32`-stamped body ++ the
CRC trailer). The body hypothesis is stated against
`whole.extract 21 (whole.size - 4)`, the body span decode reads. -/
theorem encode_eq_of_facts {whole : ByteArray} {A : Array UInt8}
    (hA21 : 21 ≤ A.size)
    (hsize : A.size + 4 = whole.size)
    (hload0 : loadU32 whole 0 = (A.size + 4).toUInt32)
    (hcrc : crc32c (whole.extract 0 (whole.size - 4)) =
      loadU32 whole (whole.size - 4))
    (hbyte4 : A[4]! = whole[4]!)
    (htx : loadU64 ⟨A⟩ 5 = loadU64 whole 5)
    (hprev : loadU64 ⟨A⟩ 13 = loadU64 whole 13)
    (hbody : ∀ j, j < A.size - 21 →
      A[21 + j]! = (whole.extract 21 (whole.size - 4))[j]!) :
    storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
      storeU32 ⟨Array.replicate 4 0⟩ 0
        (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32)) = whole := by
  let sb : ByteArray := storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32
  let cb : ByteArray := storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb)
  have hsb : sb = storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 := rfl
  have hcb : cb = storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb) := rfl
  show sb ++ cb = whole
  have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
  have hsb_size : sb.size = A.size := by
    rw [hsb]; exact size_storeU32 _ _ _
  have hcb_size : cb.size = 4 := by
    rw [hcb]; exact size_storeU32 _ _ _
  have hmin : min (whole.size - 4) whole.size = whole.size - 4 :=
    Nat.min_eq_left (by omega)
  have hload_sb : loadU32 sb 0 = (A.size + 4).toUInt32 := by
    rw [hsb]
    exact loadU32_storeU32 _ _ _ (by omega)
  -- The prefix (everything but the CRC trailer) agrees.
  have hpre : whole.extract 0 (whole.size - 4) = sb := by
    apply byteArray_ext_getElem!
    · rw [ByteArray.size_extract, hmin, hsb_size]; omega
    · intro i hi
      have hiA : i < A.size := by
        rw [ByteArray.size_extract, hmin] at hi; omega
      have hiw : (whole.extract 0 (whole.size - 4))[i]! = whole[i]! :=
        getElem!_extract_zero whole (whole.size - 4) i hi
      rw [hiw]
      by_cases hi4 : i < 4
      · have hload : loadU32 sb 0 = loadU32 whole 0 :=
          hload_sb.trans hload0.symm
        have e := byte_eq_of_loadU32_eq hload (k := i) hi4
        simp only [Nat.zero_add] at e
        exact e.symm
      · by_cases hi5 : i < 5
        · have hi4' : i = 4 := by omega
          subst hi4'
          have e : sb[4]! = A[4]! := by
            rw [hsb, getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!]
          rw [e, hbyte4]
        · by_cases hi13 : i < 13
          · have hload : loadU64 sb 5 = loadU64 whole 5 := by
              rw [hsb, loadU64_storeU32_hdr _ _ _ (by omega)]
              exact htx
            have e := byte_eq_of_loadU64_eq hload (k := i - 5) (by omega)
            have e2 : 5 + (i - 5) = i := by omega
            rw [e2] at e
            exact e.symm
          · by_cases hi21 : i < 21
            · have hload : loadU64 sb 13 = loadU64 whole 13 := by
                rw [hsb, loadU64_storeU32_hdr _ _ _ (by omega)]
                exact hprev
              have e := byte_eq_of_loadU64_eq hload (k := i - 13) (by omega)
              have e2 : 13 + (i - 13) = i := by omega
              rw [e2] at e
              exact e.symm
            · have hj : i - 21 < A.size - 21 := by omega
              have e1 : sb[i]! = A[21 + (i - 21)]! := by
                have e1' : sb[21 + (i - 21)]! = A[21 + (i - 21)]! := by
                  rw [hsb, getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!]
                have ei : sb[i]! = sb[21 + (i - 21)]! := by
                  have e2 : 21 + (i - 21) = i := by omega
                  rw [e2]
                exact ei.trans e1'
              have e3 := hbody (i - 21) hj
              have e4 : (whole.extract 21 (whole.size - 4))[i - 21]! =
                  whole[i]! := by
                have e5 := getElem!_extract_add whole 21 (whole.size - 4)
                  (i - 21) (by
                    rw [ByteArray.size_extract, hmin]; omega)
                have e6 : 21 + (i - 21) = i := by omega
                rw [e6] at e5
                exact e5
              rw [e4] at e3
              rw [e1]
              exact e3.symm
  -- Full equality: prefix bytes plus the CRC trailer.
  apply byteArray_ext_getElem!
  · rw [ByteArray.size_append, hsb_size, hcb_size]; omega
  · intro i hi
    have hisz : i < whole.size := by
      rw [ByteArray.size_append, hsb_size, hcb_size] at hi; omega
    by_cases hiA : i < A.size
    · have e1 : (sb ++ cb)[i]! = sb[i]! :=
        getElem!_append_left sb cb i (by rw [hsb_size]; exact hiA)
      rw [e1]
      have e2 : whole[i]! = (whole.extract 0 (whole.size - 4))[i]! :=
        (getElem!_extract_zero whole (whole.size - 4) i (by
          rw [ByteArray.size_extract, hmin]; omega)).symm
      rw [e2, hpre]
    · have hk : i - A.size < 4 := by omega
      have e1 : (sb ++ cb)[i]! = cb[i - A.size]! := by
        have e1' : (sb ++ cb)[A.size + (i - A.size)]! = cb[i - A.size]! := by
          have e := getElem!_append_right sb cb (A.size + (i - A.size))
            (by omega) (by rw [hcb_size, hsb_size]; omega)
          rw [hsb_size, Nat.add_sub_cancel_left] at e
          exact e
        have ei : (sb ++ cb)[i]! = (sb ++ cb)[A.size + (i - A.size)]! := by
          have e2 : A.size + (i - A.size) = i := by omega
          rw [e2]
        exact ei.trans e1'
      rw [e1]
      have hload : loadU32 whole (whole.size - 4) = loadU32 cb 0 := by
        rw [hcb, loadU32_storeU32 _ _ _ (by
          have h4 : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
          omega), ← hpre]
        exact hcrc.symm
      have e := byte_eq_of_loadU32_eq hload (k := i - A.size) hk
      have e2 : (whole.size - 4) + (i - A.size) = i := by omega
      rw [e2, Nat.zero_add] at e
      exact e.symm


/-- The digested form of a successful `readImage` at `pos`, for use
by the decode converse: the image is `none` (a single `0` flag byte)
or `some v` (a `1` flag, the u16 length of `v`, then `v` itself,
which is the corresponding body extract), and `next` is the
position just past the image. -/
def ImageSpec (body : ByteArray) (pos : Nat) (img : Option ByteArray)
    (next : Nat) : Prop :=
  (img = none ∧ next = pos + 1 ∧ body[pos]! = 0) ∨
  (∃ v, img = some v ∧ body[pos]! = 1 ∧
    loadU16 body (pos + 1) = v.size.toUInt16 ∧
    v = body.extract (pos + 1 + 2) (pos + 1 + 2 + v.size) ∧
    next = pos + 1 + 2 + v.size)

theorem imageSpec_of_readImage {body : ByteArray} {pos : Nat}
    {img : Option ByteArray} {p : Nat}
    (h : readImage body pos = some (img, p)) : ImageSpec body pos img p := by
  rcases readImage_eq_some_inv h with ⟨h1, h2, h3, h4⟩ |
    ⟨v, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨v, h1, h2, h3, h4, h5⟩

/-- Checkpoint case of the decode converse, at the level of the
encoded bytes: the stamped body ++ CRC trailer built from the
decoded fields equals `whole`. -/
theorem encoding_of_decode_checkpoint {whole body : ByteArray} {v : UInt64}
    {A : Array UInt8}
    (hA : A = pushU64 (pushU64 (pushU64
      ((pushU32 #[] 0).push (LogRecordType.toByte .Checkpoint))
      (loadU64 whole 5)) (loadU64 whole 13)) v)
    (hsize : whole.size = 33)
    (hload33 : loadU32 whole 0 = (33 : Nat).toUInt32)
    (hcrc : crc32c (whole.extract 0 (whole.size - 4)) =
      loadU32 whole (whole.size - 4))
    (heqTy : LogRecordType.ofByte whole[4]! = some .Checkpoint)
    (hbody_eq : body = whole.extract 21 (whole.size - 4))
    (hv : v = loadU64 body 0) :
    storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
      storeU32 ⟨Array.replicate 4 0⟩ 0
        (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32)) = whole := by
  let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Checkpoint)
  let tx : UInt64 := loadU64 whole 5
  let prev : UInt64 := loadU64 whole 13
  let H : Array UInt8 := pushU64 (pushU64 B tx) prev
  have hA' : A = pushU64 H v := hA
  have hB : B = (pushU32 #[] 0).push (LogRecordType.toByte .Checkpoint) := rfl
  have hH : H = pushU64 (pushU64 B tx) prev := rfl
  have htxv : tx = loadU64 whole 5 := rfl
  have hprevv : prev = loadU64 whole 13 := rfl
  have hBsize : B.size = 5 := by
    rw [hB]; simp [size_pushU32, Array.size_push]
  have h13 : (pushU64 B tx).size = 13 := by
    rw [size_pushU64, hBsize]
  have hHsize : H.size = 21 := by
    rw [hH, size_pushU64, size_pushU64, hBsize]
  have hAsize : A.size = 29 := by
    rw [hA', size_pushU64, hHsize]
  have hload0 : loadU32 whole 0 = (A.size + 4).toUInt32 := by
    have e : A.size + 4 = 33 := by omega
    rw [e]; exact hload33
  have hB4 : B[4]! = LogRecordType.toByte .Checkpoint := by
    rw [hB]
    have h4 : (pushU32 #[] 0).size = 4 := by simp [size_pushU32]
    rw [getElem!_pos _ _ (by rw [Array.size_push, h4]; omega)]
    have hpe : ((pushU32 #[] 0).push
        (LogRecordType.toByte .Checkpoint))[(pushU32 #[] 0).size] =
        LogRecordType.toByte .Checkpoint := Array.getElem_push_eq
    exact hpe
  have hbyte4 : A[4]! = whole[4]! := by
    have e : A[4]! = LogRecordType.toByte .Checkpoint := by
      rw [hA', getElem!_pushU64_lt _ _ _ (by omega), hH,
        getElem!_pushU64_lt _ _ _ (by omega),
        getElem!_pushU64_lt _ _ _ (by omega)]
      exact hB4
    rw [e, ofByte_eq_some heqTy]
  have htx : loadU64 ⟨A⟩ 5 = loadU64 whole 5 := by
    have step0 : loadU64 ⟨A⟩ 5 = loadU64 ⟨H⟩ 5 :=
      loadU64_mk_stab (fun i hi => by
        rw [hA']; exact getElem!_pushU64_lt _ _ i hi) 5 (by omega)
    have step1 : loadU64 ⟨H⟩ 5 = loadU64 ⟨pushU64 B tx⟩ 5 :=
      loadU64_mk_stab (fun i hi => getElem!_pushU64_lt _ _ i hi) 5 (by omega)
    have step2 : loadU64 ⟨pushU64 B tx⟩ 5 = tx := by
      rw [← hBsize]
      exact loadU64_pushU64 B tx
    exact step0.trans (step1.trans (step2.trans htxv))
  have hprev : loadU64 ⟨A⟩ 13 = loadU64 whole 13 := by
    have step0 : loadU64 ⟨A⟩ 13 = loadU64 ⟨H⟩ 13 :=
      loadU64_mk_stab (fun i hi => by
        rw [hA']; exact getElem!_pushU64_lt _ _ i hi) 13 (by omega)
    have step1 : loadU64 ⟨H⟩ 13 = prev := by
      rw [hH, ← h13]
      exact loadU64_pushU64 _ _
    exact step0.trans (step1.trans hprevv)
  exact encode_eq_of_facts (whole := whole) (A := A)
    (by omega) (by omega) hload0 hcrc hbyte4 htx hprev
    (by
      intro j hj
      rw [← hbody_eq]
      have hload : loadU64 ⟨A⟩ 21 = loadU64 body 0 := by
        rw [hA', ← hHsize, loadU64_pushU64]
        exact hv
      have e := byte_eq_of_loadU64_eq hload (k := j) (by omega)
      rw [Nat.zero_add, mk_getElem!] at e
      exact e)

/-- Commit/Abort case of the decode converse, at the level of the
encoded bytes. The argument is uniform in the type: only the type
byte (via `heqTy`/`ofByte_eq_some`) mentions it. -/
theorem encoding_of_decode_commit_abort {whole : ByteArray}
    {ty : LogRecordType} {A : Array UInt8}
    (hA : A = pushU64 (pushU64
      ((pushU32 #[] 0).push ty.toByte)
      (loadU64 whole 5)) (loadU64 whole 13))
    (hsize : whole.size = 25)
    (hload25 : loadU32 whole 0 = (25 : Nat).toUInt32)
    (hcrc : crc32c (whole.extract 0 (whole.size - 4)) =
      loadU32 whole (whole.size - 4))
    (heqTy : LogRecordType.ofByte whole[4]! = some ty) :
    storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
      storeU32 ⟨Array.replicate 4 0⟩ 0
        (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32)) = whole := by
  let B : Array UInt8 := (pushU32 #[] 0).push ty.toByte
  let tx : UInt64 := loadU64 whole 5
  let prev : UInt64 := loadU64 whole 13
  have hA' : A = pushU64 (pushU64 B tx) prev := hA
  have hB : B = (pushU32 #[] 0).push ty.toByte := rfl
  have htxv : tx = loadU64 whole 5 := rfl
  have hprevv : prev = loadU64 whole 13 := rfl
  have hBsize : B.size = 5 := by
    rw [hB]; simp [size_pushU32, Array.size_push]
  have h13 : (pushU64 B tx).size = 13 := by
    rw [size_pushU64, hBsize]
  have hAsize : A.size = 21 := by
    rw [hA', size_pushU64, size_pushU64, hBsize]
  have hload0 : loadU32 whole 0 = (A.size + 4).toUInt32 := by
    have e : A.size + 4 = 25 := by omega
    rw [e]; exact hload25
  have hB4 : B[4]! = ty.toByte := by
    rw [hB]
    have h4 : (pushU32 #[] 0).size = 4 := by simp [size_pushU32]
    rw [getElem!_pos _ _ (by rw [Array.size_push, h4]; omega)]
    have hpe : ((pushU32 #[] 0).push ty.toByte)[(pushU32 #[] 0).size] =
        ty.toByte := Array.getElem_push_eq
    exact hpe
  have hbyte4 : A[4]! = whole[4]! := by
    have e : A[4]! = ty.toByte := by
      rw [hA', getElem!_pushU64_lt _ _ _ (by omega),
        getElem!_pushU64_lt _ _ _ (by omega)]
      exact hB4
    rw [e, ofByte_eq_some heqTy]
  have htx : loadU64 ⟨A⟩ 5 = loadU64 whole 5 := by
    have step1 : loadU64 ⟨A⟩ 5 = loadU64 ⟨pushU64 B tx⟩ 5 :=
      loadU64_mk_stab (fun i hi => by
        rw [hA']; exact getElem!_pushU64_lt _ _ i hi) 5 (by omega)
    have step2 : loadU64 ⟨pushU64 B tx⟩ 5 = tx := by
      rw [← hBsize]
      exact loadU64_pushU64 B tx
    exact step1.trans (step2.trans htxv)
  have hprev : loadU64 ⟨A⟩ 13 = loadU64 whole 13 := by
    have step1 : loadU64 ⟨A⟩ 13 = prev := by
      rw [hA', ← h13]
      exact loadU64_pushU64 _ _
    exact step1.trans hprevv
  exact encode_eq_of_facts (whole := whole) (A := A)
    (by omega) (by omega) hload0 hcrc hbyte4 htx hprev
    (by intro j hj; exfalso; omega)

/-- Update case of the decode converse, at the level of the
encoded bytes. The hypotheses are the digested parse facts: the
key-length field and key are those of the body, and the two images
satisfy `ImageSpec` at their positions, the second ending exactly
at the end of the body. -/
theorem encoding_of_decode_update {whole body : ByteArray} {key : ByteArray}
    {bef aft : Option ByteArray} {p3 : Nat} {A : Array UInt8}
    (hA : A = pushImage (pushImage (pushBytes (pushU16
      (pushU64 (pushU64
        ((pushU32 #[] 0).push (LogRecordType.toByte .Update))
        (loadU64 whole 5)) (loadU64 whole 13))
      key.size.toUInt16) key) bef) aft)
    (hsize : whole.size = body.size + 25)
    (hload0 : loadU32 whole 0 = (body.size + 25).toUInt32)
    (hcrc : crc32c (whole.extract 0 (whole.size - 4)) =
      loadU32 whole (whole.size - 4))
    (heqTy : LogRecordType.ofByte whole[4]! = some .Update)
    (hbody_eq : body = whole.extract 21 (whole.size - 4))
    (hklen : loadU16 body 0 = key.size.toUInt16)
    (hkey : key = body.extract 2 (2 + key.size))
    (hbef : ImageSpec body (2 + key.size) bef p3)
    (haft : ImageSpec body p3 aft body.size) :
    storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
      storeU32 ⟨Array.replicate 4 0⟩ 0
        (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32)) = whole := by
  let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Update)
  let tx : UInt64 := loadU64 whole 5
  let prev : UInt64 := loadU64 whole 13
  let H : Array UInt8 := pushU64 (pushU64 B tx) prev
  let X : Array UInt8 := pushU16 H key.size.toUInt16
  let Ab : Array UInt8 := pushBytes X key
  let AbB : Array UInt8 := pushImage Ab bef
  have hA' : A = pushImage AbB aft := hA
  have hB : B = (pushU32 #[] 0).push (LogRecordType.toByte .Update) := rfl
  have hH : H = pushU64 (pushU64 B tx) prev := rfl
  have hX : X = pushU16 H key.size.toUInt16 := rfl
  have hAb : Ab = pushBytes X key := rfl
  have hAbB : AbB = pushImage Ab bef := rfl
  have htxv : tx = loadU64 whole 5 := rfl
  have hprevv : prev = loadU64 whole 13 := rfl
  have hBsize : B.size = 5 := by
    rw [hB]; simp [size_pushU32, Array.size_push]
  have h13 : (pushU64 B tx).size = 13 := by
    rw [size_pushU64, hBsize]
  have hHsize : H.size = 21 := by
    rw [hH, size_pushU64, size_pushU64, hBsize]
  have hXsize : X.size = 23 := by
    rw [hX, size_pushU16, hHsize]
  have hAbsize : Ab.size = 23 + key.size := by
    rw [hAb, size_pushBytes, hXsize]
  have hp3lo : 2 + key.size + 1 ≤ p3 := by
    rcases hbef with ⟨_, h, _⟩ | ⟨v, _, _, _, _, h⟩ <;> omega
  have hp3lt : p3 < body.size := by
    rcases haft with ⟨_, h, _⟩ | ⟨v, _, _, _, _, h⟩ <;> omega
  have hAbBsize : AbB.size = 21 + p3 := by
    rcases hbef with ⟨rfl, h, _⟩ | ⟨v, rfl, _, _, _, h⟩
    · rw [hAbB, size_pushImage_none]; omega
    · rw [hAbB, size_pushImage_some]; omega
  have hAsize : A.size = 21 + body.size := by
    rcases haft with ⟨rfl, h, _⟩ | ⟨v, rfl, _, _, _, h⟩
    · rw [hA', size_pushImage_none]; omega
    · rw [hA', size_pushImage_some]; omega
  have hload0' : loadU32 whole 0 = (A.size + 4).toUInt32 := by
    have e : A.size + 4 = body.size + 25 := by omega
    rw [e]; exact hload0
  have hB4 : B[4]! = LogRecordType.toByte .Update := by
    rw [hB]
    have h4 : (pushU32 #[] 0).size = 4 := by simp [size_pushU32]
    rw [getElem!_pos _ _ (by rw [Array.size_push, h4]; omega)]
    have hpe : ((pushU32 #[] 0).push
        (LogRecordType.toByte .Update))[(pushU32 #[] 0).size] =
        LogRecordType.toByte .Update := Array.getElem_push_eq
    exact hpe
  have hbyte4 : A[4]! = whole[4]! := by
    have e : A[4]! = LogRecordType.toByte .Update := by
      have s1 : A[4]! = AbB[4]! := by
        rw [hA']; exact getElem!_pushImage_lt _ _ _ (by omega)
      have s2 : AbB[4]! = Ab[4]! := getElem!_pushImage_lt _ _ _ (by omega)
      have s3 : Ab[4]! = X[4]! := getElem!_pushBytes_lt _ _ _ (by omega)
      have s4 : X[4]! = H[4]! := getElem!_pushU16_lt _ _ _ (by omega)
      have s5 : H[4]! = B[4]! := by
        rw [hH, getElem!_pushU64_lt _ _ _ (by omega),
          getElem!_pushU64_lt _ _ _ (by omega)]
      exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
    rw [e, ofByte_eq_some heqTy]
  have htx : loadU64 ⟨A⟩ 5 = loadU64 whole 5 := by
    have step0 : loadU64 ⟨A⟩ 5 = loadU64 ⟨AbB⟩ 5 :=
      loadU64_mk_stab (fun i hi => by
        rw [hA']; exact getElem!_pushImage_lt _ _ i hi) 5 (by omega)
    have step1 : loadU64 ⟨AbB⟩ 5 = loadU64 ⟨Ab⟩ 5 :=
      loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 5 (by omega)
    have step2 : loadU64 ⟨Ab⟩ 5 = loadU64 ⟨X⟩ 5 :=
      loadU64_mk_stab (fun i hi => getElem!_pushBytes_lt _ _ i hi) 5 (by omega)
    have step3 : loadU64 ⟨X⟩ 5 = loadU64 ⟨H⟩ 5 :=
      loadU64_mk_stab (fun i hi => getElem!_pushU16_lt _ _ i hi) 5 (by omega)
    have step4 : loadU64 ⟨H⟩ 5 = loadU64 ⟨pushU64 B tx⟩ 5 :=
      loadU64_mk_stab (fun i hi => getElem!_pushU64_lt _ _ i hi) 5 (by omega)
    have step5 : loadU64 ⟨pushU64 B tx⟩ 5 = tx := by
      rw [← hBsize]
      exact loadU64_pushU64 B tx
    exact step0.trans (step1.trans (step2.trans
      (step3.trans (step4.trans (step5.trans htxv)))))
  have hprev : loadU64 ⟨A⟩ 13 = loadU64 whole 13 := by
    have step0 : loadU64 ⟨A⟩ 13 = loadU64 ⟨AbB⟩ 13 :=
      loadU64_mk_stab (fun i hi => by
        rw [hA']; exact getElem!_pushImage_lt _ _ i hi) 13 (by omega)
    have step1 : loadU64 ⟨AbB⟩ 13 = loadU64 ⟨Ab⟩ 13 :=
      loadU64_mk_stab (fun i hi => getElem!_pushImage_lt _ _ i hi) 13 (by omega)
    have step2 : loadU64 ⟨Ab⟩ 13 = loadU64 ⟨X⟩ 13 :=
      loadU64_mk_stab (fun i hi => getElem!_pushBytes_lt _ _ i hi) 13 (by omega)
    have step3 : loadU64 ⟨X⟩ 13 = loadU64 ⟨H⟩ 13 :=
      loadU64_mk_stab (fun i hi => getElem!_pushU16_lt _ _ i hi) 13 (by omega)
    have step4 : loadU64 ⟨H⟩ 13 = prev := by
      rw [hH, ← h13]
      exact loadU64_pushU64 _ _
    exact step0.trans (step1.trans (step2.trans
      (step3.trans (step4.trans hprevv))))
  have hbody : ∀ j, j < A.size - 21 →
      A[21 + j]! = (whole.extract 21 (whole.size - 4))[j]! := by
    intro j hj
    rw [← hbody_eq]
    have hj' : j < body.size := by omega
    by_cases hjA : j < 2
    · -- the u16 key-length field
      have hload : loadU16 ⟨A⟩ 21 = loadU16 body 0 := by
        have step : loadU16 ⟨A⟩ 21 = loadU16 ⟨X⟩ 21 :=
          loadU16_congr_all (fun i hi => by
            have s1 : A[21 + i]! = AbB[21 + i]! := by
              rw [hA']; exact getElem!_pushImage_lt _ _ _ (by omega)
            have s2 : AbB[21 + i]! = Ab[21 + i]! :=
              getElem!_pushImage_lt _ _ _ (by omega)
            have s3 : Ab[21 + i]! = X[21 + i]! :=
              getElem!_pushBytes_lt _ _ _ (by omega)
            rw [mk_getElem!, mk_getElem!]
            exact s1.trans (s2.trans s3))
        rw [step, ← hHsize, hklen]
        exact loadU16_pushU16 _ _
      have e := byte_eq_of_loadU16_eq hload (k := j) hjA
      rw [Nat.zero_add, mk_getElem!] at e
      exact e
    · by_cases hjB : j < 2 + key.size
      · -- the key bytes
        have hAj : A[21 + j]! = key[j - 2]! := by
          have s1 : A[21 + j]! = AbB[21 + j]! := by
            rw [hA']; exact getElem!_pushImage_lt _ _ _ (by omega)
          have s2 : AbB[21 + j]! = Ab[21 + j]! :=
            getElem!_pushImage_lt _ _ _ (by omega)
          have s3 : Ab[21 + j]! = key[j - 2]! := by
            rw [hAb, pushBytes_eq_append]
            have hkds : key.data.size = key.size := rfl
            have e := getElem!_append_right_arr X key.data (21 + j)
              (by omega) (by omega)
            rw [hXsize] at e
            have e5 : 21 + j - 23 = j - 2 := by omega
            rw [e5] at e
            have e6 : key.data[j - 2]! = key[j - 2]! := by
              rw [getElem!_pos key.data _ (by omega),
                getElem!_pos key _ (by omega)]
              rfl
            rw [e6] at e
            exact e
          exact s1.trans (s2.trans s3)
        have hbj : body[j]! = key[j - 2]! := by
          have e := getElem!_extract_add body 2 (2 + key.size) (j - 2) (by
            rw [ByteArray.size_extract,
              Nat.min_eq_left (by omega : 2 + key.size ≤ body.size)]
            omega)
          rw [← hkey] at e
          have e2 : 2 + (j - 2) = j := by omega
          rw [e2] at e
          exact e.symm
        rw [hAj, hbj]
      · by_cases hjC : j < p3
        · -- the `before` image
          rcases hbef with ⟨rfl, hp3eq, hflag⟩ |
            ⟨v, rfl, hflag, hlen, hval, hp3eq⟩
          · have hjj : j = 2 + key.size := by omega
            have hAj : A[21 + j]! = 0 := by
              have s1 : A[21 + j]! = AbB[21 + j]! := by
                rw [hA']; exact getElem!_pushImage_lt _ _ _ (by omega)
              have s2 : AbB[21 + j]! = 0 := by
                have hidx : 21 + j = Ab.size := by omega
                rw [hidx]
                have e3 : AbB = Ab.push 0 := rfl
                rw [e3, getElem!_pos (Ab.push 0) Ab.size
                  (by rw [Array.size_push]; omega)]
                exact Array.getElem_push_eq
              rw [s1, s2]
            rw [hAj, hjj]
            exact hflag.symm
          · by_cases hjF : j = 2 + key.size
            · have hAj : A[21 + j]! = 1 := by
                have s1 : A[21 + j]! = AbB[21 + j]! := by
                  rw [hA']; exact getElem!_pushImage_lt _ _ _ (by omega)
                have s2 : AbB[21 + j]! = 1 := by
                  have hidx : 21 + j = Ab.size := by omega
                  rw [hidx]
                  have hbsz : (pushU16 (Ab.push 1) v.size.toUInt16).size =
                      Ab.size + 3 := by
                    rw [size_pushU16, Array.size_push]
                  have e3 : AbB[Ab.size]! =
                      (pushU16 (Ab.push 1) v.size.toUInt16)[Ab.size]! :=
                    getElem!_pushBytes_lt _ _ _ (by omega)
                  have e4 : (pushU16 (Ab.push 1) v.size.toUInt16)[Ab.size]! =
                      (Ab.push 1)[Ab.size]! :=
                    getElem!_pushU16_lt _ _ _ (by rw [Array.size_push]; omega)
                  rw [e3, e4, getElem!_pos (Ab.push 1) Ab.size
                    (by rw [Array.size_push]; omega)]
                  exact Array.getElem_push_eq
                rw [s1, s2]
              rw [hAj, hjF]
              exact hflag.symm
            · by_cases hjL : j < 2 + key.size + 3
              · have hload : loadU16 ⟨A⟩ (21 + (2 + key.size + 1)) =
                    loadU16 body (2 + key.size + 1) := by
                  have step1 : loadU16 ⟨A⟩ (21 + (2 + key.size + 1)) =
                      loadU16 ⟨AbB⟩ (21 + (2 + key.size + 1)) :=
                    loadU16_mk_stab (fun i hi => by
                      rw [hA']; exact getElem!_pushImage_lt _ _ i hi) _
                      (by omega)
                  have step2 : loadU16 ⟨AbB⟩ (21 + (2 + key.size + 1)) =
                      loadU16 ⟨pushU16 (Ab.push 1) v.size.toUInt16⟩
                        (21 + (2 + key.size + 1)) := by
                    have e : AbB =
                        pushBytes (pushU16 (Ab.push 1) v.size.toUInt16) v :=
                      rfl
                    rw [e]
                    exact loadU16_of_pushBytes _ _ _
                      (by rw [size_pushU16, Array.size_push]; omega)
                  have step3 : loadU16
                        ⟨pushU16 (Ab.push 1) v.size.toUInt16⟩
                          (21 + (2 + key.size + 1)) =
                      v.size.toUInt16 := by
                    have hbase : (Ab.push 1).size =
                        21 + (2 + key.size + 1) := by
                      rw [Array.size_push]; omega
                    rw [← hbase]
                    exact loadU16_pushU16 _ _
                  rw [step1, step2, step3, hlen]
                have e := byte_eq_of_loadU16_eq hload
                  (k := j - (2 + key.size + 1)) (by omega)
                have e2 : 21 + (2 + key.size + 1) +
                    (j - (2 + key.size + 1)) = 21 + j := by omega
                have e3 : 2 + key.size + 1 +
                    (j - (2 + key.size + 1)) = j := by omega
                rw [e2, e3, mk_getElem!] at e
                exact e
              · have hAj : A[21 + j]! = v[j - (2 + key.size + 3)]! := by
                  have s1 : A[21 + j]! = AbB[21 + j]! := by
                    rw [hA']; exact getElem!_pushImage_lt _ _ _ (by omega)
                  have s2 : AbB[21 + j]! = v[j - (2 + key.size + 3)]! := by
                    have e3 : AbB =
                        pushBytes (pushU16 (Ab.push 1) v.size.toUInt16) v :=
                      rfl
                    rw [e3, pushBytes_eq_append]
                    have hbasesize :
                        (pushU16 (Ab.push 1) v.size.toUInt16).size =
                        23 + key.size + 3 := by
                      rw [size_pushU16, Array.size_push]; omega
                    have hvds : v.data.size = v.size := rfl
                    have e := getElem!_append_right_arr
                      (pushU16 (Ab.push 1) v.size.toUInt16) v.data (21 + j)
                      (by omega) (by rw [hbasesize]; omega)
                    rw [hbasesize] at e
                    have e5 : 21 + j - (23 + key.size + 3) =
                        j - (2 + key.size + 3) := by omega
                    rw [e5] at e
                    have e6 : v.data[j - (2 + key.size + 3)]! =
                        v[j - (2 + key.size + 3)]! := by
                      rw [getElem!_pos v.data _ (by omega),
                        getElem!_pos v _ (by omega)]
                      rfl
                    rw [e6] at e
                    exact e
                  exact s1.trans s2
                have hbj : body[j]! = v[j - (2 + key.size + 3)]! := by
                  have hsz : (body.extract (2 + key.size + 1 + 2)
                      (2 + key.size + 1 + 2 + v.size)).size = v.size := by
                    rw [ByteArray.size_extract,
                      Nat.min_eq_left (by omega :
                        2 + key.size + 1 + 2 + v.size ≤ body.size)]
                    omega
                  have e := getElem!_extract_add body
                    (2 + key.size + 1 + 2) (2 + key.size + 1 + 2 + v.size)
                    (j - (2 + key.size + 3)) (by rw [hsz]; omega)
                  have e2 : 2 + key.size + 1 + 2 +
                      (j - (2 + key.size + 3)) = j := by omega
                  rw [e2, ← hval] at e
                  exact e.symm
                rw [hAj, hbj]
        · -- the `after` image
          rcases haft with ⟨rfl, hszEq, hflag⟩ |
            ⟨w, rfl, hflag, hlen, hval, hszEq⟩
          · have hjj : j = p3 := by omega
            have hAj : A[21 + j]! = 0 := by
              have hidx : 21 + j = AbB.size := by omega
              rw [hA', pushImage_none, hidx,
                getElem!_pos (AbB.push 0) AbB.size
                  (by rw [Array.size_push]; omega)]
              exact Array.getElem_push_eq
            rw [hAj, hjj]
            exact hflag.symm
          · by_cases hjF : j = p3
            · have hAj : A[21 + j]! = 1 := by
                have hidx : 21 + j = AbB.size := by omega
                rw [hidx]
                have hbsz : (pushU16 (AbB.push 1) w.size.toUInt16).size =
                    AbB.size + 3 := by
                  rw [size_pushU16, Array.size_push]
                rw [hA', pushImage_some,
                  getElem!_pushBytes_lt _ _ _ (by omega),
                  getElem!_pushU16_lt _ _ _ (by rw [Array.size_push]; omega),
                  getElem!_pos (AbB.push 1) AbB.size
                    (by rw [Array.size_push]; omega)]
                exact Array.getElem_push_eq
              rw [hAj, hjF]
              exact hflag.symm
            · by_cases hjL : j < p3 + 3
              · have hload : loadU16 ⟨A⟩ (21 + (p3 + 1)) =
                    loadU16 body (p3 + 1) := by
                  have step1 : loadU16 ⟨A⟩ (21 + (p3 + 1)) =
                      loadU16 ⟨pushU16 (AbB.push 1) w.size.toUInt16⟩
                        (21 + (p3 + 1)) := by
                    rw [hA', pushImage_some]
                    exact loadU16_of_pushBytes _ _ _
                      (by rw [size_pushU16, Array.size_push]; omega)
                  have step2 : loadU16
                        ⟨pushU16 (AbB.push 1) w.size.toUInt16⟩
                          (21 + (p3 + 1)) =
                      w.size.toUInt16 := by
                    have hbase : (AbB.push 1).size = 21 + (p3 + 1) := by
                      rw [Array.size_push]; omega
                    rw [← hbase]
                    exact loadU16_pushU16 _ _
                  rw [step1, step2, hlen]
                have e := byte_eq_of_loadU16_eq hload
                  (k := j - (p3 + 1)) (by omega)
                have e2 : 21 + (p3 + 1) + (j - (p3 + 1)) = 21 + j := by
                  omega
                have e3 : p3 + 1 + (j - (p3 + 1)) = j := by omega
                rw [e2, e3, mk_getElem!] at e
                exact e
              · have hAj : A[21 + j]! = w[j - (p3 + 3)]! := by
                  rw [hA', pushImage_some, pushBytes_eq_append]
                  have hbasesize :
                      (pushU16 (AbB.push 1) w.size.toUInt16).size =
                      AbB.size + 3 := by
                    rw [size_pushU16, Array.size_push]
                  have hwds : w.data.size = w.size := rfl
                  have e := getElem!_append_right_arr
                    (pushU16 (AbB.push 1) w.size.toUInt16) w.data (21 + j)
                    (by omega) (by rw [hbasesize]; omega)
                  rw [hbasesize] at e
                  have e5 : 21 + j - (AbB.size + 3) = j - (p3 + 3) := by
                    omega
                  rw [e5] at e
                  have e6 : w.data[j - (p3 + 3)]! = w[j - (p3 + 3)]! := by
                    rw [getElem!_pos w.data _ (by omega),
                      getElem!_pos w _ (by omega)]
                    rfl
                  rw [e6] at e
                  exact e
                have hbj : body[j]! = w[j - (p3 + 3)]! := by
                  have hsz : (body.extract (p3 + 1 + 2)
                      (p3 + 1 + 2 + w.size)).size = w.size := by
                    rw [ByteArray.size_extract,
                      Nat.min_eq_left (by omega :
                        p3 + 1 + 2 + w.size ≤ body.size)]
                    omega
                  have e := getElem!_extract_add body
                    (p3 + 1 + 2) (p3 + 1 + 2 + w.size)
                    (j - (p3 + 3)) (by rw [hsz]; omega)
                  have e2 : p3 + 1 + 2 + (j - (p3 + 3)) = j := by omega
                  rw [e2, ← hval] at e
                  exact e.symm
                rw [hAj, hbj]
  exact encode_eq_of_facts (whole := whole) (A := A)
    (by omega) (by omega) hload0' hcrc hbyte4 htx hprev hbody

/-- Checkpoint branch of the decode converse, factored out of
`encodeLogRecord_of_decode` so the split cascade there stays
within the per-declaration heartbeat budget: `h` is the branch
equation produced by splitting on `decodeLogRecord`'s control
flow, and the remaining hypotheses are the facts the common
prefix of the decode established. -/
theorem encodeLogRecord_of_decode_checkpoint {bs : ByteArray}
    {d : DecodedRecord} {whole body : ByteArray} {total : Nat}
    {v : UInt64} {pos : Nat}
    (h : (Except.ok ({ record := LogRecord.mk .Checkpoint (loadU64 whole 5) (loadU64 whole 13) ByteArray.empty none none v, totalLength := total } : DecodedRecord) : Except ErrorState DecodedRecord) = Except.ok d)
    (heqTy : LogRecordType.ofByte whole[4]! = some .Checkpoint)
    (heqR : readU64 body 0 = some (v, pos))
    (hpos : pos = body.size)
    (hcrc : crc32c (whole.extract 0 (whole.size - 4)) =
      loadU32 whole (whole.size - 4))
    (hbody_eq : body = whole.extract 21 (whole.size - 4))
    (hwhole : whole = bs.extract 0 total)
    (hwholesize : whole.size = total)
    (hbody_size : body.size = total - 25)
    (hload_bs : loadU32 whole 0 = loadU32 bs 0)
    (htotal : total = (loadU32 bs 0).toNat)
    (h32 : UInt32.size = 4294967296) :
    encodeLogRecord d.record = bs.extract 0 d.totalLength := by
  obtain ⟨hp, hv, hle⟩ := readU64_eq_some_inv heqR
  have hbody8 : body.size = 8 := by omega
  have htotal33 : total = 33 := by omega
  have hsize33 : whole.size = 33 := by omega
  have hload33 : loadU32 whole 0 = (33 : Nat).toUInt32 := by
    rw [hload_bs]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat_of_lt' (by omega :
      (33 : Nat) < UInt32.size)]
    omega
  injection h with h'
  cases h'
  rw [← hwhole]
  show encodeLogRecord
      { type := .Checkpoint, txId := loadU64 whole 5,
        prevLsn := loadU64 whole 13, key := ByteArray.empty,
        before := none, after := none, checkpointLsn := v } = whole
  let A : Array UInt8 := pushU64 (pushU64 (pushU64
    ((pushU32 #[] 0).push (LogRecordType.toByte .Checkpoint))
    (loadU64 whole 5)) (loadU64 whole 13)) v
  show storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
      storeU32 ⟨Array.replicate 4 0⟩ 0
        (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32)) = whole
  exact encoding_of_decode_checkpoint rfl hsize33 hload33 hcrc heqTy
    hbody_eq hv

/-- Update branch of the decode converse, factored out of
`encodeLogRecord_of_decode` like the Checkpoint branch: `h` is
the branch equation, `heqpar` is the equation for the body parse
(the `parsed` do-block of `decodeLogRecord`, written out), and
the remaining hypotheses are the common-prefix facts. -/
theorem encodeLogRecord_of_decode_update {bs : ByteArray}
    {d : DecodedRecord} {whole body : ByteArray} {total : Nat}
    {rec : LogRecord} {pos : Nat}
    (h : (Except.ok ({ record := rec, totalLength := total } : DecodedRecord) : Except ErrorState DecodedRecord) = Except.ok d)
    (heqTy : LogRecordType.ofByte whole[4]! = some .Update)
    (heqpar : (do
      let (klen, p1) ← readU16 body 0
      if klen == 0 || klen.toNat > maxKeySize then none
      else
        let (key, p2) ← readTake body p1 klen.toNat
        let (bef, p3) ← readImage body p2
        let (aft, p4) ← readImage body p3
        return (LogRecord.mk .Update (loadU64 whole 5)
          (loadU64 whole 13) key bef aft 0, p4)) = some (rec, pos))
    (hpos : pos = body.size)
    (hcrc : crc32c (whole.extract 0 (whole.size - 4)) =
      loadU32 whole (whole.size - 4))
    (hbody_eq : body = whole.extract 21 (whole.size - 4))
    (hwhole : whole = bs.extract 0 total)
    (hwholesize : whole.size = total)
    (hbody_size : body.size = total - 25)
    (hload_bs : loadU32 whole 0 = loadU32 bs 0)
    (htotal : total = (loadU32 bs 0).toNat)
    (hT32 : total < 4294967296)
    (h32 : UInt32.size = 4294967296) :
    encodeLogRecord d.record = bs.extract 0 d.totalLength := by
  obtain ⟨⟨klen, p1⟩, hr16, hrest⟩ := bind_eq_some heqpar
  dsimp only at hrest
  obtain ⟨hp1, hklenv, hle16⟩ := readU16_eq_some_inv hr16
  have hp1' : p1 = 2 := hp1
  by_cases hc : (klen == 0 ||
      decide (klen.toNat > maxKeySize)) = true
  · rw [ite_eq_left hc] at hrest
    cases hrest
  · rw [ite_eq_right hc] at hrest
    obtain ⟨⟨key, p2⟩, hrT, hrest⟩ := bind_eq_some hrest
    dsimp only at hrest
    obtain ⟨⟨bef, p3⟩, hrI1, hrest⟩ := bind_eq_some hrest
    dsimp only at hrest
    obtain ⟨⟨aft, p4⟩, hrI2, hrest⟩ := bind_eq_some hrest
    dsimp only at hrest
    injection hrest with hpair
    rw [Prod.mk.injEq] at hpair
    obtain ⟨hrec, hp4⟩ := hpair
    obtain ⟨hp2, hkey_eq, hleT⟩ := readTake_eq_some_inv hrT
    have hkey_size : key.size = klen.toNat := by
      rw [hkey_eq, ByteArray.size_extract, Nat.min_eq_left hleT]
      omega
    have hklen : loadU16 body 0 = key.size.toUInt16 := by
      apply UInt16.toNat_inj.mp
      rw [UInt16.toNat_ofNat_of_lt' (by
        show key.size < 65536
        rw [hkey_size]
        exact UInt16.toNat_lt klen), ← hklenv]
      exact hkey_size.symm
    have hkey : key = body.extract 2 (2 + key.size) := by
      rw [hp1', ← hkey_size] at hkey_eq
      exact hkey_eq
    have hp2' : p2 = 2 + key.size := by omega
    have hbef : ImageSpec body (2 + key.size) bef p3 := by
      have hspec := imageSpec_of_readImage hrI1
      rwa [hp2'] at hspec
    have hp4' : p4 = body.size := hp4.trans hpos
    have haft : ImageSpec body p3 aft body.size := by
      have hspec := imageSpec_of_readImage hrI2
      rwa [hp4'] at hspec
    have hsize : whole.size = body.size + 25 := by omega
    have hload0u : loadU32 whole 0 = (body.size + 25).toUInt32 := by
      rw [hload_bs]
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_ofNat_of_lt' (by omega :
        (body.size + 25) < UInt32.size)]
      omega
    injection h with h'
    cases h'
    rw [← hrec, ← hwhole]
    show encodeLogRecord
        { type := .Update, txId := loadU64 whole 5,
          prevLsn := loadU64 whole 13, key := key,
          before := bef, after := aft, checkpointLsn := 0 } = whole
    let A : Array UInt8 := pushImage (pushImage (pushBytes
      (pushU16 (pushU64 (pushU64
        ((pushU32 #[] 0).push (LogRecordType.toByte .Update))
        (loadU64 whole 5)) (loadU64 whole 13))
      key.size.toUInt16) key) bef) aft
    show storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
        storeU32 ⟨Array.replicate 4 0⟩ 0
          (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32)) = whole
    exact encoding_of_decode_update rfl hsize hload0u hcrc heqTy
      hbody_eq hklen hkey hbef haft

/-- Commit branch of the decode converse, factored out of
`encodeLogRecord_of_decode` like the Checkpoint branch. -/
theorem encodeLogRecord_of_decode_commit {bs : ByteArray}
    {d : DecodedRecord} {whole body : ByteArray} {total : Nat}
    (h : (Except.ok ({ record := { type := .Commit, txId := loadU64 whole 5, prevLsn := loadU64 whole 13 }, totalLength := total } : DecodedRecord) : Except ErrorState DecodedRecord) = Except.ok d)
    (heqTy : LogRecordType.ofByte whole[4]! = some .Commit)
    (hbody0 : body.size = 0)
    (hcrc : crc32c (whole.extract 0 (whole.size - 4)) =
      loadU32 whole (whole.size - 4))
    (hwhole : whole = bs.extract 0 total)
    (hwholesize : whole.size = total)
    (hbody_size : body.size = total - 25)
    (h25 : 25 ≤ total)
    (hload_bs : loadU32 whole 0 = loadU32 bs 0)
    (htotal : total = (loadU32 bs 0).toNat)
    (h32 : UInt32.size = 4294967296) :
    encodeLogRecord d.record = bs.extract 0 d.totalLength := by
  have htotal25 : total = 25 := by omega
  have hsize25 : whole.size = 25 := by omega
  have hload25 : loadU32 whole 0 = (25 : Nat).toUInt32 := by
    rw [hload_bs]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat_of_lt' (by omega :
      (25 : Nat) < UInt32.size)]
    omega
  injection h with h'
  cases h'
  rw [← hwhole]
  show encodeLogRecord
      { type := .Commit, txId := loadU64 whole 5,
        prevLsn := loadU64 whole 13, key := ByteArray.empty,
        before := none, after := none, checkpointLsn := 0 } = whole
  let A : Array UInt8 := pushU64 (pushU64
    ((pushU32 #[] 0).push (LogRecordType.toByte .Commit))
    (loadU64 whole 5)) (loadU64 whole 13)
  show storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
      storeU32 ⟨Array.replicate 4 0⟩ 0
        (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32)) = whole
  exact encoding_of_decode_commit_abort rfl hsize25 hload25 hcrc heqTy

/-- Abort branch of the decode converse, factored out of
`encodeLogRecord_of_decode` like the Checkpoint branch. -/
theorem encodeLogRecord_of_decode_abort {bs : ByteArray}
    {d : DecodedRecord} {whole body : ByteArray} {total : Nat}
    (h : (Except.ok ({ record := { type := .Abort, txId := loadU64 whole 5, prevLsn := loadU64 whole 13 }, totalLength := total } : DecodedRecord) : Except ErrorState DecodedRecord) = Except.ok d)
    (heqTy : LogRecordType.ofByte whole[4]! = some .Abort)
    (hbody0 : body.size = 0)
    (hcrc : crc32c (whole.extract 0 (whole.size - 4)) =
      loadU32 whole (whole.size - 4))
    (hwhole : whole = bs.extract 0 total)
    (hwholesize : whole.size = total)
    (hbody_size : body.size = total - 25)
    (h25 : 25 ≤ total)
    (hload_bs : loadU32 whole 0 = loadU32 bs 0)
    (htotal : total = (loadU32 bs 0).toNat)
    (h32 : UInt32.size = 4294967296) :
    encodeLogRecord d.record = bs.extract 0 d.totalLength := by
  have htotal25 : total = 25 := by omega
  have hsize25 : whole.size = 25 := by omega
  have hload25 : loadU32 whole 0 = (25 : Nat).toUInt32 := by
    rw [hload_bs]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat_of_lt' (by omega :
      (25 : Nat) < UInt32.size)]
    omega
  injection h with h'
  cases h'
  rw [← hwhole]
  show encodeLogRecord
      { type := .Abort, txId := loadU64 whole 5,
        prevLsn := loadU64 whole 13, key := ByteArray.empty,
        before := none, after := none, checkpointLsn := 0 } = whole
  let A : Array UInt8 := pushU64 (pushU64
    ((pushU32 #[] 0).push (LogRecordType.toByte .Abort))
    (loadU64 whole 5)) (loadU64 whole 13)
  show storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
      storeU32 ⟨Array.replicate 4 0⟩ 0
        (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32)) = whole
  exact encoding_of_decode_commit_abort rfl hsize25 hload25 hcrc heqTy

/-- The decode converse: if `decodeLogRecord bs = .ok d`, then
re-encoding `d.record` reproduces exactly the consumed prefix
`bs.extract 0 d.totalLength`. The proof extracts the facts decode
established (bounds, CRC, type, and the exact parse of the body)
by splitting on decode's control flow, and discharges each record
type through the corresponding `encodeLogRecord_of_decode_*`
branch lemma. -/
theorem encodeLogRecord_of_decode {bs : ByteArray} {d : DecodedRecord}
    (h : decodeLogRecord bs = .ok d) :
    encodeLogRecord d.record = bs.extract 0 d.totalLength := by
  let total : Nat := (loadU32 bs 0).toNat
  let whole : ByteArray := bs.extract 0 total
  let body : ByteArray := whole.extract logRecordHeaderSize (total - 4)
  have htotal : total = (loadU32 bs 0).toNat := rfl
  simp only [decodeLogRecord] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hsz hbd
  have hf : (decide (total < logRecordMinSize) ||
      decide (total > bs.size)) = false :=
    Bool.eq_false_iff.mpr hbd
  obtain ⟨hf1, hf2⟩ := Bool.or_eq_false_iff.mp hf
  have hb1 : logRecordMinSize ≤ total := by
    have h1 := decide_eq_false_iff_not.mp hf1
    omega
  have hb2 : total ≤ bs.size := by
    have h2 := decide_eq_false_iff_not.mp hf2
    omega
  have hmin25 : logRecordMinSize = 25 := rfl
  have h25 : 25 ≤ total := by omega
  have hT32 : total < 4294967296 := by
    rw [htotal]
    exact UInt32.toNat_lt _
  have h32 : UInt32.size = 4294967296 := rfl
  split at h
  · cases h
  rename_i hcrc
  have hcrc_eq : crc32c (whole.extract 0 (total - 4)) =
      loadU32 whole (total - 4) :=
    bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hcrc)
  have hwholesize : whole.size = total := by
    show (bs.extract 0 total).size = total
    rw [ByteArray.size_extract, Nat.min_eq_left hb2, Nat.sub_zero]
  have hbody_size : body.size = total - 25 := by
    show (whole.extract logRecordHeaderSize (total - 4)).size =
      total - 25
    rw [ByteArray.size_extract, hwholesize]
    have h21 : logRecordHeaderSize = 21 := rfl
    omega
  have hload_bs : loadU32 whole 0 = loadU32 bs 0 := by
    apply loadU32_congr_all
    intro i hi
    have e := getElem!_extract_add bs 0 total i (by
      rw [ByteArray.size_extract, Nat.min_eq_left hb2, Nat.sub_zero]
      omega)
    simpa only [Nat.zero_add] using e
  have hcrc' : crc32c (whole.extract 0 (whole.size - 4)) =
      loadU32 whole (whole.size - 4) := by
    rw [hwholesize]
    exact hcrc_eq
  have hbody_eq : body = whole.extract 21 (whole.size - 4) := by
    show whole.extract logRecordHeaderSize (total - 4) =
      whole.extract 21 (whole.size - 4)
    have h21 : logRecordHeaderSize = 21 := rfl
    rw [hwholesize, h21]
  split at h
  · cases h
  split at h
  · -- Checkpoint
    split at h
    · split at h
      · rename_i _x1 _ty heqTy _x2 v pos heqR hpos
        exact encodeLogRecord_of_decode_checkpoint h heqTy heqR
          (beq_iff_eq.mp hpos) hcrc' hbody_eq rfl hwholesize
          hbody_size hload_bs htotal h32
      · cases h
    · cases h
  · -- Update
    split at h
    · split at h
      · rename_i _x _ty heqTy _parsed rec pos heqpar hpos
        exact encodeLogRecord_of_decode_update h heqTy heqpar
          (beq_iff_eq.mp hpos) hcrc' hbody_eq rfl hwholesize
          hbody_size hload_bs htotal hT32 h32
      · cases h
    · cases h
  · -- Commit
    split at h
    · rename_i _x1 _ty heqTy hcond
      exact encodeLogRecord_of_decode_commit h heqTy
        (beq_iff_eq.mp hcond) hcrc' rfl hwholesize
        hbody_size h25 hload_bs htotal h32
    · cases h
  · -- Abort
    split at h
    · rename_i _x1 _ty heqTy hcond
      exact encodeLogRecord_of_decode_abort h heqTy
        (beq_iff_eq.mp hcond) hcrc' rfl hwholesize
        hbody_size h25 hload_bs htotal h32
    · cases h

end JomoDB.Proofs

/-
Stage 5 — the decode-prefix facts (TODO-PROOF.md, Stage 5).

This module proves the pure facts about `decodeValidPrefix`
(the model's analysis pass over durable WAL bytes) that the
recovery argument consumes:

* a successful decode consumes at least `logRecordMinSize`
  bytes and at most the input, and its result depends only on
  the consumed prefix (append stability);
* the fuel in `decodePrefixFuel` is irrelevant once it exceeds
  the input size;
* every encoded record is at least `logRecordMinSize` bytes;
* `walBytesOf` distributes over append and cons;
* decoding the WAL bytes of a list of canonical, well-formed
  records returns the list exactly
  (`decodeValidPrefix_walBytesOf_eq`);
* the restricted prefix theorem (`decodeValidPrefix_walBytesOf_prefix`,
  item 9): for canonical records whose u16 length fields do not
  truncate (`SmallSizes`), the decoded prefix is an initial
  segment of the list whose records are all well-formed — the
  first non-well-formed record is an Update record with a bad
  key length, which decode rejects; see that section's header
  for why the size restriction is needed;
* the specification of `decodeValidPrefix` as a split of the
  input bytes at `walByteLength (decodeValidPrefix bs)`
  (`decodePrefixFuel_spec`).

No axioms beyond the standard ones are used.
-/
import Proofs.Model
import Proofs.LogRecordCodec
import Proofs.LsnWal

namespace JomoDB.Proofs.DecodePrefix

open JomoDB
open JomoDB.Proofs
open JomoDB.Proofs.Model

theorem decodeLogRecord_error_of_size_lt {bs : ByteArray}
    (h : bs.size < logRecordMinSize) :
    decodeLogRecord bs = .error (ErrorState.of .Corrupt) := by
  unfold decodeLogRecord
  rw [ite_eq_left h]

theorem decodeValidPrefix_empty : decodeValidPrefix ByteArray.empty = [] := by
  unfold decodeValidPrefix decodePrefixFuel
  rw [decodeLogRecord_error_of_size_lt (by decide)]

theorem decodeLogRecord_ok_total {bs : ByteArray} {d : DecodedRecord}
    (h : decodeLogRecord bs = .ok d) :
    d.totalLength = (loadU32 bs 0).toNat := by
  simp only [decodeLogRecord] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · split at h
    · split at h
      · injection h with h'; rw [← h']
      · cases h
    · cases h
  · split at h
    · split at h
      · injection h with h'; rw [← h']
      · cases h
    · cases h
  · split at h
    · injection h with h'; rw [← h']
    · cases h
  · split at h
    · injection h with h'; rw [← h']
    · cases h

theorem decodeLogRecord_ok_total_bounds {bs : ByteArray} {d : DecodedRecord}
    (h : decodeLogRecord bs = .ok d) :
    logRecordMinSize ≤ (loadU32 bs 0).toNat ∧ (loadU32 bs 0).toNat ≤ bs.size := by
  simp only [decodeLogRecord] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hsz hbd
  have hf : (decide ((loadU32 bs 0).toNat < logRecordMinSize) ||
      decide ((loadU32 bs 0).toNat > bs.size)) = false :=
    Bool.eq_false_iff.mpr hbd
  obtain ⟨hf1, hf2⟩ := Bool.or_eq_false_iff.mp hf
  constructor
  · have h1 := decide_eq_false_iff_not.mp hf1; omega
  · have h2 := decide_eq_false_iff_not.mp hf2; omega

theorem decodeLogRecord_ok_bounds {bs : ByteArray} {d : DecodedRecord}
    (h : decodeLogRecord bs = .ok d) :
    logRecordMinSize ≤ d.totalLength ∧ d.totalLength ≤ bs.size := by
  have ht := decodeLogRecord_ok_total h
  have hb := decodeLogRecord_ok_total_bounds h
  rw [ht]; exact hb

-- extract of append at boundary
theorem extract_append_eq (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  apply byteArray_ext_getElem!
  · rw [ByteArray.size_extract, ByteArray.size_append]
    omega
  · intro i hi
    rw [ByteArray.size_extract, ByteArray.size_append] at hi
    have hi2 : i < b.size := by omega
    rw [getElem!_extract_add _ _ _ _ (by
      rw [ByteArray.size_extract, ByteArray.size_append]; omega),
      getElem!_append_right _ _ _ (by omega) (by omega),
      show a.size + i - a.size = i by omega]

theorem extract_zero_append_of_eq (bs rest : ByteArray) (t : Nat) (ht : t ≤ bs.size) :
    (bs ++ rest).extract 0 t = bs.extract 0 t := by
  apply byteArray_ext_getElem!
  · rw [ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_append]
    omega
  · intro i hi
    have hsz : ((bs ++ rest).extract 0 t).size = min t (bs.size + rest.size) := by
      rw [ByteArray.size_extract, ByteArray.size_append, Nat.sub_zero]
    have hit : i < t :=
      Nat.lt_of_lt_of_le (hsz ▸ hi) (Nat.min_le_left _ _)
    have hi1 : i < bs.size := Nat.lt_of_lt_of_le hit ht
    have hi2 : i < (bs.extract 0 t).size := by
      rw [ByteArray.size_extract, Nat.sub_zero]
      exact Nat.lt_min.mpr ⟨hit, hi1⟩
    rw [getElem!_extract_add _ _ _ _ hi, getElem!_extract_add _ _ _ _ hi2,
      show 0 + i = i by omega, getElem!_append_left _ _ _ hi1]

theorem decodeLogRecord_append_eq_of_bounds {bs : ByteArray}
    (hb1 : logRecordMinSize ≤ (loadU32 bs 0).toNat)
    (hb2 : (loadU32 bs 0).toNat ≤ bs.size) (rest : ByteArray) :
    decodeLogRecord (bs ++ rest) = decodeLogRecord bs := by
  have hwhole : (bs ++ rest).extract 0 (loadU32 bs 0).toNat =
      bs.extract 0 (loadU32 bs 0).toNat :=
    extract_zero_append_of_eq bs rest _ hb2
  have hmin25 : logRecordMinSize = 25 := rfl
  have hdec : decodeLogRecord (bs ++ rest) = decodeLogRecord bs := by
    simp only [decodeLogRecord]
    rw [ByteArray.size_append, loadU32_append_left bs rest 0 (by omega), hwhole]
    rw [ite_eq_right (by omega : ¬ (bs.size + rest.size < logRecordMinSize)),
        ite_eq_right (by omega : ¬ (bs.size < logRecordMinSize))]
    rw [ite_eq_right (show ¬ ((decide ((loadU32 bs 0).toNat < logRecordMinSize) ||
            decide ((loadU32 bs 0).toNat > bs.size + rest.size)) = true) by
          have e1 : decide ((loadU32 bs 0).toNat < logRecordMinSize) = false := by
            rw [decide_eq_false_iff_not]; omega
          have e2 : decide ((loadU32 bs 0).toNat > bs.size + rest.size) = false := by
            rw [decide_eq_false_iff_not]; omega
          rw [e1, e2]; decide),
        ite_eq_right (show ¬ ((decide ((loadU32 bs 0).toNat < logRecordMinSize) ||
            decide ((loadU32 bs 0).toNat > bs.size)) = true) by
          have e1 : decide ((loadU32 bs 0).toNat < logRecordMinSize) = false := by
            rw [decide_eq_false_iff_not]; omega
          have e2 : decide ((loadU32 bs 0).toNat > bs.size) = false := by
            rw [decide_eq_false_iff_not]; omega
          rw [e1, e2]; decide)]
  exact hdec

theorem decodeLogRecord_append_of_ok {bs : ByteArray} {d : DecodedRecord}
    (h : decodeLogRecord bs = .ok d) (ht : d.totalLength = bs.size)
    (rest : ByteArray) :
    decodeLogRecord (bs ++ rest) = .ok d := by
  have hb := decodeLogRecord_ok_bounds h
  have htotal := decodeLogRecord_ok_total h
  have hdec := decodeLogRecord_append_eq_of_bounds
    (bs := bs) (by rw [← htotal]; omega) (by rw [← htotal]; omega) rest
  rw [hdec, h]


-- ------------------------------------------------------------------
-- Section: encode size lower bound (item 4)
-- ------------------------------------------------------------------

theorem size_pushImage_ge (a : Array UInt8) (img : Option ByteArray) :
    a.size + 1 ≤ (pushImage a img).size := by
  cases img with
  | none => rw [size_pushImage_none]; exact Nat.le_refl _
  | some v => rw [size_pushImage_some]; omega

theorem encodeLogRecord_size_ge (r : LogRecord) :
    logRecordMinSize ≤ (encodeLogRecord r).size := by
  have hmin : logRecordMinSize = 25 := rfl
  cases r with
  | mk ty tx prev key bef aft ck =>
    cases ty with
    | Commit =>
      let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Commit)
      let H : Array UInt8 := pushU64 (pushU64 B tx) prev
      let A : Array UInt8 := H
      have hBsize : B.size = 5 := by
        have e : ((pushU32 #[] 0).push (LogRecordType.toByte .Commit)).size = 5 := by
          simp [size_pushU32, Array.size_push]
        exact e
      have hAsize : A.size = 21 := by
        show H.size = 21; rw [size_pushU64, size_pushU64, hBsize]
      have hEnc : encodeLogRecord { type := .Commit, txId := tx, prevLsn := prev, key := key, before := bef, after := aft, checkpointLsn := ck } =
          storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
            storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32)) := rfl
      have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
      have hrep : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
      rw [hEnc, ByteArray.size_append, size_storeU32, size_storeU32]
      show logRecordMinSize ≤ (⟨A⟩ : ByteArray).size + (⟨Array.replicate 4 0⟩ : ByteArray).size
      omega
    | Abort =>
      let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Abort)
      let H : Array UInt8 := pushU64 (pushU64 B tx) prev
      let A : Array UInt8 := H
      have hBsize : B.size = 5 := by
        have e : ((pushU32 #[] 0).push (LogRecordType.toByte .Abort)).size = 5 := by
          simp [size_pushU32, Array.size_push]
        exact e
      have hAsize : A.size = 21 := by
        show H.size = 21; rw [size_pushU64, size_pushU64, hBsize]
      have hEnc : encodeLogRecord { type := .Abort, txId := tx, prevLsn := prev, key := key, before := bef, after := aft, checkpointLsn := ck } =
          storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
            storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32)) := rfl
      have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
      have hrep : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
      rw [hEnc, ByteArray.size_append, size_storeU32, size_storeU32]
      show logRecordMinSize ≤ (⟨A⟩ : ByteArray).size + (⟨Array.replicate 4 0⟩ : ByteArray).size
      omega
    | Checkpoint =>
      let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Checkpoint)
      let H : Array UInt8 := pushU64 (pushU64 B tx) prev
      let A : Array UInt8 := pushU64 H ck
      have hBsize : B.size = 5 := by
        have e : ((pushU32 #[] 0).push (LogRecordType.toByte .Checkpoint)).size = 5 := by
          simp [size_pushU32, Array.size_push]
        exact e
      have hHsize : H.size = 21 := by rw [size_pushU64, size_pushU64, hBsize]
      have hAsize : A.size = 29 := by
        show (pushU64 H ck).size = 29; rw [size_pushU64, hHsize]
      have hEnc : encodeLogRecord { type := .Checkpoint, txId := tx, prevLsn := prev, key := key, before := bef, after := aft, checkpointLsn := ck } =
          storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
            storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32)) := rfl
      have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
      have hrep : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
      rw [hEnc, ByteArray.size_append, size_storeU32, size_storeU32]
      show logRecordMinSize ≤ (⟨A⟩ : ByteArray).size + (⟨Array.replicate 4 0⟩ : ByteArray).size
      omega
    | Update =>
      let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Update)
      let H : Array UInt8 := pushU64 (pushU64 B tx) prev
      let X : Array UInt8 := pushU16 H key.size.toUInt16
      let Ab : Array UInt8 := pushBytes X key
      let AbB : Array UInt8 := pushImage Ab bef
      let A : Array UInt8 := pushImage AbB aft
      have hBsize : B.size = 5 := by
        have e : ((pushU32 #[] 0).push (LogRecordType.toByte .Update)).size = 5 := by
          simp [size_pushU32, Array.size_push]
        exact e
      have hHsize : H.size = 21 := by rw [size_pushU64, size_pushU64, hBsize]
      have hXsize : X.size = 23 := by
        show (pushU16 H key.size.toUInt16).size = 23; rw [size_pushU16, hHsize]
      have hAbsize : Ab.size = 23 + key.size := by
        show (pushBytes X key).size = 23 + key.size; rw [size_pushBytes, hXsize]
      have g1 : Ab.size + 1 ≤ AbB.size := by
        show Ab.size + 1 ≤ (pushImage Ab bef).size; exact size_pushImage_ge _ _
      have g2 : AbB.size + 1 ≤ A.size := by
        show AbB.size + 1 ≤ (pushImage AbB aft).size; exact size_pushImage_ge _ _
      have hEnc : encodeLogRecord { type := .Update, txId := tx, prevLsn := prev, key := key, before := bef, after := aft, checkpointLsn := ck } =
          storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
            storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32)) := rfl
      have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
      have hrep : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
      rw [hEnc, ByteArray.size_append, size_storeU32, size_storeU32]
      show logRecordMinSize ≤ (⟨A⟩ : ByteArray).size + (⟨Array.replicate 4 0⟩ : ByteArray).size
      omega

-- ------------------------------------------------------------------
-- Section: fuel irrelevance (item 5)
-- ------------------------------------------------------------------

theorem decodePrefixFuel_irrel : ∀ {n m : Nat} {bs : ByteArray},
    bs.size < n → bs.size < m → decodePrefixFuel n bs = decodePrefixFuel m bs := by
  intro n
  induction n with
  | zero =>
    intro m bs h1 h2
    exact absurd h1 (Nat.not_lt_zero _)
  | succ n ih =>
    intro m bs h1 h2
    cases m with
    | zero => exact absurd h2 (Nat.not_lt_zero _)
    | succ m =>
      have hmin25 : logRecordMinSize = 25 := rfl
      show (match decodeLogRecord bs with
        | .error _ => []
        | .ok d => d.record :: decodePrefixFuel n (bs.extract d.totalLength bs.size)) =
        (match decodeLogRecord bs with
        | .error _ => []
        | .ok d => d.record :: decodePrefixFuel m (bs.extract d.totalLength bs.size))
      cases hd : decodeLogRecord bs with
      | error e => rfl
      | ok d =>
        have hb := decodeLogRecord_ok_bounds hd
        have hsz : (bs.extract d.totalLength bs.size).size < bs.size := by
          rw [ByteArray.size_extract]; omega
        exact congrArg (fun tail => d.record :: tail)
          (ih (bs := bs.extract d.totalLength bs.size) (by omega) (by omega))

theorem decodeValidPrefix_eq_fuel {bs : ByteArray} {n : Nat} (h : bs.size < n) :
    decodeValidPrefix bs = decodePrefixFuel n bs := by
  unfold decodeValidPrefix
  exact decodePrefixFuel_irrel (by omega) h

-- ------------------------------------------------------------------
-- Section: one-step unfolding of decodeValidPrefix
-- ------------------------------------------------------------------

theorem decodeValidPrefix_step_ok {bs : ByteArray} {d : DecodedRecord}
    (h : decodeLogRecord bs = .ok d) :
    decodeValidPrefix bs =
      d.record :: decodePrefixFuel bs.size (bs.extract d.totalLength bs.size) := by
  unfold decodeValidPrefix
  show (match decodeLogRecord bs with
    | .error _ => []
    | .ok d => d.record :: decodePrefixFuel bs.size (bs.extract d.totalLength bs.size)) = _
  rw [h]

theorem decodeValidPrefix_step_error {bs : ByteArray} {e : ErrorState}
    (h : decodeLogRecord bs = .error e) :
    decodeValidPrefix bs = [] := by
  unfold decodeValidPrefix
  show (match decodeLogRecord bs with
    | .error _ => []
    | .ok d => d.record :: decodePrefixFuel bs.size (bs.extract d.totalLength bs.size)) = _
  rw [h]

/-- The tail of a successful first step is itself a `decodeValidPrefix`. -/
theorem decodePrefixFuel_tail_eq {bs : ByteArray} {d : DecodedRecord}
    (h : decodeLogRecord bs = .ok d) :
    decodePrefixFuel bs.size (bs.extract d.totalLength bs.size) =
      decodeValidPrefix (bs.extract d.totalLength bs.size) := by
  have hb := decodeLogRecord_ok_bounds h
  have hmin25 : logRecordMinSize = 25 := rfl
  have hsz : (bs.extract d.totalLength bs.size).size < bs.size := by
    rw [ByteArray.size_extract]; omega
  unfold decodeValidPrefix
  exact decodePrefixFuel_irrel hsz (by omega)

-- ------------------------------------------------------------------
-- Section: decode step on an encoded record plus rest (item 7)
-- ------------------------------------------------------------------

theorem decodePrefix_step {r : LogRecord} (hc : Canonical r) (hwf : WellFormed r)
    (rest : ByteArray) :
    decodeLogRecord (encodeLogRecord r ++ rest) =
      .ok { record := r, totalLength := (encodeLogRecord r).size } :=
  decodeLogRecord_append_of_ok (decode_encode_of_canonical r hwf hc) rfl rest

-- ------------------------------------------------------------------
-- Section: walBytesOf append / cons (item 8)
-- ------------------------------------------------------------------

theorem foldl_wal_acc (l : List LogRecord) (acc : ByteArray) :
    l.foldl (fun bs r => bs ++ encodeLogRecord r) acc = acc ++ walBytesOf l := by
  induction l generalizing acc with
  | nil =>
    show acc = acc ++ walBytesOf []
    rw [show walBytesOf [] = ByteArray.empty from rfl, ByteArray.append_empty]
  | cons a l ih =>
    show l.foldl (fun bs r => bs ++ encodeLogRecord r) (acc ++ encodeLogRecord a) =
      acc ++ walBytesOf (a :: l)
    rw [ih]
    have h2 : walBytesOf (a :: l) = encodeLogRecord a ++ walBytesOf l := by
      show l.foldl (fun bs r => bs ++ encodeLogRecord r)
          (ByteArray.empty ++ encodeLogRecord a) = _
      rw [ByteArray.empty_append]
      exact ih (acc := encodeLogRecord a)
    rw [h2, ByteArray.append_assoc]

theorem walBytesOf_cons (r : LogRecord) (rs : List LogRecord) :
    walBytesOf (r :: rs) = encodeLogRecord r ++ walBytesOf rs := by
  show rs.foldl (fun bs r => bs ++ encodeLogRecord r)
      (ByteArray.empty ++ encodeLogRecord r) = _
  rw [ByteArray.empty_append]
  exact foldl_wal_acc rs (encodeLogRecord r)

theorem walBytesOf_append (l₁ l₂ : List LogRecord) :
    walBytesOf (l₁ ++ l₂) = walBytesOf l₁ ++ walBytesOf l₂ := by
  show (l₁ ++ l₂).foldl (fun bs r => bs ++ encodeLogRecord r) ByteArray.empty = _
  rw [List.foldl_append]
  show l₂.foldl (fun bs r => bs ++ encodeLogRecord r) (walBytesOf l₁) = _
  exact foldl_wal_acc l₂ (walBytesOf l₁)

theorem walByteLength_cons (r : LogRecord) (rs : List LogRecord) :
    walByteLength (r :: rs) = (encodeLogRecord r).size + walByteLength rs := by
  show ((r :: rs).map (fun r => (encodeLogRecord r).size)).sum =
    (encodeLogRecord r).size + (rs.map (fun r => (encodeLogRecord r).size)).sum
  rw [List.map_cons, List.sum_cons]

-- ------------------------------------------------------------------
-- Section: main theorem, full form (item 10)
-- ------------------------------------------------------------------

theorem decodeValidPrefix_walBytesOf_eq (l : List LogRecord)
    (h : ∀ r ∈ l, Canonical r ∧ WellFormed r) :
    decodeValidPrefix (walBytesOf l) = l := by
  induction l with
  | nil =>
    show decodeValidPrefix (walBytesOf []) = []
    rw [show walBytesOf [] = ByteArray.empty from rfl]
    exact decodeValidPrefix_empty
  | cons r rs ih =>
    have hr : Canonical r ∧ WellFormed r := h r (by simp)
    have hrs : ∀ r' ∈ rs, Canonical r' ∧ WellFormed r' :=
      fun r' hr' => h r' (List.mem_cons_of_mem r hr')
    have ih' := ih hrs
    rw [walBytesOf_cons]
    have hstep := decodePrefix_step hr.1 hr.2 (walBytesOf rs)
    rw [decodeValidPrefix_step_ok hstep, decodePrefixFuel_tail_eq hstep]
    have henc : ({ record := r, totalLength := (encodeLogRecord r).size } :
        DecodedRecord).totalLength = (encodeLogRecord r).size := rfl
    rw [henc, ByteArray.size_append, extract_append_eq]
    exact congrArg (fun tail => r :: tail) ih'



-- ------------------------------------------------------------------
-- Section: extract composition lemmas
-- ------------------------------------------------------------------

theorem extract_append_extract_self (bs : ByteArray) (t : Nat) (ht : t ≤ bs.size) :
    bs.extract 0 t ++ bs.extract t bs.size = bs := by
  apply byteArray_ext_getElem!
  · rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract]
    omega
  · intro i hi
    have hsz1 : (bs.extract 0 t).size = t := by
      rw [ByteArray.size_extract]; omega
    have hsz2 : (bs.extract t bs.size).size = bs.size - t := by
      rw [ByteArray.size_extract]; omega
    have hibs : i < bs.size := by
      have hsz : (bs.extract 0 t ++ bs.extract t bs.size).size = bs.size := by
        rw [ByteArray.size_append, hsz1, hsz2]; omega
      omega
    by_cases hit : i < t
    · rw [getElem!_append_left _ _ _ (by rw [hsz1]; exact hit),
        getElem!_extract_add _ _ _ _ (by rw [hsz1]; exact hit),
        show 0 + i = i by omega]
    · have hge : (bs.extract 0 t).size ≤ i := by rw [hsz1]; omega
      have hlt2 : i - (bs.extract 0 t).size < (bs.extract t bs.size).size := by
        rw [hsz1, hsz2]; omega
      rw [getElem!_append_right _ _ _ hge hlt2,
        getElem!_extract_add _ _ _ _ hlt2, hsz1,
        show t + (i - t) = i by omega]

theorem extract_extract_add (bs : ByteArray) (s k : Nat) (h : s + k ≤ bs.size) :
    (bs.extract s bs.size).extract k (bs.size - s) = bs.extract (s + k) bs.size := by
  apply byteArray_ext_getElem!
  · rw [ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_extract]
    omega
  · intro i hi
    have hsz1 : (bs.extract s bs.size).size = bs.size - s := by
      rw [ByteArray.size_extract]; omega
    have hi1 : i < ((bs.extract s bs.size).extract k (bs.size - s)).size := hi
    have hi2 : k + i < (bs.extract s bs.size).size := by
      rw [ByteArray.size_extract] at hi1
      omega
    have hi3 : i < (bs.extract (s + k) bs.size).size := by
      rw [ByteArray.size_extract]; omega
    rw [getElem!_extract_add _ _ _ _ hi1, getElem!_extract_add _ _ _ _ hi2,
      getElem!_extract_add _ _ _ _ hi3, show s + (k + i) = s + k + i by omega]

-- ------------------------------------------------------------------
-- Section: decodeValidPrefix specification (item 11)
-- ------------------------------------------------------------------

theorem decodePrefixFuel_spec : ∀ (n : Nat) (bs : ByteArray), bs.size < n →
    bs = walBytesOf (decodeValidPrefix bs) ++
        (bs.extract (walByteLength (decodeValidPrefix bs)) bs.size) ∧
    (walBytesOf (decodeValidPrefix bs)).size =
      walByteLength (decodeValidPrefix bs) := by
  intro n
  induction n with
  | zero =>
    intro bs h
    exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro bs hlt
    cases hd : decodeLogRecord bs with
    | error e =>
      rw [decodeValidPrefix_step_error hd]
      constructor
      · show bs = walBytesOf [] ++ bs.extract (walByteLength []) bs.size
        rw [show walBytesOf [] = ByteArray.empty from rfl, ByteArray.empty_append,
          show walByteLength [] = 0 from rfl, ByteArray.extract_zero_size]
      · show (walBytesOf []).size = walByteLength []
        rfl
    | ok d =>
      have hb := decodeLogRecord_ok_bounds hd
      have hmin25 : logRecordMinSize = 25 := rfl
      have hsz : (bs.extract d.totalLength bs.size).size < bs.size := by
        rw [ByteArray.size_extract]; omega
      have ih' := ih (bs.extract d.totalLength bs.size) (by omega)
      have henc : encodeLogRecord d.record = bs.extract 0 d.totalLength :=
        encodeLogRecord_of_decode hd
      have hencsize : (encodeLogRecord d.record).size = d.totalLength := by
        rw [henc, ByteArray.size_extract]; omega
      rw [decodeValidPrefix_step_ok hd, decodePrefixFuel_tail_eq hd,
        walBytesOf_cons, walByteLength_cons, hencsize]
      constructor
      · rw [ByteArray.append_assoc, henc]
        have hWL : walByteLength (decodeValidPrefix (bs.extract d.totalLength bs.size)) ≤
            (bs.extract d.totalLength bs.size).size := by
          have h1 : (bs.extract d.totalLength bs.size).size =
              (walBytesOf (decodeValidPrefix (bs.extract d.totalLength bs.size)) ++
                (bs.extract d.totalLength bs.size).extract
                  (walByteLength (decodeValidPrefix (bs.extract d.totalLength bs.size)))
                  (bs.extract d.totalLength bs.size).size).size :=
            congrArg ByteArray.size ih'.1
          rw [ByteArray.size_append] at h1
          omega
        have hExtract : bs.extract (d.totalLength +
              walByteLength (decodeValidPrefix (bs.extract d.totalLength bs.size))) bs.size =
            (bs.extract d.totalLength bs.size).extract
              (walByteLength (decodeValidPrefix (bs.extract d.totalLength bs.size)))
              (bs.extract d.totalLength bs.size).size := by
          have htailsize : (bs.extract d.totalLength bs.size).size =
              bs.size - d.totalLength := by
            rw [ByteArray.size_extract]; omega
          rw [htailsize]
          exact (extract_extract_add bs d.totalLength
            (walByteLength (decodeValidPrefix (bs.extract d.totalLength bs.size)))
            (by omega)).symm
        rw [hExtract, ← ih'.1]
        exact (extract_append_extract_self bs d.totalLength hb.2).symm
      · rw [ByteArray.size_append, hencsize, ih'.2]



-- ------------------------------------------------------------------
-- Section: the restricted prefix theorem (item 9)
--
-- The unrestricted statement of item 9 (for every canonical list,
-- the decoded prefix is an initial segment whose records are all
-- well-formed) requires: if the FIRST record `r` of the list is
-- canonical but not well-formed, decoding stops at `r`. For a
-- non-Update record well-formedness is vacuous, so `r` is an
-- Update record, and (given the length fields do not truncate)
-- non-well-formedness is exactly a bad key length, which decode
-- rejects at its `klen` check. The no-truncation side condition
-- is `SmallSizes` below: key and image sizes below 65536, so the
-- u16 length fields are exact. Without it the claim is not
-- provable by this route: a key of size ≥ 65536 has its length
-- field truncated modulo 65536, and the encoded bytes need not
-- decode back to a rejection at the first record.
-- ------------------------------------------------------------------

/-- No u16 length field of `r` truncates: key and (present) image
sizes are all below 65536. -/
def SmallSizes (r : LogRecord) : Prop :=
  r.key.size < 65536 ∧
    (∀ b, r.before = some b → b.size < 65536) ∧
    (∀ b, r.after = some b → b.size < 65536)

theorem size_pushImage_le (a : Array UInt8) (img : Option ByteArray)
    (h : ∀ b, img = some b → b.size < 65536) :
    (pushImage a img).size ≤ a.size + 65538 := by
  cases img with
  | none => rw [size_pushImage_none]; omega
  | some v =>
    rw [size_pushImage_some]
    have hv : v.size < 65536 := h v rfl
    omega

/-- For an Update record with small sizes, the encoded size is
bounded well below 2^32 (so the u32 total-length field is exact). -/
theorem encodeLogRecord_size_le_of_small {r : LogRecord} (hty : r.type = .Update)
    (hsm : SmallSizes r) : (encodeLogRecord r).size ≤ 196638 := by
  cases r with
  | mk ty tx prev key bef aft ck =>
    cases ty with
    | Update =>
      let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Update)
      let H : Array UInt8 := pushU64 (pushU64 B tx) prev
      let X : Array UInt8 := pushU16 H key.size.toUInt16
      let Ab : Array UInt8 := pushBytes X key
      let AbB : Array UInt8 := pushImage Ab bef
      let A : Array UInt8 := pushImage AbB aft
      have hBsize : B.size = 5 := by
        have e : ((pushU32 #[] 0).push (LogRecordType.toByte .Update)).size = 5 := by
          simp [size_pushU32, Array.size_push]
        exact e
      have hHsize : H.size = 21 := by rw [size_pushU64, size_pushU64, hBsize]
      have hXsize : X.size = 23 := by
        show (pushU16 H key.size.toUInt16).size = 23; rw [size_pushU16, hHsize]
      have hAbsize : Ab.size = 23 + key.size := by
        show (pushBytes X key).size = 23 + key.size; rw [size_pushBytes, hXsize]
      have g1 : AbB.size ≤ Ab.size + 65538 := by
        show (pushImage Ab bef).size ≤ Ab.size + 65538
        exact size_pushImage_le _ _ hsm.2.1
      have g2 : A.size ≤ AbB.size + 65538 := by
        show (pushImage AbB aft).size ≤ AbB.size + 65538
        exact size_pushImage_le _ _ hsm.2.2
      have hEnc : encodeLogRecord { type := .Update, txId := tx, prevLsn := prev, key := key, before := bef, after := aft, checkpointLsn := ck } =
          storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
            storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32)) := rfl
      have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
      have hrep : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
      have hkeylt : key.size < 65536 := hsm.1
      rw [hEnc, ByteArray.size_append, size_storeU32, size_storeU32, hAsz, hrep]
      omega
    | Commit => cases hty
    | Abort => cases hty
    | Checkpoint => cases hty

/-- The total-length field of an encoded small Update record is
exactly its encoded size. -/
theorem loadU32_encode_of_small_update {r : LogRecord} (hty : r.type = .Update)
    (hsm : SmallSizes r) :
    (loadU32 (encodeLogRecord r) 0).toNat = (encodeLogRecord r).size := by
  have hle := encodeLogRecord_size_le_of_small hty hsm
  cases r with
  | mk ty tx prev key bef aft ck =>
    cases ty with
    | Update =>
      let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Update)
      let H : Array UInt8 := pushU64 (pushU64 B tx) prev
      let X : Array UInt8 := pushU16 H key.size.toUInt16
      let Ab : Array UInt8 := pushBytes X key
      let AbB : Array UInt8 := pushImage Ab bef
      let A : Array UInt8 := pushImage AbB aft
      have hBsize : B.size = 5 := by
        have e : ((pushU32 #[] 0).push (LogRecordType.toByte .Update)).size = 5 := by
          simp [size_pushU32, Array.size_push]
        exact e
      have hHsize : H.size = 21 := by rw [size_pushU64, size_pushU64, hBsize]
      have hXsize : X.size = 23 := by
        show (pushU16 H key.size.toUInt16).size = 23; rw [size_pushU16, hHsize]
      have hAbsize : Ab.size = 23 + key.size := by
        show (pushBytes X key).size = 23 + key.size; rw [size_pushBytes, hXsize]
      have g1 : Ab.size + 1 ≤ AbB.size := size_pushImage_ge _ _
      have g2 : AbB.size + 1 ≤ A.size := size_pushImage_ge _ _
      have g1le : AbB.size ≤ Ab.size + 65538 := size_pushImage_le _ _ hsm.2.1
      have g2le : A.size ≤ AbB.size + 65538 := size_pushImage_le _ _ hsm.2.2
      have hkeylt : key.size < 65536 := hsm.1
      have hEnc : encodeLogRecord { type := .Update, txId := tx, prevLsn := prev, key := key, before := bef, after := aft, checkpointLsn := ck } =
          storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
            storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32)) := rfl
      have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
      have hrep : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
      have hWsize : (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
            storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32))).size =
          A.size + 4 := by
        rw [ByteArray.size_append, size_storeU32, size_storeU32, hAsz, hrep]
      have hsbA' : (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32).size = A.size :=
        size_storeU32 _ _ _
      have h32 : UInt32.size = 4294967296 := rfl
      have hl : loadU32 (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 ++
            storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c (storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32))) 0 =
          (A.size + 4).toUInt32 := by
        rw [loadU32_append_left _ _ _ (by omega)]
        exact loadU32_storeU32 _ _ _ (by omega)
      rw [hEnc, hWsize, hl]
      exact UInt32.toNat_ofNat_of_lt' (by omega)
    | Commit => cases hty
    | Abort => cases hty
    | Checkpoint => cases hty

/-- An Update record that is small but not well-formed has a bad
key length: 0 or above `maxKeySize`. -/
theorem key_bad_of_not_wellFormed {r : LogRecord} (hty : r.type = .Update)
    (hsm : SmallSizes r) (hnwf : ¬ WellFormed r) :
    r.key.size = 0 ∨ r.key.size > maxKeySize := by
  by_cases h1 : 1 ≤ r.key.size
  · by_cases h2 : r.key.size ≤ maxKeySize
    · exfalso
      apply hnwf
      show WellFormed r
      unfold WellFormed
      rw [hty]
      exact ⟨h1, h2, hsm.2.1, hsm.2.2⟩
    · right; omega
  · left; omega

/-- Decoding the encoding of a small Update record with a bad key
length fails: decode's `klen` check rejects it. The proof follows
`decode_encode`'s Update route up to the `klen` check, which is
all that is needed. -/
theorem decode_encode_error_of_key_bad {r : LogRecord} (hty : r.type = .Update)
    (hsm : SmallSizes r)
    (hkey : r.key.size = 0 ∨ r.key.size > maxKeySize) :
    decodeLogRecord (encodeLogRecord r) = .error (ErrorState.of .Corrupt) := by
  have hle := encodeLogRecord_size_le_of_small hty hsm
  cases r with
  | mk ty tx prev key bef aft ck =>
    cases ty with
    | Update =>
      have hmk : maxKeySize = 1024 := rfl
      have hklen : key.size.toUInt16.toNat = key.size :=
        UInt16.toNat_ofNat_of_lt' hsm.1
      have hcond : (key.size.toUInt16 == 0 ||
          decide (key.size.toUInt16.toNat > maxKeySize)) = true := by
        rcases hkey with h0 | hgt
        · have e : key.size.toUInt16 = 0 := by rw [h0]; rfl
          have e1 : (key.size.toUInt16 == 0) = true := by rw [e]; decide
          rw [Bool.or_eq_true]; exact Or.inl e1
        · have e : decide (key.size.toUInt16.toNat > maxKeySize) = true := by
            rw [hklen]; exact decide_eq_true (by omega)
          rw [Bool.or_eq_true]; exact Or.inr e
      let B : Array UInt8 := (pushU32 #[] 0).push (LogRecordType.toByte .Update)
      let H : Array UInt8 := pushU64 (pushU64 B tx) prev
      let X : Array UInt8 := pushU16 H key.size.toUInt16
      let Ab : Array UInt8 := pushBytes X key
      let AbB : Array UInt8 := pushImage Ab bef
      let A : Array UInt8 := pushImage AbB aft
      have hBsize : B.size = 5 := by
        have e : ((pushU32 #[] 0).push (LogRecordType.toByte .Update)).size = 5 := by
          simp [size_pushU32, Array.size_push]
        exact e
      have h13 : (pushU64 B tx).size = 13 := by rw [size_pushU64, hBsize]
      have hHsize : H.size = 21 := by rw [size_pushU64, size_pushU64, hBsize]
      have hXsize : X.size = 23 := by
        show (pushU16 H key.size.toUInt16).size = 23; rw [size_pushU16, hHsize]
      have hAbsize : Ab.size = 23 + key.size := by
        show (pushBytes X key).size = 23 + key.size; rw [size_pushBytes, hXsize]
      have g1 : Ab.size + 1 ≤ AbB.size := size_pushImage_ge _ _
      have g2 : AbB.size + 1 ≤ A.size := size_pushImage_ge _ _
      have g1le : AbB.size ≤ Ab.size + 65538 := size_pushImage_le _ _ hsm.2.1
      have g2le : A.size ≤ AbB.size + 65538 := size_pushImage_le _ _ hsm.2.2
      have hkeylt : key.size < 65536 := hsm.1
      have hAbBsize : AbB.size ≥ 24 + key.size := by omega
      let sb : ByteArray := storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32
      have hsb : sb = storeU32 ⟨A⟩ 0 (A.size + 4).toUInt32 := rfl
      let cb : ByteArray := storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb)
      have hcb : cb = storeU32 ⟨Array.replicate 4 0⟩ 0 (crc32c sb) := rfl
      have hEnc : encodeLogRecord { type := .Update, txId := tx, prevLsn := prev, key := key, before := bef, after := aft, checkpointLsn := ck } = sb ++ cb := rfl
      have hAsz : (⟨A⟩ : ByteArray).size = A.size := rfl
      have hrep : (⟨Array.replicate 4 0⟩ : ByteArray).size = 4 := rfl
      have hsb_size : sb.size = (⟨A⟩ : ByteArray).size := by
        rw [hsb]; exact size_storeU32 _ _ _
      have hsbA : sb.size = A.size := hsb_size.trans hAsz
      have hcb_size : cb.size = (⟨Array.replicate 4 0⟩ : ByteArray).size := by
        rw [hcb]; exact size_storeU32 _ _ _
      have hWsize : (sb ++ cb).size = A.size + 4 := by
        rw [ByteArray.size_append, hsb_size, hcb_size, hAsz, hrep]
      have htotal : (loadU32 (sb ++ cb) 0).toNat = A.size + 4 := by
        have hl : loadU32 (sb ++ cb) 0 = (A.size + 4).toUInt32 := by
          rw [loadU32_append_left _ _ _ (by omega), hsb]
          exact loadU32_storeU32 _ _ _ (by omega)
        rw [hl]
        have h32 : UInt32.size = 4294967296 := rfl
        exact UInt32.toNat_ofNat_of_lt' (by omega)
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
        have h4 : (pushU32 #[] 0).size = 4 := by simp [size_pushU32]
        rw [getElem!_pos _ _ (by rw [Array.size_push, h4]; omega)]
        have hpe : ((pushU32 #[] 0).push (LogRecordType.toByte .Update))[(pushU32 #[] 0).size] = LogRecordType.toByte .Update :=
          Array.getElem_push_eq
        exact hpe
      have h4byte : (sb ++ cb)[4]! = LogRecordType.toByte .Update := by
        rw [getElem!_append_left _ _ _ (by omega), hsb,
          getElem!_storeU32_ne _ _ _ _ (by omega), mk_getElem!,
          getElem!_pushImage_lt _ _ _ (by omega),
          getElem!_pushImage_lt _ _ _ (by omega),
          getElem!_pushBytes_lt _ _ _ (by omega),
          getElem!_pushU16_lt _ _ _ (by omega),
          getElem!_pushU64_lt _ _ _ (by omega),
          getElem!_pushU64_lt _ _ _ (by omega)]
        exact hB4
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
            rw [hdb_byte i (by omega),
              getElem!_pushImage_lt _ _ _ (by omega),
              getElem!_pushImage_lt _ _ _ (by omega),
              getElem!_pushBytes_lt _ _ _ (by omega), mk_getElem!])
        rw [hc, ← hHsize]
        exact loadU16_pushU16 H key.size.toUInt16
      have hrU16 : readU16 ((sb ++ cb).extract 21 A.size) 0 =
          some (key.size.toUInt16, 0 + 2) := by
        unfold readU16
        rw [ite_eq_right (by omega), hload16]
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
      simp only [bind_option, Option.bind_some, hrU16, hcond]
      rfl
    | Commit => cases hty
    | Abort => cases hty
    | Checkpoint => cases hty

/-- Item 9, restricted form (see the section header): for a list
of canonical, small records, the decoded valid prefix of its WAL
bytes is an initial segment of the list, all of whose records
are well-formed. -/
theorem decodeValidPrefix_walBytesOf_prefix (l : List LogRecord)
    (hcan : ∀ r ∈ l, Canonical r) (hsm : ∀ r ∈ l, SmallSizes r) :
    ∃ n, decodeValidPrefix (walBytesOf l) = l.take n ∧
      ∀ r ∈ l.take n, WellFormed r := by
  induction l with
  | nil =>
    refine ⟨0, ?_, fun r hr => by simp at hr⟩
    show decodeValidPrefix (walBytesOf []) = [].take 0
    rw [show walBytesOf [] = ByteArray.empty from rfl]
    exact decodeValidPrefix_empty
  | cons r rs ih =>
    have hcanr : Canonical r := hcan r (by simp)
    have hsmr : SmallSizes r := hsm r (by simp)
    have ih' := ih (fun r' hr' => hcan r' (List.mem_cons_of_mem r hr'))
      (fun r' hr' => hsm r' (List.mem_cons_of_mem r hr'))
    by_cases hwf : WellFormed r
    · obtain ⟨n, hn, hwn⟩ := ih'
      refine ⟨n + 1, ?_, ?_⟩
      · rw [walBytesOf_cons]
        have hstep := decodePrefix_step hcanr hwf (walBytesOf rs)
        rw [decodeValidPrefix_step_ok hstep, decodePrefixFuel_tail_eq hstep,
          show ({ record := r, totalLength := (encodeLogRecord r).size } :
            DecodedRecord).totalLength = (encodeLogRecord r).size from rfl,
          ByteArray.size_append, extract_append_eq, hn]
        rfl
      · intro r' hr'
        have htake : (r :: rs).take (n + 1) = r :: rs.take n := rfl
        rw [htake] at hr'
        rcases List.mem_cons.mp hr' with h1 | h1
        · rw [h1]; exact hwf
        · exact hwn r' h1
    · refine ⟨0, ?_, fun r' hr' => by simp at hr'⟩
      show decodeValidPrefix (walBytesOf (r :: rs)) = (r :: rs).take 0
      rw [walBytesOf_cons]
      have hty : r.type = .Update := by
        by_cases h : r.type = .Update
        · exact h
        · exfalso
          apply hwf
          cases hty' : r.type with
          | Update => exact absurd hty' h
          | Commit => unfold WellFormed; rw [hty']; exact trivial
          | Abort => unfold WellFormed; rw [hty']; exact trivial
          | Checkpoint => unfold WellFormed; rw [hty']; exact trivial
      have hkey := key_bad_of_not_wellFormed hty hsmr hwf
      have herr := decode_encode_error_of_key_bad hty hsmr hkey
      have htotal_eq := loadU32_encode_of_small_update hty hsmr
      have hdec : decodeLogRecord (encodeLogRecord r ++ walBytesOf rs) =
          .error (ErrorState.of .Corrupt) := by
        have e := decodeLogRecord_append_eq_of_bounds (bs := encodeLogRecord r)
          (by rw [htotal_eq]; exact encodeLogRecord_size_ge r)
          (by omega) (walBytesOf rs)
        rw [e]; exact herr
      exact decodeValidPrefix_step_error hdec


end JomoDB.Proofs.DecodePrefix

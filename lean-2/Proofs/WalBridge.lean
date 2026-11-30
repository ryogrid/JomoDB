/-
The decode/encode bridge on model WALs (Stage 5, closing REMAINING GAP
(1) recorded in `Proofs/SegConsistent.lean`'s section 6 header, and the
round-22 entry of TODO-PROOF.md's Stage 2 "Per-key undo correctness on
the recovery segment" item).

WHAT THIS FILE PROVES, AND AT WHAT LEVEL.  Stage 5's recovery chain
(`RecoveryFacts` / `RedoUndo` / `SegConsistent`) is stated over
`decodeValidPrefix d.walBytes`, the decodable prefix of the durable WAL
BYTES.  The model's WAL is a `List LogRecord` and the model's byte
image of it is `walBytesOf`.  Nothing in the tree connected the two:
the gap statement names exactly the needed facts —

  (1) `decodeValidPrefix (walBytesOf recs) = recs` for model records,
      needing `normalize r = r` for every appended record plus the
      prefix/fold lifting,
  (2) matching `replayStart` to the execution's checkpoint WAL length,
  (3) no IO/mutex transfer.

This file closes (1) (and thereby the decode-side half of (2): see
`replayStart_decodeValidPrefix_walBytesOf`).  The bridge is proved at
the pure `ByteArray` / `LogRecord` level, reusing `WalAnalysis`'s
prefix machinery (`decodePrefixD`, `prefixD_tiles`, `recEndD`); nothing
about IO execution is claimed (gap (3) stands, as in WalAnalysis).

THE CONTENT, by topic (the in-file section numbers are below).

* Canonicity of the model's record builders (Section 3).  The model
  appends exactly three kinds of records: `updRecord` (Update, from
  `Step.putOk` / `Step.deleteOk`), `{ type := .Abort }` /
  `{ type := .Commit }` fed through `appendFor` (from
  `abortState` / `commitState`), and `checkpointRecord` (from
  `Step.checkpoint`).  Each carries only fields the wire format stores
  (Update's `checkpointLsn` is the default 0; Abort/Commit keep only
  type/txId/prevLsn; Checkpoint keeps all four of its fields), so each
  is a fixed point of `normalize` — `Canonical` by `rfl`.  The
  `WellFormed` forms carry EXACTLY the bounds `decodeLogRecord`
  validates (key nonempty and ≤ `maxKeySize`, before/after images
  < 65536).  No such bounds are hypotheses of the model's `Step`
  constructors (the code's validation rejects oversized operations
  before logging, but the model only omits failing steps; it does not
  forbid an oversized record in a state), so they remain per-record
  hypotheses of the bridge.

* Codec facts on appends (Sections 1–2).  `decodeLogRecord` reads only the
  first `totalLength` bytes, so appending bytes after a well-formed
  encoding does not change the decode.  This is the one new codec fact
  the bridge needs; it is proved from the byte-level load/extract
  lemmas, not re-derived from scratch.

* The append lemma in both cases (Sections 4–5).  If `bs`'s decodable
  prefix consumes all of `bs`, then it is literally the concatenation
  of its records' encodings (`walBytesOf_decodeValidPrefix_eq`) and one
  more record appends to the decoded list:
  `decodeValidPrefix (bs ++ encodeLogRecord r) =
   decodeValidPrefix bs ++ [r]`.  If the prefix stops early, the append
  is invisible on the records already decoded: `decodeValidPrefix bs`
  is a prefix of `decodeValidPrefix (bs ++ tail)`
  (`decodeValidPrefix_prefix_append`).  This second case is stated for
  arbitrary bytes and does not need canonicity; the model's WALs are
  the first case by construction (every record decodes), so the
  headline below uses the first.

* Headline (Section 4).  `decodeValidPrefix (walBytesOf recs) = recs`
  for any list of canonical, well-formed records, by induction with the
  append lemma; corollaries for `State.wal`, `State.durableWal`,
  `durableOf`, `replayStart`, and `validLogEnd = (walBytesOf
  recs).size` (the `UInt64` field and its no-wrap `Nat` form).

* The obstruction / strongest true form (Section 7).  `normalize r = r`
  does NOT hold for arbitrary records (LogRecordCodec's falsification:
  `checkpointLsn` on an Update is dropped), and it also does not hold
  for every `LogRecord` the MODEL itself could carry in a WAL — the
  model's fields are untyped enough that nothing forces them to be
  format defaults.  It does hold for the records the model's steps
  actually APPEND, which is all the bridge consumes; the general
  strongest true form is `decodeValidPrefix (walBytesOf recs) =
  recs.map normalize` and the readback of the fields recovery looks at
  (`type`/`txId`/`key`/`before`/`after`) is unaffected.

No `sorry`; only Lean core + the imported proof modules.
-/
import Proofs.WalAnalysis
import Proofs.SegConsistent

namespace JomoDB.Proofs

open JomoDB
open JomoDB.Proofs.Model

-- ------------------------------------------------------------------
-- Section 0. The decoded-record view of a record
-- ------------------------------------------------------------------

/-- The `DecodedRecord` a canonical encoding of `r` decodes to: the
record itself, with its own encoded size as the consumed length. -/
def withLen (r : LogRecord) : DecodedRecord :=
  { record := r, totalLength := (encodeLogRecord r).size }

theorem withLen_record (r : LogRecord) : (withLen r).record = r := rfl

theorem withLen_totalLength (r : LogRecord) :
    (withLen r).totalLength = (encodeLogRecord r).size := rfl

theorem map_withLen_record (recs : List LogRecord) :
    (recs.map withLen).map (fun d => d.record) = recs := by
  induction recs with
  | nil => rfl
  | cons r rs ih => simp [withLen, ih]

-- ------------------------------------------------------------------
-- Section 1. Byte-level facts: the model WAL bytes
-- ------------------------------------------------------------------

theorem walBytesOf_nil : walBytesOf [] = ByteArray.empty := rfl

theorem walBytesOf_foldl_acc (acc : ByteArray) (l : List LogRecord) :
    l.foldl (fun bs r => bs ++ encodeLogRecord r) acc
      = acc ++ walBytesOf l := by
  induction l generalizing acc with
  | nil => simp [walBytesOf]
  | cons r rs ih =>
    show List.foldl (fun bs r => bs ++ encodeLogRecord r)
      (acc ++ encodeLogRecord r) rs = acc ++ walBytesOf (r :: rs)
    have hR : walBytesOf (r :: rs) =
        List.foldl (fun bs r => bs ++ encodeLogRecord r)
          (ByteArray.empty ++ encodeLogRecord r) rs := rfl
    rw [hR, ih (ByteArray.empty ++ encodeLogRecord r),
      ih (acc ++ encodeLogRecord r), ByteArray.empty_append,
      ByteArray.append_assoc]

theorem walBytesOf_cons (r : LogRecord) (rs : List LogRecord) :
    walBytesOf (r :: rs) = encodeLogRecord r ++ walBytesOf rs := by
  have h := walBytesOf_foldl_acc (encodeLogRecord r) rs
  show rs.foldl (fun bs r => bs ++ encodeLogRecord r)
      (ByteArray.empty ++ encodeLogRecord r) = _
  rw [ByteArray.empty_append]
  exact h

theorem walBytesOf_append (a b : List LogRecord) :
    walBytesOf (a ++ b) = walBytesOf a ++ walBytesOf b := by
  rw [walBytesOf, List.foldl_append]
  exact walBytesOf_foldl_acc (walBytesOf a) b

theorem walBytesOf_singleton (r : LogRecord) :
    walBytesOf [r] = encodeLogRecord r := by
  rw [walBytesOf_cons, walBytesOf_nil, ByteArray.append_empty]

theorem walBytesOf_size (l : List LogRecord) :
    (walBytesOf l).size =
      (l.map (fun r => (encodeLogRecord r).size)).sum := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    rw [walBytesOf_cons, ByteArray.size_append, ih]
    rfl

-- ------------------------------------------------------------------
-- Section 2. Decoding is stable under appending bytes
-- ------------------------------------------------------------------

/-- `decodeLogRecord` reads only the bytes covered by its own length
field, so appending `b` after a byte string `a` whose length field fits
inside `a` decodes the same way.  (The size guard is what rules out the
"not enough bytes" branch, whose outcome could differ.) -/
theorem decodeLogRecord_append_left (a b : ByteArray)
    (h25 : logRecordMinSize ≤ a.size)
    (hlen : (loadU32 a 0).toNat ≤ a.size) :
    decodeLogRecord (a ++ b) = decodeLogRecord a := by
  have h25' : 25 ≤ a.size := by simpa [logRecordMinSize] using h25
  have h4 : 0 + 4 ≤ a.size := by omega
  have hsize : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have hload : loadU32 (a ++ b) 0 = loadU32 a 0 :=
    loadU32_append_left a b 0 h4
  have hbig : ¬ (a.size + b.size < logRecordMinSize) := by
    simp [logRecordMinSize]; omega
  have hsmall : ¬ (a.size < logRecordMinSize) := by
    simp [logRecordMinSize]; omega
  have hwhole : (a ++ b).extract 0 (loadU32 a 0).toNat
      = a.extract 0 (loadU32 a 0).toNat := by
    rw [ByteArray.extract_append]
    rw [show (loadU32 a 0).toNat - a.size = 0 by omega]
    simp
  have hcond :
      (decide ((loadU32 a 0).toNat < logRecordMinSize) ||
          decide ((loadU32 a 0).toNat > a.size + b.size))
        = (decide ((loadU32 a 0).toNat < logRecordMinSize) ||
          decide ((loadU32 a 0).toNat > a.size)) := by
    by_cases hlow : (loadU32 a 0).toNat < logRecordMinSize
    · simp [hlow]
    · have hb1 : ¬ ((loadU32 a 0).toNat > a.size + b.size) := by omega
      have hb2 : ¬ ((loadU32 a 0).toNat > a.size) := by omega
      simp [hlow, hb1, hb2]
  unfold decodeLogRecord
  simp only []
  rw [hsize, hload, hwhole, ite_eq_right hbig, ite_eq_right hsmall, hcond]

/-- If `a` decodes to `d`, so does `a` followed by any bytes. -/
theorem decodeLogRecord_append_of_ok (a b : ByteArray) {d : DecodedRecord}
    (h : decodeLogRecord a = .ok d) :
    decodeLogRecord (a ++ b) = .ok d := by
  have htot := decodeLogRecord_total_eq h
  have hle := decodeLogRecord_total_le h
  have hge := decodeLogRecord_total_ge h
  have h25 : logRecordMinSize ≤ a.size := by omega
  have hlen : (loadU32 a 0).toNat ≤ a.size := by
    rw [← htot]; exact hle
  rw [decodeLogRecord_append_left a b h25 hlen, h]

/-- The consumed length recorded by a successful decode is exactly the
size of the record's re-encoding (the codec converse, at sizes). -/
theorem decodePrefixD_totalLength_eq (n : Nat) (bs : ByteArray) :
    ∀ d ∈ decodePrefixD n bs,
      d.totalLength = (encodeLogRecord d.record).size := by
  induction n generalizing bs with
  | zero =>
    intro d hd
    simp [decodePrefixD] at hd
  | succ n ih =>
    intro d hd
    cases hdec : decodeLogRecord bs with
    | error e =>
      simp [decodePrefixD, decodeStep, hdec] at hd
    | ok d0 =>
      have hle := decodeLogRecord_total_le hdec
      have hpred : decodePrefixD (n + 1) bs =
          d0 :: decodePrefixD n (bs.extract d0.totalLength bs.size) := by
        simp [decodePrefixD, decodeStep, hdec]
      rw [hpred] at hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · have henc := encodeLogRecord_of_decode hdec
        rw [henc, ByteArray.size_extract, Nat.min_eq_left hle, Nat.sub_zero]
      · exact ih (bs.extract d0.totalLength bs.size) d hd'

/-- The concatenation of decoded records' encodings is the model WAL of
their record projection (`totalLength` does not enter: both sides
concatenate exactly `encodeLogRecord` of each record). -/
theorem encCat_eq_walBytesOf (ds : List DecodedRecord) :
    encCat ds = walBytesOf (ds.map (fun d => d.record)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [encCat_cons, List.map_cons, walBytesOf_cons, ih]

/-- The decoded prefix of `bs`, re-encoded, is exactly the consumed
prefix `bs.extract 0 (recEndD (prefixD bs))` (WalAnalysis's tiling, with
the per-record sizes identified). -/
theorem walBytesOf_decodeValidPrefix_eq_extract (bs : ByteArray) :
    walBytesOf (decodeValidPrefix bs) = bs.extract 0 (recEndD (prefixD bs)) := by
  have henc : encCat (prefixD bs) = walBytesOf (decodeValidPrefix bs) := by
    rw [← prefixD_record_eq bs]
    exact encCat_eq_walBytesOf (prefixD bs)
  rw [← henc, prefixD_tiles]

/-- "`bs`'s prefix decodes all of `bs`" as an equality of byte strings. -/
theorem walBytesOf_decodeValidPrefix_eq (bs : ByteArray)
    (hfull : recEndD (prefixD bs) = bs.size) :
    walBytesOf (decodeValidPrefix bs) = bs := by
  rw [walBytesOf_decodeValidPrefix_eq_extract, hfull, ByteArray.extract_zero_size]

-- ------------------------------------------------------------------
-- Section 3. Canonicity of the model's record builders
-- ------------------------------------------------------------------

/-- The Abort record `Tx.abortTransaction` appends (through
`appendFor`, which only overwrites `txId`/`prevLsn`). -/
def abortRecord (tx : TxId) (info : TxInfo) : LogRecord :=
  { type := .Abort, txId := tx, prevLsn := info.lastLsn }

/-- The Commit record `Tx.commit` appends. -/
def commitRecord (tx : TxId) (info : TxInfo) : LogRecord :=
  { type := .Commit, txId := tx, prevLsn := info.lastLsn }

/-- An Update record as `Step.putOk`/`Step.deleteOk` append it (this is
`Model.updRecord`; restated here for the canonicity statement). -/
theorem canonical_updRecord (tx : TxId) (info : TxInfo) (k : Key)
    (before after : Option Value) :
    Canonical (updRecord tx info k before after) := rfl

theorem canonical_abortRecord (tx : TxId) (info : TxInfo) :
    Canonical (abortRecord tx info) := rfl

theorem canonical_commitRecord (tx : TxId) (info : TxInfo) :
    Canonical (commitRecord tx info) := rfl

theorem canonical_checkpointRecord (s : State) :
    Canonical (checkpointRecord s) := rfl

/-- The record `appendState`'s Abort branch appends is exactly
`abortRecord` (the model builds `appendFor s tx info { type := .Abort }`). -/
theorem appendFor_abort (s : State) (tx : TxId) (info : TxInfo) :
    (appendFor s tx info { type := .Abort }).2 = abortRecord tx info := rfl

/-- The record `commitState` appends is exactly `commitRecord`. -/
theorem appendFor_commit (s : State) (tx : TxId) (info : TxInfo) :
    (appendFor s tx info { type := .Commit }).2 = commitRecord tx info := rfl

/-- Well-formedness of an Update record, with EXACTLY the bounds
`decodeLogRecord` validates: nonempty key of at most `maxKeySize`
bytes, and before/after images strictly below 65536 bytes. -/
theorem wellFormed_updRecord (tx : TxId) (info : TxInfo) (k : Key)
    (before after : Option Value)
    (hk1 : 1 ≤ k.size) (hk2 : k.size ≤ maxKeySize)
    (hb : ∀ b, before = some b → b.size < 65536)
    (ha : ∀ b, after = some b → b.size < 65536) :
    WellFormed (updRecord tx info k before after) :=
  ⟨hk1, hk2, hb, ha⟩

theorem wellFormed_abortRecord (tx : TxId) (info : TxInfo) :
    WellFormed (abortRecord tx info) := trivial

theorem wellFormed_commitRecord (tx : TxId) (info : TxInfo) :
    WellFormed (commitRecord tx info) := trivial

theorem wellFormed_checkpointRecord (s : State) :
    WellFormed (checkpointRecord s) := trivial


/-- THE EXACT OBSTRUCTION TO CANONICITY, pinned: `normalize` keeps an
Update's `checkpointLsn` only as the default `0`; it drops `key`,
`before`, `after` (to the defaults) on every non-Update record; and on
Commit/Abort it also drops `checkpointLsn` (Checkpoint keeps it).  This
is exactly the characterization of `Canonical`. -/
theorem canonical_iff (r : LogRecord) :
    Canonical r ↔
      (r.type = .Update → r.checkpointLsn = 0) ∧
      (r.type = .Checkpoint →
        r.key = ByteArray.empty ∧ r.before = none ∧ r.after = none) ∧
      ((r.type = .Commit ∨ r.type = .Abort) →
        r.key = ByteArray.empty ∧ r.before = none ∧ r.after = none ∧
          r.checkpointLsn = 0) := by
  cases r with
  | mk ty tx prev key bef aft ck =>
    cases ty <;> simp [Canonical, normalize, eq_comm]

/-- A named witness for the obstruction: an Update record carrying a
nonzero `checkpointLsn` is not canonical (the field the wire format does
not store for Update records).  This is the shape LogRecordCodec's
anonymous counterexample uses. -/
theorem normalize_update_lsn_ne (tx : TxId) (prev : Lsn) (k : Key)
    (b a : Option Value) (ck : Lsn) (h : ck ≠ 0) :
    normalize
        { type := .Update, txId := tx, prevLsn := prev, key := k,
          before := b, after := a, checkpointLsn := ck } ≠
      { type := .Update, txId := tx, prevLsn := prev, key := k,
        before := b, after := a, checkpointLsn := ck } := by
  intro hcon
  have hlsn := congrArg LogRecord.checkpointLsn hcon
  simp [normalize] at hlsn
  exact h hlsn.symm

-- ------------------------------------------------------------------
-- Section 4. The prefix machinery, lifted to model WALs
-- ------------------------------------------------------------------

/-- `recEndD` of the decoded-record view of a record list is the byte
length of its model WAL image. -/
theorem recEndD_map_withLen (recs : List LogRecord) :
    recEndD (recs.map withLen) =
      (recs.map (fun r => (encodeLogRecord r).size)).sum := by
  induction recs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, recEndD_cons, List.map_cons, List.sum_cons, ih]
    rfl

/-- Decoding a model WAL image with a tail: with fuel exactly the number
of records, the scan consumes the records and leaves the tail. -/
theorem decodePrefixD_walBytesOf (recs : List LogRecord) (tail : ByteArray)
    (hc : ∀ r ∈ recs, Canonical r) (hw : ∀ r ∈ recs, WellFormed r) :
    decodePrefixD recs.length (walBytesOf recs ++ tail) = recs.map withLen := by
  induction recs generalizing tail with
  | nil => rfl
  | cons r rs ih =>
    have hcr : Canonical r := hc r (by simp)
    have hwr : WellFormed r := hw r (by simp)
    have hc' : ∀ x ∈ rs, Canonical x := fun x hx => hc x (by simp [hx])
    have hw' : ∀ x ∈ rs, WellFormed x := fun x hx => hw x (by simp [hx])
    rw [walBytesOf_cons, ByteArray.append_assoc]
    have hde : decodeLogRecord (encodeLogRecord r) = .ok (withLen r) :=
      decode_encode_of_canonical r hwr hcr
    have hdec : decodeLogRecord (encodeLogRecord r ++ (walBytesOf rs ++ tail))
        = .ok (withLen r) := decodeLogRecord_append_of_ok _ _ hde
    have hrest : (encodeLogRecord r ++ (walBytesOf rs ++ tail)).extract
        (encodeLogRecord r).size
        (encodeLogRecord r ++ (walBytesOf rs ++ tail)).size
        = walBytesOf rs ++ tail := by
      rw [ByteArray.size_append]
      exact ByteArray.extract_append_eq_right rfl rfl
    show decodePrefixD (rs.length + 1)
        (encodeLogRecord r ++ (walBytesOf rs ++ tail))
        = withLen r :: rs.map withLen
    rw [decodePrefixD]
    rw [show decodeStep (encodeLogRecord r ++ (walBytesOf rs ++ tail))
        = some (withLen r, walBytesOf rs ++ tail) by
      simp only [decodeStep, hdec, withLen_totalLength, hrest]]
    simp only []
    rw [ih tail hc' hw']

/-- The same with one more record appended: the scan decodes the model
records, then the appended record, leaving the tail. -/
theorem decodePrefixD_walBytesOf_snoc (recs : List LogRecord) (r : LogRecord)
    (tail : ByteArray)
    (hc : ∀ x ∈ recs, Canonical x) (hw : ∀ x ∈ recs, WellFormed x)
    (hcr : Canonical r) (hwr : WellFormed r) :
    decodePrefixD (recs.length + 1) (walBytesOf recs ++ encodeLogRecord r ++ tail)
      = recs.map withLen ++ [withLen r] := by
  induction recs generalizing tail with
  | nil =>
    have hde : decodeLogRecord (encodeLogRecord r) = .ok (withLen r) :=
      decode_encode_of_canonical r hwr hcr
    have hdec : decodeLogRecord (encodeLogRecord r ++ tail) = .ok (withLen r) :=
      decodeLogRecord_append_of_ok _ _ hde
    have hrest : (encodeLogRecord r ++ tail).extract (encodeLogRecord r).size
        (encodeLogRecord r ++ tail).size = tail := by
      rw [ByteArray.size_append]
      exact ByteArray.extract_append_eq_right rfl rfl
    show decodePrefixD 1 (encodeLogRecord r ++ tail) = [withLen r]
    rw [decodePrefixD]
    rw [show decodeStep (encodeLogRecord r ++ tail) = some (withLen r, tail) by
      simp only [decodeStep, hdec, withLen_totalLength, hrest]]
    simp only []
    rfl
  | cons x xs ih =>
    have hcx : Canonical x := hc x (by simp)
    have hwx : WellFormed x := hw x (by simp)
    have hc' : ∀ y ∈ xs, Canonical y := fun y hy => hc y (by simp [hy])
    have hw' : ∀ y ∈ xs, WellFormed y := fun y hy => hw y (by simp [hy])
    rw [walBytesOf_cons, ByteArray.append_assoc, ByteArray.append_assoc]
    have hde : decodeLogRecord (encodeLogRecord x) = .ok (withLen x) :=
      decode_encode_of_canonical x hwx hcx
    have hdec : decodeLogRecord
        (encodeLogRecord x ++ (walBytesOf xs ++ (encodeLogRecord r ++ tail)))
        = .ok (withLen x) := decodeLogRecord_append_of_ok _ _ hde
    have hrest : (encodeLogRecord x ++ (walBytesOf xs ++ (encodeLogRecord r ++ tail))).extract
        (encodeLogRecord x).size
        (encodeLogRecord x ++ (walBytesOf xs ++ (encodeLogRecord r ++ tail))).size
        = walBytesOf xs ++ (encodeLogRecord r ++ tail) := by
      rw [ByteArray.size_append]
      exact ByteArray.extract_append_eq_right rfl rfl
    show decodePrefixD ((x :: xs).length + 1)
        (encodeLogRecord x ++ (walBytesOf xs ++ (encodeLogRecord r ++ tail)))
        = List.map withLen (x :: xs) ++ [withLen r]
    rw [decodePrefixD]
    rw [show decodeStep (encodeLogRecord x ++ (walBytesOf xs ++ (encodeLogRecord r ++ tail)))
        = some (withLen x, walBytesOf xs ++ (encodeLogRecord r ++ tail)) by
      simp only [decodeStep, hdec, withLen_totalLength, hrest]]
    simp only []
    rw [List.length_cons, ← ByteArray.append_assoc, ih tail hc' hw']
    rfl

/-- Increasing the fuel by one past the point where the byte string is
exhausted does not change the decoded prefix. -/
theorem decodePrefixD_succ_of_recEnd (k : Nat) (bs : ByteArray)
    (h : recEndD (decodePrefixD k bs) = bs.size) :
    decodePrefixD (k + 1) bs = decodePrefixD k bs := by
  induction k generalizing bs with
  | zero =>
    have hsize : bs.size = 0 := by simpa [decodePrefixD, recEndD] using h.symm
    have hbs : bs = ByteArray.empty := ByteArray.size_eq_zero_iff.mp hsize
    subst hbs
    show decodePrefixD 1 ByteArray.empty = decodePrefixD 0 ByteArray.empty
    rfl
  | succ k ih =>
    cases hdec : decodeLogRecord bs with
    | error e =>
      simp [decodePrefixD, decodeStep, hdec]
    | ok d =>
      have hle := decodeLogRecord_total_le hdec
      have hpred1 : decodePrefixD (k + 1) bs =
          d :: decodePrefixD k (bs.extract d.totalLength bs.size) := by
        simp [decodePrefixD, decodeStep, hdec]
      have hpred2 : decodePrefixD (k + 1 + 1) bs =
          d :: decodePrefixD (k + 1) (bs.extract d.totalLength bs.size) := by
        simp [decodePrefixD, decodeStep, hdec]
      have hrec : recEndD (decodePrefixD k (bs.extract d.totalLength bs.size))
          = (bs.extract d.totalLength bs.size).size := by
        rw [hpred1, recEndD_cons] at h
        rw [ByteArray.size_extract, Nat.min_self]
        omega
      rw [hpred2, hpred1, ih _ hrec]

/-- Increasing the fuel anywhere past the exhaust point leaves the
decoded prefix unchanged. -/
theorem decodePrefixD_fuel_stable (k n : Nat) (hk : k ≤ n) (bs : ByteArray)
    (h : recEndD (decodePrefixD k bs) = bs.size) :
    decodePrefixD n bs = decodePrefixD k bs := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ m ih =>
    by_cases hm : k ≤ m
    · have h_eq := ih hm
      have hrec : recEndD (decodePrefixD m bs) = bs.size := by
        rw [h_eq]; exact h
      rw [decodePrefixD_succ_of_recEnd m bs hrec]
      exact h_eq
    · have hkm : k = m + 1 := by omega
      subst hkm
      rfl

/-- The model WAL bytes decode back to exactly the model record list,
under canonicity and the codec's size bounds on every record. -/
theorem decodeValidPrefix_walBytesOf (recs : List LogRecord)
    (hc : ∀ r ∈ recs, Canonical r) (hw : ∀ r ∈ recs, WellFormed r) :
    decodeValidPrefix (walBytesOf recs) = recs := by
  have hdecode : decodePrefixD recs.length (walBytesOf recs) = recs.map withLen := by
    simpa using decodePrefixD_walBytesOf recs ByteArray.empty hc hw
  have hrec : recEndD (decodePrefixD recs.length (walBytesOf recs))
      = (walBytesOf recs).size := by
    rw [hdecode, recEndD_map_withLen, walBytesOf_size]
  have hlen : recs.length ≤ (walBytesOf recs).size + 1 := by
    have h := decodePrefixD_length_le recs.length (walBytesOf recs)
    rw [hdecode] at h
    simpa using h
  have hstable := decodePrefixD_fuel_stable recs.length
    ((walBytesOf recs).size + 1) hlen (walBytesOf recs) hrec
  show decodePrefixFuel ((walBytesOf recs).size + 1) (walBytesOf recs) = recs
  rw [← decodePrefixD_record_eq ((walBytesOf recs).size + 1) (walBytesOf recs),
    hstable, hdecode, map_withLen_record]

/-- One more model record appended to a model WAL appends to the decoded
list — the append lemma for model WALs. -/
theorem decodeValidPrefix_walBytesOf_append (recs : List LogRecord) (r : LogRecord)
    (hc : ∀ x ∈ recs, Canonical x) (hw : ∀ x ∈ recs, WellFormed x)
    (hcr : Canonical r) (hwr : WellFormed r) :
    decodeValidPrefix (walBytesOf recs ++ encodeLogRecord r) = recs ++ [r] := by
  rw [← walBytesOf_singleton r, ← walBytesOf_append]
  refine decodeValidPrefix_walBytesOf (recs ++ [r]) ?_ ?_
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hc x h
    · rw [List.mem_singleton] at h; subst h; exact hcr
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hw x h
    · rw [List.mem_singleton] at h; subst h; exact hwr

-- ------------------------------------------------------------------
-- The same step-by-step at the `DecodedRecord` level
-- ------------------------------------------------------------------

/-- Case (B), structural form: decoding `bs ++ tail` yields, beyond the
records of `bs`, only extra decoded records. -/
theorem decodePrefixD_append (n : Nat) (bs tail : ByteArray) :
    ∃ rest : List DecodedRecord,
      decodePrefixD n (bs ++ tail) = decodePrefixD n bs ++ rest := by
  induction n generalizing bs tail with
  | zero => exact ⟨[], by simp [decodePrefixD]⟩
  | succ n ih =>
    cases hdec : decodeLogRecord bs with
    | error e =>
      refine ⟨decodePrefixD (n + 1) (bs ++ tail), ?_⟩
      simp [decodePrefixD, decodeStep, hdec]
    | ok d =>
      have hle := decodeLogRecord_total_le hdec
      have hdec2 : decodeLogRecord (bs ++ tail) = .ok d :=
        decodeLogRecord_append_of_ok _ _ hdec
      have hclamp : bs.extract d.totalLength (bs.size + tail.size)
          = bs.extract d.totalLength bs.size := by
        have hsplit := ByteArray.extract_append_extract (a := bs) (i := d.totalLength)
          (j := bs.size) (k := bs.size + tail.size)
        rw [Nat.min_eq_left hle, Nat.max_eq_right (Nat.le_add_right _ _)] at hsplit
        have hempty : bs.extract bs.size (bs.size + tail.size) = ByteArray.empty := by
          rw [ByteArray.extract_eq_empty_iff]; omega
        rw [hempty, ByteArray.append_empty] at hsplit
        exact hsplit.symm
      have hrest : (bs ++ tail).extract d.totalLength (bs ++ tail).size
          = bs.extract d.totalLength bs.size ++ tail := by
        rw [ByteArray.size_append, ByteArray.extract_append]
        rw [show d.totalLength - bs.size = 0 by omega]
        rw [show bs.size + tail.size - bs.size = tail.size by omega]
        rw [ByteArray.extract_zero_size, hclamp]
      have hpred1 : decodePrefixD (n + 1) bs =
          d :: decodePrefixD n (bs.extract d.totalLength bs.size) := by
        simp [decodePrefixD, decodeStep, hdec]
      have hpred2 : decodePrefixD (n + 1) (bs ++ tail) =
          d :: decodePrefixD n ((bs ++ tail).extract d.totalLength (bs ++ tail).size) := by
        simp [decodePrefixD, decodeStep, hdec2]
      obtain ⟨rest, hrestlist⟩ := ih (bs.extract d.totalLength bs.size) tail
      exact ⟨rest, by rw [hpred2, hrest, hpred1, hrestlist]; rfl⟩

-- ------------------------------------------------------------------
-- Section 5. The append lemma in the two cases
-- ------------------------------------------------------------------

/-- CASE (B): even when the prefix stops early, appending bytes never
changes the records already decoded — the old prefix is a prefix of the
new decodable list.  (Equality can fail here: if the stop was caused by
too few bytes, the appended bytes can make the scan continue.) -/
theorem decodeValidPrefix_prefix_append (bs tail : ByteArray) :
    ∃ rest, decodeValidPrefix (bs ++ tail) = decodeValidPrefix bs ++ rest := by
  obtain ⟨rest0, h0⟩ := decodePrefixD_append (bs.size + 1) bs tail
  have hle : bs.size + 1 ≤ (bs ++ tail).size + 1 := by
    rw [ByteArray.size_append]; omega
  have htake := decodePrefixFuel_take (n := bs.size + 1)
    (m := (bs ++ tail).size + 1) hle (bs ++ tail)
  refine ⟨rest0.map (fun d => d.record) ++
    (decodeValidPrefix (bs ++ tail)).drop (bs.size + 1), ?_⟩
  have htake' : (decodeValidPrefix (bs ++ tail)).take (bs.size + 1)
      = decodeValidPrefix bs ++ rest0.map (fun d => d.record) := by
    show (decodePrefixFuel ((bs ++ tail).size + 1) (bs ++ tail)).take (bs.size + 1)
      = decodePrefixFuel (bs.size + 1) bs ++ rest0.map (fun d => d.record)
    rw [← htake, ← decodePrefixD_record_eq (bs.size + 1) (bs ++ tail), h0,
      List.map_append, decodePrefixD_record_eq]
  calc decodeValidPrefix (bs ++ tail)
      = (decodeValidPrefix (bs ++ tail)).take (bs.size + 1) ++
        (decodeValidPrefix (bs ++ tail)).drop (bs.size + 1) :=
        (List.take_append_drop (bs.size + 1) (decodeValidPrefix (bs ++ tail))).symm
    _ = (decodeValidPrefix bs ++ rest0.map (fun d => d.record)) ++
        (decodeValidPrefix (bs ++ tail)).drop (bs.size + 1) := by rw [htake']
    _ = decodeValidPrefix bs ++ (rest0.map (fun d => d.record) ++
        (decodeValidPrefix (bs ++ tail)).drop (bs.size + 1)) := by
          rw [List.append_assoc]

/-- CASE (A): if the decoded prefix consumes all of `bs`, then one more
well-formed canonical record appends to the decoded list.  The
hypotheses are exactly `bs = walBytesOf (decodeValidPrefix bs)` (what
"decodes all of `bs`" means, by tiling) and the record conditions. -/
theorem decodeValidPrefix_append (bs : ByteArray) (r : LogRecord)
    (hbytes : bs = walBytesOf (decodeValidPrefix bs))
    (hc : ∀ x ∈ decodeValidPrefix bs, Canonical x)
    (hw : ∀ x ∈ decodeValidPrefix bs, WellFormed x)
    (hcr : Canonical r) (hwr : WellFormed r) :
    decodeValidPrefix (bs ++ encodeLogRecord r) = decodeValidPrefix bs ++ [r] := by
  have h := decodeValidPrefix_walBytesOf_append (decodeValidPrefix bs) r hc hw hcr hwr
  rw [← hbytes] at h
  exact h


/-- The append lemma with "the prefix consumes all of `bs`" stated as
`recEndD (prefixD bs) = bs.size` (the form obtained from tiling). -/
theorem decodeValidPrefix_append_of_recEnd (bs : ByteArray) (r : LogRecord)
    (hfull : recEndD (prefixD bs) = bs.size)
    (hc : ∀ x ∈ decodeValidPrefix bs, Canonical x)
    (hw : ∀ x ∈ decodeValidPrefix bs, WellFormed x)
    (hcr : Canonical r) (hwr : WellFormed r) :
    decodeValidPrefix (bs ++ encodeLogRecord r) = decodeValidPrefix bs ++ [r] :=
  decodeValidPrefix_append bs r (walBytesOf_decodeValidPrefix_eq bs hfull).symm hc hw hcr hwr

-- ------------------------------------------------------------------
-- Section 6. Corollaries for the model's states and the analysis
-- ------------------------------------------------------------------

/-- The decoded prefix of the model WAL image, at fuel `size + 1`. -/
theorem decodePrefixD_prefixD_walBytesOf (recs : List LogRecord)
    (hc : ∀ r ∈ recs, Canonical r) (hw : ∀ r ∈ recs, WellFormed r) :
    decodePrefixD ((walBytesOf recs).size + 1) (walBytesOf recs) = recs.map withLen := by
  have hdecode : decodePrefixD recs.length (walBytesOf recs) = recs.map withLen := by
    simpa using decodePrefixD_walBytesOf recs ByteArray.empty hc hw
  have hrec : recEndD (decodePrefixD recs.length (walBytesOf recs))
      = (walBytesOf recs).size := by
    rw [hdecode, recEndD_map_withLen, walBytesOf_size]
  have hlen : recs.length ≤ (walBytesOf recs).size + 1 := by
    have h := decodePrefixD_length_le recs.length (walBytesOf recs)
    rw [hdecode] at h
    simpa using h
  rw [decodePrefixD_fuel_stable recs.length ((walBytesOf recs).size + 1) hlen
    (walBytesOf recs) hrec, hdecode]

/-- `validLogEnd` is exactly the model WAL's byte length (`UInt64`
form; this is the form `WalAnalysis` computes, no no-wrap hypothesis). -/
theorem analyzeWal_validLogEnd_walBytesOf (recs : List LogRecord)
    (hc : ∀ r ∈ recs, Canonical r) (hw : ∀ r ∈ recs, WellFormed r) :
    (toAnalysis (scanBytes (walBytesOf recs))).validLogEnd =
      ((walBytesOf recs).size).toUInt64 := by
  rw [analyzeWal_validLogEnd, recEndU_eq_toUInt64]
  have hrec : recEndD (prefixD (walBytesOf recs)) = (walBytesOf recs).size := by
    rw [prefixD, decodePrefixD_prefixD_walBytesOf recs hc hw,
      recEndD_map_withLen, walBytesOf_size]
  rw [hrec]

/-- `validLogEnd` is the model WAL's byte length (`Nat` form, under the
no-wrap hypothesis of `WalAnalysis` GAP (3)). -/
theorem analyzeWal_validLogEnd_walBytesOf_toNat (recs : List LogRecord)
    (hc : ∀ r ∈ recs, Canonical r) (hw : ∀ r ∈ recs, WellFormed r)
    (hnoWrap : (walBytesOf recs).size < 2 ^ 64) :
    (toAnalysis (scanBytes (walBytesOf recs))).validLogEnd.toNat =
      (walBytesOf recs).size := by
  rw [analyzeWal_validLogEnd_toNat _ hnoWrap]
  rw [prefixD, decodePrefixD_prefixD_walBytesOf recs hc hw,
    recEndD_map_withLen, walBytesOf_size]

/-- The model WAL bytes are recoverable: the decoded prefix is the model
WAL of the state. -/
theorem decodeValidPrefix_state_wal (s : State)
    (hc : ∀ r ∈ s.wal, Canonical r) (hw : ∀ r ∈ s.wal, WellFormed r) :
    decodeValidPrefix (walBytesOf s.wal) = s.wal :=
  decodeValidPrefix_walBytesOf s.wal hc hw

/-- The same for the durable WAL: this is the exact list the recovery
theorems (`recover`, `committedStateFrom`, `replayStart`) quantify
over. -/
theorem decodeValidPrefix_state_durableWal (s : State)
    (hc : ∀ r ∈ s.durableWal, Canonical r)
    (hw : ∀ r ∈ s.durableWal, WellFormed r) :
    decodeValidPrefix (walBytesOf s.durableWal) = s.durableWal :=
  decodeValidPrefix_walBytesOf s.durableWal hc hw

/-- On the `DurableState` the model exposes to a crash. -/
theorem decodeValidPrefix_durableOf (s : State)
    (hc : ∀ r ∈ s.durableWal, Canonical r)
    (hw : ∀ r ∈ s.durableWal, WellFormed r) :
    decodeValidPrefix (durableOf s).walBytes = s.durableWal := by
  show decodeValidPrefix (walBytesOf s.durableWal) = s.durableWal
  exact decodeValidPrefix_walBytesOf s.durableWal hc hw

/-- The decode-side half of SegConsistent's REMAINING GAP (2): the
`replayStart` computed from the WAL BYTES is the model's `replayStart`
on the model record list.  (Matching it to an execution's checkpoint
state's `wal.length` is the other half; it is a statement about
`walBytesOf`'s length and the checkpoint step, not about decoding.) -/
theorem replayStart_decodeValidPrefix_walBytesOf (recs : List LogRecord)
    (hc : ∀ r ∈ recs, Canonical r) (hw : ∀ r ∈ recs, WellFormed r) :
    replayStart (decodeValidPrefix (walBytesOf recs)) = replayStart recs := by
  rw [decodeValidPrefix_walBytesOf recs hc hw]

-- ------------------------------------------------------------------
-- Section 7. The obstruction, and the strongest true form
-- ------------------------------------------------------------------

/-- FALSIFICATION RECORD for the "early stop" case: an append is NOT
invisible in general.  Take a valid encoding `a` and its first 24 bytes
`bs` (below `logRecordMinSize = 25`): `bs` decodes to nothing and its
prefix stops at 0 < 24, yet `bs ++ a.extract 24 a.size = a` decodes to
the record.  This is why `decodeValidPrefix_append` needs the prefix to
consume all of `bs`; `decodeValidPrefix_prefix_append` is the strongest
true statement without it. -/
theorem decodeValidPrefix_append_invisible_false :
    ∃ (bs tail : ByteArray) (r : LogRecord),
      recEndD (prefixD bs) < bs.size ∧
      decodeValidPrefix bs = [] ∧
      decodeValidPrefix (bs ++ tail) = [r] := by
  let r : LogRecord := { type := .Commit }
  let a : ByteArray := encodeLogRecord r
  let bs : ByteArray := a.extract 0 24
  let tail : ByteArray := a.extract 24 a.size
  have hcr : Canonical r := rfl
  have hwr : WellFormed r := trivial
  have hde : decodeLogRecord a = .ok (withLen r) := by
    change decodeLogRecord (encodeLogRecord r) = .ok (withLen r)
    exact decode_encode_of_canonical r hwr hcr
  have hge : logRecordMinSize ≤ (withLen r).totalLength :=
    decodeLogRecord_total_ge hde
  have hle : (withLen r).totalLength ≤ a.size := decodeLogRecord_total_le hde
  have h24 : 24 ≤ a.size := by
    have h1 := hge
    have h2 := hle
    simp [logRecordMinSize] at h1
    omega
  have hbsize : bs.size = 24 := by
    change (a.extract 0 24).size = 24
    rw [ByteArray.size_extract, Nat.min_eq_left h24, Nat.sub_zero]
  have hlt : bs.size < logRecordMinSize := by
    rw [hbsize]; decide
  have herr : decodeLogRecord bs = .error (ErrorState.of .Corrupt) := by
    change decodeLogRecord (a.extract 0 24) = .error (ErrorState.of .Corrupt)
    unfold decodeLogRecord
    rw [ite_eq_left hlt]
  have hprefix : decodeValidPrefix bs = [] := by
    rw [decodeValidPrefix, hbsize]
    simp only [decodePrefixFuel, herr]
  have hsplit : a = bs ++ tail := by
    change a = a.extract 0 24 ++ a.extract 24 a.size
    have h := ByteArray.extract_eq_extract_append_extract (a := a) (i := 0) 24
      (by omega) h24
    rw [ByteArray.extract_zero_size] at h
    exact h
  have hdec : decodeValidPrefix (bs ++ tail) = [r] := by
    rw [← hsplit]
    have hmain := decodeValidPrefix_walBytesOf [r]
      (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact hcr)
      (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact hwr)
    change decodeValidPrefix (encodeLogRecord r) = [r]
    simpa [walBytesOf_singleton] using hmain
  have hmap : (decodePrefixD (bs.size + 1) bs).map (fun d => d.record) = [] := by
    rw [decodePrefixD_record_eq]
    exact hprefix
  have hpd : prefixD bs = [] := by
    show decodePrefixD (bs.size + 1) bs = []
    cases h : decodePrefixD (bs.size + 1) bs with
    | nil => rfl
    | cons d ds =>
      rw [h] at hmap
      simp at hmap
  have hstop : recEndD (prefixD bs) < bs.size := by
    rw [hpd]
    simp [recEndD, hbsize]
  exact ⟨bs, tail, r, hstop, hprefix, hdec⟩

/-- `normalize` keeps the type. -/
theorem normalize_type (r : LogRecord) : (normalize r).type = r.type := by
  cases r with
  | mk ty tx prev key bef aft ck => cases ty <;> rfl

/-- `normalize` keeps the transaction id. -/
theorem normalize_txId (r : LogRecord) : (normalize r).txId = r.txId := by
  cases r with
  | mk ty tx prev key bef aft ck => cases ty <;> rfl

/-- `normalize` keeps the previous-LSN link. -/
theorem normalize_prevLsn (r : LogRecord) : (normalize r).prevLsn = r.prevLsn := by
  cases r with
  | mk ty tx prev key bef aft ck => cases ty <;> rfl

/-- For an Update record `normalize` keeps the key. -/
theorem normalize_key_of_update {r : LogRecord} (h : r.type = .Update) :
    (normalize r).key = r.key := by
  cases r with
  | mk ty tx prev key bef aft ck =>
    cases ty <;> simp [normalize] at h ⊢

/-- For an Update record `normalize` keeps the before-image. -/
theorem normalize_before_of_update {r : LogRecord} (h : r.type = .Update) :
    (normalize r).before = r.before := by
  cases r with
  | mk ty tx prev key bef aft ck =>
    cases ty <;> simp [normalize] at h ⊢

/-- For an Update record `normalize` keeps the after-image. -/
theorem normalize_after_of_update {r : LogRecord} (h : r.type = .Update) :
    (normalize r).after = r.after := by
  cases r with
  | mk ty tx prev key bef aft ck =>
    cases ty <;> simp [normalize] at h ⊢

/-- For a Checkpoint record `normalize` keeps the checkpoint LSN. -/
theorem normalize_checkpointLsn_of_checkpoint {r : LogRecord}
    (h : r.type = .Checkpoint) :
    (normalize r).checkpointLsn = r.checkpointLsn := by
  cases r with
  | mk ty tx prev key bef aft ck =>
    cases ty <;> simp [normalize] at h ⊢

/-- The decoded-record view of a NORMALIZED record: what an encoding of
`r` actually decodes to. -/
def withNorm (r : LogRecord) : DecodedRecord :=
  { record := normalize r, totalLength := (encodeLogRecord r).size }

/-- The general decode of a model WAL image, with only the codec's
well-formedness bounds: the decoded prefix is the list of
NORMALIZATIONS. -/
theorem decodePrefixD_walBytesOf_norm (recs : List LogRecord) (tail : ByteArray)
    (hw : ∀ r ∈ recs, WellFormed r) :
    decodePrefixD recs.length (walBytesOf recs ++ tail) = recs.map withNorm := by
  induction recs generalizing tail with
  | nil => rfl
  | cons r rs ih =>
    have hwr : WellFormed r := hw r (by simp)
    have hw' : ∀ x ∈ rs, WellFormed x := fun x hx => hw x (by simp [hx])
    rw [walBytesOf_cons, ByteArray.append_assoc]
    have hde : decodeLogRecord (encodeLogRecord r) = .ok (withNorm r) :=
      decode_encode r hwr
    have hdec : decodeLogRecord (encodeLogRecord r ++ (walBytesOf rs ++ tail))
        = .ok (withNorm r) := decodeLogRecord_append_of_ok _ _ hde
    have hrest : (encodeLogRecord r ++ (walBytesOf rs ++ tail)).extract
        (encodeLogRecord r).size
        (encodeLogRecord r ++ (walBytesOf rs ++ tail)).size
        = walBytesOf rs ++ tail := by
      rw [ByteArray.size_append]
      exact ByteArray.extract_append_eq_right rfl rfl
    show decodePrefixD (rs.length + 1)
        (encodeLogRecord r ++ (walBytesOf rs ++ tail))
        = withNorm r :: rs.map withNorm
    rw [decodePrefixD]
    rw [show decodeStep (encodeLogRecord r ++ (walBytesOf rs ++ tail))
        = some (withNorm r, walBytesOf rs ++ tail) by
      simp only [decodeStep, hdec, withNorm, hrest]]
    simp only []
    rw [ih tail hw']

/-- `recEndD` of the normalized decoded-record view. -/
theorem recEndD_map_withNorm (recs : List LogRecord) :
    recEndD (recs.map withNorm) =
      (recs.map (fun r => (encodeLogRecord r).size)).sum := by
  induction recs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, recEndD_cons, List.map_cons, List.sum_cons, ih]
    rfl

/-- THE STRONGEST TRUE FORM (no canonicity): the decoded prefix of a
model WAL image is the record list with `normalize` applied.  The
model's builders are canonical (Section 3), so for the model's own
states the `normalize` is the identity — the corollary
`decodeValidPrefix_walBytesOf` above. -/
theorem decodeValidPrefix_walBytesOf_norm (recs : List LogRecord)
    (hw : ∀ r ∈ recs, WellFormed r) :
    decodeValidPrefix (walBytesOf recs) = recs.map normalize := by
  have hdecode : decodePrefixD recs.length (walBytesOf recs) = recs.map withNorm := by
    simpa using decodePrefixD_walBytesOf_norm recs ByteArray.empty hw
  have hrecEnd := recEndD_map_withNorm recs
  have hrec : recEndD (decodePrefixD recs.length (walBytesOf recs))
      = (walBytesOf recs).size := by
    rw [hdecode, hrecEnd, walBytesOf_size]
  have hlen : recs.length ≤ (walBytesOf recs).size + 1 := by
    have h := decodePrefixD_length_le recs.length (walBytesOf recs)
    rw [hdecode] at h
    simpa using h
  have hstable := decodePrefixD_fuel_stable recs.length
    ((walBytesOf recs).size + 1) hlen (walBytesOf recs) hrec
  show decodePrefixFuel ((walBytesOf recs).size + 1) (walBytesOf recs) = recs.map normalize
  rw [← decodePrefixD_record_eq ((walBytesOf recs).size + 1) (walBytesOf recs),
    hstable, hdecode, List.map_map]
  rfl

/-- READBACK: even without canonicity, the decoded records agree with
the model's on `type` and `txId` (the fields the analysis and the
committedness rule read). -/
theorem decodeValidPrefix_walBytesOf_types (recs : List LogRecord)
    (hw : ∀ r ∈ recs, WellFormed r) :
    (decodeValidPrefix (walBytesOf recs)).map (fun r => (r.type, r.txId)) =
      recs.map (fun r => (r.type, r.txId)) := by
  rw [decodeValidPrefix_walBytesOf_norm recs hw, List.map_map]
  congr 1
  funext r
  simp [Function.comp, normalize_type, normalize_txId]

/-- READBACK: for Update records, the key is unaffected. -/
theorem decodeValidPrefix_walBytesOf_update_keys (recs : List LogRecord)
    (hw : ∀ r ∈ recs, WellFormed r) :
    (decodeValidPrefix (walBytesOf recs)).map
        (fun r => if r.type = .Update then some r.key else none) =
      recs.map (fun r => if r.type = .Update then some r.key else none) := by
  rw [decodeValidPrefix_walBytesOf_norm recs hw, List.map_map]
  congr 1
  funext r
  by_cases h : r.type = .Update
  · simp [Function.comp, h, normalize_type, normalize_key_of_update h]
  · simp [Function.comp, h, normalize_type]

/-- READBACK: for Update records, the before-image is unaffected (the
field `undoStep` consumes). -/
theorem decodeValidPrefix_walBytesOf_update_befores (recs : List LogRecord)
    (hw : ∀ r ∈ recs, WellFormed r) :
    (decodeValidPrefix (walBytesOf recs)).map
        (fun r => if r.type = .Update then some r.before else none) =
      recs.map (fun r => if r.type = .Update then some r.before else none) := by
  rw [decodeValidPrefix_walBytesOf_norm recs hw, List.map_map]
  congr 1
  funext r
  by_cases h : r.type = .Update
  · simp [Function.comp, h, normalize_type, normalize_before_of_update h]
  · simp [Function.comp, h, normalize_type]

/-- READBACK: for Update records, the after-image is unaffected (the
field redo consumes). -/
theorem decodeValidPrefix_walBytesOf_update_afters (recs : List LogRecord)
    (hw : ∀ r ∈ recs, WellFormed r) :
    (decodeValidPrefix (walBytesOf recs)).map
        (fun r => if r.type = .Update then some r.after else none) =
      recs.map (fun r => if r.type = .Update then some r.after else none) := by
  rw [decodeValidPrefix_walBytesOf_norm recs hw, List.map_map]
  congr 1
  funext r
  by_cases h : r.type = .Update
  · simp [Function.comp, h, normalize_type, normalize_after_of_update h]
  · simp [Function.comp, h, normalize_type]

end JomoDB.Proofs


/-
Stage 5, item 1 (pure characterization half) — WAL analysis.

WHAT IS PROVED HERE, AND AT WHAT LEVEL. `Recovery.analyzeWal`
(`JomoDB/Recovery.lean`) is an `IO` loop: it reads the WAL file through
`Recovery.readRecordAt`, which performs positioned `IO` reads and returns
`.ok none` at the torn tail, and it threads five pieces of mutable state
(`offset`, `maxTxId`, `lastCheckpoint`, `hasUpdate`, `committed`) through
`while scanning do ...`. Lean core cannot reason about the execution of
that `IO` code, so — exactly as `Proofs/LsnWal.lean` Sections 4–5 and
`Proofs/LockFacts.lean` do for their subjects — this file proves the
PURE CONTENT of the loop over an in-file abstraction, with a line-by-line
correspondence argument in the CODE MAP below. The transfer from that
abstraction to real `IO` executions (that `wal.readAt off n` returns
`bytes.extract off (off + n)` and that the `while` loop follows the fold)
is the Stage 5/6 refinement obligation and is NOT claimed here. See
`JomoDB.Proofs.Model.decodeValidPrefix` / `decodePrefixFuel`
(`Proofs/Model.lean`), whose fuel-honesty this file discharges.

THE ABSTRACTION. The WAL file's bytes are a `ByteArray` and a record is
decoded from the suffix starting at an offset:

  `decodeStep bs`          = `decodeLogRecord bs`, plus the remainder
                             `bs.extract d.totalLength bs.size`;
  `decodePrefixD fuel bs`  = the decoded records (`DecodedRecord`, i.e.
                             record + `totalLength`) of the first `fuel`
                             successful steps — the pure mirror of
                             `Recovery.readRecordAt`'s `.ok (some _)` and
                             `.ok none` outcomes (an `.error e` I/O
                             failure has no pure counterpart and is
                             outside this file's scope);
  `prefixD bs`             = `decodePrefixD (bs.size + 1) bs`, the
                             decoded form of `Model.decodeValidPrefix`;
  `recEndD recs`           = the sum of the records' `totalLength`s;
  `encCat recs`            = `encodeLogRecord` of the records, concatenated;
  `ScanState` / `scanStep` = the five loop variables and one loop body
                             iteration (transcribed below);
  `scanBytes bs`           = `(prefixD bs).foldl scanStep {}`.

CODE MAP (`JomoDB/Recovery.lean`, `analyzeWal` lines 170–200, and
`Recovery.readRecordAt` lines 62–82). `readRecordAt` returns `.ok none`
exactly when the suffix at `offset` does not decode: fewer than
`logRecordMinSize` bytes remain (line 65), the length field is out of
range (line 73), a positional read is short (lines 70/78), or
`decodeLogRecord` rejects the window (line 81). Over an in-memory file
whose content is `bs`, those are precisely the outcomes of
`decodeLogRecord (bs.extract offset bs.size)` (which itself checks
`bytes.size < logRecordMinSize` and `total > bytes.size`), so
`decodeStep`'s `.ok (some _) ↔ continue` / `.ok none ↔ stop` split is
the pure content of `readRecordAt`. (The `.error e` I/O branch is not
modelled; see GAP (1).)

Loop body, statement by statement (lines 183–192), against `scanStep`:

  * line 184 `let record := decoded.record`
      → `d.record` in `scanStep`;
  * line 185 `maxTxId := max maxTxId record.txId`
      → `maxTxId := max s.maxTxId d.record.txId` (`analyzeWal_maxTxId`);
  * lines 186–187 `if record.type == .Checkpoint then
      lastCheckpoint := offset`
      → `lastCheckpoint := if d.record.type == .Checkpoint then
      s.offset else s.lastCheckpoint`, i.e. the record's START offset,
      before the length is added (`analyzeWal_lastCheckpoint_spec`;
      note this is an OFFSET, not the record's own `checkpointLsn`
      payload field);
  * lines 188–189 `if record.type == .Commit then
      committed := committed.insert record.txId ()`
      → `committed := if type == .Commit then txId :: s.committed
      else s.committed` (`analyzeWal_committed`);
  * lines 190–191 `else if record.type == .Update then
      hasUpdate := hasUpdate.insert record.txId ()`
      → the `else if` is preserved verbatim: a Commit record never
      reaches the Update arm, so `hasUpdate` collects exactly the
      Update records (`scanRecords_hasUpdate_mem`); Checkpoint and Abort
      records enter NEITHER set (Abort affects only `maxTxId`;
      `scanStep_abort`);
  * line 192 `offset := offset + decoded.totalLength.toUInt64`
      → `offset := s.offset + d.totalLength.toUInt64`
      (`analyzeWal_validLogEnd`);
  * line 182 `.ok none => scanning := false` — the fold stops exactly
      where `decodeStep` returns `none`; with fuel `bs.size + 1` the
      stopping point is the end of `prefixD` (`prefixD_step_none`).

Post-loop loser derivation (lines 193–196), against `losersOf`:
`for (tx, _) in hasUpdate.toList do if !committed.contains tx then
losers.insert tx ()` — membership in `losers` is exactly "some Update
record of `tx` and no Commit record of `tx`" (`losers_mem_iff`); the
arbitrary `HashMap` iteration order does not affect the SET, only the
order of insertion. The returned record (lines 197–200) is
`toAnalysis (scanBytes bs)` with the field correspondence in
`analyzeWal_correspondence`.

FUEL (what `Model.decodeValidPrefix`'s `bs.size + 1` is owed):
`decodePrefixD_record_eq` (the record projection of
`decodePrefixD`), `decodePrefixFuel_length_le` (a prefix has at most
`bs.size + 1` records, since every `totalLength ≥ logRecordMinSize = 25`),
and `decodePrefixFuel_stable`: once the fuel reaches the prefix length,
further fuel changes nothing. `decodeValidPrefix bs` therefore really is
the whole decodable prefix.

TILING AND THE TORN TAIL: `decodePrefixD_tiles` — the first
`recEndD (prefixD bs)` bytes of `bs` are exactly the concatenation of
the records' `encodeLogRecord` (using the codec converse
`encodeLogRecord_of_decode`); `recEndD_le` — that end is at most
`bs.size`; `decodePrefixD_step_none_of_length_lt` / `prefixD_step_none` — the
bytes from there on do NOT decode (so the prefix is maximal in the
strong sense: the scanning loop stops there). No claim is made about
CRC detection power (TODO-PROOF.md risk (3)): "does not decode" is the
whole formal content of the torn tail.

KNOWN GAPS (none hidden):
(1) `readRecordAt`'s `.error e` (I/O failure) branch has no pure
    counterpart; `analyzeWal` propagates it, this file has no analogue.
    Real file reads returning the queried bytes is Stage 5/6 refinement.
(2) `Std.HashMap` vs the `List TxId` used inside `ScanState`: only
    membership is compared (`txSet_contains`, `analyzeWal_*`); equal
    membership is all the analysis exposes. The output maps are built by
    `txSet` (a `foldl` of `insert`), and the theorems state
    `contains`-equivalence with the pure sets, not `HashMap` equality.
(3) `analyzeWal` adds `decoded.totalLength.toUInt64` in wrapping
    `UInt64` arithmetic. `analyzeWal_validLogEnd` states
    `offset = recEndU prefixD`, and `recEndU_eq_toUInt64` identifies
    that with `(recEndD prefixD).toUInt64`; the no-wrap form
    `offset.toNat = recEndD prefixD` (`analyzeWal_validLogEnd_toNat`)
    carries the explicit hypothesis `bs.size < 2^64` (Lean's
    `ByteArray.size` is an unbounded `Nat`, so the bound is not free),
    which every real file satisfies. This is the standard
    "`toNat` of the fold" gap, recorded rather than assumed away.
(4) No `IO`, no mutex, no scheduler: this is a pure-`ByteArray`
    characterization of the analysis phase only (phases 2–3, redo/undo,
    are other Stage 5 items). Nothing here claims that a real run of
    `Db.open` executes it.
-/
import Proofs.Model
import Proofs.LsnWal
import Proofs.LogRecordCodec

namespace JomoDB.Proofs

open JomoDB
open JomoDB.Proofs.Model

-- ------------------------------------------------------------------
-- Decoding the valid prefix, retaining the consumed lengths
-- ------------------------------------------------------------------

/-- One `readRecordAt` success: the decoded record and the remaining
bytes. `none` is `readRecordAt`'s `.ok none` (the torn tail). -/
def decodeStep (bs : ByteArray) : Option (DecodedRecord × ByteArray) :=
  match decodeLogRecord bs with
  | .error _ => none
  | .ok d => some (d, bs.extract d.totalLength bs.size)

/-- The decoded records of the first `fuel` successful steps — the
pure mirror of `analyzeWal`'s scan, keeping `totalLength`. -/
def decodePrefixD : Nat → ByteArray → List DecodedRecord
  | 0, _ => []
  | fuel + 1, bs =>
      match decodeStep bs with
      | none => []
      | some (d, rest) => d :: decodePrefixD fuel rest

/-- The bytes remaining after `fuel` steps (the current `offset`'s
suffix, at the end of the fold). -/
def decodeRestD : Nat → ByteArray → ByteArray
  | 0, bs => bs
  | fuel + 1, bs =>
      match decodeStep bs with
      | none => bs
      | some (_, rest) => decodeRestD fuel rest

/-- The decoded form of `Model.decodeValidPrefix`. -/
def prefixD (bs : ByteArray) : List DecodedRecord :=
  decodePrefixD (bs.size + 1) bs

/-- Sum of the records' consumed lengths (`validLogEnd` in `Nat`). -/
def recEndD (recs : List DecodedRecord) : Nat :=
  (recs.map (fun d => d.totalLength)).sum

/-- The records' encodings, concatenated (`bs.extract 0 validLogEnd`). -/
def encCat (recs : List DecodedRecord) : ByteArray :=
  recs.foldl (fun acc d => acc ++ encodeLogRecord d.record) ByteArray.empty

-- ------------------------------------------------------------------
-- Elementary facts about `decodeLogRecord`'s accepted values
-- ------------------------------------------------------------------

/-- Every accepted decode records the length field it parsed. -/
theorem decodeLogRecord_total_eq {bs : ByteArray} {d : DecodedRecord}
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
  · split at h
    · split at h
      · split at h
        · exact (congrArg DecodedRecord.totalLength (Except.ok.inj h)).symm
        · cases h
      · cases h
    · split at h
      · split at h
        · exact (congrArg DecodedRecord.totalLength (Except.ok.inj h)).symm
        · cases h
      · cases h
    · split at h
      · exact (congrArg DecodedRecord.totalLength (Except.ok.inj h)).symm
      · cases h
    · split at h
      · exact (congrArg DecodedRecord.totalLength (Except.ok.inj h)).symm
      · cases h

/-- An accepted decode's length is at least the minimum record size. -/
theorem decodeLogRecord_total_ge {bs : ByteArray} {d : DecodedRecord}
    (h : decodeLogRecord bs = .ok d) :
    logRecordMinSize ≤ d.totalLength := by
  have horig := h
  simp only [decodeLogRecord] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hbd
  have h1 : logRecordMinSize ≤ (loadU32 bs 0).toNat := by
    have hf : (decide ((loadU32 bs 0).toNat < logRecordMinSize) ||
        decide ((loadU32 bs 0).toNat > bs.size)) = false :=
      Bool.eq_false_iff.mpr hbd
    obtain ⟨hf1, _⟩ := Bool.or_eq_false_iff.mp hf
    have := decide_eq_false_iff_not.mp hf1
    omega
  rw [decodeLogRecord_total_eq horig]
  exact h1

/-- An accepted decode's length is at most the bytes it was read from. -/
theorem decodeLogRecord_total_le {bs : ByteArray} {d : DecodedRecord}
    (h : decodeLogRecord bs = .ok d) :
    d.totalLength ≤ bs.size := by
  have horig := h
  simp only [decodeLogRecord] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hbd
  have h1 : (loadU32 bs 0).toNat ≤ bs.size := by
    have hf : (decide ((loadU32 bs 0).toNat < logRecordMinSize) ||
        decide ((loadU32 bs 0).toNat > bs.size)) = false :=
      Bool.eq_false_iff.mpr hbd
    obtain ⟨_, hf2⟩ := Bool.or_eq_false_iff.mp hf
    have := decide_eq_false_iff_not.mp hf2
    omega
  rw [decodeLogRecord_total_eq horig]
  exact h1

-- ------------------------------------------------------------------
-- The record projection and fuel sufficiency
-- ------------------------------------------------------------------

/-- `decodePrefixD` is the `DecodedRecord`-carrying version of
`Model.decodePrefixFuel`. -/
theorem decodePrefixD_record_eq (n : Nat) (bs : ByteArray) :
    (decodePrefixD n bs).map (fun d => d.record) = decodePrefixFuel n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases hdec : decodeLogRecord bs with
    | error e =>
      simp [decodePrefixD, decodeStep, decodePrefixFuel, hdec]
    | ok d =>
      simp [decodePrefixD, decodeStep, decodePrefixFuel, hdec, ih]

theorem decodePrefixD_length_eq (n : Nat) (bs : ByteArray) :
    (decodePrefixD n bs).length = (decodePrefixFuel n bs).length := by
  rw [← decodePrefixD_record_eq, List.length_map]

/-- Fuel beyond the current prefix changes nothing (same bytes). -/
theorem decodePrefixFuel_take {n m : Nat} (h : n ≤ m) (bs : ByteArray) :
    decodePrefixFuel n bs = (decodePrefixFuel m bs).take n := by
  induction n generalizing m bs with
  | zero => simp [decodePrefixFuel]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ k =>
      have hnk : n ≤ k := by omega
      cases hdec : decodeLogRecord bs with
      | error e => simp [decodePrefixFuel, hdec]
      | ok d =>
        simp [decodePrefixFuel, hdec, ih hnk (bs.extract d.totalLength bs.size)]

/-- A decodable prefix has at most `bs.size + 1` records (every
accepted record consumes at least `logRecordMinSize = 25 > 0` bytes). -/
theorem decodePrefixFuel_length_le (n : Nat) (bs : ByteArray) :
    (decodePrefixFuel n bs).length ≤ bs.size + 1 := by
  induction n generalizing bs with
  | zero => simp [decodePrefixFuel]
  | succ n ih =>
    cases hdec : decodeLogRecord bs with
    | error e => simp [decodePrefixFuel, hdec]
    | ok d =>
      have hge : 1 ≤ d.totalLength := by
        have hg := decodeLogRecord_total_ge hdec
        have hmin : logRecordMinSize = 25 := rfl
        omega
      have hle := decodeLogRecord_total_le hdec
      have hsize : (bs.extract d.totalLength bs.size).size = bs.size - d.totalLength := by
        rw [ByteArray.size_extract, Nat.min_self]
      have hrec := ih (bs.extract d.totalLength bs.size)
      rw [hsize] at hrec
      simp only [decodePrefixFuel, hdec, List.length_cons]
      omega

theorem decodePrefixD_length_le (n : Nat) (bs : ByteArray) :
    (decodePrefixD n bs).length ≤ bs.size + 1 := by
  rw [decodePrefixD_length_eq]
  exact decodePrefixFuel_length_le n bs

theorem decodeValidPrefix_length_le (bs : ByteArray) :
    (decodeValidPrefix bs).length ≤ bs.size + 1 :=
  decodePrefixFuel_length_le (bs.size + 1) bs

/-- FUEL SUFFICIENCY: once the fuel covers the number of records in the
valid prefix, `decodePrefixFuel` is that prefix. This is what makes
`decodeValidPrefix`'s `bs.size + 1` fuel honest. -/
theorem decodePrefixFuel_stable (n : Nat) (bs : ByteArray)
    (h : (decodeValidPrefix bs).length ≤ n) :
    decodePrefixFuel n bs = decodeValidPrefix bs := by
  by_cases hn : n ≤ bs.size + 1
  · have h' : (decodePrefixFuel (bs.size + 1) bs).length ≤ n := h
    rw [decodePrefixFuel_take hn bs]
    exact List.take_of_length_le h'
  · have hN : bs.size + 1 ≤ n := by omega
    show decodePrefixFuel n bs = decodePrefixFuel (bs.size + 1) bs
    rw [decodePrefixFuel_take hN bs]
    rw [List.take_of_length_le (decodePrefixFuel_length_le n bs)]

-- ------------------------------------------------------------------
-- Tiling: the prefix is a genuine byte decomposition
-- ------------------------------------------------------------------

theorem recEndD_cons (d : DecodedRecord) (ds : List DecodedRecord) :
    recEndD (d :: ds) = d.totalLength + recEndD ds := by
  simp [recEndD]

theorem foldl_append_encCat (acc : ByteArray) (ds : List DecodedRecord) :
    ds.foldl (fun acc d => acc ++ encodeLogRecord d.record) acc
      = acc ++ encCat ds := by
  induction ds generalizing acc with
  | nil => simp [encCat]
  | cons d ds ih =>
    simp only [encCat, List.foldl_cons]
    rw [ih (acc ++ encodeLogRecord d.record),
      ih (ByteArray.empty ++ encodeLogRecord d.record), ByteArray.append_assoc,
      ByteArray.empty_append]

theorem encCat_cons (d : DecodedRecord) (ds : List DecodedRecord) :
    encCat (d :: ds) = encodeLogRecord d.record ++ encCat ds := by
  simp only [encCat, List.foldl_cons]
  rw [foldl_append_encCat (ByteArray.empty ++ encodeLogRecord d.record) ds,
    ByteArray.empty_append]
  rfl

/-- The consumed lengths fit in the byte string. -/
theorem recEndD_le (n : Nat) (bs : ByteArray) :
    recEndD (decodePrefixD n bs) ≤ bs.size := by
  induction n generalizing bs with
  | zero => simp [decodePrefixD, recEndD]
  | succ n ih =>
    cases hdec : decodeLogRecord bs with
    | error e =>
      have hnil : decodePrefixD (n + 1) bs = [] := by
        simp [decodePrefixD, decodeStep, hdec]
      simp [hnil, recEndD]
    | ok d =>
      have hle := decodeLogRecord_total_le hdec
      have hsize : (bs.extract d.totalLength bs.size).size = bs.size - d.totalLength := by
        rw [ByteArray.size_extract, Nat.min_self]
      have hpred : decodePrefixD (n + 1) bs =
          d :: decodePrefixD n (bs.extract d.totalLength bs.size) := by
        simp [decodePrefixD, decodeStep, hdec]
      rw [hpred, recEndD_cons]
      have hrec := ih (bs.extract d.totalLength bs.size)
      rw [hsize] at hrec
      omega

/-- `(b.extract i b.size).extract 0 n = b.extract i (i + n)` when the
slice stays in bounds. -/
theorem extract_extract_zero (b : ByteArray) {i n : Nat} (hi : i ≤ b.size)
    (h : n ≤ b.size - i) :
    (b.extract i b.size).extract 0 n = b.extract i (i + n) := by
  rw [ByteArray.extract_extract]
  have hmin : min (i + n) b.size = i + n := by
    rw [Nat.min_eq_left]
    omega
  rw [hmin, Nat.add_zero]

/-- TILING: the first `recEndD (prefixD bs)` bytes are exactly the
concatenation of the accepted records' encodings
(`encodeLogRecord_of_decode`, the codec converse). -/
theorem decodePrefixD_tiles (n : Nat) (bs : ByteArray) :
    bs.extract 0 (recEndD (decodePrefixD n bs)) = encCat (decodePrefixD n bs) := by
  induction n generalizing bs with
  | zero =>
    simp [decodePrefixD, recEndD, encCat]
  | succ n ih =>
    cases hdec : decodeLogRecord bs with
    | error e =>
      have hnil : decodePrefixD (n + 1) bs = [] := by
        simp [decodePrefixD, decodeStep, hdec]
      simp [hnil, recEndD, encCat]
    | ok d =>
      have hle := decodeLogRecord_total_le hdec
      have hS : recEndD (decodePrefixD n (bs.extract d.totalLength bs.size)) ≤
          bs.size - d.totalLength := by
        have h := recEndD_le n (bs.extract d.totalLength bs.size)
        rw [ByteArray.size_extract, Nat.min_self] at h
        exact h
      have hpred : decodePrefixD (n + 1) bs =
          d :: decodePrefixD n (bs.extract d.totalLength bs.size) := by
        simp [decodePrefixD, decodeStep, hdec]
      have ih' := ih (bs.extract d.totalLength bs.size)
      have henc : encodeLogRecord d.record = bs.extract 0 d.totalLength :=
        encodeLogRecord_of_decode hdec
      rw [hpred, recEndD_cons, encCat_cons, henc, ← ih']
      rw [extract_extract_zero bs hle hS]
      rw [ByteArray.extract_append_extract (i := 0) (j := d.totalLength)
        (k := d.totalLength + recEndD (decodePrefixD n
          (bs.extract d.totalLength bs.size)))]
      rw [Nat.zero_min, Nat.max_eq_right (by omega)]

/-- The prefix of the full valid prefix (fuel `bs.size + 1`). -/
theorem prefixD_tiles (bs : ByteArray) :
    bs.extract 0 (recEndD (prefixD bs)) = encCat (prefixD bs) :=
  decodePrefixD_tiles (bs.size + 1) bs

theorem prefixD_le (bs : ByteArray) : recEndD (prefixD bs) ≤ bs.size :=
  recEndD_le (bs.size + 1) bs

theorem prefixD_record_eq (bs : ByteArray) :
    (prefixD bs).map (fun d => d.record) = decodeValidPrefix bs :=
  decodePrefixD_record_eq (bs.size + 1) bs

/-- Where the prefix scanner has got to: the remaining suffix. -/
theorem decodeRestD_eq_extract (n : Nat) (bs : ByteArray) :
    decodeRestD n bs = bs.extract (recEndD (decodePrefixD n bs)) bs.size := by
  induction n generalizing bs with
  | zero => simp [decodeRestD, decodePrefixD, recEndD, ByteArray.extract_zero_size]
  | succ n ih =>
    cases hdec : decodeLogRecord bs with
    | error e =>
      have hnil : decodePrefixD (n + 1) bs = [] := by
        simp [decodePrefixD, decodeStep, hdec]
      simp [decodeRestD, decodeStep, hdec, hnil, recEndD, ByteArray.extract_zero_size]
    | ok d =>
      have hle := decodeLogRecord_total_le hdec
      have hpred : decodePrefixD (n + 1) bs =
          d :: decodePrefixD n (bs.extract d.totalLength bs.size) := by
        simp [decodePrefixD, decodeStep, hdec]
      have hrest : decodeRestD (n + 1) bs =
          decodeRestD n (bs.extract d.totalLength bs.size) := by
        simp [decodeRestD, decodeStep, hdec]
      have hS : recEndD (decodePrefixD n (bs.extract d.totalLength bs.size)) ≤
          bs.size - d.totalLength := by
        have h := recEndD_le n (bs.extract d.totalLength bs.size)
        rw [ByteArray.size_extract, Nat.min_self] at h
        exact h
      rw [hrest, ih, hpred, recEndD_cons]
      rw [show (bs.extract d.totalLength bs.size).size = bs.size - d.totalLength by
        rw [ByteArray.size_extract, Nat.min_self]]
      rw [ByteArray.extract_extract]
      rw [Nat.add_comm d.totalLength (bs.size - d.totalLength),
        Nat.sub_add_cancel hle, Nat.min_self]

/-- Each accepted record consumes at least one byte, so the record count
is bounded by the consumed length. -/
theorem decodePrefixD_length_le_recEnd (n : Nat) (bs : ByteArray) :
    (decodePrefixD n bs).length ≤ recEndD (decodePrefixD n bs) := by
  induction n generalizing bs with
  | zero => simp [decodePrefixD, recEndD]
  | succ n ih =>
    cases hdec : decodeLogRecord bs with
    | error e => simp [decodePrefixD, decodeStep, hdec, recEndD]
    | ok d =>
      have hge : 1 ≤ d.totalLength := by
        have hg := decodeLogRecord_total_ge hdec
        have hmin : logRecordMinSize = 25 := rfl
        omega
      have hpred : decodePrefixD (n + 1) bs =
          d :: decodePrefixD n (bs.extract d.totalLength bs.size) := by
        simp [decodePrefixD, decodeStep, hdec]
      rw [hpred, List.length_cons, recEndD_cons]
      have hrec := ih (bs.extract d.totalLength bs.size)
      omega

/-- A scan that stops before using all its fuel stopped because the next
bytes do not decode (not because the fuel ran out). -/
theorem decodePrefixD_step_none_of_length_lt (n : Nat) (bs : ByteArray)
    (h : (decodePrefixD n bs).length < n) :
    decodeStep (decodeRestD n bs) = none := by
  induction n generalizing bs with
  | zero => simp [decodePrefixD] at h
  | succ n ih =>
    cases hstep : decodeStep bs with
    | none =>
      have hsame : decodeRestD (n + 1) bs = bs := by simp [decodeRestD, hstep]
      rw [hsame]
      exact hstep
    | some p =>
      obtain ⟨d, rest⟩ := p
      have hpred : decodePrefixD (n + 1) bs = d :: decodePrefixD n rest := by
        simp [decodePrefixD, hstep]
      have hrest : decodeRestD (n + 1) bs = decodeRestD n rest := by
        simp [decodeRestD, hstep]
      rw [hpred, List.length_cons] at h
      rw [hrest]
      exact ih rest (by omega)

/-- THE PREFIX IS MAXIMAL: the bytes after `validLogEnd` do not decode.
This is the pure content of `analyzeWal`'s `.ok none => scanning := false`
stop (the `.ok none` of `readRecordAt`, see the file header). -/
theorem prefixD_step_none (bs : ByteArray) :
    decodeStep (bs.extract (recEndD (prefixD bs)) bs.size) = none := by
  have hlen : (decodePrefixD (bs.size + 1) bs).length < bs.size + 1 := by
    have h1 := decodePrefixD_length_le_recEnd (bs.size + 1) bs
    have h2 := recEndD_le (bs.size + 1) bs
    omega
  have h := decodePrefixD_step_none_of_length_lt (bs.size + 1) bs hlen
  simpa [prefixD, decodeRestD_eq_extract] using h

/-- The same fact as an explicit failed decode: some error is what the
scan sees at `validLogEnd` (risk (3): no claim about which corruption). -/
theorem prefixD_stops (bs : ByteArray) :
    ∃ e : ErrorState,
      decodeLogRecord (bs.extract (recEndD (prefixD bs)) bs.size) = .error e := by
  have h := prefixD_step_none bs
  unfold decodeStep at h
  cases hdec : decodeLogRecord (bs.extract (recEndD (prefixD bs)) bs.size) with
  | error e => exact ⟨e, rfl⟩
  | ok d =>
    rw [hdec] at h
    exact absurd h (by simp)

-- ------------------------------------------------------------------
-- The analysis loop as a pure fold
-- ------------------------------------------------------------------

/-- The five loop variables of `analyzeWal` (lines 172–177); `hasUpdate`
and `committed` are the SETS that the code's `Std.HashMap`s represent
(membership is all the analysis exposes; see GAP (2)). -/
structure ScanState where
  offset : UInt64 := 0
  maxTxId : UInt64 := 0
  lastCheckpoint : UInt64 := 0
  hasUpdate : List TxId := []
  committed : List TxId := []

/-- One iteration of the loop body (lines 184–192), verbatim: the
`lastCheckpoint` update reads the record's START offset, and the
Commit/Update arms are an `else if` (a Commit record never reaches the
Update arm). -/
def scanStep (s : ScanState) (d : DecodedRecord) : ScanState :=
  { offset := s.offset + d.totalLength.toUInt64
    maxTxId := max s.maxTxId d.record.txId
    lastCheckpoint := if d.record.type == .Checkpoint then s.offset else s.lastCheckpoint
    hasUpdate := if d.record.type == .Commit then s.hasUpdate
      else if d.record.type == .Update then d.record.txId :: s.hasUpdate
      else s.hasUpdate
    committed := if d.record.type == .Commit then d.record.txId :: s.committed
      else s.committed }

/-- `analyzeWal`'s loop over the decoded record list. -/
def scanRecords (recs : List DecodedRecord) : ScanState :=
  recs.foldl scanStep {}

/-- `analyzeWal`'s loop over the valid prefix of the WAL bytes. -/
def scanBytes (bs : ByteArray) : ScanState :=
  scanRecords (prefixD bs)

/-- The `offset` fold in `UInt64`, i.e. `validLogEnd`. -/
def recEndU (recs : List DecodedRecord) : UInt64 :=
  recs.foldl (fun acc d => acc + d.totalLength.toUInt64) 0

theorem recEndU_fold_acc (acc : UInt64) (ds : List DecodedRecord) :
    ds.foldl (fun acc d => acc + d.totalLength.toUInt64) acc
      = acc + recEndU ds := by
  induction ds generalizing acc with
  | nil => simp [recEndU]
  | cons d ds ih =>
    simp only [recEndU, List.foldl_cons]
    rw [ih (acc + d.totalLength.toUInt64), UInt64.zero_add, ih (d.totalLength.toUInt64),
      UInt64.add_assoc]

theorem recEndU_cons (d : DecodedRecord) (ds : List DecodedRecord) :
    recEndU (d :: ds) = d.totalLength.toUInt64 + recEndU ds := by
  have h := recEndU_fold_acc d.totalLength.toUInt64 ds
  simpa [recEndU, List.foldl_cons, UInt64.zero_add] using h

theorem recEndU_nil : recEndU [] = 0 := rfl

/-- The `UInt64` fold agrees with the `Nat` sum (mod 2^64; `toUInt64` is
`ofNat`). -/
theorem recEndU_eq_toUInt64 (recs : List DecodedRecord) :
    recEndU recs = (recEndD recs).toUInt64 := by
  induction recs with
  | nil => simp [recEndU, recEndD]
  | cons d ds ih =>
    rw [recEndU_cons, recEndD_cons, ih]
    apply UInt64.toNat_inj.mp
    show ((UInt64.ofNat d.totalLength).toNat + (UInt64.ofNat (recEndD ds)).toNat) % 2 ^ 64
      = (UInt64.ofNat (d.totalLength + recEndD ds)).toNat
    simp only [UInt64.toNat_ofNat']
    omega

/-- Below `2^64` the fold is the plain `Nat` sum (no wrap). -/
theorem recEndU_toNat_eq (recs : List DecodedRecord) (h : recEndD recs < 2 ^ 64) :
    (recEndU recs).toNat = recEndD recs := by
  rw [recEndU_eq_toUInt64]
  show (UInt64.ofNat (recEndD recs)).toNat = recEndD recs
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

/-- The loop's `offset` after `recs`. -/
theorem scanFold_offset (recs : List DecodedRecord) (s : ScanState) :
    (recs.foldl scanStep s).offset = s.offset + recEndU recs := by
  induction recs generalizing s with
  | nil => simp [recEndU]
  | cons d ds ih =>
    rw [List.foldl_cons, ih, recEndU_cons]
    show s.offset + d.totalLength.toUInt64 + recEndU ds =
      s.offset + (d.totalLength.toUInt64 + recEndU ds)
    rw [UInt64.add_assoc]

/-- The loop's `maxTxId` after `recs` is exactly `LsnWal`'s `maxTxIdOf`
fold (no redefinition: the `foldMaxFrom`/`maxTxIdOf` lemmas apply). -/
theorem scanFold_maxTxId (recs : List DecodedRecord) (s : ScanState) :
    (recs.foldl scanStep s).maxTxId =
      foldMaxFrom s.maxTxId (recs.map (fun d => d.record)) := by
  induction recs generalizing s with
  | nil => simp [foldMaxFrom]
  | cons d ds ih =>
    rw [List.foldl_cons, ih, List.map_cons, foldMaxFrom_cons]
    rfl

-- ------------------------------------------------------------------
-- What the loop records about each record type
-- ------------------------------------------------------------------

/-- Membership in `hasUpdate` after one step: exactly the Update records
(Commit never reaches the `else if`, Checkpoint/Abort are neither). -/
theorem scanStep_hasUpdate_mem (s : ScanState) (d : DecodedRecord) (tx : TxId) :
    tx ∈ (scanStep s d).hasUpdate ↔
      tx ∈ s.hasUpdate ∨ (d.record.type = .Update ∧ d.record.txId = tx) := by
  cases ht : d.record.type with
  | Update =>
    have hc : (LogRecordType.Update == LogRecordType.Commit) = false := by decide
    simp [scanStep, ht, hc]
    constructor
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
  | Commit =>
    simp [scanStep, ht]
  | Abort =>
    have hc : (LogRecordType.Abort == LogRecordType.Commit) = false := by decide
    have hu : (LogRecordType.Abort == LogRecordType.Update) = false := by decide
    simp [scanStep, ht, hc, hu]
  | Checkpoint =>
    have hc : (LogRecordType.Checkpoint == LogRecordType.Commit) = false := by decide
    have hu : (LogRecordType.Checkpoint == LogRecordType.Update) = false := by decide
    simp [scanStep, ht, hc, hu]

/-- Membership in `committed` after one step: exactly the Commit
records. -/
theorem scanStep_committed_mem (s : ScanState) (d : DecodedRecord) (tx : TxId) :
    tx ∈ (scanStep s d).committed ↔
      tx ∈ s.committed ∨ (d.record.type = .Commit ∧ d.record.txId = tx) := by
  cases ht : d.record.type with
  | Update =>
    have hc : (LogRecordType.Update == LogRecordType.Commit) = false := by decide
    simp [scanStep, ht, hc]
  | Commit =>
    simp [scanStep, ht]
    constructor
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
  | Abort =>
    have hc : (LogRecordType.Abort == LogRecordType.Commit) = false := by decide
    simp [scanStep, ht, hc]
  | Checkpoint =>
    have hc : (LogRecordType.Checkpoint == LogRecordType.Commit) = false := by decide
    simp [scanStep, ht, hc]

/-- `Abort` records enter neither `hasUpdate` nor `committed` (they
affect only `maxTxId`). -/
theorem scanStep_abort (s : ScanState) (d : DecodedRecord)
    (h : d.record.type = .Abort) :
    (scanStep s d).hasUpdate = s.hasUpdate ∧
      (scanStep s d).committed = s.committed := by
  have hc : (LogRecordType.Abort == LogRecordType.Commit) = false := by decide
  have hu : (LogRecordType.Abort == LogRecordType.Update) = false := by decide
  refine ⟨?_, ?_⟩ <;> simp [scanStep, h, hc, hu]

/-- Fold form of `scanStep_hasUpdate_mem`, phrased with `List.any`. -/
theorem scanFold_hasUpdate_any (recs : List DecodedRecord) (s : ScanState)
    (tx : TxId) :
    tx ∈ (recs.foldl scanStep s).hasUpdate ↔
      tx ∈ s.hasUpdate ∨
        recs.any (fun d =>
          (d.record.type == .Update) && (d.record.txId == tx)) = true := by
  induction recs generalizing s with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, ih (scanStep s d), scanStep_hasUpdate_mem]
    rw [List.any_cons, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- `hasUpdate` membership over a list: a record with type `Update` and
that txId. -/
theorem scanFold_hasUpdate_mem (recs : List DecodedRecord) (s : ScanState)
    (tx : TxId) :
    tx ∈ (recs.foldl scanStep s).hasUpdate ↔
      tx ∈ s.hasUpdate ∨
        ∃ d ∈ recs, d.record.type = .Update ∧ d.record.txId = tx := by
  rw [scanFold_hasUpdate_any, List.any_eq_true]
  constructor
  · rintro (h | ⟨d, hd, hb⟩)
    · exact Or.inl h
    · rw [Bool.and_eq_true] at hb
      exact Or.inr ⟨d, hd, beq_iff_eq.mp hb.1, beq_iff_eq.mp hb.2⟩
  · rintro (h | ⟨d, hd, ht, htx⟩)
    · exact Or.inl h
    · refine Or.inr ⟨d, hd, ?_⟩
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      exact ⟨ht, htx⟩

/-- Fold form of `scanStep_committed_mem`, phrased with `List.any`. -/
theorem scanFold_committed_any (recs : List DecodedRecord) (s : ScanState)
    (tx : TxId) :
    tx ∈ (recs.foldl scanStep s).committed ↔
      tx ∈ s.committed ∨
        recs.any (fun d =>
          (d.record.type == .Commit) && (d.record.txId == tx)) = true := by
  induction recs generalizing s with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, ih (scanStep s d), scanStep_committed_mem]
    rw [List.any_cons, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- `committed` membership over a list: a record with type `Commit` and
that txId. -/
theorem scanFold_committed_mem (recs : List DecodedRecord) (s : ScanState)
    (tx : TxId) :
    tx ∈ (recs.foldl scanStep s).committed ↔
      tx ∈ s.committed ∨
        ∃ d ∈ recs, d.record.type = .Commit ∧ d.record.txId = tx := by
  rw [scanFold_committed_any, List.any_eq_true]
  constructor
  · rintro (h | ⟨d, hd, hb⟩)
    · exact Or.inl h
    · rw [Bool.and_eq_true] at hb
      exact Or.inr ⟨d, hd, beq_iff_eq.mp hb.1, beq_iff_eq.mp hb.2⟩
  · rintro (h | ⟨d, hd, ht, htx⟩)
    · exact Or.inl h
    · refine Or.inr ⟨d, hd, ?_⟩
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      exact ⟨ht, htx⟩

theorem scanRecords_hasUpdate_mem (recs : List DecodedRecord) (tx : TxId) :
    tx ∈ (scanRecords recs).hasUpdate ↔
      ∃ d ∈ recs, d.record.type = .Update ∧ d.record.txId = tx := by
  rw [scanRecords, scanFold_hasUpdate_mem]
  simp

theorem scanRecords_committed_mem (recs : List DecodedRecord) (tx : TxId) :
    tx ∈ (scanRecords recs).committed ↔
      ∃ d ∈ recs, d.record.type = .Commit ∧ d.record.txId = tx := by
  rw [scanRecords, scanFold_committed_mem]
  simp

-- ------------------------------------------------------------------
-- The output maps and the loser set
-- ------------------------------------------------------------------

/-- The `Std.HashMap` a `List TxId` set stands for in the output (its
build order is immaterial: only `contains` is characterized). -/
def txSet (l : List TxId) : Std.HashMap TxId Unit :=
  l.foldl (fun m t => m.insert t ()) ∅

theorem foldl_insert_mem (l : List TxId) (m : Std.HashMap TxId Unit) (tx : TxId) :
    tx ∈ (l.foldl (fun m t => m.insert t ()) m) ↔ tx ∈ l ∨ tx ∈ m := by
  induction l generalizing m with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, ih (m.insert a ())]
    rw [Std.HashMap.mem_insert, List.mem_cons, beq_iff_eq]
    constructor
    · rintro (h | (h | h))
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem txSet_contains (l : List TxId) (tx : TxId) :
    (txSet l).contains tx = true ↔ tx ∈ l := by
  rw [Std.HashMap.contains_iff_mem, txSet, foldl_insert_mem]
  simp

/-- The loser derivation of lines 193–196: `hasUpdate` filtered by
`!committed.contains`. -/
def losersOf (s : ScanState) : List TxId :=
  s.hasUpdate.filter (fun tx => !((txSet s.committed).contains tx))

theorem losersOf_mem (s : ScanState) (tx : TxId) :
    tx ∈ losersOf s ↔
      tx ∈ s.hasUpdate ∧ (txSet s.committed).contains tx = false := by
  rw [losersOf, List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_cases hc : (txSet s.committed).contains tx = true
    · rw [hc] at h2
      exact absurd h2 (by simp)
    · exact Bool.eq_false_iff.mpr hc
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2]
    rfl

/-- THE LOSER SET: transactions with some Update record and no Commit
record in the prefix. -/
theorem losers_mem_iff (recs : List DecodedRecord) (tx : TxId) :
    tx ∈ losersOf (scanRecords recs) ↔
      (∃ d ∈ recs, d.record.type = .Update ∧ d.record.txId = tx) ∧
        ¬ (∃ d ∈ recs, d.record.type = .Commit ∧ d.record.txId = tx) := by
  rw [losersOf_mem, scanRecords_hasUpdate_mem]
  constructor
  · rintro ⟨hupd, hcf⟩
    refine ⟨hupd, ?_⟩
    intro hcommit
    have hct : (txSet (scanRecords recs).committed).contains tx = true := by
      rw [txSet_contains]
      exact (scanRecords_committed_mem recs tx).mpr hcommit
    rw [hct] at hcf
    exact absurd hcf (by simp)
  · rintro ⟨hupd, hnc⟩
    refine ⟨hupd, ?_⟩
    by_cases hct : (txSet (scanRecords recs).committed).contains tx = true
    · exact absurd ((scanRecords_committed_mem recs tx).mp ((txSet_contains (scanRecords recs).committed tx).mp hct)) hnc
    · exact Bool.eq_false_iff.mpr hct

-- ------------------------------------------------------------------
-- The last Checkpoint offset (D18 replay start)
-- ------------------------------------------------------------------

theorem scanStep_lastCheckpoint_ck (s : ScanState) (d : DecodedRecord)
    (h : d.record.type = .Checkpoint) :
    (scanStep s d).lastCheckpoint = s.offset := by
  have hc : (d.record.type == .Checkpoint) = true := beq_iff_eq.mpr h
  simp [scanStep, hc]

theorem scanFold_lastCheckpoint_noCk (recs : List DecodedRecord) (s : ScanState)
    (h : ∀ d ∈ recs, d.record.type ≠ .Checkpoint) :
    (recs.foldl scanStep s).lastCheckpoint = s.lastCheckpoint := by
  induction recs generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons]
    have hd : d.record.type ≠ .Checkpoint := h d (by simp)
    have hds : ∀ x ∈ ds, x.record.type ≠ .Checkpoint :=
      fun x hx => h x (by simp [hx])
    rw [ih (scanStep s d) hds]
    have hc : (d.record.type == .Checkpoint) = false := by
      by_cases hbb : (d.record.type == .Checkpoint) = true
      · exact absurd (beq_iff_eq.mp hbb) hd
      · exact Bool.eq_false_iff.mpr hbb
    simp [scanStep, hc]

/-- THE D18 REPLAY START: for a decomposition at the last Checkpoint
record (`q` holds no further Checkpoint), `lastCheckpointLsn` is the
offset where that record starts — the sum of the preceding records'
lengths. `p`'s own Checkpoints are irrelevant (later assignments win),
which is why only `q` needs the no-Checkpoint hypothesis. -/
theorem scanFold_lastCheckpoint_spec (p q : List DecodedRecord)
    (ck : DecodedRecord)
    (hck : ck.record.type = .Checkpoint)
    (hq : ∀ d ∈ q, d.record.type ≠ .Checkpoint) :
    ((p ++ ck :: q).foldl scanStep {}).lastCheckpoint = recEndU p := by
  rw [List.foldl_append, List.foldl_cons]
  rw [scanFold_lastCheckpoint_noCk q _ hq]
  rw [scanStep_lastCheckpoint_ck _ _ hck]
  rw [scanFold_offset]
  show ({} : ScanState).offset + recEndU p = recEndU p
  rw [show ({} : ScanState).offset = 0 from rfl, UInt64.zero_add]

/-- With no Checkpoint record at all, `lastCheckpointLsn` is 0. -/
theorem scanFold_lastCheckpoint_none (recs : List DecodedRecord)
    (h : ∀ d ∈ recs, d.record.type ≠ .Checkpoint) :
    (recs.foldl scanStep {}).lastCheckpoint = 0 := by
  rw [scanFold_lastCheckpoint_noCk recs {} h]

/-- Every list either has no Checkpoint, or splits at its LAST
Checkpoint (nothing after it in `q` is a Checkpoint). -/
theorem lastCheckpoint_cases (recs : List DecodedRecord) :
    (∀ d ∈ recs, d.record.type ≠ .Checkpoint) ∨
      ∃ p ck q, recs = p ++ ck :: q ∧ ck.record.type = .Checkpoint ∧
        (∀ d ∈ q, d.record.type ≠ .Checkpoint) := by
  induction recs with
  | nil => exact Or.inl (by simp)
  | cons d ds ih =>
    rcases ih with hnone | ⟨p, ck, q, hsplit, hck, hq⟩
    · by_cases hd : d.record.type = .Checkpoint
      · refine Or.inr ⟨[], d, ds, ?_, hd, hnone⟩
        simp
      · exact Or.inl (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hd
          · exact hnone x hx')
    · refine Or.inr ⟨d :: p, ck, q, ?_, hck, hq⟩
      rw [hsplit]
      simp

theorem scanBytes_lastCheckpoint_spec (bs : ByteArray)
    (p q : List DecodedRecord) (ck : DecodedRecord)
    (hsplit : prefixD bs = p ++ ck :: q)
    (hck : ck.record.type = .Checkpoint)
    (hq : ∀ d ∈ q, d.record.type ≠ .Checkpoint) :
    (scanBytes bs).lastCheckpoint = recEndU p := by
  rw [scanBytes, scanRecords, hsplit]
  exact scanFold_lastCheckpoint_spec p q ck hck hq

theorem scanBytes_lastCheckpoint_none (bs : ByteArray)
    (h : ∀ d ∈ prefixD bs, d.record.type ≠ .Checkpoint) :
    (scanBytes bs).lastCheckpoint = 0 := by
  rw [scanBytes, scanRecords]
  exact scanFold_lastCheckpoint_none _ h

theorem scanBytes_lastCheckpoint_cases (bs : ByteArray) :
    (scanBytes bs).lastCheckpoint = 0 ∨
      ∃ p ck q, prefixD bs = p ++ ck :: q ∧
        ck.record.type = .Checkpoint ∧
        (∀ d ∈ q, d.record.type ≠ .Checkpoint) ∧
        (scanBytes bs).lastCheckpoint = recEndU p := by
  rcases lastCheckpoint_cases (prefixD bs) with hnone | ⟨p, ck, q, hsplit, hck, hq⟩
  · exact Or.inl (scanBytes_lastCheckpoint_none bs hnone)
  · exact Or.inr ⟨p, ck, q, hsplit, hck, hq,
      scanBytes_lastCheckpoint_spec bs p q ck hsplit hck hq⟩

-- ------------------------------------------------------------------
-- The `WalAnalysis` correspondence
-- ------------------------------------------------------------------

/-- The `WalAnalysis` record `analyzeWal` returns (lines 197–200), with
`hasUpdate`/`committed` mapped to the `Std.HashMap`s the code builds. -/
def toAnalysis (s : ScanState) : WalAnalysis :=
  { validLogEnd := s.offset
    lastCheckpointLsn := s.lastCheckpoint
    maxTxId := s.maxTxId
    committed := txSet s.committed
    losers := txSet (losersOf s) }

theorem analyzeWal_validLogEnd (bs : ByteArray) :
    (toAnalysis (scanBytes bs)).validLogEnd = recEndU (prefixD bs) := by
  show (scanBytes bs).offset = recEndU (prefixD bs)
  rw [scanBytes, scanRecords, scanFold_offset]
  show ({} : ScanState).offset + recEndU (prefixD bs) = recEndU (prefixD bs)
  rw [show ({} : ScanState).offset = 0 from rfl, UInt64.zero_add]

/-- The no-wrap form of `validLogEnd` (GAP (3)): for any `ByteArray`
whose size fits `UInt64`, the offset fold is the plain `Nat` sum, and
that sum is at most the byte length. -/
theorem analyzeWal_validLogEnd_toNat (bs : ByteArray) (h : bs.size < 2 ^ 64) :
    (toAnalysis (scanBytes bs)).validLogEnd.toNat = recEndD (prefixD bs) := by
  rw [analyzeWal_validLogEnd]
  exact recEndU_toNat_eq (prefixD bs) (by have := prefixD_le bs; omega)

theorem analyzeWal_validLogEnd_le (bs : ByteArray) :
    recEndD (prefixD bs) ≤ bs.size :=
  prefixD_le bs

theorem prefixD_totalLength_sum (bs : ByteArray) :
    recEndD (prefixD bs) = ((prefixD bs).map (fun d => d.totalLength)).sum :=
  rfl

/-- The `validLogEnd` field as the sum of the accepted records' lengths
(the `Nat` form, under the no-wrap hypothesis of GAP (3)). -/
theorem analyzeWal_validLogEnd_toNat_eq_sum (bs : ByteArray)
    (h : bs.size < 2 ^ 64) :
    (toAnalysis (scanBytes bs)).validLogEnd.toNat
      = ((prefixD bs).map (fun d => d.totalLength)).sum := by
  rw [analyzeWal_validLogEnd_toNat bs h, prefixD_totalLength_sum]

/-- `maxTxId` is exactly `LsnWal`'s `maxTxIdOf` (definition reused, not
re-stated): every WAL txId is ≤ it and any bound on all ids bounds it
(`mem_txId_le_maxTxIdOf`, `maxTxIdOf_le_of_forall`). -/
theorem analyzeWal_maxTxId (bs : ByteArray) :
    (toAnalysis (scanBytes bs)).maxTxId =
      maxTxIdOf ((prefixD bs).map (fun d => d.record)) := by
  show (scanBytes bs).maxTxId = maxTxIdOf ((prefixD bs).map (fun d => d.record))
  rw [scanBytes, scanRecords, scanFold_maxTxId]
  rfl

/-- Every WAL txId in the prefix is at most the computed `maxTxId`
(`LsnWal.mem_txId_le_maxTxIdOf` on the reused `maxTxIdOf`). -/
theorem analyzeWal_maxTxId_ub (bs : ByteArray) (d : DecodedRecord)
    (hd : d ∈ prefixD bs) :
    d.record.txId ≤ (toAnalysis (scanBytes bs)).maxTxId := by
  rw [analyzeWal_maxTxId]
  exact mem_txId_le_maxTxIdOf (List.mem_map.mpr ⟨d, hd, rfl⟩)

/-- Leastness: any bound on the prefix's ids bounds the computed
`maxTxId` (`LsnWal.maxTxIdOf_le_of_forall`). -/
theorem analyzeWal_maxTxId_least (bs : ByteArray) (bound : TxId)
    (h : ∀ d ∈ prefixD bs, d.record.txId ≤ bound) :
    (toAnalysis (scanBytes bs)).maxTxId ≤ bound := by
  rw [analyzeWal_maxTxId]
  exact maxTxIdOf_le_of_forall (fun r hr => by
    rcases List.mem_map.mp hr with ⟨d, hd, hfd⟩
    rw [← hfd]
    exact h d hd)

/-- `committed.contains tx` is exactly "some Commit record of `tx` in the
prefix". -/
theorem analyzeWal_committed (bs : ByteArray) (tx : TxId) :
    (toAnalysis (scanBytes bs)).committed.contains tx = true ↔
      ∃ d ∈ prefixD bs, d.record.type = .Commit ∧ d.record.txId = tx := by
  show (txSet (scanRecords (prefixD bs)).committed).contains tx = true ↔ _
  rw [txSet_contains, scanRecords_committed_mem]

/-- `losers.contains tx` is exactly "some Update record of `tx` and no
Commit record of `tx`" (Abort records are in neither set). -/
theorem analyzeWal_losers (bs : ByteArray) (tx : TxId) :
    (toAnalysis (scanBytes bs)).losers.contains tx = true ↔
      (∃ d ∈ prefixD bs, d.record.type = .Update ∧ d.record.txId = tx) ∧
        ¬ (∃ d ∈ prefixD bs, d.record.type = .Commit ∧ d.record.txId = tx) := by
  show (txSet (losersOf (scanRecords (prefixD bs)))).contains tx = true ↔ _
  rw [txSet_contains, losers_mem_iff]

theorem analyzeWal_lastCheckpoint_none (bs : ByteArray)
    (h : ∀ d ∈ prefixD bs, d.record.type ≠ .Checkpoint) :
    (toAnalysis (scanBytes bs)).lastCheckpointLsn = 0 := by
  show (scanBytes bs).lastCheckpoint = 0
  exact scanBytes_lastCheckpoint_none bs h

theorem analyzeWal_lastCheckpoint_spec (bs : ByteArray)
    (p q : List DecodedRecord) (ck : DecodedRecord)
    (hsplit : prefixD bs = p ++ ck :: q)
    (hck : ck.record.type = .Checkpoint)
    (hq : ∀ d ∈ q, d.record.type ≠ .Checkpoint) :
    (toAnalysis (scanBytes bs)).lastCheckpointLsn = recEndU p := by
  show (scanBytes bs).lastCheckpoint = recEndU p
  exact scanBytes_lastCheckpoint_spec bs p q ck hsplit hck hq

theorem analyzeWal_lastCheckpoint_cases (bs : ByteArray) :
    (toAnalysis (scanBytes bs)).lastCheckpointLsn = 0 ∨
      ∃ p ck q, prefixD bs = p ++ ck :: q ∧
        ck.record.type = .Checkpoint ∧
        (∀ d ∈ q, d.record.type ≠ .Checkpoint) ∧
        (toAnalysis (scanBytes bs)).lastCheckpointLsn = recEndU p := by
  rcases scanBytes_lastCheckpoint_cases bs with h0 | ⟨p, ck, q, hsplit, hck, hq, hval⟩
  · exact Or.inl h0
  · exact Or.inr ⟨p, ck, q, hsplit, hck, hq, hval⟩

/-- `analyzeWal` CORRESPONDENCE (pure): all four computed fields over
the valid prefix. The tiling and maximality of the prefix are
`analyzeWal_prefix_tiles_and_stops` below. The `validLogEnd` field is
the `UInt64` length fold (GAP (3)); the no-wrap `Nat` form is
`analyzeWal_validLogEnd_toNat_eq_sum`. -/
theorem analyzeWal_correspondence (bs : ByteArray) :
    (toAnalysis (scanBytes bs)).validLogEnd = recEndU (prefixD bs) ∧
    (toAnalysis (scanBytes bs)).maxTxId =
      maxTxIdOf ((prefixD bs).map (fun d => d.record)) ∧
    (∀ tx, (toAnalysis (scanBytes bs)).committed.contains tx = true ↔
      ∃ d ∈ prefixD bs, d.record.type = .Commit ∧ d.record.txId = tx) ∧
    (∀ tx, (toAnalysis (scanBytes bs)).losers.contains tx = true ↔
      (∃ d ∈ prefixD bs, d.record.type = .Update ∧ d.record.txId = tx) ∧
        ¬ (∃ d ∈ prefixD bs, d.record.type = .Commit ∧ d.record.txId = tx)) ∧
    ((toAnalysis (scanBytes bs)).lastCheckpointLsn = 0 ∨
      ∃ p ck q, prefixD bs = p ++ ck :: q ∧
        ck.record.type = .Checkpoint ∧
        (∀ d ∈ q, d.record.type ≠ .Checkpoint) ∧
        (toAnalysis (scanBytes bs)).lastCheckpointLsn = recEndU p) ∧
    recEndD (prefixD bs) ≤ bs.size :=
  ⟨analyzeWal_validLogEnd bs, analyzeWal_maxTxId bs,
    analyzeWal_committed bs, analyzeWal_losers bs,
    analyzeWal_lastCheckpoint_cases bs, analyzeWal_validLogEnd_le bs⟩

/-- The four-byte-tiling statement in one place: the prefix's records
re-encode to exactly the first `recEndD` bytes, and the rest does not
decode. -/
theorem analyzeWal_prefix_tiles_and_stops (bs : ByteArray) :
    bs.extract 0 (recEndD (prefixD bs)) = encCat (prefixD bs) ∧
    recEndD (prefixD bs) ≤ bs.size ∧
    (prefixD bs).map (fun d => d.record) = decodeValidPrefix bs ∧
    decodeStep (bs.extract (recEndD (prefixD bs)) bs.size) = none :=
  ⟨prefixD_tiles bs, prefixD_le bs, prefixD_record_eq bs, prefixD_step_none bs⟩

end JomoDB.Proofs

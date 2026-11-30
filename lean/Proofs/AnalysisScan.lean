/-
Stage 5 — the pure fold-level facts about `Recovery.analyzeWal`'s
scalar outputs (TODO-PROOF.md, Stage 5).

WHAT THIS MODULE PROVES, AND AT WHAT LEVEL. `analyzeWal`
(`JomoDB/Recovery.lean`) is an `IO` while loop over the WAL file;
this module proves nothing about that loop's execution. What it
proves is the pure arithmetic content the loop's scalar outputs
have as functions of the decoded record prefix
`recs = decodeValidPrefix bs` (the model's name for the prefix,
`Proofs/Model.lean`):

  * `validLogEnd` — the byte offset just past the last decodable
    record — is the fold that starts at `0` and adds
    `(encodeLogRecord r).size` per record; its final value is
    `walByteLength recs` (Section 3, `ckptFold_fst`, together
    with `walByteLength_snoc`).
  * `maxTxId` is the fold `foldl (fun m r => max m r.txId) 0`,
    which is `maxTxIdOf recs` of `Proofs/LsnWal.lean` by
    definition (Section 4).
  * `lastCheckpointLsn` — the BYTE OFFSET of the last Checkpoint
    record's first byte, i.e. the offset accumulated BEFORE that
    record's own size is added — is `ckptOffset recs` below, and
    Section 3 proves the closed form
    `ckptOffset recs = walByteLength (recs.take (replayStart recs - 1))`:
    the byte length of everything before the last Checkpoint
    record. Here `replayStart` is the model's record-index form
    of the same point (index just past the last Checkpoint,
    `Proofs/Model.lean`, D18), characterised in Section 2.

The remaining step — tying the `IO` loop of `analyzeWal` (and
`readRecordAt`'s byte-level scan) to these folds over
`decodeValidPrefix bs` — is the Stage 5 refinement obligation
recorded in `Proofs/Model.lean`; Section 5 below takes the first
byte-level step (a fuelled offset scan equal to
`decodeValidPrefix`). Nothing here discharges the `IO` tie
itself.

All inductions over record lists are by SNOC induction
(append one record at the end), because `analyzeWal`'s scan and
every fold here process records in append order; Lean core has
no snoc induction principle, so Section 0 proves one.
-/
import Proofs.Model
import Proofs.LsnWal
import JomoDB.Recovery

namespace JomoDB.Proofs.AnalysisScan

open JomoDB
open JomoDB.Proofs.Model

-- ------------------------------------------------------------------
-- Section 0: snoc induction for lists.
-- ------------------------------------------------------------------

/-- Induction on a list by appending one element at the end:
to prove `P` for every list it suffices to prove it for `[]`
and to extend it across `l ++ [a]`. Proved through `reverse`:
cons induction on the reversed list is snoc induction on the
original. -/
theorem snoc_induction {α : Type} {P : List α → Prop}
    (h0 : P []) (hs : ∀ (l : List α) (a : α), P l → P (l ++ [a])) :
    ∀ l : List α, P l := by
  intro l
  have key : ∀ l : List α, P l.reverse := by
    intro l
    induction l with
    | nil => exact h0
    | cons a as ih =>
      rw [List.reverse_cons]
      exact hs as.reverse a ih
  have h := key l.reverse
  rwa [List.reverse_reverse] at h

-- ------------------------------------------------------------------
-- Section 1: `zipIdx` and `replayStart` under snoc.
-- ------------------------------------------------------------------

/-- (Deliverable 1.) `zipIdx` of a snoc: the appended record
gets index `l.length`, all earlier indices are unchanged.
Lean core already has `List.zipIdx_append`; this is its
singleton specialisation. -/
theorem zipIdx_append_singleton {α : Type} (l : List α) (r : α) :
    (l ++ [r]).zipIdx = l.zipIdx ++ [(r, l.length)] := by
  have h := @List.zipIdx_append α l [r] 0
  simpa using h

/-- (Deliverable 2.) One snoc step of `replayStart`: appending
a Checkpoint record moves the replay start just past it
(index `recs.length + 1`); appending any other record leaves
the replay start unchanged. -/
theorem replayStart_snoc (recs : List LogRecord) (r : LogRecord) :
    replayStart (recs ++ [r]) =
      if r.type == .Checkpoint then recs.length + 1
      else replayStart recs := by
  unfold replayStart
  rw [zipIdx_append_singleton, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

/-- The replay start never exceeds the record count (it is an
index into the list, or `0`). -/
theorem replayStart_le_length (recs : List LogRecord) :
    replayStart recs ≤ recs.length := by
  induction recs using snoc_induction with
  | h0 => exact Nat.zero_le _
  | hs l r ih =>
    rw [replayStart_snoc]
    by_cases hr : r.type = .Checkpoint
    · have hb : (r.type == .Checkpoint) = true := by rw [hr]; decide
      rw [ite_eq_left hb]
      simp
    · have hb : ¬ ((r.type == .Checkpoint) = true) :=
        fun h => hr (beq_iff_eq.mp h)
      rw [ite_eq_right hb]
      have hlen : (l ++ [r]).length = l.length + 1 := by simp
      omega

-- ------------------------------------------------------------------
-- Section 2: the specification of `replayStart`
-- (deliverable 3).
-- ------------------------------------------------------------------

/-- (Deliverable 3, main form.) Exactly one of two cases holds:
either there is no Checkpoint record at all and the replay
start is `0`, or `recs` decomposes as `pre ++ ck :: suf` where
`ck` is the LAST Checkpoint record — the replay start is
`pre.length + 1` (just past `ck`) and `suf`, the segment
recovery actually replays, contains no Checkpoint. -/
theorem replayStart_spec (recs : List LogRecord) :
    (replayStart recs = 0 ∧ ∀ r ∈ recs, r.type ≠ .Checkpoint) ∨
    (∃ pre ck suf, recs = pre ++ ck :: suf ∧
      ck.type = .Checkpoint ∧
      replayStart recs = pre.length + 1 ∧
      ∀ r ∈ suf, r.type ≠ .Checkpoint) := by
  induction recs using snoc_induction with
  | h0 => exact Or.inl ⟨rfl, by simp⟩
  | hs l r ih =>
    rw [replayStart_snoc]
    by_cases hr : r.type = .Checkpoint
    · have hb : (r.type == .Checkpoint) = true := by rw [hr]; decide
      rw [ite_eq_left hb]
      exact Or.inr ⟨l, r, [], rfl, hr, rfl, by simp⟩
    · have hb : ¬ ((r.type == .Checkpoint) = true) :=
        fun h => hr (beq_iff_eq.mp h)
      rw [ite_eq_right hb]
      cases ih with
      | inl h =>
        refine Or.inl ⟨h.1, ?_⟩
        intro x hx
        rw [List.mem_append] at hx
        cases hx with
        | inl hx => exact h.2 x hx
        | inr hx =>
          rw [List.mem_singleton] at hx
          rw [hx]
          exact hr
      | inr h =>
        obtain ⟨pre, ck, suf, hdecomp, hck, hrs, hsuf⟩ := h
        refine Or.inr ⟨pre, ck, suf ++ [r], ?_, hck, hrs, ?_⟩
        · rw [hdecomp]
          simp [List.append_assoc]
        · intro x hx
          rw [List.mem_append] at hx
          cases hx with
          | inl hx => exact hsuf x hx
          | inr hx =>
            rw [List.mem_singleton] at hx
            rw [hx]
            exact hr

/-- Corollary: the replay start is `0` iff the prefix contains
no Checkpoint record. -/
theorem replayStart_eq_zero_iff_no_checkpoint (recs : List LogRecord) :
    replayStart recs = 0 ↔ ∀ r ∈ recs, r.type ≠ .Checkpoint := by
  constructor
  · intro hzero
    cases replayStart_spec recs with
    | inl h => exact h.2
    | inr h =>
      obtain ⟨pre, ck, suf, -, -, hrs, -⟩ := h
      omega
  · intro hnone
    cases replayStart_spec recs with
    | inl h => exact h.1
    | inr h =>
      obtain ⟨pre, ck, suf, hdecomp, hck, -, -⟩ := h
      exact absurd hck (hnone ck (by
        rw [hdecomp]
        exact List.mem_append_right pre (List.mem_cons.mpr (Or.inl rfl))))

/-- Corollary: a positive replay start exhibits the last
Checkpoint decomposition of `replayStart_spec`. -/
theorem replayStart_pos_checkpoint {recs : List LogRecord}
    (hpos : 0 < replayStart recs) :
    ∃ pre ck suf, recs = pre ++ ck :: suf ∧
      ck.type = .Checkpoint ∧
      replayStart recs = pre.length + 1 ∧
      ∀ r ∈ suf, r.type ≠ .Checkpoint := by
  cases replayStart_spec recs with
  | inl h => omega
  | inr h => exact h

/-- Corollary: the segment recovery replays — `recs` from the
replay start on — contains no Checkpoint record. -/
theorem no_checkpoint_in_drop_replayStart (recs : List LogRecord) :
    ∀ r ∈ recs.drop (replayStart recs), r.type ≠ .Checkpoint := by
  intro x hx
  cases replayStart_spec recs with
  | inl h =>
    rw [h.1, List.drop_zero] at hx
    exact h.2 x hx
  | inr h =>
    obtain ⟨pre, ck, suf, hdecomp, hck, hrs, hsuf⟩ := h
    have hdrop : recs.drop (replayStart recs) = suf := by
      rw [hrs, hdecomp]
      simp [List.drop_append]
    rw [hdrop] at hx
    exact hsuf x hx

/-- Corollary: when the replay start is positive, the last
record before it — the last record of
`recs.take (replayStart recs)` — is a Checkpoint record (the
last one in the prefix). -/
theorem take_replayStart_getLast? {recs : List LogRecord}
    (hpos : 0 < replayStart recs) :
    ∃ ck, (recs.take (replayStart recs)).getLast? = some ck ∧
      ck.type = .Checkpoint := by
  obtain ⟨pre, ck, suf, hdecomp, hck, hrs, -⟩ :=
    replayStart_pos_checkpoint hpos
  refine ⟨ck, ?_, hck⟩
  have htake : recs.take (replayStart recs) = pre ++ [ck] := by
    rw [hrs, hdecomp, List.take_append,
      List.take_of_length_le (show pre.length ≤ pre.length + 1 by omega)]
    have e : pre.length + 1 - pre.length = 1 := by omega
    rw [e]
    rfl
  rw [htake]
  simp

-- ------------------------------------------------------------------
-- Section 3: the checkpoint byte offset (deliverable 4).
--
-- `analyzeWal` accumulates, per decoded record, the pair
-- (offset after this record, offset of the last Checkpoint
-- seen so far): on a Checkpoint it records the offset BEFORE
-- adding the record's own size. `ckptOffset` is the second
-- component of exactly that fold.
-- ------------------------------------------------------------------

/-- The byte offset of the last Checkpoint record in `recs`
(its first byte), exactly as `analyzeWal` accumulates
`lastCheckpointLsn`: fold the pair (running byte offset,
last checkpoint offset) over the records, recording the
running offset BEFORE adding a Checkpoint record's own size.
`0` when there is no Checkpoint — `analyzeWal`'s initial
value. -/
def ckptOffset (recs : List LogRecord) : Nat :=
  (recs.foldl (fun acc r => (acc.1 + (encodeLogRecord r).size,
    if r.type == .Checkpoint then acc.1 else acc.2)) (0, 0)).2

/-- Snoc step of the WAL byte length (`walByteLength` is the
model's name, `Proofs/Model.lean`; it is the sum of the
encoded record sizes). -/
theorem walByteLength_snoc (l : List LogRecord) (r : LogRecord) :
    walByteLength (l ++ [r]) =
      walByteLength l + (encodeLogRecord r).size := by
  unfold walByteLength
  rw [List.map_append, List.sum_append]
  simp

/-- The first component of `ckptOffset`'s fold after the whole
prefix is the running byte offset `analyzeWal` calls
`validLogEnd`: it equals `walByteLength recs`. -/
theorem ckptFold_fst (recs : List LogRecord) :
    (recs.foldl (fun acc r => (acc.1 + (encodeLogRecord r).size,
      if r.type == .Checkpoint then acc.1 else acc.2)) (0, 0)).1 =
    walByteLength recs := by
  induction recs using snoc_induction with
  | h0 => rfl
  | hs l r ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih, walByteLength_snoc]

/-- One snoc step of `ckptOffset`: appending a Checkpoint
record makes its offset the byte length of everything before
it; appending any other record leaves the checkpoint offset
unchanged. -/
theorem ckptOffset_snoc (recs : List LogRecord) (r : LogRecord) :
    ckptOffset (recs ++ [r]) =
      if r.type == .Checkpoint then walByteLength recs
      else ckptOffset recs := by
  unfold ckptOffset
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [ckptFold_fst]

/-- (Deliverable 4.) Closed form of the checkpoint offset: it
is the byte length of the records BEFORE the last Checkpoint
record — `recs.take (replayStart recs - 1)`, since
`replayStart recs - 1` is the last Checkpoint's record index.
When there is no Checkpoint, `replayStart recs = 0`, the take
is empty and both sides are `0`. -/
theorem ckptOffset_eq (recs : List LogRecord) :
    ckptOffset recs =
      walByteLength (recs.take (replayStart recs - 1)) := by
  induction recs using snoc_induction with
  | h0 => rfl
  | hs l r ih =>
    by_cases hr : r.type = .Checkpoint
    · have hb : (r.type == .Checkpoint) = true := by rw [hr]; decide
      rw [ckptOffset_snoc, ite_eq_left hb, replayStart_snoc, ite_eq_left hb]
      have e : l.length + 1 - 1 = l.length := by omega
      rw [e, List.take_left]
    · have hb : ¬ ((r.type == .Checkpoint) = true) :=
        fun h => hr (beq_iff_eq.mp h)
      rw [ckptOffset_snoc, ite_eq_right hb, replayStart_snoc, ite_eq_right hb,
        List.take_append_of_le_length
          (show replayStart l - 1 ≤ l.length by
            have hle := replayStart_le_length l
            omega)]
      exact ih

-- ------------------------------------------------------------------
-- Section 4: the maxTxId fold (deliverable 5).
-- ------------------------------------------------------------------

/-- (Deliverable 5.) The `maxTxId` fold `analyzeWal`'s loop
computes — `foldl (fun m r => max m r.txId) 0` over the decoded
records — is `maxTxIdOf` of `Proofs/LsnWal.lean`: `maxTxIdOf`
is DEFINED as `foldMaxFrom 0 recs`, and `foldMaxFrom` is
defined as exactly this fold, so the two are equal by `rfl`. -/
theorem foldl_max_eq_maxTxIdOf (recs : List LogRecord) :
    recs.foldl (fun m r => max m r.txId) 0 = maxTxIdOf recs := rfl

/-- The same fold computed over the mapped transaction ids
(the form a scan that first projects `txId` would compute):
`List.foldl_map` turns it into `foldl_max_eq_maxTxIdOf`. -/
theorem foldl_max_map_eq_maxTxIdOf (recs : List LogRecord) :
    (recs.map (fun r => r.txId)).foldl (fun m tx => max m tx) 0 =
      maxTxIdOf recs := by
  rw [List.foldl_map]
  exact foldl_max_eq_maxTxIdOf recs

-- ------------------------------------------------------------------
-- Section 5 (stretch, deliverable 6): the byte-level scan.
--
-- `scanFuel` mirrors `Recovery.readRecordAt`'s guards at the
-- pure level: at byte offset `off` it decodes the whole
-- remaining tail `bs.extract off bs.size` (which is what
-- `readRecordAt`'s positioned reads assemble: the length field
-- at `off`, then `total` bytes from `off`), stops at the first
-- record that does not decode or whose `totalLength` is below
-- `logRecordMinSize` (a guard `readRecordAt` checks on the raw
-- length field before decoding; after a successful decode it
-- is automatic, `decodeLogRecord_ok_minSize` below), and
-- advances by `d.totalLength`. The theorem at the end identifies
-- the scan from offset `0` with the model's
-- `decodeValidPrefix`: the two recursions differ only in
-- bookkeeping — `decodePrefixFuel` re-extracts the tail at
-- every step, `scanFuel` carries the offset.
-- ------------------------------------------------------------------

/-- The fuelled offset scan described above. `acc` accumulates
the decoded records in scan order. -/
def scanFuel : Nat → ByteArray → Nat → List LogRecord →
    List LogRecord
  | 0, _, _, acc => acc
  | fuel + 1, bs, off, acc =>
      match decodeLogRecord (bs.extract off bs.size) with
      | .error _ => acc
      | .ok d =>
          if d.totalLength < logRecordMinSize then acc
          else scanFuel fuel bs (off + d.totalLength) (acc ++ [d.record])

/-- A successfully decoded record is at least
`logRecordMinSize` bytes long: `decodeLogRecord` rejects any
smaller length field before it can return `.ok`, and every
`.ok` it returns carries `totalLength` equal to that field.
(Proved by splitting on decode's control flow, in the style of
`Proofs/LogRecordCodec.lean`.) -/
theorem decodeLogRecord_ok_minSize {bs : ByteArray}
    {d : DecodedRecord} (h : decodeLogRecord bs = .ok d) :
    logRecordMinSize ≤ d.totalLength := by
  let total : Nat := (loadU32 bs 0).toNat
  have htotal : total = (loadU32 bs 0).toNat := rfl
  simp only [decodeLogRecord] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i _hsz hbd
  have hf : (decide (total < logRecordMinSize) ||
      decide (total > bs.size)) = false :=
    Bool.eq_false_iff.mpr hbd
  obtain ⟨hf1, -⟩ := Bool.or_eq_false_iff.mp hf
  have hb1 : logRecordMinSize ≤ total := by
    have h1 := decide_eq_false_iff_not.mp hf1
    omega
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · -- Checkpoint
    split at h
    · split at h
      · cases h
        exact hb1
      · cases h
    · cases h
  · -- Update
    split at h
    · split at h
      · cases h
        exact hb1
      · cases h
    · cases h
  · -- Commit
    split at h
    · cases h
      exact hb1
    · cases h
  · -- Abort
    split at h
    · cases h
      exact hb1
    · cases h

/-- The tail-extraction identity the scan correspondence
turns on: extracting a record-length prefix from the tail at
`off` is extracting from `off + n` in the original bytes.
Unconditional — both sides are empty once `off` runs past the
end. -/
theorem extract_extract_tail (bs : ByteArray) (off n : Nat) :
    (bs.extract off bs.size).extract n (bs.extract off bs.size).size =
      bs.extract (off + n) bs.size := by
  rw [ByteArray.extract_extract, ByteArray.size_extract, Nat.min_self]
  congr 1
  exact Nat.min_eq_right (by omega)

/-- The scan correspondence, in accumulator form: scanning
`bs` from `off` with fuel `fuel` appends exactly the records
`decodePrefixFuel fuel` extracts from the tail at `off`. -/
theorem scanFuel_eq (fuel : Nat) (bs : ByteArray) (off : Nat)
    (acc : List LogRecord) :
    scanFuel fuel bs off acc =
      acc ++ decodePrefixFuel fuel (bs.extract off bs.size) := by
  induction fuel generalizing off acc with
  | zero =>
    simp [scanFuel, decodePrefixFuel]
  | succ fuel ih =>
    rw [scanFuel, decodePrefixFuel]
    cases hdec : decodeLogRecord (bs.extract off bs.size) with
    | error e =>
      simp
    | ok d =>
      show (if d.totalLength < logRecordMinSize then acc
          else scanFuel fuel bs (off + d.totalLength)
            (acc ++ [d.record])) =
        acc ++ d.record :: decodePrefixFuel fuel
          ((bs.extract off bs.size).extract d.totalLength
            (bs.extract off bs.size).size)
      rw [ite_eq_right (show ¬ d.totalLength < logRecordMinSize by
          have hmin := decodeLogRecord_ok_minSize hdec
          omega),
        ih, extract_extract_tail]
      simp [List.append_assoc]

/-- (Deliverable 6.) From offset `0` with the standard fuel
`bs.size + 1`, the offset scan is exactly the model's
decodable valid prefix of `bs`. -/
theorem scanFuel_eq_decodeValidPrefix (bs : ByteArray) :
    scanFuel (bs.size + 1) bs 0 [] = decodeValidPrefix bs := by
  rw [scanFuel_eq, decodeValidPrefix, ByteArray.extract_zero_size]
  simp

end JomoDB.Proofs.AnalysisScan

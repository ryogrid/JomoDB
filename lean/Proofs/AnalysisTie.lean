/-
Stage 6, item 9 — the `analyzeWal` IO tie (the Stage 5 item 1
remainder), plus the Stage 2 item 2 disposition (Section 4).

WHAT THIS MODULE DOES. Stage 5 discharged the pure and byte
levels of analysis correctness: `Proofs/AnalysisScan.lean`
proves the scalar folds over `recs = decodeValidPrefix bs`
(`ckptOffset_eq`, `foldl_max_eq_maxTxIdOf`, and the byte-level
scan `scanFuel = decodeValidPrefix`), and
`Proofs/DecodePrefix.lean` proves `decodePrefixFuel_spec` (the
consumed prefix re-encodes to `walBytesOf (decodeValidPrefix
bs)`, and `validLogEnd` is its byte length). What was left is
the tie from those folds to the actual outputs of
`Recovery.analyzeWal`, whose result is a `WalAnalysis` with
`Std.HashMap` fields. This module:

  * defines a PURE fold, `analyzeFold`, over a record list,
    computing exactly the five outputs `analyzeWal` returns —
    the byte length of the prefix, `maxTxId`, the last
    checkpoint byte offset, and the committed / has-update
    status of every transaction as FUNCTIONS `TxId → Bool`
    (the pure shadow of the code's `HashMap TxId Unit`
    fields; `redoPass`/`runRecovery` consume those maps only
    through `.contains`, i.e. through exactly these
    functions);
  * proves each component against the Stage 5
    characterisations (Sections 1–2): byte length =
    `walByteLength`, `maxTxId` = `LsnWal.maxTxIdOf`,
    checkpoint offset = `AnalysisScan.ckptOffset` (hence its
    closed form), committedness (pointwise) =
    `Model.committedIn`, and the loser predicate =
    has-update ∧ ¬ committed;
  * composes with `DecodePrefix.decodePrefixFuel_spec` to
    state the full pure-level characterisation over
    `decodeValidPrefix bs` (Section 3, `analyzeFold_spec_bytes`).

LINE-LEVEL AUDIT — `analyzeWal`'s IO loop vs `analyzeFold`
(all citations are to `JomoDB/Recovery.lean` at master
eebf1f21; line numbers verified against that file).

  * The loop: `analyzeWal` is defined at lines 170–200. It
    initialises `hasUpdate := ∅`, `committed := ∅`,
    `maxTxId := 0`, `lastCheckpoint := 0`, `offset := 0`
    (lines 172–176) — `analyzeFold`'s initial state `{}` —
    and iterates `while scanning` (line 178), calling
    `Recovery.readRecordAt (fun off n => wal.readAt off n)
    walSize offset` (lines 179–180). An IO error returns the
    error (line 181); `.ok none` sets `scanning := false`
    (line 182) — the loop TERMINATES AT THE FIRST
    UNDECODABLE RECORD, which is exactly the prefix
    discipline of `decodeValidPrefix` / `scanFuel`
    (`AnalysisScan.scanFuel_eq_decodeValidPrefix`).
  * `readRecordAt`'s guards (lines 62–82): fewer than
    `logRecordMinSize` bytes remaining → none (lines 65–66);
    a short 4-byte length read → none (lines 70–71); the
    length field `total` below `logRecordMinSize` or running
    past `walSize` → none (lines 72–74); a short full read →
    none (lines 78–79); `decodeLogRecord bytes` failing
    (CRC / structure) → none (lines 80–81); success returns
    the `DecodedRecord` (line 82). These are the guards
    `AnalysisScan.scanFuel` mirrors at the byte level.
  * Offset advance: on a decoded record the loop does
    `offset := offset + decoded.totalLength.toUInt64`
    (line 192), and the returned `validLogEnd` is that final
    `offset` (line 198). `readRecordAt` returns
    `decodeLogRecord`'s own `DecodedRecord`, whose
    `totalLength` is the record's length field, equal to
    `(encodeLogRecord r).size` for the decoded record `r`
    (Stage 1 codec facts) — so the offset fold is
    `analyzeFold`'s byte-length component, proved equal to
    `walByteLength recs` in Section 1. (The code's offset is
    `UInt64`, the fold's is `Nat`; they agree as values
    because every offset is bounded by `walSize`, itself a
    `UInt64` file size — the cast is the one place the audit
    reads a `UInt64` accumulator as its `Nat` value.)
  * Accumulator updates per record (lines 185–191), against
    `analyzeStep`:
      - `maxTxId := max maxTxId record.txId` (line 185) —
        `analyzeStep`'s `max` update, verbatim.
      - `if record.type == .Checkpoint then
        lastCheckpoint := offset` (lines 186–187): the
        offset BEFORE this record's own size is added at
        line 192 — `analyzeStep` records the pre-update
        byte length in exactly this case, and
        `AnalysisScan.ckptOffset`'s fold does the same.
      - `if record.type == .Commit then committed :=
        committed.insert record.txId ()` (lines 188–189);
        `else if record.type == .Update then hasUpdate :=
        hasUpdate.insert record.txId ()` (lines 190–191).
        `analyzeStep`'s status updates are the pointwise
        Bool form: `committed tx` gains `r.type == .Commit
        && r.txId == tx`, `hasUpdate tx` gains the Update
        analogue. The `else if` is immaterial: a record has
        exactly one type, so at most one branch can fire —
        the same exclusivity the unconditional Bool updates
        encode.
  * HashMap insert/lookup discipline for tx status. Both
    maps are `Std.HashMap TxId Unit` insert-only sets: the
    loop NEVER deletes and never inserts a value other than
    `()`, so membership is monotone and a later record can
    never REMOVE a status. In particular a later Abort or
    Update record for an already-committed transaction does
    NOT overwrite its committed status: Abort records touch
    neither map (lines 188–191 have no Abort branch — the
    docstring at lines 164–169 records "Abort records affect
    only maxTxId"), and an Update inserts only into
    `hasUpdate`. The code's committedness test, used by
    `redoPass` at line 138 (`analysis.committed.contains
    record.txId`), is therefore "a Commit record for this
    tx occurs SOMEWHERE in the prefix" — exactly
    `Model.committedIn recs tx = recs.any (fun r =>
    r.type == .Commit && r.txId == tx)`, order-free.
  * Losers: after the loop, lines 193–196 build `losers`
    from `hasUpdate.toList`, inserting `tx` iff
    `!committed.contains tx` — pointwise, `hasUpdate tx &&
    !committed tx`, which is `analyzeLoser` below; `redoPass`
    consults it at line 150 (`analysis.losers.contains
    record.txId`). This matches the model's loser test
    `!committedIn recs r.txId` for Update records (see the
    scope check in `Proofs/RecoveryFacts.lean`'s header).
  * The returned record (lines 197–200) assembles exactly
    the five audited components: `validLogEnd := offset`,
    `maxTxId`, `lastCheckpointLsn := lastCheckpoint`,
    `committed`, `losers`.

RESIDUAL GAP (named, not hidden). The correspondence between
the IO while-loop above and the pure fold `analyzeFold` is
established by this line-level correspondence — loop guard,
termination condition, offset advance, and each accumulator
update matched one by one — NOT by a machine-checked IO
semantics: no semantics of `IO` while-loops, `File.readAt`,
or `Std.HashMap` execution exists in this development, and
none is introduced here. What IS machine-checked is
everything on the pure side: `analyzeFold`'s components are
proved equal to the Stage 5 folds, and those are proved
equal to `decodeValidPrefix`'s content. The residual is
exactly the step "the IO loop executes the fold" — the same
shape of residual Stage 5 recorded for the byte scan, now
closed down to this single step.
-/
import Proofs.AnalysisScan
import Proofs.DecodePrefix

namespace JomoDB.Proofs.AnalysisTie

open JomoDB
open JomoDB.Proofs.Model

-- ------------------------------------------------------------------
-- Section 0: the pure fold.
-- ------------------------------------------------------------------

/-- The pure state of the analysis fold: the five outputs of
`analyzeWal`, with the two `HashMap TxId Unit` fields replaced
by their membership functions `TxId → Bool` (the only way
`redoPass` / `runRecovery` consume them — `.contains`). Byte
offsets are `Nat` (the model's `walByteLength` currency); the
code's are the same values held in `UInt64` (see the header). -/
structure AnalyzeFold where
  validLogEnd : Nat := 0
  maxTxId : UInt64 := 0
  lastCheckpointLsn : Nat := 0
  committed : TxId → Bool := fun _ => false
  hasUpdate : TxId → Bool := fun _ => false

/-- One step of the fold, mirroring `analyzeWal`'s per-record
updates (Recovery.lean lines 185–192): `maxTxId` by `max`;
the checkpoint offset records the byte length BEFORE this
record when the record is a Checkpoint; the status functions
gain this record's contribution (Commit → committed, Update
→ has-update; the two are mutually exclusive since a record
has one type, matching the code's `if / else if`); the byte
length advances by the record's encoded size. -/
def analyzeStep (st : AnalyzeFold) (r : LogRecord) : AnalyzeFold where
  validLogEnd := st.validLogEnd + (encodeLogRecord r).size
  maxTxId := max st.maxTxId r.txId
  lastCheckpointLsn :=
    if r.type == .Checkpoint then st.validLogEnd
    else st.lastCheckpointLsn
  committed := fun tx => st.committed tx ||
    (r.type == .Commit && r.txId == tx)
  hasUpdate := fun tx => st.hasUpdate tx ||
    (r.type == .Update && r.txId == tx)

/-- The pure analysis of a record list: fold `analyzeStep`
over the list in scan order, from the empty state (the
loop's initialisation, Recovery.lean lines 172–176). -/
def analyzeFold (recs : List LogRecord) : AnalyzeFold :=
  recs.foldl analyzeStep {}

/-- Whether `tx` has an Update record in `recs` (the
`any`-form of `analyzeFold`'s has-update function). -/
def hasUpdateIn (recs : List LogRecord) (tx : TxId) : Bool :=
  recs.any (fun r => r.type == .Update && r.txId == tx)

/-- The loser predicate, pointwise as `analyzeWal` builds it
after the loop (Recovery.lean lines 193–196): has an Update
and is not committed. -/
def analyzeLoser (recs : List LogRecord) (tx : TxId) : Bool :=
  (analyzeFold recs).hasUpdate tx && !(analyzeFold recs).committed tx

/-- The fold over a snoc is one more step. -/
theorem analyzeFold_snoc (l : List LogRecord) (r : LogRecord) :
    analyzeFold (l ++ [r]) = analyzeStep (analyzeFold l) r := by
  simp [analyzeFold, List.foldl_append]

-- ------------------------------------------------------------------
-- Section 1: the scalar components.
-- ------------------------------------------------------------------

/-- The byte-length component of the fold is `walByteLength`:
the pure form of "`validLogEnd` is the offset just past the
last valid record". -/
theorem analyzeFold_validLogEnd (recs : List LogRecord) :
    (analyzeFold recs).validLogEnd = walByteLength recs := by
  induction recs using AnalysisScan.snoc_induction with
  | h0 => rfl
  | hs l r ih =>
    rw [analyzeFold_snoc]
    show (analyzeFold l).validLogEnd + (encodeLogRecord r).size = _
    rw [ih, AnalysisScan.walByteLength_snoc]

/-- One snoc step of `maxTxIdOf` (the fold of
`Proofs/LsnWal.lean`). -/
theorem maxTxIdOf_snoc (l : List LogRecord) (r : LogRecord) :
    maxTxIdOf (l ++ [r]) = max (maxTxIdOf l) r.txId := by
  simp [maxTxIdOf, foldMaxFrom, List.foldl_append]

/-- The fold's `maxTxId` is `LsnWal.maxTxIdOf` — the same
fold `AnalysisScan.foldl_max_eq_maxTxIdOf` identifies for
the scalar loop expression. -/
theorem analyzeFold_maxTxId (recs : List LogRecord) :
    (analyzeFold recs).maxTxId = maxTxIdOf recs := by
  induction recs using AnalysisScan.snoc_induction with
  | h0 => rfl
  | hs l r ih =>
    rw [analyzeFold_snoc]
    show max (analyzeFold l).maxTxId r.txId = _
    rw [ih, maxTxIdOf_snoc]

/-- The fold's checkpoint offset is `AnalysisScan.ckptOffset`:
both record, at a Checkpoint record, the byte length of
everything before it. -/
theorem analyzeFold_lastCheckpointLsn (recs : List LogRecord) :
    (analyzeFold recs).lastCheckpointLsn =
      AnalysisScan.ckptOffset recs := by
  induction recs using AnalysisScan.snoc_induction with
  | h0 => rfl
  | hs l r ih =>
    rw [analyzeFold_snoc, AnalysisScan.ckptOffset_snoc]
    by_cases hr : r.type = .Checkpoint
    · have hb : (r.type == .Checkpoint) = true := by
        rw [hr]; decide
      show (if r.type == .Checkpoint then (analyzeFold l).validLogEnd
          else (analyzeFold l).lastCheckpointLsn) = _
      rw [ite_eq_left hb, ite_eq_left hb, analyzeFold_validLogEnd]
    · have hb : ¬ ((r.type == .Checkpoint) = true) :=
        fun h => hr (beq_iff_eq.mp h)
      show (if r.type == .Checkpoint then (analyzeFold l).validLogEnd
          else (analyzeFold l).lastCheckpointLsn) = _
      rw [ite_eq_right hb, ite_eq_right hb]
      exact ih

/-- Corollary (closed form, via
`AnalysisScan.ckptOffset_eq`): the checkpoint offset is the
byte length of the records before the last Checkpoint
record. -/
theorem analyzeFold_lastCheckpointLsn_eq (recs : List LogRecord) :
    (analyzeFold recs).lastCheckpointLsn =
      walByteLength (recs.take (replayStart recs - 1)) := by
  rw [analyzeFold_lastCheckpointLsn, AnalysisScan.ckptOffset_eq]

-- ------------------------------------------------------------------
-- Section 2: the tx-status functions.
-- ------------------------------------------------------------------

/-- One snoc step of `committedIn`. -/
theorem committedIn_snoc (l : List LogRecord) (r : LogRecord)
    (tx : TxId) :
    committedIn (l ++ [r]) tx =
      (committedIn l tx || (r.type == .Commit && r.txId == tx)) := by
  simp [committedIn, List.any_append]

/-- The fold's committedness function is, pointwise,
`Model.committedIn`: `tx` is committed iff some record of
the list is a Commit record for it. This is the pure form
of the audit's central HashMap observation — inserts are
monotone, Abort/Update records never touch the committed
map, so membership is exactly "a Commit occurs somewhere". -/
theorem analyzeFold_committed (recs : List LogRecord) (tx : TxId) :
    (analyzeFold recs).committed tx = committedIn recs tx := by
  induction recs using AnalysisScan.snoc_induction with
  | h0 => rfl
  | hs l r ih =>
    rw [analyzeFold_snoc]
    show ((analyzeFold l).committed tx ||
        (r.type == .Commit && r.txId == tx)) = _
    rw [ih, committedIn_snoc]

/-- One snoc step of `hasUpdateIn`. -/
theorem hasUpdateIn_snoc (l : List LogRecord) (r : LogRecord)
    (tx : TxId) :
    hasUpdateIn (l ++ [r]) tx =
      (hasUpdateIn l tx || (r.type == .Update && r.txId == tx)) := by
  simp [hasUpdateIn, List.any_append]

/-- The fold's has-update function is, pointwise,
`hasUpdateIn`. -/
theorem analyzeFold_hasUpdate (recs : List LogRecord) (tx : TxId) :
    (analyzeFold recs).hasUpdate tx = hasUpdateIn recs tx := by
  induction recs using AnalysisScan.snoc_induction with
  | h0 => rfl
  | hs l r ih =>
    rw [analyzeFold_snoc]
    show ((analyzeFold l).hasUpdate tx ||
        (r.type == .Update && r.txId == tx)) = _
    rw [ih, hasUpdateIn_snoc]

/-- The loser predicate in closed form: `tx` is a loser of
`recs` iff it has an Update record in `recs` and no Commit
record — the pointwise content of the post-loop construction
at Recovery.lean lines 193–196. -/
theorem analyzeLoser_eq (recs : List LogRecord) (tx : TxId) :
    analyzeLoser recs tx =
      (hasUpdateIn recs tx && !committedIn recs tx) := by
  unfold analyzeLoser
  rw [analyzeFold_hasUpdate, analyzeFold_committed]

-- ------------------------------------------------------------------
-- Section 3: the assembled characterisation, and the
-- composition over raw bytes.
-- ------------------------------------------------------------------

/-- The full pure-level characterisation of the analysis
outputs over a record list: every component of
`analyzeFold recs` in terms of the Stage 5 folds and
predicates. -/
theorem analyzeFold_components (recs : List LogRecord) :
    (analyzeFold recs).validLogEnd = walByteLength recs ∧
    (analyzeFold recs).maxTxId = maxTxIdOf recs ∧
    (analyzeFold recs).lastCheckpointLsn =
      walByteLength (recs.take (replayStart recs - 1)) ∧
    (∀ tx, (analyzeFold recs).committed tx = committedIn recs tx) ∧
    (∀ tx, analyzeLoser recs tx =
      (hasUpdateIn recs tx && !committedIn recs tx)) :=
  ⟨analyzeFold_validLogEnd recs, analyzeFold_maxTxId recs,
   analyzeFold_lastCheckpointLsn_eq recs,
   fun tx => analyzeFold_committed recs tx,
   fun tx => analyzeLoser_eq recs tx⟩

/-- The composition over raw WAL bytes: for
`recs = decodeValidPrefix bs`, the fold's components are as
in `analyzeFold_components`, AND the byte length is a true
split point of `bs` — `bs` is the re-encoding of the prefix
followed by the torn tail (from
`DecodePrefix.decodePrefixFuel_spec`), with the
re-encoding's size equal to the fold's `validLogEnd`. This
is the complete pure-level statement of what `analyzeWal`
computes over a WAL file whose bytes are `bs`: the valid
prefix, its byte length, the max tx id, the last checkpoint
offset, and the committed / loser status of every tx. -/
theorem analyzeFold_spec_bytes (bs : ByteArray) :
    let recs := decodeValidPrefix bs
    (analyzeFold recs).validLogEnd = walByteLength recs ∧
    (analyzeFold recs).maxTxId = maxTxIdOf recs ∧
    (analyzeFold recs).lastCheckpointLsn =
      walByteLength (recs.take (replayStart recs - 1)) ∧
    (∀ tx, (analyzeFold recs).committed tx = committedIn recs tx) ∧
    (∀ tx, analyzeLoser recs tx =
      (hasUpdateIn recs tx && !committedIn recs tx)) ∧
    bs = walBytesOf recs ++
        bs.extract (analyzeFold recs).validLogEnd bs.size ∧
    (walBytesOf recs).size = (analyzeFold recs).validLogEnd := by
  have hspec := DecodePrefix.decodePrefixFuel_spec (bs.size + 1) bs
    (Nat.lt_succ_self _)
  obtain ⟨hcomps1, hcomps2, hcomps3, hcomps4, hcomps5⟩ :=
    analyzeFold_components (decodeValidPrefix bs)
  refine ⟨hcomps1, hcomps2, hcomps3, hcomps4, hcomps5, ?_, ?_⟩
  · rw [hcomps1]
    exact hspec.1
  · rw [hcomps1]
    exact hspec.2

-- ------------------------------------------------------------------
-- Section 4: Stage 2 item 2 disposition (WAL-rule watermarks).
--
-- DISPOSITION (audit performed for this round; the text is
-- the deliverable — no new theorem is needed or claimed).
--
-- `Proofs/LsnWal.lean` Sections 4–5 prove, at the abstraction
-- level: the watermark arithmetic of `LogManager`
-- (`writtenAdvance`, `flushAdvance`, and
-- `flushAdvance_eq_goal` — a flush whose goal is already
-- written lands exactly on its goal); the watermark
-- invariant `flushed ≤ written ≤ next` (`WmInv`) preserved
-- by every `WmStep` and hence at every `WmReach`-reachable
-- state from `LogManager.new`'s initial state
-- (`WmStep.inv_preserved`, `wm_reach_inv`); flush coverage
-- (`flushToState_covers_target`: a flush step to a target
-- `≤ next` reaches `flushed ≥ target`); and the WAL rule
-- over the `WbStep`/`WbReach` abstraction of
-- `BufferPool.writeBackFrame` (`WbStep.no_direct_write` —
-- no step writes from idle; `WbReach.covered` — every
-- flushed/written reachable state certifies
-- `flushedThrough ≥ pageLsn`), combined as
-- `wal_rule_flush_covers`.
--
-- AUDIT of LsnWal's header correspondence claims against the
-- CURRENT implementation files (master eebf1f21; verified
-- this round, line numbers current):
--   * `BufferPool.writeBackFrame` (JomoDB/BufferPool.lean
--     lines 153–…, body to line 186): reads the frame's
--     pageId under the pool mutex (lines 155–157); on
--     `some pageId` takes the frame's read latch (line 165),
--     copies the image (line 167), calls
--     `pool.walFlushHook (TreePage.pageLsn copy)` FIRST
--     (line 168), and only on `.ok` writes the sealed page
--     via `pool.disk.writePage pageId
--     (TreePage.sealChecksum copy)` (line 171); on a hook
--     error it returns the error and writes nothing (line
--     169). This matches LsnWal Section 5's four-step
--     summary exactly. It is the only write-back path:
--     `flushAll` (line 190) calls it at line 206 and the
--     eviction path in `getFrame` calls it at line 369.
--   * The hook installation: `DbInner.new`
--     (JomoDB/Db.lean line 74) passes
--     `(fun lsn => log.flushUpTo lsn)` to `BufferPool.new`,
--     under the comment at lines 72–73 stating the WAL rule
--     — exactly as LsnWal's header claims (its citation of
--     `DbInner.new` in `JomoDB/Db.lean` is current).
--   * `LogManager.flushUpTo` (JomoDB/LogManager.lean lines
--     301–310) serialises on `flushMutex`/`appendMutex` and
--     delegates to `flushInner` (lines 245–299), whose two
--     completion sites update the watermarks with the exact
--     `max`/`min` expressions LsnWal Section 4 abstracts:
--     already-written branch, line 271
--     (`flushedLsn := max flushedLsn (min goal
--     writtenLsn)`); copy-write branch, lines 294–297
--     (`writtenLsn := max writtenLsn (copyBase +
--     copyLen)` then `flushedLsn := max flushedLsn (min
--     goal newWritten)`), with `goal := min target
--     nextLsn` (line 252). The append side's monotone
--     advance is line 211 (`writtenLsn := max writtenLsn
--     claimEnd`, with the "monotone advance with max, never
--     assignment" comment at lines 209–210), matching
--     `writtenAdvance`. No discrepancy found: LsnWal's
--     correspondence claims stand as written.
--
-- CONCLUSION: Stage 2 item 2 is DISCHARGED at the
-- abstraction level. What remains is not a watermark lemma
-- but the TRANSFER of `WbReach.covered` /
-- `wal_rule_flush_covers` to the implementation's real
-- crash states — i.e. showing that a page the real
-- write-back made durable was preceded by a real
-- `flushUpTo (pageLsn)` success. That transfer is one half
-- of the DurableStateOk derivation package (the Stage 6
-- adoption obligation from Stage 5): a real crash state's
-- durable content is a per-page mix of write-back results,
-- and clause-level `DurableStateOk` follows only once each
-- written page is known to carry logged content — which is
-- precisely the WAL rule transferred. Proposed TODO
-- wording is in this worker's report.
-- ------------------------------------------------------------------

end JomoDB.Proofs.AnalysisTie

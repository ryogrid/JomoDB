/-
Recovery — port of `src/recovery.hpp` / `src/recovery.cpp`
(05-wal-and-recovery.md section 5), run inside Db.open before the
Db is returned. The WAL is the only authority on what committed;
the DB file may hold any steal/no-force mix of committed,
uncommitted, and partially undone state.

Phase 1 (analysis) is a pure scan of the WAL file and runs before
DbInner exists; phases 2–3 (redo, undo) replay logical
after-images and before-images through the tree inside DbInner and write
no WAL records, so a crash during recovery is harmless: the next
open runs the same three phases over the same WAL.

Sets are `Std.HashMap _ Unit` (the C++ `std::unordered_set`).
-/
import Std.Data.HashMap
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.DiskManager
import JomoDB.Tree
import JomoDB.LogRecord
import JomoDB.Db

namespace JomoDB

/-- The facts one WAL analysis establishes (C++ `WalAnalysis`). -/
structure WalAnalysis where
  /-- Offset just past the last valid record. Scanning stops at
  the first incomplete or CRC-failing record — the torn tail;
  everything from there on is ignored, and new appends start at
  validLogEnd, overwriting it. -/
  validLogEnd : UInt64 := 0
  /-- LSN of the last valid Checkpoint record in the prefix, or
  0 when there is none. Normal recovery starts its replay here
  (D18): a Checkpoint is appended only by shutdown, after every
  active transaction was aborted and the DB file was synced
  through the record's own LSN, so no transaction spans one and
  every pre-checkpoint effect is already durable in the DB
  file. The D8(b) rebuild ignores this and always replays from
  offset 0. -/
  lastCheckpointLsn : UInt64 := 0
  maxTxId : UInt64 := 0
  /-- Transactions with a Commit record. -/
  committed : Std.HashMap TxId Unit := ∅
  /-- Losers: transactions with at least one Update record and no
  Commit record (crashed mid-flight, or aborted at runtime). -/
  losers : Std.HashMap TxId Unit := ∅

instance : Inhabited WalAnalysis := ⟨{}⟩

namespace Recovery

/-- Reads and decodes the record starting at `offset`, where
`read off n` is a positioned read of `n` bytes.
  ok (some record) — a valid record.
  ok none — the torn tail starts here: fewer than a minimum
    record's bytes remain, the length field runs past the end
    of the file, the read came back short, or the record fails
    validation/CRC.
  error — an I/O failure while reading. -/
def readRecordAt (read : UInt64 → Nat → IO (Result ByteArray))
    (walSize offset : UInt64) :
    IO (Result (Option DecodedRecord)) := do
  if offset + logRecordMinSize.toUInt64 > walSize then
    return .ok none
  match ← read offset 4 with
  | .error e => return .error e
  | .ok lenBytes =>
    if lenBytes.size < 4 then
      return .ok none  -- short read: the torn tail
    let total := (loadU32 lenBytes 0).toUInt64
    if total < logRecordMinSize.toUInt64 || offset + total > walSize then
      return .ok none
    match ← read offset total.toNat with
    | .error e => return .error e
    | .ok bytes =>
      if bytes.size < total.toNat then
        return .ok none  -- short read: the torn tail
      match decodeLogRecord bytes with
      | .error _ => return .ok none  -- CRC / structure: torn tail
      | .ok decoded => return .ok (some decoded)

/-- Applies one logical image through the tree (a raw internal
operation: no locks, no new WAL records). A `none` image means
"key deleted / did not exist", i.e. erase. Erasing an absent key
is a no-op in effect — the desired end state already holds — so
NotFound is tolerated; every other error propagates. -/
def applyImage (tree : Tree) (key : ByteArray)
    (image : Option ByteArray) (stamp : Lsn) :
    IO (Result Unit) := do
  match image with
  | some v => tree.put key v stamp
  | none =>
    match ← tree.erase key stamp with
    | .error e =>
      if e.error == .NotFound then return .ok ()
      return .error e
    | .ok () => return .ok ()

/-- The undo facts the redo pass collects for runRecovery's
phase 3: the set of keys a committed transaction wrote, and —
for keys a loser wrote — the before-image of the first update
to the key. -/
structure RedoFacts where
  committedKeys : Std.HashMap ByteArray Unit := ∅
  loserFirstBefore : Std.HashMap ByteArray (Option ByteArray) := ∅
  deriving Inhabited

/-- Phase 2 — redo (forward): replay committed transactions'
after-images in log order, starting at `replayStart`; records
before it are not read at all. After-images are absolute, so
redo is idempotent over whatever page state the DB file holds,
and when it finishes, every key any committed transaction
wrote at or after `replayStart` holds that key's final
committed value (for same-key writes, SS2PL makes log order
agree with commit order). When `facts` is present the pass
also collects the undo facts above; the D8(b) rebuild
(replayCommitted) passes none — it applies the redo to a fresh
tree losers never touched, so it needs no undo facts. -/
partial def redoPass (inner : DbInner) (analysis : WalAnalysis)
    (facts? : Option (IO.Ref RedoFacts)) (replayStart : UInt64) :
    IO (Result Unit) := do
  let walSize := analysis.validLogEnd
  let tree : Tree := ⟨inner.treeEnv⟩
  let mut offset : UInt64 := replayStart
  while offset < walSize do
    match ← readRecordAt (fun off n => inner.disk.walReadAt off n)
        walSize offset with
    | .error e => return .error e
    | .ok none =>
      -- Analysis validated this prefix; a record that no longer
      -- decodes means the file changed under us.
      return .error (ErrorState.of .Corrupt)
    | .ok (some decoded) =>
      let record := decoded.record
      if record.type == .Update then
        if analysis.committed.contains record.txId then
          match facts? with
          | some facts =>
            facts.modify fun f =>
              { f with committedKeys := f.committedKeys.insert record.key () }
          | none => pure ()
          -- Pages are stamped with the record's end offset, the
          -- same convention as runtime application (Tree.put).
          match ← applyImage tree record.key record.after
              (offset + decoded.totalLength.toUInt64) with
          | .error e => return .error e
          | .ok () => pure ()
        else if analysis.losers.contains record.txId then
          match facts? with
          | some facts =>
            let f ← facts.get
            if !f.loserFirstBefore.contains record.key then
              facts.set { f with
                loserFirstBefore :=
                  f.loserFirstBefore.insert record.key record.before }
          | none => pure ()
      offset := offset + decoded.totalLength.toUInt64
  return .ok ()

end Recovery

/-- Phase 1: one forward scan of the WAL from offset 0,
verifying each record's CRC. `walSize` is the file's current
size. Abort records affect only maxTxId; the scan also records
the offset of the last Checkpoint record (its own LSN — the
payload field carries the same value by construction, 05
section 2) as the replay start for runRecovery. -/
def analyzeWal (wal : File) (walSize : UInt64) :
    IO (Result WalAnalysis) := do
  let mut hasUpdate : Std.HashMap TxId Unit := ∅
  let mut committed : Std.HashMap TxId Unit := ∅
  let mut maxTxId : UInt64 := 0
  let mut lastCheckpoint : UInt64 := 0
  let mut offset : UInt64 := 0
  let mut scanning := true
  while scanning do
    match ← Recovery.readRecordAt (fun off n => wal.readAt off n)
        walSize offset with
    | .error e => return .error e
    | .ok none => scanning := false  -- torn tail: stop here
    | .ok (some decoded) =>
      let record := decoded.record
      maxTxId := max maxTxId record.txId
      if record.type == .Checkpoint then
        lastCheckpoint := offset
      if record.type == .Commit then
        committed := committed.insert record.txId ()
      else if record.type == .Update then
        hasUpdate := hasUpdate.insert record.txId ()
      offset := offset + decoded.totalLength.toUInt64
  let mut losers : Std.HashMap TxId Unit := ∅
  for (tx, _) in hasUpdate.toList do
    if !committed.contains tx then
      losers := losers.insert tx ()
  return .ok
    { validLogEnd := offset, maxTxId := maxTxId,
      lastCheckpointLsn := lastCheckpoint,
      committed := committed, losers := losers }

/-- Phases 2–3 against a constructed DbInner whose log manager
starts at analysis.validLogEnd: redo replays committed
transactions' after-images in log order, starting at
analysis.lastCheckpointLsn (offset 0 when the log holds no
Checkpoint record), which establishes the final value of every
key any committed transaction wrote at or after that point —
keys written only before it already hold their final value in
the synced DB file; undo then restores, for each key written
only by losers, the before-image of the first update to that
key at or after the same point. (Undo is per key, not per
transaction: a runtime-aborted loser's before-image is stale
for any key a later transaction committed, so walking prev-LSN
chains after redo would clobber committed values — see 05
section 5's order note.)
A page checksum failure during replay is Error.Corrupt; the
open path treats that as a torn DB page and falls back to the
D8(b) rebuild (05 section 7) instead of failing the open. -/
def runRecovery (inner : DbInner) (analysis : WalAnalysis) :
    IO (Result Unit) := do
  -- Replay starts at the last Checkpoint record (D18). The
  -- start is sound because of what a Checkpoint certifies
  -- (05 sections 2 and 5): it is appended only by shutdown,
  -- after every active transaction was aborted — their Abort
  -- records precede it — and the DB file was synced through
  -- the record's own LSN. No transaction therefore spans a
  -- checkpoint, the transaction table is empty at that point,
  -- and every pre-checkpoint effect (committed values, and
  -- the runtime undo of aborted transactions) is already
  -- durable in the DB file. Undo facts are collected over the
  -- same post-checkpoint segment: a post-checkpoint loser's
  -- first before-image for a key reflects exactly the
  -- checkpointed state or a post-checkpoint writer, so the
  -- per-key argument of 05 section 5 applies unchanged within
  -- the segment. The Checkpoint record itself is a no-op when
  -- the pass steps over it.
  let facts ← IO.mkRef ({} : Recovery.RedoFacts)
  match ← Recovery.redoPass inner analysis (some facts)
      analysis.lastCheckpointLsn with
  | .error e => return .error e
  | .ok () => pure ()
  let facts ← facts.get
  let tree : Tree := ⟨inner.treeEnv⟩
  -- Phase 3 — undo, per key: for each key no committed
  -- transaction ever wrote (within the replayed segment),
  -- restore the before-image of the first update to it (the
  -- key's state at the segment's start). Keys with
  -- a committed writer are already final after redo and must
  -- not be touched. The applied images are absolute, so this
  -- phase is idempotent like redo. Pages are stamped with
  -- validLogEnd: every record they reflect is already durable
  -- (Db.open synced the valid prefix before recovery ran).
  -- (Iteration order of the map is arbitrary in the C++ too —
  -- unordered_map — and the per-key images are absolute, so
  -- order is unobservable.)
  for (key, before) in facts.loserFirstBefore.toList do
    if !facts.committedKeys.contains key then
      match ← Recovery.applyImage tree key before
          analysis.validLogEnd with
      | .error e => return .error e
      | .ok () => pure ()
  return .ok ()

/-- Phase 2 alone (redo), against a DbInner over a FRESH DB
file: the D8(b) torn-page rebuild (05 section 7). Only committed
transactions' after-images are applied, in log order; losers are
never applied to the fresh tree, so no undo phase exists here —
the rebuilt file's logical content is exactly the committed
state of the analyzed prefix. The replay always starts at
offset 0 (D18): the fresh file holds none of the
pre-checkpoint state, so no part of the log may be skipped. -/
def replayCommitted (inner : DbInner) (analysis : WalAnalysis) :
    IO (Result Unit) :=
  Recovery.redoPass inner analysis none 0

end JomoDB

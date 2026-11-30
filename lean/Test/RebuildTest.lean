/-
Port of `tests/rebuild_test.cpp`: the D8(b) torn-page rebuild
(05 section 7). A DB file page whose checksum fails — data page,
internal page, or the meta page itself — no longer fails
Db.open when the WAL certifies a non-empty valid prefix: open
rebuilds a fresh DB file by replaying the committed transactions
from the log, swaps it in atomically, and opens normally. Plus
the refusal cases where no rebuild may happen (a WAL that
certifies nothing must never let open fabricate an empty
database). Check-for-check correspondence with the C++ file.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.LogRecord
import JomoDB.Db
import JomoDB.Tx
import JomoDB.Open
import Test.Harness
import Test.TxTest
import Test.RecoveryTest
import Test.ShutdownTest

namespace Test.RebuildTest

open JomoDB
open Test.TxTest (checkOk commitKv committedGet)
open Test.RecoveryTest (appendToWal)

private def scratchDir : String :=
  "/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch"

private def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def scratchPath (name : String) : IO String := do
  IO.FS.createDirAll scratchDir
  return s!"{scratchDir}/reb-{name}"

private def cleanup (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")
  removeQuiet (base ++ ".rebuild")

private def pathExists (p : String) : IO Bool :=
  (System.FilePath.mk p).pathExists

/-- All entries as an ascending (key, value) string list. -/
def scanAll (h : Harness) (db : Db) :
    IO (List (String × String)) := do
  match ← db.begin with
  | .error e =>
    check h false s!"rebuild scan_all: begin ({e.error})"
    return []
  | .ok tx =>
    let mut out : List (String × String) := []
    match ← tx.scanRange ByteArray.empty ByteArray.empty with
    | .error e => check h false s!"rebuild scan_all: scan ({e.error})"
    | .ok entries =>
      check h true "rebuild scan_all: scan"
      out := entries.toList.map
        fun e => (stringOf e.key, stringOf e.value)
    checkOk h (← tx.commit) "rebuild scan_all: commit"
    return out

def readWholeFile (h : Harness) (path : String) : IO ByteArray := do
  match ← File.open path oRdOnly with
  | .error _ =>
    check h false "rebuild read whole: open"
    return ByteArray.empty
  | .ok f =>
    match ← f.size with
    | .error _ =>
      check h false "rebuild read whole: size"
      f.close
      return ByteArray.empty
    | .ok sz =>
      if sz == 0 then
        f.close
        return ByteArray.empty
      match ← f.readAt 0 sz.toNat with
      | .error _ =>
        check h false "rebuild read whole: read"
        f.close
        return ByteArray.empty
      | .ok bytes =>
        f.close
        return bytes

def writeWholeFile (h : Harness) (path : String)
    (bytes : ByteArray) : IO Unit := do
  match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
  | .error _ => check h false "rebuild write whole: open"
  | .ok f =>
    if !bytes.isEmpty then
      match ← f.writeAt 0 bytes with
      | .error _ => check h false "rebuild write whole: write"
      | .ok () => check h true "rebuild write whole: write"
    f.close

/-- Flips every bit of the byte at `offset` in the DB file: the
page containing it now fails its checksum. -/
def flipDbByte (h : Harness) (base : String)
    (offset : UInt64) : IO Unit := do
  match ← File.open base oRdWr with
  | .error _ => check h false "flip db: open"
  | .ok f =>
    match ← f.readAt offset 1 with
    | .error _ => check h false "flip db: read"
    | .ok b =>
      check h true "flip db: read"
      let flipped := ⟨#[b[0]! ^^^ 0xFF]⟩
      match ← f.writeAt offset flipped with
      | .error _ => check h false "flip db: write"
      | .ok () => check h true "flip db: write"
    f.close

def dbFileSize (h : Harness) (base : String) : IO UInt64 := do
  match ← File.open base oRdOnly with
  | .error _ =>
    check h false "db size: open"
    return 0
  | .ok f =>
    match ← f.size with
    | .ok sz => f.close; return sz
    | .error _ =>
      check h false "db size: size"
      f.close
      return 0

/-- Builds a small database with three committed keys, ended
with the INTERNAL close protocol: it flushes everything and —
unlike shutdown — writes no Checkpoint record. These scenarios
predate checkpoints, and their WALs must stay checkpoint-free
so the open-time detection and replay they exercise are the
ones 05 section 7 originally specified; the checkpoint-present
rebuild has its own scenario (tornPageWithCheckpointRebuilds).
(The C++ test ends these sessions by handle destruction, whose
internal close this is.) -/
def makeSmallDb (h : Harness) (name : String) : IO String := do
  let base ← scratchPath name
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"make_small {name}: open ({e.error})"
  | .ok db =>
    check h true s!"make_small {name}: open"
    commitKv h db "alpha" "1"
    commitKv h db "beta" "2"
    commitKv h db "gamma" "3"
    checkOk h (← db.inner.close) "make_small: internal close"
  return base

def smallModel : List (String × String) :=
  [("alpha", "1"), ("beta", "2"), ("gamma", "3")]

def pad4 (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (4 - s.length) '0') ++ s

-- ------------------------------------------------------------------
-- (a) A torn data page (the root leaf of a small database):
-- open rebuilds, the full committed content is present, the
-- database keeps working, and the .rebuild file is gone.
-- ------------------------------------------------------------------
def tornDataPageRebuilds (h : Harness) : IO Unit := do
  let base ← makeSmallDb h "data"
  flipDbByte h base (pageSize.toUInt64 + 128)  -- inside page 1
  match ← Db.open base with
  | .error e => check h false s!"reb-data: open ({e.error})"
  | .ok db =>
    check h true "reb-data: open (rebuilt)"
    check h ((← scanAll h db) == smallModel) "reb-data: model"
    check h (!(← pathExists (base ++ ".rebuild")))
      "reb-data: .rebuild consumed by rename"
    commitKv h db "delta" "4"
    checkOk h (← db.shutdown) "reb-data: shutdown"
  match ← Db.open base with
  | .error e => check h false s!"reb-data: reopen ({e.error})"
  | .ok db =>
    check h true "reb-data: reopen"
    check h ((← scanAll h db) ==
      [("alpha", "1"), ("beta", "2"), ("delta", "4"), ("gamma", "3")])
      "reb-data: model with delta"
    checkOk h (← db.shutdown) "reb-data: shutdown 2"
  cleanup base

-- ------------------------------------------------------------------
-- (b) A torn meta page: the meta checksum fails before any page
-- of the tree is read. The WAL alone certifies the content;
-- open rebuilds and the database is whole.
-- ------------------------------------------------------------------
def tornMetaPageRebuilds (h : Harness) : IO Unit := do
  let base ← makeSmallDb h "meta"
  flipDbByte h base 200  -- inside page 0, the meta page
  match ← Db.open base with
  | .error e => check h false s!"reb-meta: open ({e.error})"
  | .ok db =>
    check h true "reb-meta: open (rebuilt)"
    check h ((← scanAll h db) == smallModel) "reb-meta: model"
    commitKv h db "delta" "4"
    checkOk h (← db.shutdown) "reb-meta: shutdown"
  cleanup base

-- ------------------------------------------------------------------
-- (c) A torn internal page (the root of a grown, multi-level
-- tree — verified internal through the page layer before it is
-- corrupted), and then, after that rebuild, a torn non-root
-- page. Both rebuild to the full model.
-- ------------------------------------------------------------------
def tornInternalAndLeafPagesRebuild (h : Harness) : IO Unit := do
  let base ← scratchPath "grown"
  cleanup base
  let mut model : List (String × String) := []
  match ← Db.open base with
  | .error e => check h false s!"reb-grown: open ({e.error})"
  | .ok db =>
    check h true "reb-grown: open"
    for batch in [0:8] do
      match ← db.begin with
      | .error e => check h false s!"reb-grown: begin ({e.error})"
      | .ok tx =>
        for i in [0:100] do
          let n := batch * 100 + i
          let key := s!"key{pad4 n}"
          let value := String.ofList
            (List.replicate 100 (Char.ofNat ('a'.toNat + n % 26)))
          match ← tx.put (bytesOf key) (bytesOf value) with
          | .ok () =>
            check h true "reb-grown: put"
            model := model ++ [(key, value)]
          | .error e =>
            check h false s!"reb-grown: put ({e.error})"
        checkOk h (← tx.commit) "reb-grown: commit"
    -- Internal close, not shutdown (no Checkpoint record): the
    -- reopens below must replay the whole log, which is what
    -- reads — and so detects — the torn pages.
    checkOk h (← db.inner.close) "reb-grown: internal close"
  -- The root page (from the meta page) must be internal.
  let mut rootId : PageId := 0
  match ← File.open base oRdOnly with
  | .error _ => check h false "reb-grown: raw open"
  | .ok f =>
    match ← f.readAt 0 pageSize with
    | .error _ => check h false "reb-grown: meta read"
    | .ok metaImg =>
      check h true "reb-grown: meta read"
      match decodeMetaPage metaImg with
      | .error _ => check h false "reb-grown: meta decodes"
      | .ok metaPg =>
        check h true "reb-grown: meta decodes"
        rootId := metaPg.rootPageId
        match ← f.readAt (metaPg.rootPageId * pageSize.toUInt64)
            pageSize with
        | .error _ => check h false "reb-grown: root read"
        | .ok rootImg =>
          check h true "reb-grown: root read"
          check h (TreePage.type rootImg == .internal)
            "reb-grown: root is internal"
    f.close
  flipDbByte h base (rootId * pageSize.toUInt64 + 500)
  match ← Db.open base with
  | .error e => check h false s!"reb-grown: open torn root ({e.error})"
  | .ok db =>
    check h true "reb-grown: open torn root (rebuilt)"
    check h ((← scanAll h db) == model) "reb-grown: model after root rebuild"
    -- Internal close again, not shutdown: a Checkpoint here
    -- would move the next open's replay start past every
    -- record, and the torn page below would go unread — and
    -- undetected — at open (05 section 7's narrowed detection
    -- coverage under D18).
    checkOk h (← db.inner.close) "reb-grown: internal close 2"
  let pages := (← dbFileSize h base) / pageSize.toUInt64
  check h (pages > 2) "reb-grown: more than 2 pages"
  flipDbByte h base ((pages - 1) * pageSize.toUInt64 + 42)
  match ← Db.open base with
  | .error e => check h false s!"reb-grown: open torn leaf ({e.error})"
  | .ok db =>
    check h true "reb-grown: open torn leaf (rebuilt)"
    check h ((← scanAll h db) == model) "reb-grown: model after leaf rebuild"
    checkOk h (← db.shutdown) "reb-grown: shutdown"
  cleanup base

-- ------------------------------------------------------------------
-- (d) A stale .rebuild file is ignored by a healthy open and
-- discarded by a rebuilding one.
-- ------------------------------------------------------------------
def staleRebuildFileIsIgnored (h : Harness) : IO Unit := do
  let base ← makeSmallDb h "stale"
  let garbage := bytesOf "interrupted rebuild residue"
  writeWholeFile h (base ++ ".rebuild") garbage
  match ← Db.open base with
  | .error e => check h false s!"reb-stale: open ({e.error})"
  | .ok db =>
    check h true "reb-stale: open"
    check h ((← scanAll h db) == smallModel) "reb-stale: model"
    checkOk h (← db.shutdown) "reb-stale: shutdown"
  writeWholeFile h (base ++ ".rebuild") garbage
  flipDbByte h base (pageSize.toUInt64 + 64)
  match ← Db.open base with
  | .error e => check h false s!"reb-stale: open torn ({e.error})"
  | .ok db =>
    check h true "reb-stale: open torn (rebuilt)"
    check h ((← scanAll h db) == smallModel) "reb-stale: model 2"
    check h (!(← pathExists (base ++ ".rebuild")))
      "reb-stale: .rebuild gone after rebuild"
    checkOk h (← db.shutdown) "reb-stale: shutdown 2"
  cleanup base

-- ------------------------------------------------------------------
-- (e) A torn DB page and a torn WAL tail together: the rebuild
-- replays the valid prefix exactly as normal recovery defines
-- it, and the result is the prefix's committed state.
-- ------------------------------------------------------------------
def tornPageAndTornTail (h : Harness) : IO Unit := do
  let base ← makeSmallDb h "bothtorn"
  let partialRec : LogRecord :=
    { type := .Update, txId := 99, key := bytesOf "x",
      after := some (bytesOf "y") }
  let encoded := encodeLogRecord partialRec
  appendToWal h base (encoded.extract 0 10)
  appendToWal h base
    (⟨#[0xDE, 0xAD, 0xBE, 0xEF]⟩ ++ bytesOf " not a record at all")
  flipDbByte h base (pageSize.toUInt64 + 128)
  match ← Db.open base with
  | .error e => check h false s!"reb-both: open ({e.error})"
  | .ok db =>
    check h true "reb-both: open (rebuilt)"
    check h ((← scanAll h db) == smallModel) "reb-both: model"
    commitKv h db "delta" "4"
    checkOk h (← db.shutdown) "reb-both: shutdown"
  match ← Db.open base with
  | .error e => check h false s!"reb-both: reopen ({e.error})"
  | .ok db =>
    check h true "reb-both: reopen"
    check h ((← committedGet h db "delta") == some "4")
      "reb-both: delta is 4"
    check h ((← committedGet h db "alpha") == some "1")
      "reb-both: alpha is 1"
    checkOk h (← db.shutdown) "reb-both: shutdown 2"
  cleanup base

-- ------------------------------------------------------------------
-- (f) No rebuild without WAL evidence: an emptied or missing
-- WAL certifies no committed state, so a corrupt DB file still
-- fails the open with Error.Corrupt — open must never fabricate
-- an empty database.
-- ------------------------------------------------------------------
def noWalEvidenceNoRebuild (h : Harness) : IO Unit := do
  -- WAL emptied, DB page torn.
  let base ← makeSmallDb h "emptywal"
  writeWholeFile h (base ++ ".wal") ByteArray.empty
  flipDbByte h base (pageSize.toUInt64 + 128)
  match ← Db.open base with
  | .ok _ => check h false "reb-nowal: emptied wal open fails"
  | .error e =>
    checkEq h e.error .Corrupt "reb-nowal: emptied wal is Corrupt"
  cleanup base
  -- WAL missing, DB page torn.
  let base ← makeSmallDb h "nowal"
  removeQuiet (base ++ ".wal")
  flipDbByte h base (pageSize.toUInt64 + 128)
  match ← Db.open base with
  | .ok _ => check h false "reb-nowal: missing wal open fails"
  | .error e =>
    checkEq h e.error .Corrupt "reb-nowal: missing wal is Corrupt"
  cleanup base
  -- WAL missing, DB healthy: still Corrupt (exactly one file).
  let base ← makeSmallDb h "nowalok"
  removeQuiet (base ++ ".wal")
  match ← Db.open base with
  | .ok _ => check h false "reb-nowal: missing wal (healthy) fails"
  | .error e =>
    checkEq h e.error .Corrupt
      "reb-nowal: missing wal (healthy) is Corrupt"
  cleanup base

-- ------------------------------------------------------------------
-- Transaction IDs after a rebuild continue from the WAL's
-- maximum: a transaction begun after the rebuild that rolls back
-- stays rolled back across a reopen.
-- ------------------------------------------------------------------
def txIdsFreshAfterRebuild (h : Harness) : IO Unit := do
  let base ← scratchPath "txids"
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"reb-txids: open ({e.error})"
  | .ok db =>
    check h true "reb-txids: open"
    commitKv h db "k" "v1"
    checkOk h (← db.inner.close) "reb-txids: internal close"
  let upd : LogRecord :=
    { type := .Update, txId := 1000000, key := bytesOf "k",
      before := some (bytesOf "v1"), after := some (bytesOf "v2") }
  appendToWal h base (encodeLogRecord upd)
  let commit : LogRecord := { type := .Commit, txId := 1000000 }
  appendToWal h base (encodeLogRecord commit)
  flipDbByte h base (pageSize.toUInt64 + 128)
  match ← Db.open base with
  | .error e => check h false s!"reb-txids: open torn ({e.error})"
  | .ok db =>
    check h true "reb-txids: open torn (rebuilt)"
    check h ((← committedGet h db "k") == some "v2")
      "reb-txids: rebuild replayed crafted commit (k is v2)"
    match ← db.begin with
    | .error e => check h false s!"reb-txids: begin ({e.error})"
    | .ok tx =>
      checkOk h (← tx.put (bytesOf "k") (bytesOf "v3"))
        "reb-txids: put v3"
      checkOk h (← tx.rollback) "reb-txids: rollback"
    checkOk h (← db.shutdown) "reb-txids: shutdown 2"
  match ← Db.open base with
  | .error e => check h false s!"reb-txids: reopen ({e.error})"
  | .ok db =>
    check h true "reb-txids: reopen"
    check h ((← committedGet h db "k") == some "v2")
      "reb-txids: k still v2"
    checkOk h (← db.shutdown) "reb-txids: shutdown 3"
  cleanup base

-- ------------------------------------------------------------------
-- The CHECKPOINT semantics survive a rebuild: a database that
-- was rebuilt at open can be shut down, the Checkpoint record
-- lands last in the (unchanged, still appending) WAL with
-- payload == its own LSN, and the content reopens whole.
-- ------------------------------------------------------------------
def checkpointAfterRebuild (h : Harness) : IO Unit := do
  let base ← makeSmallDb h "ckptre"
  flipDbByte h base (pageSize.toUInt64 + 128)
  match ← Db.open base with
  | .error e => check h false s!"reb-ckpt: open ({e.error})"
  | .ok db =>
    check h true "reb-ckpt: open (rebuilt)"
    check h ((← scanAll h db) == smallModel) "reb-ckpt: model"
    checkOk h (← db.shutdown) "reb-ckpt: shutdown"
  let wal ← readWholeFile h (base ++ ".wal")
  check h (!wal.isEmpty) "reb-ckpt: wal non-empty"
  let records ← Test.ShutdownTest.walkWalImage h wal
  let mut checkpoints := 0
  for (offset, decoded) in records do
    if decoded.record.type == .Checkpoint then
      checkpoints := checkpoints + 1
      checkEq h decoded.record.checkpointLsn offset
        "reb-ckpt: payload is its own LSN"
      checkEq h (offset + decoded.totalLength.toUInt64)
        wal.size.toUInt64 "reb-ckpt: checkpoint is last"
  checkEq h checkpoints 1 "reb-ckpt: exactly one checkpoint"
  match ← Db.open base with
  | .error e => check h false s!"reb-ckpt: reopen ({e.error})"
  | .ok db =>
    check h true "reb-ckpt: reopen"
    check h ((← scanAll h db) == smallModel) "reb-ckpt: model 2"
    checkOk h (← db.shutdown) "reb-ckpt: shutdown 2"
  cleanup base

-- ------------------------------------------------------------------
-- (h) A torn page with a Checkpoint record in the WAL (D18):
-- the session below commits its data and shuts down cleanly,
-- so the WAL ends with a Checkpoint and the DB file holds the
-- full committed state. Tearing the root leaf is detected by
-- the open's root pre-check — a trigger that does not depend
-- on replay — and the rebuild recovers the PRE-checkpoint
-- committed data. That is the discriminating point: the
-- rebuild always replays the full log from offset 0, so the
-- data is there; a rebuild that (wrongly) started at the
-- checkpoint like normal recovery would produce an empty
-- database, because no post-checkpoint records exist.
-- ------------------------------------------------------------------
def tornPageWithCheckpointRebuilds (h : Harness) : IO Unit := do
  let base ← scratchPath "ckpttorn"
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"reb-ckpttorn: open ({e.error})"
  | .ok db =>
    check h true "reb-ckpttorn: open"
    commitKv h db "alpha" "1"
    commitKv h db "beta" "2"
    commitKv h db "gamma" "3"
    checkOk h (← db.shutdown) "reb-ckpttorn: shutdown"
  flipDbByte h base (pageSize.toUInt64 + 128)  -- page 1: root leaf
  match ← Db.open base with
  | .error e =>
    check h false s!"reb-ckpttorn: open torn ({e.error})"
  | .ok db =>
    check h true "reb-ckpttorn: open torn (rebuilt)"
    check h ((← scanAll h db) == smallModel) "reb-ckpttorn: model"
    check h (!(← pathExists (base ++ ".rebuild")))
      "reb-ckpttorn: .rebuild consumed by rename"
    checkOk h (← db.shutdown) "reb-ckpttorn: shutdown 2"
  cleanup base

def run (h : Harness) : IO Unit := do
  tornDataPageRebuilds h
  tornMetaPageRebuilds h
  tornInternalAndLeafPagesRebuild h
  staleRebuildFileIsIgnored h
  tornPageAndTornTail h
  noWalEvidenceNoRebuild h
  txIdsFreshAfterRebuild h
  checkpointAfterRebuild h
  tornPageWithCheckpointRebuilds h

end Test.RebuildTest

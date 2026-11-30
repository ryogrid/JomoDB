/-
Port of `tests/shutdown_test.cpp`: graceful shutdown
(Db.shutdown) and the CHECKPOINT WAL record. Check-for-check
correspondence with the C++ file. The C++ "crash state" is a
pair of file copies taken mid-session; the port does the same
(all port writes are direct syscalls, so a copy taken while the
session is live holds exactly what a crashed process would
leave).
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.LogRecord
import JomoDB.Db
import JomoDB.Tx
import JomoDB.Recovery
import JomoDB.Open
import Test.Harness
import Test.TxTest

namespace Test.ShutdownTest

open JomoDB
open Test.TxTest (checkOk checkErrAny errOf commitKv walFileSize)

private def scratchDir : String :=
  "/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch"

private def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def scratchPath (name : String) : IO String := do
  IO.FS.createDirAll scratchDir
  return s!"{scratchDir}/sd-{name}"

private def cleanup (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")
  removeQuiet (base ++ ".rebuild")

def openFresh (h : Harness) (name : String) : IO Db := do
  let base ← scratchPath name
  cleanup base
  match ← Db.open base with
  | .ok db => check h true "open fresh: ok"; return db
  | .error e =>
    check h false s!"open fresh: ok ({e.error})"
    Test.TxTest.dummyDb

def reopen (h : Harness) (name : String) : IO Db := do
  let base ← scratchPath name
  match ← Db.open base with
  | .ok db => check h true "reopen: ok"; return db
  | .error e =>
    check h false s!"reopen: ok ({e.error})"
    Test.TxTest.dummyDb

/-- All entries as an ascending (key, value) string list. -/
def scanAll (h : Harness) (db : Db) :
    IO (List (String × String)) := do
  match ← db.begin with
  | .error e =>
    check h false s!"scan_all: begin ({e.error})"
    return []
  | .ok tx =>
    let mut out : List (String × String) := []
    match ← tx.scanRange ByteArray.empty ByteArray.empty with
    | .error e => check h false s!"scan_all: scan ({e.error})"
    | .ok entries =>
      check h true "scan_all: scan"
      out := entries.toList.map
        fun e => (stringOf e.key, stringOf e.value)
    checkOk h (← tx.commit) "scan_all: commit"
    return out

def readWholeFile (h : Harness) (path : String) : IO ByteArray := do
  match ← File.open path oRdOnly with
  | .error _ =>
    check h false "read whole: open"
    return ByteArray.empty
  | .ok f =>
    match ← f.size with
    | .error _ =>
      check h false "read whole: size"
      f.close
      return ByteArray.empty
    | .ok sz =>
      if sz == 0 then
        f.close
        return ByteArray.empty
      match ← f.readAt 0 sz.toNat with
      | .error _ =>
        check h false "read whole: read"
        f.close
        return ByteArray.empty
      | .ok bytes =>
        f.close
        return bytes

def writeWholeFile (h : Harness) (path : String)
    (bytes : ByteArray) : IO Unit := do
  match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
  | .error _ => check h false "write whole: open"
  | .ok f =>
    if !bytes.isEmpty then
      match ← f.writeAt 0 bytes with
      | .error _ => check h false "write whole: write"
      | .ok () => check h true "write whole: write"
    f.close

/-- Walks a WAL image with the project's own codec; returns the
(offset, record) pairs. A decode failure is a test failure. -/
def walkWalImage (h : Harness) (wal : ByteArray) :
    IO (Array (UInt64 × DecodedRecord)) := do
  let mut records : Array (UInt64 × DecodedRecord) := #[]
  let mut offset : Nat := 0
  let mut failed := false
  while offset < wal.size && !failed do
    match decodeLogRecord (wal.extract offset wal.size) with
    | .error _ =>
      check h false "walk wal: record decodes"
      failed := true
    | .ok decoded =>
      check h true "walk wal: record decodes"
      records := records.push (offset.toUInt64, decoded)
      offset := offset + decoded.totalLength
  checkEq h offset wal.size "walk wal: ends exactly at file size"
  return records

-- ------------------------------------------------------------------
-- Shutdown with a still-active transaction: the transaction is
-- aborted, its writes never become visible, committed data is
-- untouched, and no new transaction can begin.
-- ------------------------------------------------------------------
def shutdownAbortsActiveTx (h : Harness) : IO Unit := do
  let db ← openFresh h "abort"
  commitKv h db "k1" "v1"
  commitKv h db "keep" "safe"
  match ← db.begin with
  | .error e => check h false s!"sd-abort: begin ({e.error})"
  | .ok tx =>
    checkOk h (← tx.put (bytesOf "k2") (bytesOf "v2"))
      "sd-abort: put k2"
    checkOk h (← tx.put (bytesOf "k1") (bytesOf "changed"))
      "sd-abort: put k1"
    checkOk h (← db.shutdown) "sd-abort: shutdown"
    -- The aborted handle answers DbClosed to everything (the
    -- closing state is checked before the transaction's own
    -- phase).
    checkErr h (← tx.put (bytesOf "x") (bytesOf "y")) .DbClosed
      "sd-abort: put after shutdown"
    checkErrAny h (← tx.get (bytesOf "k1")) .DbClosed
      "sd-abort: get after shutdown"
    checkErr h (← tx.commit) .DbClosed "sd-abort: commit"
    checkErr h (← tx.rollback) .DbClosed "sd-abort: rollback"
  checkErrAny h (← db.begin) .DbClosed "sd-abort: begin"
  checkOk h (← db.close) "sd-abort: close"
  let db2 ← reopen h "abort"
  check h ((← scanAll h db2) == [("k1", "v1"), ("keep", "safe")])
    "sd-abort: committed state intact, aborted writes absent"
  checkOk h (← db2.close) "sd-abort: close 2"
  cleanup (← scratchPath "abort")

-- ------------------------------------------------------------------
-- After a successful shutdown the DB file stands alone: empty
-- the WAL of the closed database and everything committed must
-- still be there (see the C++ file header for why this is the
-- honest form of the check).
-- ------------------------------------------------------------------
def shutdownFlushesDbFile (h : Harness) : IO Unit := do
  let base ← scratchPath "flush"
  cleanup base
  let mut model : List (String × String) := []
  match ← Db.open base with
  | .error e => check h false s!"sd-flush: open ({e.error})"
  | .ok db =>
    check h true "sd-flush: open"
    commitKv h db "a" "1"
    commitKv h db "b" "2"
    commitKv h db "c" "3"
    commitKv h db "a" "1b"
    match ← db.begin with
    | .error e => check h false s!"sd-flush: begin ({e.error})"
    | .ok tx =>
      checkOk h (← tx.delete_ (bytesOf "b")) "sd-flush: delete b"
      checkOk h (← tx.commit) "sd-flush: commit delete"
    model := [("a", "1b"), ("c", "3")]
    checkOk h (← db.shutdown) "sd-flush: shutdown"
    checkOk h (← db.close) "sd-flush: close"
  writeWholeFile h (base ++ ".wal") ByteArray.empty
  match ← Db.open base with
  | .error e => check h false s!"sd-flush: reopen ({e.error})"
  | .ok db =>
    check h true "sd-flush: reopen"
    check h ((← scanAll h db) == model)
      "sd-flush: state survives on the DB file alone"
    -- The database keeps working on the emptied log.
    commitKv h db "d" "4"
    model := model ++ [("d", "4")]
    checkOk h (← db.close) "sd-flush: close 2"
    match ← Db.open base with
    | .error e => check h false s!"sd-flush: reopen 2 ({e.error})"
    | .ok db2 =>
      check h true "sd-flush: reopen 2"
      check h ((← scanAll h db2) == model)
        "sd-flush: state after more work"
      checkOk h (← db2.close) "sd-flush: close 3"
  cleanup base

-- ------------------------------------------------------------------
-- The documented shutdown/close matrix: a successful shutdown
-- is idempotent — including across a later close — while a
-- shutdown that arrives only after a close it never preceded is
-- refused with DbClosed.
-- ------------------------------------------------------------------
def closeShutdownMatrix (h : Harness) : IO Unit := do
  let db ← openFresh h "matrix"
  commitKv h db "k" "v"
  checkOk h (← db.shutdown) "matrix: shutdown"
  checkOk h (← db.shutdown) "matrix: shutdown idempotent"
  checkOk h (← db.close) "matrix: close"
  checkOk h (← db.close) "matrix: close idempotent"
  checkOk h (← db.shutdown) "matrix: shutdown after close ok"
  let db2 ← openFresh h "matrix2"
  commitKv h db2 "k" "v"
  checkOk h (← db2.close) "matrix2: close"
  checkErr h (← db2.shutdown) .DbClosed
    "matrix2: shutdown after close is DbClosed"
  let want : List (String × String) := [("k", "v")]
  let db3 ← reopen h "matrix"
  check h ((← scanAll h db3) == want) "matrix: state"
  checkOk h (← db3.close) "matrix: close reopened"
  let db4 ← reopen h "matrix2"
  check h ((← scanAll h db4) == want) "matrix2: state"
  checkOk h (← db4.close) "matrix2: close reopened"
  cleanup (← scratchPath "matrix")
  cleanup (← scratchPath "matrix2")

-- ------------------------------------------------------------------
-- Tx handles after shutdown: finished and still-active alike,
-- every operation answers DbClosed.
-- ------------------------------------------------------------------
def txHandlesAfterShutdown (h : Harness) : IO Unit := do
  let db ← openFresh h "handles"
  commitKv h db "k" "v"
  match ← db.begin with
  | .error e => check h false s!"handles: begin done ({e.error})"
  | .ok done =>
    checkOk h (← done.put (bytesOf "done-k") (bytesOf "1"))
      "handles: done put"
    checkOk h (← done.commit) "handles: done commit"
    match ← db.begin with
    | .error e => check h false s!"handles: begin reader ({e.error})"
    | .ok reader =>
      check h ((← reader.get (bytesOf "k")).isOk) "handles: reader get"
      checkOk h (← db.shutdown) "handles: shutdown"
      checkErr h (← done.put (bytesOf "x") (bytesOf "y")) .DbClosed
        "handles: done put"
      checkErr h (← done.commit) .DbClosed "handles: done commit 2"
      checkErrAny h (← reader.get (bytesOf "k")) .DbClosed
        "handles: reader get"
      checkErr h (← reader.delete_ (bytesOf "k")) .DbClosed
        "handles: reader delete"
      checkErrAny h
        (← reader.scanRange ByteArray.empty ByteArray.empty)
        .DbClosed "handles: reader scan"
      checkErr h (← reader.rollback) .DbClosed
        "handles: reader rollback"
  checkOk h (← db.close) "handles: close"
  cleanup (← scratchPath "handles")

-- ------------------------------------------------------------------
-- The CHECKPOINT record is physically in the WAL after
-- shutdown, in the project's own codec/analysis view: exactly
-- one, last in the file, payload == its own LSN (the recovery
-- point), no transaction, no chain.
-- ------------------------------------------------------------------
def checkpointRecordInWal (h : Harness) : IO Unit := do
  let base ← scratchPath "ckpt"
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"ckpt: open ({e.error})"
  | .ok db =>
    check h true "ckpt: open"
    commitKv h db "a" "1"
    commitKv h db "b" "2"
    checkOk h (← db.shutdown) "ckpt: shutdown"
    checkOk h (← db.close) "ckpt: close"
  let wal ← readWholeFile h (base ++ ".wal")
  check h (!wal.isEmpty) "ckpt: wal non-empty"
  let records ← walkWalImage h wal
  let mut checkpoints := 0
  for (offset, decoded) in records do
    if decoded.record.type == .Checkpoint then
      checkpoints := checkpoints + 1
      checkEq h decoded.record.txId 0 "ckpt: tx id 0"
      checkEq h decoded.record.prevLsn 0 "ckpt: prev lsn 0"
      checkEq h decoded.record.checkpointLsn offset
        "ckpt: payload is its own LSN"
      checkEq h (offset + decoded.totalLength.toUInt64)
        wal.size.toUInt64 "ckpt: checkpoint is last"
  checkEq h checkpoints 1 "ckpt: exactly one checkpoint"
  -- The project's own analysis path accepts the WAL unchanged:
  -- the record enters neither the committed nor the loser set.
  match ← File.open (base ++ ".wal") oRdOnly with
  | .error _ => check h false "ckpt: analysis open"
  | .ok f =>
    match ← analyzeWal f wal.size.toUInt64 with
    | .error e => check h false s!"ckpt: analysis ({e.error})"
    | .ok analysis =>
      check h true "ckpt: analysis"
      checkEq h analysis.validLogEnd wal.size.toUInt64
        "ckpt: analysis end is file size"
      checkEq h analysis.committed.size 2 "ckpt: two committed"
      check h analysis.losers.isEmpty "ckpt: no losers"
    f.close
  cleanup base

-- ------------------------------------------------------------------
-- Work committed after a checkpoint: the record sits mid-log
-- and the committed-prefix model is undisturbed — a crash state
-- frozen by copying both files mid-session recovers to the full
-- committed state.
-- ------------------------------------------------------------------
def checkpointThenMoreWorkSurvivesCrashState (h : Harness) :
    IO Unit := do
  let base ← scratchPath "ckcrash"
  let copy ← scratchPath "ckcrash-copy"
  cleanup base
  cleanup copy
  let mut model : List (String × String) := []
  match ← Db.open base with
  | .error e => check h false s!"ckcrash: open ({e.error})"
  | .ok db =>
    check h true "ckcrash: open"
    commitKv h db "a" "1"
    model := [("a", "1")]
    checkOk h (← db.shutdown) "ckcrash: shutdown"
    checkOk h (← db.close) "ckcrash: close"
  match ← Db.open base with
  | .error e => check h false s!"ckcrash: reopen ({e.error})"
  | .ok db =>
    check h true "ckcrash: reopen"
    commitKv h db "b" "2"
    commitKv h db "a" "1b"
    model := [("a", "1b"), ("b", "2")]
    -- Freeze the crash state: copies of both files while the
    -- session is live. The copies are what a crash leaves —
    -- WAL complete through the last commit, DB file possibly
    -- behind. Closing the original afterwards does not touch
    -- the copies.
    writeWholeFile h copy (← readWholeFile h base)
    writeWholeFile h (copy ++ ".wal")
      (← readWholeFile h (base ++ ".wal"))
    checkOk h (← db.close) "ckcrash: close 2"
  -- The checkpoint is mid-log in the copied WAL: records
  -- follow it.
  let copyWal ← readWholeFile h (copy ++ ".wal")
  let records ← walkWalImage h copyWal
  check h (!records.isEmpty) "ckcrash: copied wal non-empty"
  let mut checkpointMidLog := false
  for (offset, decoded) in records do
    if decoded.record.type == .Checkpoint &&
        offset + decoded.totalLength.toUInt64 <
          copyWal.size.toUInt64 then
      checkpointMidLog := true
  check h checkpointMidLog "ckcrash: checkpoint is mid-log"
  match ← Db.open copy with
  | .error e => check h false s!"ckcrash: open copy ({e.error})"
  | .ok db =>
    check h true "ckcrash: open copy"
    check h ((← scanAll h db) == model)
      "ckcrash: copy recovers to full committed state"
    checkOk h (← db.close) "ckcrash: close copy"
  cleanup base
  cleanup copy

-- ------------------------------------------------------------------
-- A poisoned Db: the commit flush fails under an RLIMIT_FSIZE
-- cap (the tx_test technique) and latches the log manager's
-- sticky error. Shutdown must still run its protocol, attempt
-- the flush, and report Error::Io — never claim success — and
-- a retry reports it again.
-- ------------------------------------------------------------------
def poisonedDbShutdownReportsError (h : Harness) : IO Unit := do
  let base ← scratchPath "poison"
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"sd-poison: open ({e.error})"
  | .ok db =>
    check h true "sd-poison: open"
    commitKv h db "base" "1"
    checkOk h (← db.close) "sd-poison: close setup"
  match ← Db.open base with
  | .error e => check h false s!"sd-poison: reopen ({e.error})"
  | .ok db =>
    check h true "sd-poison: reopen"
    let walBytes ← walFileSize h base
    check h (walBytes > 0) "sd-poison: wal non-empty"
    match ← db.begin with
    | .error e => check h false s!"sd-poison: begin ({e.error})"
    | .ok tx =>
      -- Buffered WAL append only: no file write happens yet.
      checkOk h (← tx.put (bytesOf "phantom") (bytesOf "evil"))
        "sd-poison: put phantom"
      checkOk h (← capFileSize walBytes) "sd-poison: cap installed"
      let committed ← tx.commit
      checkOk h (← restoreFileSize) "sd-poison: cap restored"
      checkErr h committed .Io "sd-poison: commit fails with Io"
    checkErr h (← db.shutdown) .Io "sd-poison: shutdown answers Io"
    checkErr h (← db.shutdown) .Io
      "sd-poison: shutdown retry answers Io"
    let _ ← db.close
  cleanup base

def run (h : Harness) : IO Unit := do
  shutdownAbortsActiveTx h
  shutdownFlushesDbFile h
  closeShutdownMatrix h
  txHandlesAfterShutdown h
  checkpointRecordInWal h
  checkpointThenMoreWorkSurvivesCrashState h
  poisonedDbShutdownReportsError h

end Test.ShutdownTest

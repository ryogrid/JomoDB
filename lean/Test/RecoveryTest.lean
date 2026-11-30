/-
Port of `tests/recovery_test.cpp`: recovery (05 section 5) —
torn WAL tails, hand-crafted WAL scenarios (committed survives,
loser undone per-key), transaction-ID non-reuse across crashes,
and reopening after a runtime abort. Check-for-check
correspondence with the C++ file.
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

namespace Test.RecoveryTest

open JomoDB
open Test.TxTest (checkOk checkErrAny commitKv committedGet)

private def scratchDir : String :=
  "/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch"

private def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def scratchPath (name : String) : IO String := do
  IO.FS.createDirAll scratchDir
  return s!"{scratchDir}/rec-{name}"

private def cleanup (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")
  removeQuiet (base ++ ".rebuild")

def appendToWal (h : Harness) (base : String)
    (bytes : ByteArray) : IO Unit := do
  match ← File.open (base ++ ".wal") oRdWr with
  | .error _ => check h false "append wal: open"
  | .ok f =>
    check h true "append wal: open"
    match ← f.size with
    | .error _ => check h false "append wal: size"
    | .ok sz =>
      check h true "append wal: size"
      match ← f.writeAt sz bytes with
      | .error _ => check h false "append wal: write"
      | .ok () => check h true "append wal: write"
    f.close

def walSize (h : Harness) (base : String) : IO UInt64 := do
  match ← File.open (base ++ ".wal") oRdOnly with
  | .error _ =>
    check h false "wal size: open"
    return 0
  | .ok f =>
    match ← f.size with
    | .ok sz => f.close; return sz
    | .error _ =>
      check h false "wal size: size"
      f.close
      return 0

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

/-- Builds a database with two committed keys, shut down
cleanly (its WAL therefore ends with a Checkpoint record). -/
def makeDb (h : Harness) (name : String) : IO String := do
  let base ← scratchPath name
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"make_db {name}: open ({e.error})"
  | .ok db =>
    check h true s!"make_db {name}: open"
    commitKv h db "alpha" "1"
    commitKv h db "beta" "2"
    checkOk h (← db.shutdown) "make_db: shutdown"
  return base

def checkTwoKeys (h : Harness) (base : String) : IO Unit := do
  match ← Db.open base with
  | .error e => check h false s!"two keys: open ({e.error})"
  | .ok db =>
    check h true "two keys: open"
    check h ((← committedGet h db "alpha") == some "1")
      "two keys: alpha is 1"
    check h ((← committedGet h db "beta") == some "2")
      "two keys: beta is 2"
    checkOk h (← db.shutdown) "two keys: shutdown"

-- ------------------------------------------------------------------
-- A torn tail (partial record, then garbage) is ignored; the
-- database opens, the committed prefix is intact, and new appends
-- overwrite the tail so the database keeps working.
-- ------------------------------------------------------------------
def tornTailIsIgnored (h : Harness) : IO Unit := do
  let base ← makeDb h "torn"
  let partialRec : LogRecord :=
    { type := .Update, txId := 99, key := bytesOf "x",
      after := some (bytesOf "y") }
  let encoded := encodeLogRecord partialRec
  appendToWal h base (encoded.extract 0 10)
  appendToWal h base
    ⟨#[0xDE, 0xAD, 0xBE, 0xEF]⟩ -- plus raw garbage text bytes
  appendToWal h base (bytesOf " not a record at all")
  checkTwoKeys h base
  match ← Db.open base with
  | .error e => check h false s!"torn: open 2 ({e.error})"
  | .ok db =>
    check h true "torn: open 2"
    commitKv h db "gamma" "3"
    checkOk h (← db.shutdown) "torn: shutdown 2"
  match ← Db.open base with
  | .error e => check h false s!"torn: open 3 ({e.error})"
  | .ok db =>
    check h true "torn: open 3"
    check h ((← committedGet h db "gamma") == some "3")
      "torn: gamma is 3"
    check h ((← committedGet h db "alpha") == some "1")
      "torn: alpha is 1"
    checkOk h (← db.shutdown) "torn: shutdown 3"
  cleanup base

-- ------------------------------------------------------------------
-- A full-length record whose CRC fails is a torn tail too — and
-- scanning stops there even if valid records follow it.
-- ------------------------------------------------------------------
def badCrcStopsTheScan (h : Harness) : IO Unit := do
  let base ← makeDb h "badcrc"
  let bad : LogRecord :=
    { type := .Update, txId := 50, key := bytesOf "alpha",
      after := some (bytesOf "99") }
  let encoded := encodeLogRecord bad
  let broken := encoded.set! 10 (encoded[10]! ^^^ 0x01)
  appendToWal h base broken
  let upd : LogRecord :=
    { type := .Update, txId := 51, key := bytesOf "alpha",
      after := some (bytesOf "7") }
  appendToWal h base (encodeLogRecord upd)
  let commit : LogRecord := { type := .Commit, txId := 51 }
  appendToWal h base (encodeLogRecord commit)
  for round in [1, 2] do
    match ← Db.open base with
    | .error e => check h false s!"badcrc {round}: open ({e.error})"
    | .ok db =>
      check h true s!"badcrc {round}: open"
      check h ((← committedGet h db "alpha") == some "1")
        s!"badcrc {round}: alpha still 1 (not 99/7)"
      checkOk h (← db.shutdown) s!"badcrc {round}: shutdown"
  cleanup base

-- ------------------------------------------------------------------
-- Hand-crafted WAL: a committed transaction whose pages never
-- reached the DB file is redone, and a loser (updates, no Commit)
-- that wrote the same key later in the log does not disturb the
-- result: the key has a committed writer, so per-key undo skips
-- it (05 section 5), and the final state is the winner's value,
-- established by redo alone.
-- ------------------------------------------------------------------
def craftedCommittedRedoAndLoserUndo (h : Harness) : IO Unit := do
  let base ← scratchPath "crafted"
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"crafted: open ({e.error})"
  | .ok db =>
    check h true "crafted: open"
    commitKv h db "k" "committed"
    checkOk h (← db.shutdown) "crafted: shutdown"
  let win : LogRecord :=
    { type := .Update, txId := 100, key := bytesOf "k",
      before := some (bytesOf "committed"),
      after := some (bytesOf "win") }
  let winBytes := encodeLogRecord win
  appendToWal h base winBytes
  let winEnd ← walSize h base
  let winCommit : LogRecord :=
    { type := .Commit, txId := 100,
      prevLsn := winEnd - winBytes.size.toUInt64 }
  appendToWal h base (encodeLogRecord winCommit)
  let lose : LogRecord :=
    { type := .Update, txId := 101, key := bytesOf "k",
      before := some (bytesOf "win"),
      after := some (bytesOf "lose") }
  appendToWal h base (encodeLogRecord lose)
  -- No Commit record for tx 101: it is a loser.
  for round in [1, 2] do
    match ← Db.open base with
    | .error e => check h false s!"crafted {round}: open ({e.error})"
    | .ok db =>
      check h true s!"crafted {round}: open"
      check h ((← committedGet h db "k") == some "win")
        s!"crafted {round}: k is win"
      checkOk h (← db.shutdown) s!"crafted {round}: shutdown"
  cleanup base

-- ------------------------------------------------------------------
-- A transaction ID from the WAL must never be reused: if it were,
-- a later loser's records would inherit an earlier incarnation's
-- Commit record.
-- ------------------------------------------------------------------
def txIdsNotReused (h : Harness) : IO Unit := do
  let base ← scratchPath "txids"
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"txids: open ({e.error})"
  | .ok db =>
    check h true "txids: open"
    commitKv h db "k" "v1"
    checkOk h (← db.shutdown) "txids: shutdown"
  let upd : LogRecord :=
    { type := .Update, txId := 1000000, key := bytesOf "k",
      before := some (bytesOf "v1"), after := some (bytesOf "v2") }
  appendToWal h base (encodeLogRecord upd)
  let commit : LogRecord := { type := .Commit, txId := 1000000 }
  appendToWal h base (encodeLogRecord commit)
  match ← Db.open base with
  | .error e => check h false s!"txids: reopen ({e.error})"
  | .ok db =>
    check h true "txids: reopen"
    check h ((← committedGet h db "k") == some "v2")
      "txids: k is v2"
    match ← db.begin with
    | .error e => check h false s!"txids: begin ({e.error})"
    | .ok tx =>
      checkOk h (← tx.put (bytesOf "k") (bytesOf "v3"))
        "txids: put v3"
      checkOk h (← tx.rollback) "txids: rollback"
    checkOk h (← db.shutdown) "txids: shutdown 2"
  match ← Db.open base with
  | .error e => check h false s!"txids: reopen 2 ({e.error})"
  | .ok db =>
    check h true "txids: reopen 2"
    check h ((← committedGet h db "k") == some "v2")
      "txids: k still v2 (rollback stayed rolled back)"
    checkOk h (← db.shutdown) "txids: shutdown 3"
  cleanup base

-- ------------------------------------------------------------------
-- An aborted-at-runtime transaction whose undo pages reached the
-- DB file (forced by a tiny buffer pool and the flush at
-- shutdown) stays aborted after reopen: recovery undoes it from
-- the WAL.
-- ------------------------------------------------------------------
def runtimeAbortSurvivesReopen (h : Harness) : IO Unit := do
  let base ← scratchPath "abortreopen"
  cleanup base
  match ← Db.openWithOptions base { frameCount := 4 } with
  | .error e => check h false s!"abortreopen: open ({e.error})"
  | .ok db =>
    check h true "abortreopen: open"
    commitKv h db "k" "orig"
    match ← db.begin with
    | .error e => check h false s!"abortreopen: begin ({e.error})"
    | .ok tx =>
      checkOk h (← tx.put (bytesOf "k") (bytesOf "changed"))
        "abortreopen: put changed"
      for i in [0:200] do
        let key := s!"filler{pad3 i}"
        checkOk h (← tx.put (bytesOf key) (bytesOf "f"))
          s!"abortreopen: put {key}"
      checkOk h (← tx.rollback) "abortreopen: rollback"
    checkOk h (← db.shutdown) "abortreopen: shutdown"
  match ← Db.open base with
  | .error e => check h false s!"abortreopen: reopen ({e.error})"
  | .ok db =>
    check h true "abortreopen: reopen"
    check h ((← committedGet h db "k") == some "orig")
      "abortreopen: k is orig"
    check h ((← committedGet h db "filler000") == none)
      "abortreopen: filler000 absent"
    checkOk h (← db.shutdown) "abortreopen: shutdown 2"
  cleanup base
where
  pad3 (n : Nat) : String :=
    let s := toString n
    String.ofList (List.replicate (3 - s.length) '0') ++ s

-- ------------------------------------------------------------------
-- Checkpoint-start recovery (D18), the end-to-end form: session
-- 1 commits data and shuts down cleanly, so the WAL holds a
-- Checkpoint record and the DB file is durable through it.
-- Session 2 adds a committed write and an uncommitted one, then
-- "crashes" — the crash state is frozen by copying both files
-- mid-session (the ShutdownTest technique). Reopening the
-- copies must show the pre-checkpoint data intact, the
-- post-checkpoint commit present, and the uncommitted write
-- absent.
-- ------------------------------------------------------------------
def checkpointStartRecoversPostCheckpointWork (h : Harness) :
    IO Unit := do
  let base ← scratchPath "ckptstart"
  let copy ← scratchPath "ckptstart-copy"
  cleanup base
  cleanup copy
  match ← Db.open base with
  | .error e => check h false s!"ckptstart: open ({e.error})"
  | .ok db =>
    check h true "ckptstart: open"
    commitKv h db "pre" "old"
    commitKv h db "keep" "1"
    checkOk h (← db.shutdown) "ckptstart: shutdown"
  match ← Db.open base with
  | .error e => check h false s!"ckptstart: reopen ({e.error})"
  | .ok db =>
    check h true "ckptstart: reopen"
    match ← db.begin with
    | .error e => check h false s!"ckptstart: begin ghost ({e.error})"
    | .ok ghost =>
      checkOk h (← ghost.put (bytesOf "ghost") (bytesOf "x"))
        "ckptstart: ghost put"
      -- A commit after the ghost's put: its flush carries the
      -- ghost's Update record into the file copy below, so the
      -- loser is genuinely present in the crash state's WAL.
      commitKv h db "post" "new"
      writeWholeFile h copy (← readWholeFile h base)
      writeWholeFile h (copy ++ ".wal")
        (← readWholeFile h (base ++ ".wal"))
      -- The session value is dropped without shutdown — for
      -- the copies, this is the crash.
  -- The frozen WAL really has a checkpoint to start from, with
  -- records after it.
  match ← File.open (copy ++ ".wal") oRdOnly with
  | .error _ => check h false "ckptstart: analysis open"
  | .ok f =>
    match ← f.size with
    | .error _ => check h false "ckptstart: analysis size"
    | .ok sz =>
      match ← analyzeWal f sz with
      | .error e => check h false s!"ckptstart: analysis ({e.error})"
      | .ok analysis =>
        check h true "ckptstart: analysis"
        check h (analysis.lastCheckpointLsn > 0)
          "ckptstart: checkpoint present"
        check h (analysis.lastCheckpointLsn < analysis.validLogEnd)
          "ckptstart: records follow the checkpoint"
    f.close
  match ← Db.open copy with
  | .error e => check h false s!"ckptstart: open copy ({e.error})"
  | .ok db =>
    check h true "ckptstart: open copy"
    check h ((← committedGet h db "pre") == some "old")
      "ckptstart: pre-checkpoint data intact"
    check h ((← committedGet h db "keep") == some "1")
      "ckptstart: keep intact"
    check h ((← committedGet h db "post") == some "new")
      "ckptstart: post-checkpoint commit present"
    check h ((← committedGet h db "ghost") == none)
      "ckptstart: uncommitted write absent"
    checkOk h (← db.shutdown) "ckptstart: shutdown copy"
  cleanup base
  cleanup copy

-- ------------------------------------------------------------------
-- Checkpoint-start recovery (D18), the discriminating form:
-- pre-checkpoint records are NOT replayed. The DB file holds
-- "victim" at its checkpointed value; the WAL is then replaced
-- wholesale with a crafted one holding a committed PUT of
-- "victim" to a STALE value BEFORE a Checkpoint record, and
-- nothing after it. Opening must yield the checkpointed value:
-- full replay would wrongly resurrect the stale one. (The
-- crafted checkpoint's payload is its own offset, exactly as
-- shutdown writes it.)
-- ------------------------------------------------------------------
def checkpointStartSkipsStaleReplay (h : Harness) : IO Unit := do
  let base ← scratchPath "ckptstale"
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"ckptstale: open ({e.error})"
  | .ok db =>
    check h true "ckptstale: open"
    commitKv h db "victim" "good"
    commitKv h db "other" "x"
    checkOk h (← db.shutdown) "ckptstale: shutdown"
  -- The crafted WAL: [Update tx7 victim=stale][Commit tx7]
  -- [Checkpoint]. It certifies nothing about "other" — that
  -- key's value comes from the DB file alone.
  let upd : LogRecord :=
    { type := .Update, txId := 7, key := bytesOf "victim",
      after := some (bytesOf "stale") }
  let updEnc := encodeLogRecord upd
  let commit : LogRecord := { type := .Commit, txId := 7 }
  let commitEnc := encodeLogRecord commit
  let ckpt : LogRecord :=
    { type := .Checkpoint,
      checkpointLsn := (updEnc.size + commitEnc.size).toUInt64 }
  let ckptEnc := encodeLogRecord ckpt
  let crafted := updEnc ++ commitEnc ++ ckptEnc
  writeWholeFile h (base ++ ".wal") crafted
  -- Analysis sees the crafted checkpoint as the replay start.
  match ← File.open (base ++ ".wal") oRdOnly with
  | .error _ => check h false "ckptstale: analysis open"
  | .ok f =>
    match ← analyzeWal f crafted.size.toUInt64 with
    | .error e => check h false s!"ckptstale: analysis ({e.error})"
    | .ok analysis =>
      check h true "ckptstale: analysis"
      checkEq h analysis.lastCheckpointLsn ckpt.checkpointLsn
        "ckptstale: replay start is the crafted checkpoint"
      checkEq h analysis.validLogEnd crafted.size.toUInt64
        "ckptstale: valid end is the crafted size"
    f.close
  match ← Db.open base with
  | .error e => check h false s!"ckptstale: reopen ({e.error})"
  | .ok db =>
    check h true "ckptstale: reopen"
    check h ((← committedGet h db "victim") == some "good")
      "ckptstale: checkpointed value survives (no stale replay)"
    check h ((← committedGet h db "other") == some "x")
      "ckptstale: other key from the DB file"
    checkOk h (← db.shutdown) "ckptstale: shutdown"
  cleanup base

def run (h : Harness) : IO Unit := do
  tornTailIsIgnored h
  badCrcStopsTheScan h
  craftedCommittedRedoAndLoserUndo h
  txIdsNotReused h
  runtimeAbortSurvivesReopen h
  checkpointStartRecoversPostCheckpointWork h
  checkpointStartSkipsStaleReplay h

end Test.RecoveryTest

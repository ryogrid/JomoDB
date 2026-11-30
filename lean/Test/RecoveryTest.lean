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

/-- Builds a database with two committed keys, closed cleanly. -/
def makeDb (h : Harness) (name : String) : IO String := do
  let base ← scratchPath name
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"make_db {name}: open ({e.error})"
  | .ok db =>
    check h true s!"make_db {name}: open"
    commitKv h db "alpha" "1"
    commitKv h db "beta" "2"
    checkOk h (← db.close) "make_db: close"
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
    checkOk h (← db.close) "two keys: close"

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
    checkOk h (← db.close) "torn: close 2"
  match ← Db.open base with
  | .error e => check h false s!"torn: open 3 ({e.error})"
  | .ok db =>
    check h true "torn: open 3"
    check h ((← committedGet h db "gamma") == some "3")
      "torn: gamma is 3"
    check h ((← committedGet h db "alpha") == some "1")
      "torn: alpha is 1"
    checkOk h (← db.close) "torn: close 3"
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
      checkOk h (← db.close) s!"badcrc {round}: close"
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
    checkOk h (← db.close) "crafted: close"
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
      checkOk h (← db.close) s!"crafted {round}: close"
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
    checkOk h (← db.close) "txids: close"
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
    checkOk h (← db.close) "txids: close 2"
  match ← Db.open base with
  | .error e => check h false s!"txids: reopen 2 ({e.error})"
  | .ok db =>
    check h true "txids: reopen 2"
    check h ((← committedGet h db "k") == some "v2")
      "txids: k still v2 (rollback stayed rolled back)"
    checkOk h (← db.close) "txids: close 3"
  cleanup base

-- ------------------------------------------------------------------
-- An aborted-at-runtime transaction whose undo pages reached the
-- DB file (forced by a tiny buffer pool and a flush at close)
-- stays aborted after reopen: recovery undoes it from the WAL.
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
    checkOk h (← db.close) "abortreopen: close"
  match ← Db.open base with
  | .error e => check h false s!"abortreopen: reopen ({e.error})"
  | .ok db =>
    check h true "abortreopen: reopen"
    check h ((← committedGet h db "k") == some "orig")
      "abortreopen: k is orig"
    check h ((← committedGet h db "filler000") == none)
      "abortreopen: filler000 absent"
    checkOk h (← db.close) "abortreopen: close 2"
  cleanup base
where
  pad3 (n : Nat) : String :=
    let s := toString n
    String.ofList (List.replicate (3 - s.length) '0') ++ s

def run (h : Harness) : IO Unit := do
  tornTailIsIgnored h
  badCrcStopsTheScan h
  craftedCommittedRedoAndLoserUndo h
  txIdsNotReused h
  runtimeAbortSurvivesReopen h

end Test.RecoveryTest

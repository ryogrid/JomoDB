/-
Port of `tests/db_test.cpp`: Db.open create path and plain open
path, create/shutdown/reopen identity of the meta and root pages,
corrupt file detection, Options handling, and the page allocator
via DbInner. Check-for-check correspondence with the C++ file.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.Db
import JomoDB.Tx
import JomoDB.Open
import Test.Harness
import Test.TxTest

namespace Test.DbTest

open JomoDB
open Test.TxTest (checkOk errOf)

private def scratchDir : String :=
  "/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch"

private def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def scratchPath (name : String) : IO String := do
  IO.FS.createDirAll scratchDir
  return s!"{scratchDir}/db-{name}"

private def cleanup (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")
  removeQuiet (base ++ ".rebuild")

private def pathExists (p : String) : IO Bool :=
  (System.FilePath.mk p).pathExists

private def readRawPage (h : Harness) (dbPath : String)
    (id : PageId) : IO ByteArray := do
  match ← File.open dbPath oRdOnly with
  | .error _ =>
    check h false "raw page: open"
    return zeroPage
  | .ok f =>
    match ← f.readAt (id * pageSize.toUInt64) pageSize with
    | .error _ =>
      check h false "raw page: read"
      f.close
      return zeroPage
    | .ok img =>
      f.close
      return img

private def flipByte (h : Harness) (path : String)
    (offset : UInt64) : IO Unit := do
  match ← File.open path oRdWr with
  | .error _ => check h false "flip: open"
  | .ok f =>
    match ← f.readAt offset 1 with
    | .error _ => check h false "flip: read"
    | .ok b =>
      check h true "flip: read"
      let flipped := ⟨#[b[0]! ^^^ 0xFF]⟩
      match ← f.writeAt offset flipped with
      | .error _ => check h false "flip: write"
      | .ok () => check h true "flip: write"
    f.close

def createShutdownReopenIdentity (h : Harness) : IO Unit := do
  let base ← scratchPath "identity"
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"identity: open ({e.error})"
  | .ok db =>
    check h true "identity: open"
    check h (← pathExists base) "identity: db file exists"
    check h (← pathExists (base ++ ".wal")) "identity: wal exists"
    checkOk h (← db.shutdown) "identity: shutdown"
    checkOk h (← db.shutdown) "identity: shutdown idempotent"
  let metaBefore ← readRawPage h base 0
  let rootBefore ← readRawPage h base 1
  match decodeMetaPage metaBefore with
  | .error _ => check h false "identity: meta decodes"
  | .ok m =>
    check h true "identity: meta decodes"
    checkEq h m.rootPageId 1 "identity: meta root is 1"
    checkEq h m.pageCount 2 "identity: meta page count is 2"
    checkEq h m.nextTxId 1 "identity: meta next tx id is 1"
  check h (TreePage.verifyChecksum rootBefore)
    "identity: root checksum"
  check h (TreePage.type rootBefore == .leaf) "identity: root is leaf"
  checkEq h (TreePage.level rootBefore) 0 "identity: root level 0"
  checkEq h (TreePage.cellCount rootBefore) 0
    "identity: root cell count 0"
  -- Reopen (plain open path) and shut down again: nothing may
  -- change.
  match ← Db.open base with
  | .error e => check h false s!"identity: reopen ({e.error})"
  | .ok db =>
    check h true "identity: reopen"
    checkOk h (← db.shutdown) "identity: shutdown after reopen"
  checkBytes h (← readRawPage h base 0) metaBefore
    "identity: meta unchanged"
  checkBytes h (← readRawPage h base 1) rootBefore
    "identity: root unchanged"
  cleanup base

def exactlyOneFileIsCorrupt (h : Harness) : IO Unit := do
  let base ← scratchPath "onefile"
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"onefile: open ({e.error})"
  | .ok db =>
    check h true "onefile: open"
    checkOk h (← db.shutdown) "onefile: shutdown"
  removeQuiet (base ++ ".wal")
  match ← Db.open base with
  | .ok _ => check h false "onefile: missing wal is Corrupt"
  | .error e => checkEq h e.error .Corrupt "onefile: missing wal"
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"onefile: open 2 ({e.error})"
  | .ok db =>
    check h true "onefile: open 2"
    checkOk h (← db.shutdown) "onefile: shutdown 2"
  removeQuiet base
  match ← Db.open base with
  | .ok _ => check h false "onefile: missing db is Corrupt"
  | .error e => checkEq h e.error .Corrupt "onefile: missing db"
  cleanup base

def flippedBytesAreCorrupt (h : Harness) : IO Unit := do
  let base ← scratchPath "flip"
  cleanup base
  -- The setup sessions end with the INTERNAL close protocol,
  -- NOT shutdown: the scenario's premise is a WAL that
  -- certifies nothing (empty valid prefix), so the D8(b)
  -- rebuild gate refuses and the corruption stands. A shutdown
  -- would append a Checkpoint record — a non-empty valid
  -- prefix certifying an empty committed state — and the
  -- rebuild would then legitimately succeed. (The C++ test
  -- ends these sessions by handle destruction, whose internal
  -- close this is.)
  match ← Db.open base with
  | .error e => check h false s!"flip: open ({e.error})"
  | .ok db =>
    check h true "flip: open"
    checkOk h (← db.inner.close) "flip: internal close"
  -- A flipped byte in the meta page (inside the reserved area;
  -- the checksum catches it).
  flipByte h base 100
  match ← Db.open base with
  | .ok _ => check h false "flip: bad meta is Corrupt"
  | .error e => checkEq h e.error .Corrupt "flip: bad meta"
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"flip: open 2 ({e.error})"
  | .ok db =>
    check h true "flip: open 2"
    checkOk h (← db.inner.close) "flip: internal close 2"
  -- A flipped byte in the root page: the plain open path
  -- verifies the root checksum.
  flipByte h base (pageSize.toUInt64 + 8)
  match ← Db.open base with
  | .ok _ => check h false "flip: bad root is Corrupt"
  | .error e => checkEq h e.error .Corrupt "flip: bad root"
  cleanup base

def optionsAndAllocator (h : Harness) : IO Unit := do
  let base ← scratchPath "alloc"
  cleanup base
  match ← Db.openWithOptions base { frameCount := 0 } with
  | .ok _ => check h false "alloc: frameCount 0 rejected"
  | .error e =>
    checkEq h e.error .InvalidArgument "alloc: frameCount 0"
  check h (!(← pathExists base))
    "alloc: validation happens before any file is made"
  match ← DbInner.create base { frameCount := 4 } with
  | .error e => check h false s!"alloc: create ({e.error})"
  | .ok inner =>
    check h true "alloc: create"
    checkEq h (← inner.rootPageId) 1 "alloc: root is 1"
    checkEq h (← inner.pageCount) 2 "alloc: page count 2"
    match ← inner.allocatePage with
    | .error e => check h false s!"alloc: allocate ({e.error})"
    | .ok id => checkEq h id 2 "alloc: first allocation is 2"
    checkEq h (← inner.pageCount) 3 "alloc: page count 3"
    checkOk h (← inner.shutdown) "alloc: shutdown"
  -- The allocation is durable in the meta page.
  match decodeMetaPage (← readRawPage h base 0) with
  | .error _ => check h false "alloc: meta decodes"
  | .ok m =>
    check h true "alloc: meta decodes"
    checkEq h m.pageCount 3 "alloc: meta page count 3"
  -- Reopening sees the grown page count and can allocate further.
  match ← DbInner.openExisting base {} with
  | .error e => check h false s!"alloc: reopen ({e.error})"
  | .ok inner =>
    check h true "alloc: reopen"
    checkEq h (← inner.pageCount) 3 "alloc: reopened page count 3"
    match ← inner.allocatePage with
    | .error e => check h false s!"alloc: allocate 2 ({e.error})"
    | .ok id => checkEq h id 3 "alloc: next allocation is 3"
    checkOk h (← inner.shutdown) "alloc: shutdown 2"
  cleanup base

def run (h : Harness) : IO Unit := do
  createShutdownReopenIdentity h
  exactlyOneFileIsCorrupt h
  flippedBytesAreCorrupt h
  optionsAndAllocator h

end Test.DbTest

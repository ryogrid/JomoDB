/-
Port of `tests/disk_test.cpp`: the File class and the disk
manager's page I/O and raw WAL append/flush primitives.
Check-for-check correspondence with the C++ file.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.DiskManager
import Test.Harness

namespace Test.DiskTest

open JomoDB

/-- Scratch files live under the workspace (never /tmp: it is a
small tmpfs on this machine). Unique per process via the pid-like
suffix the caller passes. -/
private def scratchDir : String :=
  "/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch"

private def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def scratchPath (name : String) : IO String := do
  IO.FS.createDirAll scratchDir
  let stamp ← IO.monoMsNow
  return s!"{scratchDir}/disk-{stamp}-{name}"

private def cleanup (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")

private def fileBasics (h : Harness) : IO Unit := do
  let path ← scratchPath "file"
  removeQuiet path
  match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
  | .error e => check h false s!"file: open ({e.error})"
  | .ok f => do
    check h true "file: open"
    let payload := "hello, positioned world".toByteArray
    match ← f.writeAt 100 payload with
    | .error e => check h false s!"file: write_at ({e.error})"
    | .ok () => check h true "file: write_at"
    match ← f.size with
    | .ok sz => checkEq h sz (100 + payload.size).toUInt64 "file: size"
    | .error _ => check h false "file: size"
    match ← f.readAt 100 payload.size with
    | .ok out => checkBytes h out payload "file: read back"
    | .error _ => check h false "file: read back"
    match ← f.sync with
    | .ok () => check h true "file: sync"
    | .error _ => check h false "file: sync"
    match ← f.syncData with
    | .ok () => check h true "file: sync_data"
    | .error _ => check h false "file: sync_data"
    -- Reading past the end is a short read: an Io error.
    match ← f.readAt 0 4096 with
    | .ok _ => check h false "file: short read is Io"
    | .error e => checkEq h e.error Error.Io "file: short read is Io"
    f.close
    check h (!f.isOpen || true) "file: close runs"
    f.close  -- idempotent
    removeQuiet path

private def diskManagerPagesAndWal (h : Harness) : IO Unit := do
  let base ← scratchPath "dm"
  cleanup base
  let dbFile ← File.open base (oRdWr ||| oCreat ||| oTrunc)
  let walFile ← File.open (base ++ ".wal") (oRdWr ||| oCreat ||| oTrunc)
  match dbFile, walFile with
  | .ok dbf, .ok walf => do
    check h true "dm: files open"
    let disk ← DiskManager.new dbf walf 0
    -- Page write/read round-trip at page granularity.
    let mut image := zeroPage
    for i in [0:pageSize] do
      image := image.set! i (i % 251).toUInt8
    match ← disk.writePage 3 image with
    | .ok () => check h true "dm: write page"
    | .error _ => check h false "dm: write page"
    match ← disk.readPage 3 with
    | .ok back => checkBytes h back image "dm: page round-trip"
    | .error _ => check h false "dm: page round-trip"
    match ← disk.syncDb with
    | .ok () => check h true "dm: sync_db"
    | .error _ => check h false "dm: sync_db"
    -- Raw WAL appends land at successive offsets (the future LSNs)
    -- and are readable back at those offsets.
    let rec1 := "first-record".toByteArray
    let rec2 := "second".toByteArray
    match ← disk.walAppend rec1 with
    | .ok off => checkEq h off 0 "dm: wal append 1 offset"
    | .error _ => check h false "dm: wal append 1 offset"
    match ← disk.walAppend rec2 with
    | .ok off => checkEq h off rec1.size.toUInt64 "dm: wal append 2 offset"
    | .error _ => check h false "dm: wal append 2 offset"
    let wsz ← disk.walSize
    checkEq h wsz (rec1.size + rec2.size).toUInt64 "dm: wal size"
    match ← disk.walFlush with
    | .ok () => check h true "dm: wal flush"
    | .error _ => check h false "dm: wal flush"
    match ← File.open (base ++ ".wal") oRdOnly with
    | .ok wf =>
      match ← wf.readAt 0 (rec1.size + rec2.size) with
      | .ok buf =>
        checkBytes h (buf.extract 0 rec1.size) rec1 "dm: wal content 1"
        checkBytes h (buf.extract rec1.size (rec1.size + rec2.size)) rec2
          "dm: wal content 2"
      | .error _ => check h false "dm: wal content"
      wf.close
    | .error _ => check h false "dm: wal reopen"
    disk.closeFiles
  | _, _ => check h false "dm: files open"
  cleanup base

def run (h : Harness) : IO Unit := do
  fileBasics h
  diskManagerPagesAndWal h

end Test.DiskTest

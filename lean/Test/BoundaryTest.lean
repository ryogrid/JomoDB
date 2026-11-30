/-
Port of `tests/boundary_test.cpp`: boundary conditions at the
public API level (09 Phase 6) — the size limits of 02 section 5
(maximum key, the guaranteed value size, and per-operation
values up to the absolute ceiling), the empty value, a
single-entry database, multi-level growth driven entirely
through transactions, and scan edge cases, all with persistence
across close/reopen. Check-for-check correspondence with the
C++ file.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.Db
import JomoDB.Tx
import JomoDB.Open
import Test.Harness
import Test.TxTest

namespace Test.BoundaryTest

open JomoDB
open Test.TxTest (checkOk checkErrAny errOf dummyDb)

private def scratchDir : String :=
  "/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch"

private def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def scratchPath (name : String) : IO String := do
  IO.FS.createDirAll scratchDir
  return s!"{scratchDir}/bnd-{name}"

private def cleanup (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")
  removeQuiet (base ++ ".rebuild")

/-- A value of `size` bytes whose content depends on position and
seed, so a shifted or truncated round-trip cannot pass (the C++
`pattern_value`). -/
def patternValue (size : Nat) (seed : Nat) : ByteArray :=
  ⟨(List.range size).map (fun i =>
    ((seed * 131 + i * 7 + (i >>> 3)) &&& 0xFF).toUInt8) |>.toArray⟩

def pad (n width : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width - s.length) '0') ++ s

def openFresh (h : Harness) (name : String) : IO Db := do
  let base ← scratchPath name
  cleanup base
  match ← Db.open base with
  | .ok db => check h true "bnd open fresh: ok"; return db
  | .error e =>
    check h false s!"bnd open fresh: ok ({e.error})"
    dummyDb

def reopen (h : Harness) (name : String) : IO Db := do
  let base ← scratchPath name
  match ← Db.open base with
  | .ok db => check h true "bnd reopen: ok"; return db
  | .error e =>
    check h false s!"bnd reopen: ok ({e.error})"
    dummyDb

def commitPut (h : Harness) (db : Db) (key value : ByteArray) :
    IO Unit := do
  match ← db.begin with
  | .error e => check h false s!"bnd commit_put: begin ({e.error})"
  | .ok tx =>
    checkOk h (← tx.put key value) "bnd commit_put: put"
    checkOk h (← tx.commit) "bnd commit_put: commit"

/-- get() as an Option ByteArray: none = NotFound; any other
error is a test failure. -/
def committedGet (h : Harness) (db : Db) (key : ByteArray) :
    IO (Option ByteArray) := do
  match ← db.begin with
  | .error e =>
    check h false s!"bnd committed_get: begin ({e.error})"
    return none
  | .ok tx =>
    let mut out : Option ByteArray := none
    match ← tx.get key with
    | .error es =>
      checkEq h es.error Error.NotFound "bnd committed_get: NotFound"
    | .ok v => out := some v
    checkOk h (← tx.commit) "bnd committed_get: commit"
    return out

/-- All entries as (key, value) ByteArray pairs, in scan order. -/
def scanAll (h : Harness) (db : Db) :
    IO (List (ByteArray × ByteArray)) := do
  match ← db.begin with
  | .error e =>
    check h false s!"bnd scan_all: begin ({e.error})"
    return []
  | .ok tx =>
    let mut out : List (ByteArray × ByteArray) := []
    match ← tx.scanRange ByteArray.empty ByteArray.empty with
    | .error e => check h false s!"bnd scan_all: scan ({e.error})"
    | .ok entries =>
      check h true "bnd scan_all: scan"
      out := entries.toList.map fun e => (e.key, e.value)
    checkOk h (← tx.commit) "bnd scan_all: commit"
    return out

/-- Elementwise equality for (key, value) pair lists. -/
def pairsEq (a b : List (ByteArray × ByteArray)) : Bool :=
  a.length == b.length &&
    (List.zip a b).all (fun (x, y) => x.1 == y.1 && x.2 == y.2)

-- ------------------------------------------------------------------
-- Maximum key (1,024 bytes) with the guaranteed value size
-- (1,978 bytes), including after the tree has split around it:
-- the guarantee of 02 section 5 holds for any key in any leaf.
-- ------------------------------------------------------------------
def maxKeyAndGuaranteedValue (h : Harness) : IO Unit := do
  let db ← openFresh h "maxkey"
  let keyA := filled maxKeySize 'K'.toNat.toUInt8
  let keyB := filled maxKeySize 'L'.toNat.toUInt8
  let valueA := patternValue maxValueSize 1
  let valueB := patternValue maxValueSize 2
  commitPut h db keyA valueA
  for i in [0:120] do
    let key := bytesOf s!"f{pad i 3}"
    commitPut h db key (patternValue 64 i)
  commitPut h db keyB valueB
  checkOk h (← db.shutdown) "maxkey: shutdown"
  let db2 ← reopen h "maxkey"
  match ← committedGet h db2 keyA with
  | some v => checkBytes h v valueA "maxkey: value A round-trips"
  | none => check h false "maxkey: value A present"
  match ← committedGet h db2 keyB with
  | some v => checkBytes h v valueB "maxkey: value B round-trips"
  | none => check h false "maxkey: value B present"
  let all ← scanAll h db2
  checkEq h all.length 122 "maxkey: 122 entries"
  checkOk h (← db2.shutdown) "maxkey: shutdown 2"
  cleanup (← scratchPath "maxkey")

-- ------------------------------------------------------------------
-- Per-operation values near the ceiling (02 section 5): with a
-- 1-byte key in a fresh database's rightmost (only) leaf the
-- high key is empty, so the absolute ceiling 4,025 is reachable;
-- with a maximum key in the same position the limit is exactly
-- 4026 - 1024 - 0 = 3,002. One byte over either limit is
-- ValueTooLarge and — a validation-class error — leaves the
-- transaction active.
-- ------------------------------------------------------------------
def perOperationCeiling (h : Harness) : IO Unit := do
  -- Absolute ceiling, 1-byte key.
  let db ← openFresh h "ceil1"
  let value := patternValue absoluteMaxValueSize 3
  commitPut h db (bytesOf "x") value
  checkOk h (← db.shutdown) "ceil1: shutdown"
  let db2 ← reopen h "ceil1"
  match ← committedGet h db2 (bytesOf "x") with
  | some v => checkBytes h v value "ceil1: value round-trips"
  | none => check h false "ceil1: value present"
  checkOk h (← db2.shutdown) "ceil1: shutdown 2"
  cleanup (← scratchPath "ceil1")
  -- Maximum key: limit exactly 3,002.
  let db ← openFresh h "ceil2"
  let key := filled maxKeySize 'K'.toNat.toUInt8
  let value := patternValue 3002 4
  commitPut h db key value
  checkOk h (← db.shutdown) "ceil2: shutdown"
  let db2 ← reopen h "ceil2"
  match ← committedGet h db2 key with
  | some v => checkBytes h v value "ceil2: value round-trips"
  | none => check h false "ceil2: value present"
  checkOk h (← db2.shutdown) "ceil2: shutdown 2"
  cleanup (← scratchPath "ceil2")
  -- One byte over either limit: ValueTooLarge, tx stays active.
  let db ← openFresh h "ceil3"
  match ← db.begin with
  | .error e => check h false s!"ceil3: begin ({e.error})"
  | .ok tx =>
    let key := filled maxKeySize 'K'.toNat.toUInt8
    checkErr h (← tx.put key (patternValue 3003 5)) .ValueTooLarge
      "ceil3: 3003 under max key is ValueTooLarge"
    checkErr h
      (← tx.put (bytesOf "x") (patternValue (absoluteMaxValueSize + 1) 6))
      .ValueTooLarge "ceil3: 4026 is ValueTooLarge"
    checkOk h (← tx.put (bytesOf "ok") (bytesOf "fine"))
      "ceil3: tx still active, put ok"
    checkOk h (← tx.commit) "ceil3: commit"
  checkOk h (← db.shutdown) "ceil3: shutdown"
  let db2 ← reopen h "ceil3"
  let key := filled maxKeySize 'K'.toNat.toUInt8
  check h ((← committedGet h db2 key).isNone)
    "ceil3: rejected key absent"
  match ← committedGet h db2 (bytesOf "ok") with
  | some v => check h (stringOf v == "fine") "ceil3: ok is fine"
  | none => check h false "ceil3: ok present"
  checkOk h (← db2.shutdown) "ceil3: shutdown 2"
  cleanup (← scratchPath "ceil3")

-- ------------------------------------------------------------------
-- The empty value (02 section 5): a real value, distinct from
-- NotFound, that persists, scans, and deletes like any other.
-- ------------------------------------------------------------------
def emptyValuePersists (h : Harness) : IO Unit := do
  let db ← openFresh h "emptyval"
  commitPut h db (bytesOf "e") ByteArray.empty
  commitPut h db (bytesOf "f") (bytesOf "x")
  checkOk h (← db.shutdown) "emptyval: shutdown"
  let db2 ← reopen h "emptyval"
  match ← committedGet h db2 (bytesOf "e") with
  | some v => check h v.isEmpty "emptyval: e is the empty value"
  | none => check h false "emptyval: e present (not NotFound)"
  let all ← scanAll h db2
  checkEq h all.length 2 "emptyval: 2 entries"
  check h (all.any (fun kv => kv.1 == bytesOf "e" && kv.2.isEmpty))
    "emptyval: scan shows e with empty value"
  match ← db2.begin with
  | .error e => check h false s!"emptyval: begin ({e.error})"
  | .ok tx =>
    checkOk h (← tx.delete_ (bytesOf "e")) "emptyval: delete e"
    checkOk h (← tx.commit) "emptyval: commit delete"
  checkOk h (← db2.shutdown) "emptyval: shutdown 2"
  let db3 ← reopen h "emptyval"
  check h ((← committedGet h db3 (bytesOf "e")).isNone)
    "emptyval: e is NotFound after delete"
  match ← committedGet h db3 (bytesOf "f") with
  | some v => check h (stringOf v == "x") "emptyval: f is x"
  | none => check h false "emptyval: f present"
  checkOk h (← db3.shutdown) "emptyval: shutdown 3"
  cleanup (← scratchPath "emptyval")

-- ------------------------------------------------------------------
-- A single-entry database, and an empty one: scans of an empty
-- database succeed with no entries; the one entry is visible to
-- point and range reads; deleting it returns the database to
-- empty, across reopens, and the database stays usable.
-- ------------------------------------------------------------------
def singleEntryDatabase (h : Harness) : IO Unit := do
  let db ← openFresh h "single"
  check h ((← scanAll h db).isEmpty) "single: empty scan"
  match ← db.begin with
  | .error e => check h false s!"single: begin ({e.error})"
  | .ok tx =>
    match ← tx.scanRange (bytesOf "a") (bytesOf "z") with
    | .error e => check h false s!"single: scan a-z ({e.error})"
    | .ok entries =>
      check h entries.isEmpty "single: scan a-z empty"
    checkOk h (← tx.commit) "single: commit"
  commitPut h db (bytesOf "only") (bytesOf "one")
  checkOk h (← db.shutdown) "single: shutdown"
  let db2 ← reopen h "single"
  let all ← scanAll h db2
  checkEq h all.length 1 "single: 1 entry"
  check h (all.any (fun kv =>
    kv.1 == bytesOf "only" && stringOf kv.2 == "one"))
    "single: the entry is only=one"
  match ← db2.begin with
  | .error e => check h false s!"single: begin 2 ({e.error})"
  | .ok tx =>
    match ← tx.scanRange ByteArray.empty (bytesOf "only") with
    | .error e => check h false s!"single: scan before ({e.error})"
    | .ok entries =>
      check h entries.isEmpty "single: range before entry is empty"
    match ← tx.scanRange (bytesOf "only") ByteArray.empty with
    | .error e => check h false s!"single: scan from ({e.error})"
    | .ok entries =>
      checkEq h entries.size 1 "single: range from entry has 1"
    match ← tx.scanRange (bytesOf "onlz") ByteArray.empty with
    | .error e => check h false s!"single: scan past ({e.error})"
    | .ok entries =>
      check h entries.isEmpty "single: range past entry is empty"
    checkOk h (← tx.delete_ (bytesOf "only")) "single: delete only"
    checkOk h (← tx.commit) "single: commit delete"
  check h ((← scanAll h db2).isEmpty) "single: empty after delete"
  checkOk h (← db2.shutdown) "single: shutdown 2"
  let db3 ← reopen h "single"
  check h ((← committedGet h db3 (bytesOf "only")).isNone)
    "single: only absent after reopen"
  check h ((← scanAll h db3).isEmpty) "single: scan empty after reopen"
  commitPut h db3 (bytesOf "again") (bytesOf "two")
  match ← committedGet h db3 (bytesOf "again") with
  | some v => check h (stringOf v == "two") "single: again is two"
  | none => check h false "single: again present"
  checkOk h (← db3.shutdown) "single: shutdown 3"
  cleanup (← scratchPath "single")

-- ------------------------------------------------------------------
-- Multi-level growth through the public API: 6,000 entries with
-- 200-byte values in batched transactions — enough for a
-- 3-level tree — verified by full scans and spot reads, before
-- and after a reopen, plus a bounded range count.
-- ------------------------------------------------------------------
def threeLevelGrowthViaApi (h : Harness) : IO Unit := do
  let db ← openFresh h "growth"
  let count := 6000
  let mut model : List (ByteArray × ByteArray) := []
  for base in List.range (count / 200) do
    match ← db.begin with
    | .error e => check h false s!"growth: begin ({e.error})"
    | .ok tx =>
      for i in [base * 200 : base * 200 + 200] do
        let key := bytesOf s!"k{pad i 5}"
        let value := patternValue 200 i
        match ← tx.put key value with
        | .ok () =>
          check h true "growth: put"
          model := model ++ [(key, value)]
        | .error e => check h false s!"growth: put ({e.error})"
      checkOk h (← tx.commit) "growth: commit"
  check h (pairsEq (← scanAll h db) model) "growth: scan == model"
  checkOk h (← db.shutdown) "growth: shutdown"
  let db2 ← reopen h "growth"
  check h (pairsEq (← scanAll h db2) model)
    "growth: scan == model after reopen"
  for i in List.range (count / 499 + 1) do
    let n := i * 499
    if n < count then
      let key := bytesOf s!"k{pad n 5}"
      match ← committedGet h db2 key with
      | some v =>
        checkBytes h v (patternValue 200 n) s!"growth: spot {n}"
      | none => check h false s!"growth: spot {n} present"
  match ← db2.begin with
  | .error e => check h false s!"growth: begin 2 ({e.error})"
  | .ok tx =>
    match ← tx.scanRange (bytesOf "k01000") (bytesOf "k02000") with
    | .error e => check h false s!"growth: range ({e.error})"
    | .ok entries =>
      checkEq h entries.size 1000 "growth: range has 1000 entries"
      if entries.size == 1000 then
        check h (stringOf entries[0]!.key == "k01000")
          "growth: range front is k01000"
        check h (stringOf entries[entries.size - 1]!.key == "k01999")
          "growth: range back is k01999"
    checkOk h (← tx.commit) "growth: commit 2"
  checkOk h (← db2.shutdown) "growth: shutdown 2"
  cleanup (← scratchPath "growth")

-- ------------------------------------------------------------------
-- Scan edge cases (07 section 2, decision D6): [start, end),
-- empty end = unbounded, empty start = from the first key.
-- ------------------------------------------------------------------
def scanEdgeCases (h : Harness) : IO Unit := do
  let db ← openFresh h "scanedge"
  for key in ["a1", "a2", "b1", "b2", "c1"] do
    commitPut h db (bytesOf key) (bytesOf s!"v-{key}")
  match ← db.begin with
  | .error e => check h false s!"scanedge: begin ({e.error})"
  | .ok tx =>
    let scanKeys := fun (start end_ : String) => do
      match ← tx.scanRange (bytesOf start) (bytesOf end_) with
      | .error e =>
        check h false s!"scanedge: scan ({e.error})"
        return ([] : List String)
      | .ok entries =>
        check h true "scanedge: scan"
        return entries.toList.map (fun e => stringOf e.key)
    check h ((← scanKeys "" "") == ["a1", "a2", "b1", "b2", "c1"])
      "scanedge: full scan"
    check h ((← scanKeys "a2" "a2").isEmpty)
      "scanedge: start == end at a key"
    check h ((← scanKeys "b1" "b1").isEmpty)
      "scanedge: start == end at b1"
    check h ((← scanKeys "c1" "a1").isEmpty)
      "scanedge: start > end"
    check h ((← scanKeys "" "a1").isEmpty)
      "scanedge: end == first key"
    check h ((← scanKeys "" "a2") == ["a1"])
      "scanedge: end is exclusive"
    check h ((← scanKeys "a2" "") == ["a2", "b1", "b2", "c1"])
      "scanedge: from a2 unbounded"
    check h ((← scanKeys "c1" "") == ["c1"])
      "scanedge: start == last key"
    check h ((← scanKeys "c2" "").isEmpty)
      "scanedge: start past last key"
    check h ((← scanKeys "a" "a2") == ["a1"])
      "scanedge: start a prefix of a key"
    check h ((← scanKeys "a1x" "b1") == ["a2"])
      "scanedge: start between keys"
    check h ((← scanKeys "b" "b1").isEmpty)
      "scanedge: end == key, start prefix"
    check h ((← scanKeys "0" "a1").isEmpty)
      "scanedge: range before all keys"
    checkOk h (← tx.commit) "scanedge: commit"
  checkOk h (← db.shutdown) "scanedge: shutdown"
  cleanup (← scratchPath "scanedge")

def run (h : Harness) : IO Unit := do
  maxKeyAndGuaranteedValue h
  perOperationCeiling h
  emptyValuePersists h
  singleEntryDatabase h
  threeLevelGrowthViaApi h
  scanEdgeCases h

end Test.BoundaryTest

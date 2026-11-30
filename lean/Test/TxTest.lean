/-
Port of `tests/tx_test.cpp`: the public transaction API — the
operation protocol, no-wait conflicts between interleaved
transactions on one thread, forced aborts, runtime rollback
(including multiple writes to the same key in one transaction),
and the TxNotActive / validation-error contract (06, 07).
Check-for-check correspondence with the C++ file, with one
adaptation: `destructor_rolls_back` (see its comment — Lean has
no Tx destructor; PORTING.md P3).

Scratch paths are deterministic per test name (the suite runs
sequentially and cleans up first), so a test can reopen its own
database by name.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.DiskManager
import JomoDB.Db
import JomoDB.Tx
import JomoDB.Open
import Test.Harness

namespace Test.TxTest

open JomoDB

private def scratchDir : String :=
  "/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch"

private def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def scratchPath (name : String) : IO String := do
  IO.FS.createDirAll scratchDir
  return s!"{scratchDir}/tx-{name}"

private def cleanup (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")
  removeQuiet (base ++ ".rebuild")

/-- The error code of a fallible result, if it failed. -/
def errOf (r : Result α) : Option Error :=
  match r with
  | .error es => some es.error
  | .ok _ => none

/-- checkErr for result types without a `Repr` (ByteArray,
Entry arrays). -/
def checkErrAny (h : Harness) (r : Result α) (e : Error)
    (msg : String) : IO Unit :=
  check h (errOf r == some e) msg

/-- A Db over dead files, returned when an open that must
succeed has already failed its check (the failure is recorded;
subsequent operations fail harmlessly). -/
def dummyDb : IO Db := do
  let disk ← DiskManager.new {} {} 0
  let inner ← DbInner.new disk 4 {} "dummy" 0 1
  return { inner }

def openFresh (h : Harness) (name : String)
    (options : Options := {}) : IO Db := do
  let base ← scratchPath name
  cleanup base
  match ← Db.openWithOptions base options with
  | .ok db => check h true "open fresh: ok"; return db
  | .error e =>
    check h false s!"open fresh: ok ({e.error})"
    dummyDb

def reopen (h : Harness) (name : String) : IO Db := do
  let base ← scratchPath name
  match ← Db.open base with
  | .ok db => check h true "reopen: ok"; return db
  | .error e =>
    check h false s!"reopen: ok ({e.error})"
    dummyDb

def checkOk (h : Harness) (r : Result Unit) (msg : String) :
    IO Unit := do
  match r with
  | .ok () => check h true msg
  | .error e => check h false s!"{msg} ({e.error})"

/-- get() as an Option String: none = NotFound; any other error
is a test failure (as in the C++ `get_opt`). -/
def getOpt (h : Harness) (tx : Tx) (key : String) :
    IO (Option String) := do
  match ← tx.get (bytesOf key) with
  | .error es =>
    checkEq h es.error Error.NotFound "get_opt: NotFound"
    return none
  | .ok v => return some (stringOf v)

def commitKv (h : Harness) (db : Db) (key val : String) :
    IO Unit := do
  match ← db.begin with
  | .error e => check h false s!"commit_kv: begin ({e.error})"
  | .ok tx =>
    checkOk h (← tx.put (bytesOf key) (bytesOf val)) "commit_kv: put"
    checkOk h (← tx.commit) "commit_kv: commit"

def committedGet (h : Harness) (db : Db) (key : String) :
    IO (Option String) := do
  match ← db.begin with
  | .error e =>
    check h false s!"committed_get: begin ({e.error})"
    return none
  | .ok tx =>
    let out ← getOpt h tx key
    checkOk h (← tx.commit) "committed_get: commit"
    return out

def walFileSize (h : Harness) (base : String) : IO UInt64 := do
  match ← File.open (base ++ ".wal") oRdOnly with
  | .error _ =>
    check h false "wal size: open"
    return 0
  | .ok wf =>
    match ← wf.size with
    | .ok sz =>
      wf.close
      return sz
    | .error _ =>
      check h false "wal size: size"
      wf.close
      return 0

-- ------------------------------------------------------------------
-- Tests.
-- ------------------------------------------------------------------

def basicCommitAndReopen (h : Harness) : IO Unit := do
  let base ← scratchPath "basic"
  cleanup base
  let db ← openFresh h "basic"
  commitKv h db "apple" "red"
  commitKv h db "banana" "yellow"
  check h ((← committedGet h db "apple") == some "red")
    "basic: apple is red"
  check h ((← committedGet h db "missing") == none)
    "basic: missing is absent"
  checkOk h (← db.shutdown) "basic: shutdown"
  let db2 ← reopen h "basic"
  check h ((← committedGet h db2 "apple") == some "red")
    "basic: apple survives reopen"
  check h ((← committedGet h db2 "banana") == some "yellow")
    "basic: banana survives reopen"
  checkOk h (← db2.shutdown) "basic: shutdown 2"
  cleanup base

def ownWritesVisibleAndEmptyValue (h : Harness) : IO Unit := do
  let db ← openFresh h "ownwrites"
  match ← db.begin with
  | .error e => check h false s!"ownwrites: begin ({e.error})"
  | .ok tx =>
    checkOk h (← tx.put (bytesOf "k") (bytesOf "v1")) "own: put v1"
    check h ((← getOpt h tx "k") == some "v1") "own: sees v1"
    checkOk h (← tx.put (bytesOf "k") (bytesOf "v2")) "own: put v2"
    check h ((← getOpt h tx "k") == some "v2") "own: sees v2"
    -- An empty value is a real value, distinct from NotFound.
    checkOk h (← tx.put (bytesOf "empty") ByteArray.empty)
      "own: put empty"
    match ← tx.get (bytesOf "empty") with
    | .ok v => check h v.isEmpty "own: empty value is empty"
    | .error _ => check h false "own: empty value is empty"
    checkOk h (← tx.commit) "own: commit"
  checkOk h (← db.shutdown) "own: shutdown"

def interleavedConflicts (h : Harness) : IO Unit := do
  let db ← openFresh h "conflicts"
  commitKv h db "shared" "base"
  -- A writer's X lock aborts a concurrent reader (no-wait).
  match ← db.begin, ← db.begin with
  | .ok w, .ok r =>
    checkOk h (← w.put (bytesOf "shared") (bytesOf "w"))
      "conflicts: writer put"
    checkErrAny h (← r.get (bytesOf "shared")) .TxAborted
      "conflicts: reader aborted"
    -- The aborted reader is finished.
    checkErrAny h (← r.get (bytesOf "shared")) .TxNotActive
      "conflicts: aborted reader inert"
    checkOk h (← w.commit) "conflicts: writer commit"
    check h ((← committedGet h db "shared") == some "w")
      "conflicts: writer value committed"
  | _, _ => check h false "conflicts: begins"
  -- A reader's S lock aborts a concurrent writer.
  match ← db.begin, ← db.begin with
  | .ok r, .ok w =>
    check h ((← getOpt h r "shared") == some "w")
      "conflicts: reader sees w"
    checkErr h (← w.put (bytesOf "shared") (bytesOf "x")) .TxAborted
      "conflicts: writer aborted"
    checkOk h (← r.commit) "conflicts: reader commit"
  | _, _ => check h false "conflicts: begins 2"
  -- Two readers coexist.
  match ← db.begin, ← db.begin with
  | .ok r1, .ok r2 =>
    check h ((← getOpt h r1 "shared") == some "w") "conflicts: r1"
    check h ((← getOpt h r2 "shared") == some "w") "conflicts: r2"
    checkOk h (← r1.commit) "conflicts: r1 commit"
    checkOk h (← r2.commit) "conflicts: r2 commit"
  | _, _ => check h false "conflicts: begins 3"
  -- S -> X upgrade succeeds for the sole holder...
  match ← db.begin with
  | .error e => check h false s!"conflicts: begin ({e.error})"
  | .ok tx =>
    check h ((← getOpt h tx "shared") == some "w")
      "conflicts: upgrade read"
    checkOk h (← tx.put (bytesOf "shared") (bytesOf "up"))
      "conflicts: upgrade put"
    checkOk h (← tx.commit) "conflicts: upgrade commit"
  -- ...but not with a second reader present.
  match ← db.begin, ← db.begin with
  | .ok r1, .ok r2 =>
    check h ((← getOpt h r1 "shared") == some "up") "conflicts: u r1"
    check h ((← getOpt h r2 "shared") == some "up") "conflicts: u r2"
    checkErr h (← r1.put (bytesOf "shared") (bytesOf "no")) .TxAborted
      "conflicts: upgrade with second reader aborts"
    checkOk h (← r2.commit) "conflicts: u r2 commit"
  | _, _ => check h false "conflicts: begins 4"
  -- Disjoint keys never conflict.
  match ← db.begin, ← db.begin with
  | .ok a, .ok b =>
    checkOk h (← a.put (bytesOf "ka") (bytesOf "1")) "conflicts: a put"
    checkOk h (← b.put (bytesOf "kb") (bytesOf "2")) "conflicts: b put"
    checkOk h (← a.commit) "conflicts: a commit"
    checkOk h (← b.commit) "conflicts: b commit"
  | _, _ => check h false "conflicts: begins 5"
  checkOk h (← db.shutdown) "conflicts: shutdown"

def forcedAbortRollsBackEarlierWrites (h : Harness) : IO Unit := do
  let db ← openFresh h "forcedabort"
  commitKv h db "held" "by-other"
  -- tx_other holds an X lock on "held" (uncommitted write).
  match ← db.begin with
  | .error e => check h false s!"forced: begin other ({e.error})"
  | .ok other =>
    checkOk h (← other.put (bytesOf "held") (bytesOf "other"))
      "forced: other put"
    match ← db.begin with
    | .error e => check h false s!"forced: begin tx ({e.error})"
    | .ok tx =>
      checkOk h (← tx.put (bytesOf "fresh") (bytesOf "mine"))
        "forced: tx put fresh"
      -- The conflicting operation aborts the whole transaction...
      checkErr h (← tx.put (bytesOf "held") (bytesOf "mine"))
        .TxAborted "forced: conflicting put aborts"
      -- ...including its earlier, successful write.
      check h ((← committedGet h db "fresh") == none)
        "forced: earlier write rolled back"
      checkOk h (← other.rollback) "forced: other rollback"
      check h ((← committedGet h db "held") == some "by-other")
        "forced: held restored"
  checkOk h (← db.shutdown) "forced: shutdown"

def rollbackCorrectness (h : Harness) : IO Unit := do
  let db ← openFresh h "rollback"
  commitKv h db "k" "v0"
  commitKv h db "gone" "here"
  -- Multiple writes to the same key in one transaction: the
  -- earliest before-image wins (v0, not v1 or v2).
  match ← db.begin with
  | .error e => check h false s!"rollback: begin ({e.error})"
  | .ok tx =>
    checkOk h (← tx.put (bytesOf "k") (bytesOf "v1")) "rb: put v1"
    checkOk h (← tx.put (bytesOf "k") (bytesOf "v2")) "rb: put v2"
    checkOk h (← tx.delete_ (bytesOf "k")) "rb: delete k"
    checkOk h (← tx.put (bytesOf "k") (bytesOf "v3")) "rb: put v3"
    checkOk h (← tx.rollback) "rb: rollback"
    check h ((← committedGet h db "k") == some "v0")
      "rb: earliest before-image wins"
  -- Insert-then-rollback: the key is gone.
  match ← db.begin with
  | .error e => check h false s!"rollback: begin 2 ({e.error})"
  | .ok tx =>
    checkOk h (← tx.put (bytesOf "new") (bytesOf "n")) "rb: put new"
    checkOk h (← tx.rollback) "rb: rollback 2"
    check h ((← committedGet h db "new") == none)
      "rb: insert rolled back"
  -- Delete-then-rollback: the key is back with its old value.
  match ← db.begin with
  | .error e => check h false s!"rollback: begin 3 ({e.error})"
  | .ok tx =>
    checkOk h (← tx.delete_ (bytesOf "gone")) "rb: delete gone"
    check h ((← getOpt h tx "gone") == none) "rb: gone in tx"
    checkOk h (← tx.rollback) "rb: rollback 3"
    check h ((← committedGet h db "gone") == some "here")
      "rb: delete rolled back"
  -- Mixed inserts, overwrites and deletes across keys.
  match ← db.begin with
  | .error e => check h false s!"rollback: begin 4 ({e.error})"
  | .ok tx =>
    checkOk h (← tx.put (bytesOf "k") (bytesOf "changed"))
      "rb: put changed"
    checkOk h (← tx.delete_ (bytesOf "gone")) "rb: delete gone 2"
    checkOk h (← tx.put (bytesOf "extra") (bytesOf "e")) "rb: put extra"
    checkOk h (← tx.rollback) "rb: rollback 4"
    check h ((← committedGet h db "k") == some "v0") "rb: k restored"
    check h ((← committedGet h db "gone") == some "here")
      "rb: gone restored"
    check h ((← committedGet h db "extra") == none)
      "rb: extra rolled back"
  checkOk h (← db.shutdown) "rb: shutdown"

def finishedTxIsInert (h : Harness) : IO Unit := do
  let db ← openFresh h "inert"
  match ← db.begin with
  | .error e => check h false s!"inert: begin ({e.error})"
  | .ok tx =>
    checkOk h (← tx.put (bytesOf "a") (bytesOf "1")) "inert: put"
    checkOk h (← tx.commit) "inert: commit"
    checkErr h (← tx.put (bytesOf "a") (bytesOf "2")) .TxNotActive
      "inert: put after commit"
    checkErrAny h (← tx.get (bytesOf "a")) .TxNotActive
      "inert: get after commit"
    checkErr h (← tx.delete_ (bytesOf "a")) .TxNotActive
      "inert: delete after commit"
    checkErrAny h (← tx.scanRange ByteArray.empty ByteArray.empty)
      .TxNotActive "inert: scan after commit"
    checkErr h (← tx.commit) .TxNotActive "inert: commit after commit"
    checkErr h (← tx.rollback) .TxNotActive
      "inert: rollback after commit"
  match ← db.begin with
  | .error e => check h false s!"inert: begin 2 ({e.error})"
  | .ok tx2 =>
    checkOk h (← tx2.rollback) "inert: rollback"
    checkErr h (← tx2.rollback) .TxNotActive
      "inert: rollback after rollback"
    checkErr h (← tx2.commit) .TxNotActive
      "inert: commit after rollback"
  checkOk h (← db.shutdown) "inert: shutdown"

/-- Adaptation of the C++ `destructor_rolls_back`: Lean has no
Tx destructor (PORTING.md P3), so the still-active transaction
is abandoned WITHOUT an explicit rollback and `Db.shutdown`'s
abort pass is what aborts it — the same observable end
state the C++ destructor path produces. -/
def destructorRollsBack (h : Harness) : IO Unit := do
  let db ← openFresh h "dtor"
  commitKv h db "stable" "s"
  match ← db.begin with
  | .error e => check h false s!"dtor: begin ({e.error})"
  | .ok tx =>
    checkOk h (← tx.put (bytesOf "stable") (bytesOf "changed"))
      "dtor: put stable"
    checkOk h (← tx.put (bytesOf "temp") (bytesOf "t")) "dtor: put temp"
    -- No commit, no rollback: the handle is simply dropped here.
  -- shutdown() aborts the abandoned transaction.
  checkOk h (← db.shutdown) "dtor: shutdown"
  let db2 ← reopen h "dtor"
  check h ((← committedGet h db2 "stable") == some "s")
    "dtor: stable unchanged"
  check h ((← committedGet h db2 "temp") == none) "dtor: temp absent"
  checkOk h (← db2.shutdown) "dtor: shutdown 2"

def notfoundLeavesTxActive (h : Harness) : IO Unit := do
  let db ← openFresh h "notfound"
  match ← db.begin with
  | .error e => check h false s!"notfound: begin ({e.error})"
  | .ok tx =>
    checkErrAny h (← tx.get (bytesOf "nope")) .NotFound
      "notfound: get"
    checkErr h (← tx.delete_ (bytesOf "nope")) .NotFound
      "notfound: delete"
    -- The transaction is still alive and can do real work.
    checkOk h (← tx.put (bytesOf "nope") (bytesOf "now"))
      "notfound: put after"
    checkOk h (← tx.commit) "notfound: commit"
    check h ((← committedGet h db "nope") == some "now")
      "notfound: value committed"
  checkOk h (← db.shutdown) "notfound: shutdown"

def validationLeavesTxActive (h : Harness) : IO Unit := do
  let db ← openFresh h "validation"
  match ← db.begin with
  | .error e => check h false s!"validation: begin ({e.error})"
  | .ok tx =>
    checkErr h (← tx.put ByteArray.empty (bytesOf "v"))
      .InvalidArgument "validation: empty key put"
    let bigKey := filled (maxKeySize + 1) 'k'.toNat.toUInt8
    checkErr h (← tx.put bigKey (bytesOf "v")) .KeyTooLarge
      "validation: big key put"
    let bigVal := filled (absoluteMaxValueSize + 1) 'v'.toNat.toUInt8
    checkErr h (← tx.put (bytesOf "k") bigVal) .ValueTooLarge
      "validation: big value put"
    -- Malformed UTF-8 in a key (a lone continuation byte).
    let badUtf8 : ByteArray := ⟨#[0x80]⟩
    checkErr h (← tx.put badUtf8 (bytesOf "v")) .InvalidArgument
      "validation: bad utf8 put"
    checkErrAny h (← tx.get ByteArray.empty) .InvalidArgument
      "validation: empty key get"
    checkErr h (← tx.delete_ bigKey) .KeyTooLarge
      "validation: big key delete"
    -- Still active after all of that.
    checkOk h (← tx.put (bytesOf "k") (bytesOf "fine"))
      "validation: put after"
    checkOk h (← tx.commit) "validation: commit"
    check h ((← committedGet h db "k") == some "fine")
      "validation: value committed"
  checkOk h (← db.shutdown) "validation: shutdown"

def scanRangeSemantics (h : Harness) : IO Unit := do
  let db ← openFresh h "scan"
  for key in ["a1", "a2", "b1", "b2", "c1"] do
    commitKv h db key ("v-" ++ key)
  match ← db.begin with
  | .error e => check h false s!"scan: begin ({e.error})"
  | .ok tx =>
    match ← tx.scanRange ByteArray.empty ByteArray.empty with
    | .error e => check h false s!"scan: all ok ({e.error})"
    | .ok all => checkEq h all.size 5 "scan: all size"
    match ← tx.scanRange (bytesOf "a2") (bytesOf "c1") with
    | .error e => check h false s!"scan: range ok ({e.error})"
    | .ok range =>
      checkEq h range.size 3 "scan: range size"
      if range.size == 3 then
        checkBytes h range[0]!.key (bytesOf "a2") "scan: range[0] key"
        checkBytes h range[1]!.key (bytesOf "b1") "scan: range[1] key"
        checkBytes h range[2]!.key (bytesOf "b2") "scan: range[2] key"
        checkBytes h range[0]!.value (bytesOf "v-a2")
          "scan: range[0] value"
    -- start >= end (both non-empty) is an empty success.
    match ← tx.scanRange (bytesOf "b2") (bytesOf "b1") with
    | .error e => check h false s!"scan: empty ok ({e.error})"
    | .ok empty => check h empty.isEmpty "scan: empty range"
    -- The scan sees the transaction's own writes.
    checkOk h (← tx.put (bytesOf "b15") (bytesOf "own"))
      "scan: put own"
    match ← tx.scanRange (bytesOf "b1") (bytesOf "b2") with
    | .error e => check h false s!"scan: own ok ({e.error})"
    | .ok withOwn => checkEq h withOwn.size 2 "scan: own size"
    checkOk h (← tx.commit) "scan: commit"
  -- Scan locks its returned keys: a concurrent writer aborts.
  match ← db.begin, ← db.begin with
  | .ok reader, .ok writer =>
    match ← reader.scanRange (bytesOf "a1") (bytesOf "a2") with
    | .error e => check h false s!"scan: reader ok ({e.error})"
    | .ok scanned => checkEq h scanned.size 1 "scan: reader size"
    checkErr h (← writer.put (bytesOf "a1") (bytesOf "blocked"))
      .TxAborted "scan: writer on scanned key aborts"
    checkOk h (← reader.commit) "scan: reader commit"
  | _, _ => check h false "scan: begins"
  -- A scan that reaches a key X-locked by another transaction
  -- aborts and discards the partial result.
  match ← db.begin with
  | .error e => check h false s!"scan: begin holder ({e.error})"
  | .ok holder =>
    checkOk h (← holder.put (bytesOf "b1") (bytesOf "held"))
      "scan: holder put"
    match ← db.begin with
    | .error e => check h false s!"scan: begin scanner ({e.error})"
    | .ok scanner =>
      checkErrAny h
        (← scanner.scanRange ByteArray.empty ByteArray.empty)
        .TxAborted "scan: scan over held key aborts"
      checkOk h (← holder.rollback) "scan: holder rollback"
  checkOk h (← db.shutdown) "scan: shutdown"

def readOnlyCommitWritesNoWal (h : Harness) : IO Unit := do
  let base ← scratchPath "readonly"
  cleanup base
  let db ← openFresh h "readonly"
  commitKv h db "k" "v"
  let before ← walFileSize h base
  match ← db.begin with
  | .error e => check h false s!"readonly: begin ({e.error})"
  | .ok tx =>
    check h ((← getOpt h tx "k") == some "v") "readonly: get"
    checkOk h (← tx.commit) "readonly: commit"
  checkEq h (← walFileSize h base) before
    "readonly: wal size unchanged"
  checkOk h (← db.shutdown) "readonly: shutdown"
  cleanup base

def closedDbAnswers (h : Harness) : IO Unit := do
  let base ← scratchPath "closed"
  let db ← openFresh h "closed"
  match ← db.begin with
  | .error e => check h false s!"closed: begin ({e.error})"
  | .ok tx =>
    checkOk h (← tx.put (bytesOf "k") (bytesOf "v")) "closed: put"
    -- shutdown() aborts the still-active transaction.
    checkOk h (← db.shutdown) "closed: shutdown"
    checkErrAny h (← tx.get (bytesOf "k")) .DbClosed
      "closed: get after shutdown"
    checkErr h (← tx.commit) .DbClosed "closed: commit after shutdown"
    checkErrAny h (← db.begin) .DbClosed "closed: begin after shutdown"
    checkOk h (← db.shutdown) "closed: shutdown idempotent"
    -- The uncommitted write did not survive.
    let db2 ← reopen h "closed"
    check h ((← committedGet h db2 "k") == none)
      "closed: uncommitted write absent"
    checkOk h (← db2.shutdown) "closed: shutdown 2"
  cleanup base

/-- A WAL I/O failure during commit poisons the Db (07
section 2): the failed transaction is aborted without runtime
rollback — the WAL at the next recovery decides its outcome —
so its applied values must never be observed in-process, and no
new work may start. The fault injection is the C++ test's: the
process file-size limit is capped at the current WAL size
(SIGXFSZ ignored, so the write fails with EFBIG instead of
killing the process), which makes the commit flush's write fail
and latch the log manager's sticky error. The limit is restored
immediately after the commit call. The C++ technique is
available here through the File layer's shim (`capFileSize`),
exactly as LogTest opens /dev/full through it. -/
def walFailurePoisonsDb (h : Harness) : IO Unit := do
  let base ← scratchPath "poison"
  cleanup base
  let db0 ← openFresh h "poison"
  commitKv h db0 "base" "1"
  checkOk h (← db0.shutdown) "poison: shutdown setup"
  let db ← reopen h "poison"
  let walBytes ← walFileSize h base
  check h (walBytes > 0) "poison: wal non-empty"
  -- A bystander transaction, alive and working before the fault.
  match ← db.begin with
  | .error e => check h false s!"poison: begin bystander ({e.error})"
  | .ok bystander =>
    check h ((← getOpt h bystander "base") == some "1")
      "poison: bystander reads base"
    match ← db.begin with
    | .error e => check h false s!"poison: begin tx ({e.error})"
    | .ok tx =>
      -- Buffered WAL append only: no file write happens yet.
      checkOk h (← tx.put (bytesOf "phantom") (bytesOf "evil"))
        "poison: put phantom"
      checkOk h (← capFileSize walBytes) "poison: cap installed"
      let committed ← tx.commit
      checkOk h (← restoreFileSize) "poison: cap restored"
      checkErr h committed .Io "poison: commit fails with Io"
    -- No new transactions on a poisoned Db.
    checkErrAny h (← db.begin) .Io "poison: begin answers Io"
    -- The still-active bystander can neither read the phantom
    -- (or anything else) nor write or commit: every operation
    -- answers Error::Io, so the uncommitted value is never
    -- readable.
    checkErrAny h (← bystander.get (bytesOf "phantom")) .Io
      "poison: bystander get phantom"
    checkErrAny h (← bystander.get (bytesOf "base")) .Io
      "poison: bystander get base"
    checkErr h (← bystander.put (bytesOf "x") (bytesOf "y")) .Io
      "poison: bystander put"
    checkErr h (← bystander.commit) .Io "poison: bystander commit"
    -- Shutdown still runs its protocol and honestly reports the
    -- WAL failure (Error.Io, pinned in ShutdownTest); reopening
    -- is the documented way back, not exercised here.
    let _ ← db.shutdown
  cleanup base

/-- Larger-scale sanity through the public API: many keys,
splits, a small buffer pool (write-backs exercise the WAL
rule), then verify and reopen. -/
def manyKeysWithSmallPool (h : Harness) : IO Unit := do
  let db ← openFresh h "many" { frameCount := 8 }
  let count := 600
  match ← db.begin with
  | .error e => check h false s!"many: begin ({e.error})"
  | .ok tx =>
    for i in [0:count] do
      let key := "key" ++
        String.ofList (List.replicate (4 - (toString i).length) '0') ++
        toString i
      checkOk h (← tx.put (bytesOf key) (bytesOf ("val" ++ toString i)))
        "many: put"
    checkOk h (← tx.commit) "many: commit"
  match ← db.begin with
  | .error e => check h false s!"many: begin 2 ({e.error})"
  | .ok tx =>
    match ← tx.scanRange ByteArray.empty ByteArray.empty with
    | .error e => check h false s!"many: scan ok ({e.error})"
    | .ok all => checkEq h all.size count "many: scan size"
    checkOk h (← tx.commit) "many: commit 2"
  checkOk h (← db.shutdown) "many: shutdown"
  let db2 ← reopen h "many"
  check h ((← committedGet h db2 "key0000") == some "val0")
    "many: key0000 after reopen"
  check h ((← committedGet h db2 "key0599") == some "val599")
    "many: key0599 after reopen"
  checkOk h (← db2.shutdown) "many: shutdown 2"
  cleanup (← scratchPath "many")

/-- Phantom investigation (proof project, Stage 0): scanRange
takes a shared lock only on each key it actually returns (F4),
so a concurrent transaction can insert a NEW key inside the
scanned range and commit, and the key then appears in the
first transaction's re-scan — the phantom is REAL under this
locking discipline (ANSI REPEATABLE READ permits phantoms;
nothing here claims serializable range protection). This test
pins the observed behavior exactly. -/
def phantomInsertAppearsOnRescan (h : Harness) : IO Unit := do
  let db ← openFresh h "phantom"
  commitKv h db "a" "va"
  commitKv h db "c" "vc"
  match ← db.begin with
  | .error e => check h false s!"phantom: begin t1 ({e.error})"
  | .ok t1 =>
    match ← t1.scanRange (bytesOf "a") (bytesOf "d") with
    | .error e => check h false s!"phantom: r1 ok ({e.error})"
    | .ok r1 =>
      checkEq h r1.size 2 "phantom: r1 size"
      if r1.size == 2 then
        checkBytes h r1[0]!.key (bytesOf "a") "phantom: r1[0] key"
        checkBytes h r1[0]!.value (bytesOf "va")
          "phantom: r1[0] value"
        checkBytes h r1[1]!.key (bytesOf "c") "phantom: r1[1] key"
        checkBytes h r1[1]!.value (bytesOf "vc")
          "phantom: r1[1] value"
    -- T2 inserts the previously absent "b", inside T1's range.
    -- T1 holds shared locks on "a" and "c" only, so the insert
    -- conflicts with nothing and commits.
    match ← db.begin with
    | .error e => check h false s!"phantom: begin t2 ({e.error})"
    | .ok t2 =>
      checkOk h (← t2.put (bytesOf "b") (bytesOf "vb"))
        "phantom: t2 put b"
      checkOk h (← t2.commit) "phantom: t2 commit"
    -- The re-scan sees the phantom: "b" appears between the
    -- keys T1 already read.
    match ← t1.scanRange (bytesOf "a") (bytesOf "d") with
    | .error e => check h false s!"phantom: r2 ok ({e.error})"
    | .ok r2 =>
      checkEq h r2.size 3 "phantom: r2 size (phantom b appears)"
      if r2.size == 3 then
        checkBytes h r2[0]!.key (bytesOf "a") "phantom: r2[0] key"
        checkBytes h r2[1]!.key (bytesOf "b") "phantom: r2[1] key"
        checkBytes h r2[1]!.value (bytesOf "vb")
          "phantom: r2[1] value"
        checkBytes h r2[2]!.key (bytesOf "c") "phantom: r2[2] key"
    checkOk h (← t1.rollback) "phantom: t1 rollback"
  checkOk h (← db.shutdown) "phantom: shutdown"

/-- Non-repeatable-read counterpart to the phantom test: a key
that was actually read (shared lock held) cannot be changed
by a concurrent writer — the writer's exclusive request is
denied no-wait and its transaction is force-aborted, so the
reader re-reads the same value. Pins the observed behavior. -/
def readKeyStableAgainstConcurrentWriter (h : Harness) :
    IO Unit := do
  let db ← openFresh h "nrr"
  commitKv h db "a" "va"
  commitKv h db "c" "vc"
  match ← db.begin with
  | .error e => check h false s!"nrr: begin t1 ({e.error})"
  | .ok t1 =>
    check h ((← getOpt h t1 "a") == some "va") "nrr: v1 is va"
    match ← db.begin with
    | .error e => check h false s!"nrr: begin t2 ({e.error})"
    | .ok t2 =>
      checkErr h (← t2.put (bytesOf "a") (bytesOf "changed"))
        .TxAborted "nrr: t2 put on read key aborts"
    check h ((← getOpt h t1 "a") == some "va") "nrr: v2 still va"
    checkOk h (← t1.rollback) "nrr: t1 rollback"
  check h ((← committedGet h db "a") == some "va")
    "nrr: a still va after"
  checkOk h (← db.shutdown) "nrr: shutdown"

def run (h : Harness) : IO Unit := do
  basicCommitAndReopen h
  ownWritesVisibleAndEmptyValue h
  interleavedConflicts h
  forcedAbortRollsBackEarlierWrites h
  rollbackCorrectness h
  finishedTxIsInert h
  destructorRollsBack h
  notfoundLeavesTxActive h
  validationLeavesTxActive h
  scanRangeSemantics h
  readOnlyCommitWritesNoWal h
  closedDbAnswers h
  walFailurePoisonsDb h
  manyKeysWithSmallPool h
  phantomInsertAppearsOnRescan h
  readKeyStableAgainstConcurrentWriter h

end Test.TxTest

/-
Reduced multithreaded load check (the task-specified reduction
of `tests/concurrency_test.cpp`'s versioned-transaction stress
scenario; the full C++ suite's contention/storm/logmt scenarios
are not part of the reduction — see PORTING.md P5).

Shape: 8 dedicated Lean tasks × 250 transactions each against
one shared Db. Every transaction does a get-then-put
(read-modify-write) on one of 4 shared keys — the get takes the
shared lock, the put upgrades it, so conflicts abort with
TxAborted (or BufferFull) and the task retries the whole
transaction, as the C++ scenarios do — plus a put to the task's
own private key. Every value is versioned text "t<task>:<seq>"
(seq = the task's per-task transaction sequence, 1..250).

Verification rule (the C++ versioned-value discipline, in the
recorded-history form the task specifies): a lock-protected
history records, for every successful commit, the
(shared key, task, seq) it wrote, tagged with a commit index
taken under the history lock just before committing. Per key,
the "last committed write" is the entry with the largest index.
That index order equals the real commit order for any two
writes to the SAME key: a second writer cannot even take the
key's exclusive lock until the first writer's commit has
finished (locks are released only at the end of commit, after
the WAL flush), so the second writer necessarily takes its
index after the first — while commits to different keys, whose
relative order the check never consults, proceed in parallel.
After all tasks join:
  * the total number of successful commits equals the sum of
    the per-task counts (and therefore 8 × 250);
  * for each shared key, the final stored value equals
    "t<task>:<seq>" of the LAST history entry for that key;
  * each task's private key holds its own final sequence
    "t<task>:250";
and the shared/private checks are repeated after closing and
REOPENING the Db (durability of the final state).
-/
import Std.Sync
import JomoDB.Api
import JomoDB.Db
import JomoDB.Tx
import JomoDB.Open
import Test.Harness
import Test.TxTest

namespace Test.ConcurrencyTest

open JomoDB
open Test.TxTest (checkOk errOf)

private def scratchDir : String :=
  "/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch"

private def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def cleanup (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")
  removeQuiet (base ++ ".rebuild")

def taskCount : Nat := 8
def txPerTask : Nat := 250
def sharedKeys : Array String :=
  #["shared-0", "shared-1", "shared-2", "shared-3"]

/-- One recorded committed shared-key write, tagged with its
commit index (see the module header for why index order is
commit order per key). -/
structure CommitRec where
  key : String
  taskId : Nat
  seq : Nat
  ord : Nat
  deriving DecidableEq, Repr

inductive Attempt where
  | committed
  | retry
  | failed
  deriving DecidableEq

private def retryable (e : Error) : Bool :=
  e == .TxAborted || e == .BufferFull

/-- One transaction attempt for (taskId, seq): get-then-put on
the shared key, a put on the task's private key, take a commit
index, commit, and on success append the history record with
that index (both history touches are short locked sections;
the commit itself runs unlocked). -/
def attemptOnce (db : Db) (histLock : Std.BaseMutex)
    (history : IO.Ref (Array CommitRec))
    (nextOrd : IO.Ref Nat)
    (taskId seq : Nat) : IO Attempt := do
  let key := sharedKeys[(taskId + seq) % sharedKeys.size]!
  let value := s!"t{taskId}:{seq}"
  let privKey := s!"priv-{taskId}"
  match ← db.begin with
  | .error _ => return .failed
  | .ok tx =>
    match ← tx.get key.toByteArray with
    | .ok _ => pure ()
    | .error es =>
      if es.error == .NotFound then
        pure ()
      else
        return if retryable es.error then .retry else .failed
    match ← tx.put key.toByteArray value.toByteArray with
    | .error es =>
      return if retryable es.error then .retry else .failed
    | .ok () => pure ()
    match ← tx.put privKey.toByteArray value.toByteArray with
    | .error es =>
      return if retryable es.error then .retry else .failed
    | .ok () => pure ()
    histLock.lock
    let ord ← try
      (do
        let o ← nextOrd.get
        nextOrd.set (o + 1)
        return o)
      finally histLock.unlock
    match ← tx.commit with
    | .error es =>
      return if retryable es.error then .retry else .failed
    | .ok () =>
      histLock.lock
      try history.modify (·.push { key, taskId, seq, ord })
        finally histLock.unlock
      return .committed

/-- One worker: txPerTask transactions, retrying aborted ones.
Returns its successful-commit count (0 after a hard failure,
which the shared `failed` flag also records). -/
def worker (db : Db) (histLock : Std.BaseMutex)
    (history : IO.Ref (Array CommitRec)) (nextOrd : IO.Ref Nat)
    (failed : IO.Ref Bool)
    (taskId : Nat) : IO Nat := do
  let mut commits := 0
  for seq in [1 : txPerTask + 1] do
    let mut done := false
    let mut attempts := 0
    while !done do
      attempts := attempts + 1
      if attempts > 100000 then
        failed.set true
        done := true
      else
        match ← attemptOnce db histLock history nextOrd taskId seq with
        | .committed =>
          commits := commits + 1
          done := true
        | .retry => IO.sleep 1  -- don't busy-spin under contention
        | .failed =>
          failed.set true
          done := true
    if ← failed.get then
      return commits
  return commits

/-- Read back and check the final state against the history:
per shared key the last committed write, per task its private
key's final sequence. Run before and after reopen. -/
def verifyFinal (h : Harness) (db : Db)
    (history : Array CommitRec) (label : String) : IO Unit := do
  match ← db.begin with
  | .error e => check h false s!"{label}: verify begin ({e.error})"
  | .ok tx =>
    for key in sharedKeys do
      let last := (history.filter (·.key == key)).foldl
        (fun acc rec => match acc with
          | some r => if rec.ord > r.ord then some rec else acc
          | none => some rec) none
      match last with
      | none => check h false s!"{label}: no commits for {key}"
      | some rec =>
        match ← tx.get key.toByteArray with
        | .ok v =>
          checkEq h (stringOf v) s!"t{rec.taskId}:{rec.seq}"
            s!"{label}: final value of {key} is last committed write"
        | .error es =>
          check h false s!"{label}: get {key} ({es.error})"
    for taskId in [0 : taskCount] do
      match ← tx.get s!"priv-{taskId}".toByteArray with
      | .ok v =>
        checkEq h (stringOf v) s!"t{taskId}:{txPerTask}"
          s!"{label}: private key of task {taskId} holds its final seq"
      | .error es =>
        check h false s!"{label}: get priv-{taskId} ({es.error})"
    checkOk h (← tx.commit) s!"{label}: verify commit"

def run (h : Harness) : IO Unit := do
  let base := s!"{scratchDir}/concurrency-load.db"
  IO.FS.createDirAll scratchDir
  cleanup base
  match ← Db.open base with
  | .error e => check h false s!"concurrency: open ({e.error})"
  | .ok db =>
    check h true "concurrency: open"
    let histLock ← Std.BaseMutex.new
    let history ← IO.mkRef (#[] : Array CommitRec)
    let nextOrd ← IO.mkRef 0
    let failed ← IO.mkRef false
    let mut tasks : Array (Task (Except IO.Error Nat)) := #[]
    for taskId in [0 : taskCount] do
      tasks := tasks.push
        (← IO.asTask (worker db histLock history nextOrd failed taskId)
          Task.Priority.dedicated)
    let mut total := 0
    for t in tasks do
      match ← IO.wait t with
      | .ok n => total := total + n
      | .error e => check h false s!"concurrency: worker finished ({e})"
    check h (!(← failed.get)) "concurrency: no worker failure"
    let hist ← history.get
    checkEq h total (taskCount * txPerTask)
      "concurrency: total commits = sum over tasks"
    checkEq h hist.size total
      "concurrency: history records every successful commit"
    verifyFinal h db hist "concurrency"
    checkOk h (← db.shutdown) "concurrency: shutdown"
    match ← Db.open base with
    | .error e => check h false s!"concurrency: reopen ({e.error})"
    | .ok db2 =>
      check h true "concurrency: reopen"
      verifyFinal h db2 hist "concurrency (reopened)"
      checkOk h (← db2.shutdown) "concurrency: shutdown after reopen"
  cleanup base

end Test.ConcurrencyTest

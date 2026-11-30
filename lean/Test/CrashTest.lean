/-
Port of `tests/crash_test.cpp` + `tests/crash_helper.cpp`: the
committed-prefix model under kill -9.

The C++ driver forks a helper PROCESS, lets it run random
transactions, kills it with SIGKILL at a random point, reopens,
and checks that the visible state is exactly the model of
acknowledged commits — plus, atomically, the one in-flight commit
whose ACK may have been lost to the kill.

This port is an IN-PROCESS simulation, as specified for M4c: it
drives a Db through the same scripted intent sequences and
simulates a crash by abandoning the Db value WITHOUT close or
shutdown at chosen points. That is faithful here because this
port performs all file writes as direct syscalls and commit ends
with a WAL flush (fsync), so at the abandonment point the files
hold exactly what a killed process would leave: committed WAL
records durable, dirty buffer-pool pages either stolen to the DB
file by eviction or lost. The abandoned value's descriptors
staying open in-process is unobservable on Linux (no file locks
are held), so reopening the same path in-process sees exactly
the post-crash files.

One consequence: in-process commit is synchronous, so there is
no "ACK lost" window — a commit that returned has its record
durable, and an intent that never began committing has none.
The model checked after reopen is therefore exactly the
committed prefix (the C++ check also allows model+in-flight;
that disjunct cannot arise in this simulation, and the
mid-transaction crash points below pin the atomicity half of
it: a transaction interrupted before commit is wholly absent).

Crash points covered, per seed: crash between intents (after k
fully-executed intents, k = 0..txCount) and crash mid-transaction
(intent k's puts applied, no commit). Plus the scripted steal
scenario (check_steal): with 4 frames, an uncommitted
transaction's pages are written back before the crash; after
reopen its keys must be absent — recovery undo.

The C++ helper uses splitmix64 / an LCG for its streams; as
elsewhere in this port (see TreeTest), the Lean port uses a
deterministic xorshift64* PRNG with the same scenario structure
— the op stream differs, the checked properties are identical.
Seed count is 16 (C++ default 120 process-kill rounds); each
in-process seed still runs the full 30-intent sequence shape at
two crash-point families.

The steal scenario's ending mirrors the C++ helper exactly:
steal_mode holds its Db as a local variable, so when
steal_mode returns — before main's ::_exit — the Db is
destroyed and ~DbInner runs the close protocol (force-roll-back
of the still-active tx B, flush of every dirty page). The
scenario therefore ends with the internal close protocol
(DbInner.close) here, not with
abandonment: B's pages were genuinely stolen into the DB file
during its puts (that is what the scenario exercises), the
runtime roll-back then undoes them, and the reopen checks the
C++ check_steal expectations. (Verified against the C++
original: both end with all 24 allocated pages on disk and the
same visible state. A true abandonment instead of the close
would leave a harder state — a stolen page referencing a page
that never reached the file — which the C++ scenario never
produces; its run-mode kill scenarios are the crash coverage,
mirrored by the seed rounds above.)
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.Db
import JomoDB.Tx
import JomoDB.Open
import Test.Harness
import Test.TxTest

namespace Test.CrashTest

open JomoDB
open Test.TxTest (checkOk checkErrAny)

private def scratchDir : String :=
  "/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch"

private def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def scratchPath (name : String) : IO String := do
  IO.FS.createDirAll scratchDir
  return s!"{scratchDir}/crash-{name}"

private def cleanup (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")
  removeQuiet (base ++ ".rebuild")

-- ------------------------------------------------------------------
-- Deterministic xorshift64* PRNG (pure state, threaded by hand).
-- ------------------------------------------------------------------

structure Rng where
  state : UInt64

def Rng.next (r : Rng) : Rng × UInt64 :=
  let x := r.state
  let x := x ^^^ (x >>> 12)
  let x := x ^^^ (x <<< 25)
  let x := x ^^^ (x >>> 27)
  ({ state := x }, x * 0x2545F4914F6CDD1D)

def Rng.below (r : Rng) (n : Nat) : Rng × Nat :=
  let (r, v) := r.next
  (r, (v % n.toUInt64).toNat)

-- ------------------------------------------------------------------
-- Intents and the committed-prefix model (assoc lists, sorted by
-- construction of the checks: models are compared against full
-- scans, which come back in key order, via `modelEqScan`).
-- ------------------------------------------------------------------

/-- One op: `value = none` is a delete. -/
structure Op where
  key : String
  value : Option String
  deriving Inhabited

structure Intent where
  seq : Nat
  commit : Bool
  ops : List Op
  deriving Inhabited

/-- The model: an association list (key → value). -/
abbrev Model := List (String × String)

def modelApply (m : Model) (it : Intent) : Model := Id.run do
  let mut m := m
  for op in it.ops do
    m := m.filter (fun kv => kv.1 != op.key)
    match op.value with
    | some v => m := m ++ [(op.key, v)]
    | none => pure ()
  return m

def modelLookup (m : Model) (key : String) : Option String :=
  (m.find? (fun kv => kv.1 == key)).map Prod.snd

/-- Generates the helper's workload shape: 30 intents, every 7th
(seq % 7 == 3) rolls back, 1–3 ops each over keys k00..k23, a
delete with probability 1/5, values `v<seq>_<i>`. -/
def genIntents (seed : UInt64) : List Intent := Id.run do
  let mut rng : Rng :=
    { state := seed * 0x9E3779B97F4A7C15 + 0x1234567 }
  let mut intents : List Intent := []
  for seq in [0:30] do
    let commit := seq % 7 != 3
    let (r1, nops) := rng.below 3
    rng := r1
    let mut ops : List Op := []
    for i in [0:nops + 1] do
      let (r2, ki) := rng.below 24
      rng := r2
      let (r3, del) := rng.below 5
      rng := r3
      let key := s!"k{pad2 ki}"
      let value := if del == 0 then none else some s!"v{seq}_{i}"
      ops := ops ++ [{ key, value }]
    intents := intents ++ [{ seq, commit, ops }]
  return intents
where
  pad2 (n : Nat) : String :=
    let s := toString n
    String.ofList (List.replicate (2 - s.length) '0') ++ s

/-- All entries as an ascending (key, value) string list. -/
def scanAll (h : Harness) (db : Db) :
    IO (List (String × String)) := do
  match ← db.begin with
  | .error e =>
    check h false s!"crash scan_all: begin ({e.error})"
    return []
  | .ok tx =>
    let mut out : List (String × String) := []
    match ← tx.scanRange ByteArray.empty ByteArray.empty with
    | .error e => check h false s!"crash scan_all: scan ({e.error})"
    | .ok entries =>
      check h true "crash scan_all: scan"
      out := entries.toList.map
        fun e => (stringOf e.key, stringOf e.value)
    checkOk h (← tx.commit) "crash scan_all: commit"
    return out

/-- Model equality against a scan: same keys, same values. -/
def modelEqScan (m : Model) (scan : List (String × String)) : Bool :=
  m.length == scan.length &&
    m.all (fun kv => modelLookup scan kv.1 == some kv.2)

/-- Executes one intent against a live Db (the helper's run_ops):
returns true on success. A delete of a missing key is NotFound,
a successful no-op for the model. -/
def runIntent (h : Harness) (db : Db) (it : Intent) : IO Bool := do
  match ← db.begin with
  | .error e =>
    check h false s!"crash run: begin ({e.error})"
    return false
  | .ok tx =>
    let mut ok := true
    for op in it.ops do
      match op.value with
      | some v =>
        match ← tx.put (bytesOf op.key) (bytesOf v) with
        | .ok () => pure ()
        | .error e =>
          check h false s!"crash run: put ({e.error})"
          ok := false
      | none =>
        match ← tx.delete_ (bytesOf op.key) with
        | .ok () => pure ()
        | .error e =>
          if e.error != .NotFound then
            check h false s!"crash run: delete ({e.error})"
            ok := false
    if it.commit then
      match ← tx.commit with
      | .ok () => pure ()
      | .error e =>
        check h false s!"crash run: commit ({e.error})"
        ok := false
    else
      match ← tx.rollback with
      | .ok () => pure ()
      | .error e =>
        check h false s!"crash run: rollback ({e.error})"
        ok := false
    return ok

/-- Applies an intent's puts inside a transaction that is then
abandoned mid-flight (no commit, no rollback): the crash
mid-transaction point. -/
def runIntentPartial (h : Harness) (db : Db) (it : Intent) :
    IO Unit := do
  match ← db.begin with
  | .error e => check h false s!"crash partial: begin ({e.error})"
  | .ok tx =>
    for op in it.ops do
      match op.value with
      | some v =>
        match ← tx.put (bytesOf op.key) (bytesOf v) with
        | .ok () => check h true "crash partial: put"
        | .error e =>
          check h false s!"crash partial: put ({e.error})"
      | none =>
        match ← tx.delete_ (bytesOf op.key) with
        | .ok () => check h true "crash partial: delete"
        | .error e =>
          check h (e.error == .NotFound)
            "crash partial: delete NotFound ok"
    -- No commit, no rollback: `tx` and `db` are abandoned by the
    -- caller — the simulated crash.

/-- One seed at one crash point. `crashAfter` intents run to
completion; if `midTx`, intent `crashAfter` is additionally
started and abandoned mid-transaction. The Db is then abandoned
without close/shutdown and reopened; the visible state must
equal exactly the committed prefix model. -/
def checkSeedPoint (h : Harness) (seed : UInt64)
    (crashAfter : Nat) (midTx : Bool) : IO Unit := do
  let tag := s!"s{seed}-a{crashAfter}{if midTx then "m" else ""}"
  let base ← scratchPath tag
  cleanup base
  let intents := genIntents seed
  let mut model : Model := []
  let pre := intents.take crashAfter
  -- Execute the committed prefix, then abandon the Db.
  match ← Db.openWithOptions base { frameCount := 6 } with
  | .error e => check h false s!"crash {tag}: open ({e.error})"
  | .ok db =>
    check h true s!"crash {tag}: open"
    for it in pre do
      let ok ← runIntent h db it
      check h ok s!"crash {tag}: intent {it.seq} ran"
      if it.commit then model := modelApply model it
    if midTx then
      match intents[crashAfter]? with
      | some it => runIntentPartial h db it
      | none => pure ()
    -- CRASH: `db` is abandoned here — no close, no shutdown.
  match ← Db.open base with
  | .error e =>
    -- Only acceptable before any intent could have run, and the
    -- C++ driver accepts it only when nothing was ever reported;
    -- in-process, open of a created database must succeed, so
    -- any failure here is a real failure.
    check h false s!"crash {tag}: reopen ({e.error})"
  | .ok db =>
    check h true s!"crash {tag}: reopen"
    let visible ← scanAll h db
    check h (modelEqScan model visible)
      s!"crash {tag}: visible state == committed-prefix model"
    checkOk h (← db.shutdown) s!"crash {tag}: shutdown"
  cleanup base

def checkSeed (h : Harness) (seed : UInt64) : IO Unit := do
  -- Deterministic per-seed crash points (the C++ LCG choice):
  -- one between-intents point in 0..31 (31 = run to completion,
  -- then "crash" instead of close) and one mid-transaction point.
  let rng : Rng := { state := seed * 2654435761 + 97 }
  let (rng, between) := rng.below 32
  let (_, mid) := rng.below 30
  checkSeedPoint h seed between false
  checkSeedPoint h seed mid true
  -- Edge points for every seed: crash before the first intent
  -- completes, and crash after all intents with the last one
  -- interrupted mid-flight is covered by `mid` when it is 29;
  -- pin the two extremes explicitly for seed 1 only.
  if seed == 1 then
    checkSeedPoint h seed 0 false
    checkSeedPoint h seed 0 true
    checkSeedPoint h seed 30 false

-- ------------------------------------------------------------------
-- The steal scenario: tx A commits a base value plus filler; tx B
-- (never finished) overwrites the base key and adds its own
-- filler — with a tiny buffer pool B's dirty pages are written
-- back (stolen) during its puts. The scenario then ends the way
-- the C++ helper does: the internal close protocol (the
-- helper's Db destruction) force-rolls B back and flushes,
-- and the reopen verifies none of B's stolen writes survive.
-- ------------------------------------------------------------------
def checkSteal (h : Harness) : IO Unit := do
  let base ← scratchPath "steal"
  cleanup base
  let filler := filled 400 'f'.toNat.toUInt8
  match ← Db.openWithOptions base { frameCount := 4 } with
  | .error e => check h false s!"steal: open ({e.error})"
  | .ok db =>
    check h true "steal: open"
    -- Tx A: the committed base state.
    match ← db.begin with
    | .error e => check h false s!"steal: begin A ({e.error})"
    | .ok tx =>
      checkOk h (← tx.put (bytesOf "shared") (bytesOf "base"))
        "steal: A put shared"
      for i in [0:60] do
        let key := s!"afill{pad2 i}"
        match ← tx.put (bytesOf key) filler with
        | .ok () => check h true s!"steal: A put {key}"
        | .error e =>
          check h false s!"steal: A put {key} ({e.error})"
      checkOk h (← tx.commit) "steal: A commit"
    -- Tx B: intent only — left active at the "crash".
    match ← db.begin with
    | .error e => check h false s!"steal: begin B ({e.error})"
    | .ok tx =>
      checkOk h (← tx.put (bytesOf "shared") (bytesOf "loser"))
        "steal: B put shared"
      checkOk h (← tx.put (bytesOf "bonly") (bytesOf "yes"))
        "steal: B put bonly"
      for i in [0:60] do
        let key := s!"bfill{pad2 i}"
        match ← tx.put (bytesOf key) filler with
        | .ok () => check h true s!"steal: B put {key}"
        | .error e =>
          check h false s!"steal: B put {key} ({e.error})"
      -- No commit. The C++ helper's Db local is destroyed when
      -- steal_mode returns, running the close protocol
      -- (force-roll-back of B + flush) before ::_exit; mirror
      -- that ending exactly (see the module header).
    checkOk h (← db.inner.close) "steal: internal close (helper destruction)"
  match ← Db.open base with
  | .error e => check h false s!"steal: reopen ({e.error})"
  | .ok db =>
    check h true "steal: reopen"
    let visible ← scanAll h db
    check h (modelLookup visible "shared" == some "base")
      "steal: shared is base"
    checkEq h visible.length 61 "steal: 61 entries"
    for i in [0:60] do
      let key := s!"afill{pad2 i}"
      check h (modelLookup visible key).isSome
        s!"steal: {key} present"
    check h (modelLookup visible "bonly").isNone
      "steal: bonly absent"
    for i in [0:60] do
      let key := s!"bfill{pad2 i}"
      check h (modelLookup visible key).isNone
        s!"steal: {key} absent (undone)"
    checkOk h (← db.shutdown) "steal: shutdown"
  cleanup base
where
  pad2 (n : Nat) : String :=
    let s := toString n
    String.ofList (List.replicate (2 - s.length) '0') ++ s

def run (h : Harness) : IO Unit := do
  checkSteal h
  for seed in [1:17] do
    checkSeed h seed.toUInt64

end Test.CrashTest

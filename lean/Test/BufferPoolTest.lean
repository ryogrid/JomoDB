/-
Port of `tests/buffer_pool_test.cpp`: buffer pool fetch/new_page,
Clock victim selection under a scripted access pattern, dirty
write-back, BufferFull, checksum rejection on load, and the two
Phase 4 (F1) concurrency tests. Check-for-check correspondence with
the C++ file; where the C++ relies on RAII guard destruction, the
release points are explicit here and placed exactly where the C++
guards go out of scope.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.DiskManager
import JomoDB.BufferPool
import Test.Harness

namespace Test.BufferPoolTest

open JomoDB

/-- Scratch files live under the workspace (never /tmp), as in
DiskTest. -/
private def scratchDir : String :=
  "/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch"

private def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def scratchPath (name : String) : IO String := do
  IO.FS.createDirAll scratchDir
  let stamp ← IO.monoMsNow
  return s!"{scratchDir}/pool-{stamp}-{name}"

private def cleanup (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")

private def noopHook : Lsn → IO (Result Unit) :=
  fun _ => return .ok ()

/-- A fresh disk manager over fresh files, with the given pages
pre-written as sealed empty leaves carrying page LSN = id * 10, so
tests can tell pages (and versions of pages) apart. -/
private def makeFixture (h : Harness) (name : String)
    (pages : List PageId) : IO (String × DiskManager) := do
  let base ← scratchPath name
  cleanup base
  let dbFile ← File.open base (oRdWr ||| oCreat ||| oTrunc)
  let walFile ← File.open (base ++ ".wal") (oRdWr ||| oCreat ||| oTrunc)
  match dbFile, walFile with
  | .ok dbf, .ok walf =>
    check h true "fixture: files open"
    let disk ← DiskManager.new dbf walf 0
    for id in pages do
      let img := TreePage.init .leaf 0 ByteArray.empty
      let img := TreePage.setPageLsn img (id * 10)
      let img := TreePage.sealChecksum img
      match ← disk.writePage id img with
      | .ok () => check h true s!"fixture: write page {id}"
      | .error _ => check h false s!"fixture: write page {id}"
    return (base, disk)
  | _, _ =>
    check h false "fixture: files open"
    let disk ← DiskManager.new {} {} 0
    return (base, disk)

/-- The on-disk page LSN, read directly through the disk manager
(the C++ `disk_page_lsn`, whose read is itself a check). -/
private def diskPageLsn (h : Harness) (disk : DiskManager)
    (id : PageId) : IO Lsn := do
  match ← disk.readPage id with
  | .ok img =>
    check h true s!"disk read page {id}"
    return TreePage.pageLsn img
  | .error _ =>
    check h false s!"disk read page {id}"
    return 0

private def guardPageLsn (g : PageGuard) : IO Lsn := do
  return TreePage.pageLsn (← g.bytes)

/-- A read fetch that must succeed and show `expected` as its page
LSN: the C++ pair of checks (fetch has_value, guard LSN), with the
guard released where the C++ guard's scope ends. -/
private def checkFetchLsn (h : Harness) (pool : BufferPool)
    (id : PageId) (expected : Lsn) (msg : String) : IO Unit := do
  match ← pool.fetch id .read with
  | .ok g =>
    check h true s!"{msg}: fetch ok"
    checkEq h (← guardPageLsn g) expected s!"{msg}: lsn"
    g.release
  | .error e =>
    check h false s!"{msg}: fetch ok ({e.error})"
    check h false s!"{msg}: lsn"

private def checkFlush (h : Harness) (pool : BufferPool)
    (msg : String) : IO Unit := do
  match ← pool.flushAll with
  | .ok () => check h true msg
  | .error e => check h false s!"{msg} ({e.error})"

/-- Sets the guard's page LSN (the C++ `TreePage(guard.bytes())
.set_page_lsn(...)` mutation of the byte span). -/
private def guardSetLsn (g : PageGuard) (lsn : Lsn) : IO Unit := do
  let img ← g.bytes
  g.setBytes (TreePage.setPageLsn img lsn)

/-- Scripted Clock scenario on 3 frames (04 section 4), ported from
`clock_eviction_order`. -/
private def clockEvictionOrder (h : Harness) : IO Unit := do
  let (base, disk) ← makeFixture h "clock" [1, 2, 3, 4, 5]
  -- Recording WAL hook: remembers every LSN it was called with,
  -- plus the on-disk LSN of page 2 at the moment it was called for
  -- page 2's write-back (LSN 222).
  let hookLsns ← IO.mkRef (#[] : Array Lsn)
  let diskLsnAtHook222 ← IO.mkRef (0 : Lsn)
  let recordingHook : Lsn → IO (Result Unit) := fun lsn => do
    hookLsns.modify (·.push lsn)
    if lsn == 222 then
      match ← disk.readPage 2 with
      | .ok img => diskLsnAtHook222.set (TreePage.pageLsn img)
      | .error _ => pure ()
    return .ok ()
  let pool ← BufferPool.new disk 3 recordingHook
  checkFetchLsn h pool 1 10 "clock: fetch 1"
  checkFetchLsn h pool 2 20 "clock: fetch 2"
  checkFetchLsn h pool 3 30 "clock: fetch 3"
  -- Make page 2 dirty with a new LSN; the cached copy shows the
  -- new content, the disk copy stays at the old one.
  match ← pool.fetch 2 .write with
  | .ok g =>
    check h true "clock: fetch 2 write ok"
    guardSetLsn g 222
    g.markDirty
    g.release
  | .error _ => check h false "clock: fetch 2 write ok"
  checkFetchLsn h pool 2 222 "clock: fetch 2 again"
  checkEq h (← diskPageLsn h disk 2) 20 "clock: disk page 2 still 20"
  -- Miss on page 4: the sweep clears all three ref bits on its
  -- first revolution, then evicts frame 0 (page 1, clean).
  checkFetchLsn h pool 4 40 "clock: fetch 4"
  checkEq h (← diskPageLsn h disk 2) 20 "clock: disk page 2 still 20 (2)"
  -- A probe hit on page 3 (still cached; sets its ref bit).
  checkFetchLsn h pool 3 30 "clock: fetch 3 probe"
  -- Miss on page 1 (evicted above): evicts page 2 — dirty, so it
  -- is written back now.
  checkFetchLsn h pool 1 10 "clock: fetch 1 again"
  checkEq h (← diskPageLsn h disk 2) 222 "clock: disk page 2 now 222"
  -- The WAL hook ran exactly once so far — for page 2's write-back,
  -- with the page's LSN — and at hook time the on-disk page still
  -- carried the old LSN 20: the hook runs before the write.
  let lsns ← hookLsns.get
  checkEq h lsns.size 1 "clock: hook called once"
  if !lsns.isEmpty then
    checkEq h lsns[0]! 222 "clock: hook LSN 222"
  checkEq h (← diskLsnAtHook222.get) 20 "clock: disk LSN at hook time"
  -- Pages 3 and 4 were never evicted.
  checkFetchLsn h pool 3 30 "clock: fetch 3 still cached"
  checkFetchLsn h pool 4 40 "clock: fetch 4 still cached"
  -- Second chance, decisively (see the C++ comment): a sweep
  -- clears page 1's ref bit and evicts page 3; touching page 4 then
  -- sets its ref bit, and the next miss clears that bit and evicts
  -- page 1 (observable by its write-back) while page 4 stays
  -- cached. A FIFO pool would evict page 4 and fail.
  match ← pool.fetch 1 .write with
  | .ok g =>
    check h true "clock: fetch 1 write ok"
    guardSetLsn g 1111
    g.markDirty
    g.release
  | .error _ => check h false "clock: fetch 1 write ok"
  checkFetchLsn h pool 5 50 "clock: fetch 5"
  checkEq h (← diskPageLsn h disk 1) 10 "clock: disk page 1 still 10"
  checkFetchLsn h pool 4 40 "clock: fetch 4 touch"
  checkFetchLsn h pool 3 30 "clock: fetch 3 decisive"
  checkEq h (← diskPageLsn h disk 1) 1111 "clock: disk page 1 now 1111"
  checkFetchLsn h pool 4 40 "clock: fetch 4 final"
  disk.closeFiles
  cleanup base

private def bufferFullWhenAllPinned (h : Harness) : IO Unit := do
  let (base, disk) ← makeFixture h "full" [1, 2, 3]
  let pool ← BufferPool.new disk 2 noopHook
  let r1 ← pool.fetch 1 .write
  let r2 ← pool.fetch 2 .write
  match r1, r2 with
  | .ok g1, .ok g2 =>
    check h true "full: two fetches ok"
    check h ((← g1.active) && (← g2.active)) "full: guards active"
    match ← pool.fetch 3 .read with
    | .ok g =>
      check h false "full: third fetch rejected"
      check h false "full: BufferFull error"
      g.release
    | .error e =>
      check h true "full: third fetch rejected"
      checkEq h e.error .BufferFull "full: BufferFull error"
    -- Releasing a pin makes room again (the C++ assigns an empty
    -- guard over g1, destroying it).
    g1.release
    match ← pool.fetch 3 .read with
    | .ok g4 =>
      check h true "full: fetch after release ok"
      g4.release
    | .error _ => check h false "full: fetch after release ok"
    g2.release
  | _, _ =>
    check h false "full: two fetches ok"
    check h false "full: guards active"
  disk.closeFiles
  cleanup base

private def newPageAndFlushAll (h : Harness) : IO Unit := do
  let (base, disk) ← makeFixture h "newpage" [1, 2]
  let pool ← BufferPool.new disk 2 noopHook
  -- Extra check beyond the C++ file, for the ported API contract:
  -- new_page in read mode is InvalidArgument.
  match ← pool.newPage 9 .read with
  | .ok g =>
    check h false "newpage: read mode rejected"
    g.release
  | .error e =>
    checkEq h e.error .InvalidArgument "newpage: read mode rejected"
  -- new_page: zero-filled, marked dirty by the pool itself.
  match ← pool.newPage 9 .write with
  | .ok g =>
    check h true "newpage: new_page ok"
    let img ← g.bytes
    check h (img.data.all (· == 0)) "newpage: zero-filled"
    guardSetLsn g 99
    g.release
  | .error _ =>
    check h false "newpage: new_page ok"
    check h false "newpage: zero-filled"
  checkFlush h pool "newpage: flush_all"
  checkEq h (← diskPageLsn h disk 9) 99 "newpage: disk page 9 lsn 99"
  match ← disk.readPage 9 with
  | .ok img =>
    check h true "newpage: read page 9 ok"
    check h (TreePage.verifyChecksum img) "newpage: page 9 checksum"
  | .error _ =>
    check h false "newpage: read page 9 ok"
    check h false "newpage: page 9 checksum"
  -- A fetch-made dirty page reaches disk only at flush_all.
  match ← pool.fetch 1 .write with
  | .ok g =>
    check h true "newpage: fetch 1 write ok"
    guardSetLsn g 111
    g.markDirty
    g.release
  | .error _ => check h false "newpage: fetch 1 write ok"
  checkEq h (← diskPageLsn h disk 1) 10 "newpage: disk page 1 still 10"
  checkFlush h pool "newpage: flush_all (2)"
  checkEq h (← diskPageLsn h disk 1) 111 "newpage: disk page 1 now 111"
  disk.closeFiles
  cleanup base

/-- F1 regression, deterministic form: two concurrent misses for
the same page must load ONE copy. The WAL hook blocks the first
fetch's victim write-back — the exact window in which the page
used to be missing from the page table — while a second fetch of
the same page is issued. The C++ blocks the hook on a mutex +
condition variable; here IO.Ref flags plus IO.sleep polling give
the same choreography. -/
private def concurrentMissSamePageClaim (h : Harness) : IO Unit := do
  let (base, disk) ← makeFixture h "claim" [1, 2, 3]
  let hookEntered ← IO.mkRef false
  let hookReleased ← IO.mkRef false
  let hookCalls ← IO.mkRef (0 : Nat)
  let blockingHook : Lsn → IO (Result Unit) := fun _ => do
    let n ← hookCalls.get
    hookCalls.set (n + 1)
    if n == 0 then
      hookEntered.set true
      while !(← hookReleased.get) do
        IO.sleep 5
    return .ok ()
  let pool ← BufferPool.new disk 2 blockingHook
  -- Fill both frames with dirty pages.
  match ← pool.fetch 1 .write with
  | .ok g =>
    check h true "claim: fetch 1 write ok"
    guardSetLsn g 101
    g.markDirty
    g.release
  | .error _ => check h false "claim: fetch 1 write ok"
  match ← pool.fetch 2 .write with
  | .ok g =>
    check h true "claim: fetch 2 write ok"
    guardSetLsn g 102
    g.markDirty
    g.release
  | .error _ => check h false "claim: fetch 2 write ok"
  -- Each fetcher increments page 3's counter (its page LSN) under
  -- the write latch.
  let fetchAndIncrement : IO.Ref Bool → IO Unit := fun okRef => do
    match ← pool.fetch 3 .write with
    | .error _ => okRef.set false
    | .ok g =>
      okRef.set true
      let lsn ← guardPageLsn g
      guardSetLsn g (lsn + 1)
      g.markDirty
      g.release
  let okA ← IO.mkRef false
  let okB ← IO.mkRef false
  let taskA ← IO.asTask (fetchAndIncrement okA) Task.Priority.dedicated
  -- Wait until A is inside the victim write-back, with page 3
  -- claimed (fixed code) or not yet mapped (pre-fix code).
  let mut waited : Nat := 0
  while !(← hookEntered.get) && waited < 2000 do
    IO.sleep 5
    waited := waited + 1
  -- Issue the racing fetch and give it time to reach the claim
  -- wait (the C++ sleeps 300 ms here).
  let taskB ← IO.asTask (fetchAndIncrement okB) Task.Priority.dedicated
  IO.sleep 300
  hookReleased.set true
  match ← IO.wait taskA with
  | .ok () => pure ()
  | .error e => check h false s!"claim: task A finished ({e})"
  match ← IO.wait taskB with
  | .ok () => pure ()
  | .error e => check h false s!"claim: task B finished ({e})"
  check h ((← okA.get) && (← okB.get)) "claim: both increments ok"
  check h ((← hookCalls.get) >= 1) "claim: hook called"
  checkFlush h pool "claim: flush_all"
  -- Page 3 started at LSN 30; both increments must have landed on
  -- the one loaded copy.
  checkEq h (← diskPageLsn h disk 3) 32 "claim: disk page 3 lsn 32"
  disk.closeFiles
  cleanup base

/-- F1 regression, counter form: many tasks increment per-page
counters (the page LSN) through the pool with fewer frames than
pages, so misses, claims and evictions interleave constantly. A
duplicate load loses increments: the totals are exact. -/
private def concurrentPerPageCounters (h : Harness) : IO Unit := do
  let pages : List PageId := (List.range 16).map fun i => (i + 1).toUInt64
  let (base, disk) ← makeFixture h "counters" pages
  let pool ← BufferPool.new disk 4 noopHook
  let ticket ← Std.Mutex.new (0 : Nat)
  let failed ← IO.mkRef false
  let badError ← IO.mkRef false
  let worker : IO Unit := do
    let mut aborted := false
    for _ in [0:500] do
      if !aborted then
        let t ← ticket.atomically do
          let cur ← get
          set (cur + 1)
          return cur
        let page : PageId := (1 + t % 16).toUInt64
        -- BufferFull is transient (all frames pinned by other
        -- increments); retry for it. Any other error fails.
        let mut done := false
        let mut spin : Nat := 0
        while !done do
          match ← pool.fetch page .write with
          | .ok g =>
            let lsn ← guardPageLsn g
            guardSetLsn g (lsn + 1)
            g.markDirty
            g.release
            done := true
          | .error e =>
            if e.error != .BufferFull then
              badError.set true
              failed.set true
              aborted := true
              done := true
            else
              spin := spin + 1
              if spin > 1000000 then
                failed.set true
                aborted := true
                done := true
              else if spin % 1000 == 0 then
                IO.sleep 1
  let mut tasks : Array (Task (Except IO.Error Unit)) := #[]
  for _ in [0:8] do
    tasks := tasks.push (← IO.asTask worker Task.Priority.dedicated)
  for t in tasks do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error e => check h false s!"counters: worker finished ({e})"
  check h (!(← failed.get)) "counters: no failure"
  check h (!(← badError.get)) "counters: no bad error"
  checkFlush h pool "counters: flush_all"
  -- Every page received exactly 8 * 500 / 16 = 250 increments on
  -- top of its initial LSN (id * 10).
  for i in [1:17] do
    let expected : Lsn := (i * 10 + 250).toUInt64
    checkEq h (← diskPageLsn h disk i.toUInt64) expected
      s!"counters: page {i} total"
  disk.closeFiles
  cleanup base

private def corruptPageRejectedOnLoad (h : Harness) : IO Unit := do
  let (base, disk) ← makeFixture h "corrupt" [1, 6]
  -- Flip a byte in page 6's on-disk copy.
  match ← File.open base oRdWr with
  | .error _ => check h false "corrupt: raw open"
  | .ok raw =>
    check h true "corrupt: raw open"
    match ← raw.writeAt (6 * pageSize + 100).toUInt64 ⟨#[0xAB]⟩ with
    | .ok () => check h true "corrupt: flip byte"
    | .error _ => check h false "corrupt: flip byte"
    raw.close
  let pool ← BufferPool.new disk 2 noopHook
  match ← pool.fetch 6 .read with
  | .ok g =>
    check h false "corrupt: fetch rejected"
    check h false "corrupt: Corrupt error"
    g.release
  | .error e =>
    check h true "corrupt: fetch rejected"
    checkEq h e.error .Corrupt "corrupt: Corrupt error"
  -- The pool is still usable for good pages.
  match ← pool.fetch 1 .read with
  | .ok g =>
    check h true "corrupt: pool still usable"
    g.release
  | .error _ => check h false "corrupt: pool still usable"
  disk.closeFiles
  cleanup base

def run (h : Harness) : IO Unit := do
  clockEvictionOrder h
  bufferFullWhenAllPinned h
  newPageAndFlushAll h
  concurrentMissSamePageClaim h
  concurrentPerPageCounters h
  corruptPageRejectedOnLoad h

end Test.BufferPoolTest

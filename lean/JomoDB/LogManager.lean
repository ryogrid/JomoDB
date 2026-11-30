/-
Log manager — port of `src/log_manager.hpp` / `.cpp`
(05-wal-and-recovery.md section 4): owns the WAL append buffer
and the position state, and is the only writer of the WAL file
above the disk manager's positioned-write primitive.

Lock discipline (mirrors the C++ step for step):
- `appendMutex` guards the buffer and all position state. It is
  held for in-memory work only; every out-of-buffer write
  (spill claim, oversized direct write, flush copy-write) and
  every WAL sync happens with `appendMutex` RELEASED, bracketed
  by an explicit `unlock` / `lock` pair with no return in between.
- `flushMutex` serializes flushers and is held for the whole
  `flushUpTo` call, including waits and the sync; appends never
  take it.
- The locked bodies are separate functions (`appendLoop`,
  `flushInner`) whose entry and exit both hold `appendMutex`;
  the public entry points lock, run the body to a value, then
  unlock exactly once — no early return crosses a lock boundary.
- All watermark updates advance with `max`, never assignment:
  `writtenLsn` / `flushedLsn` are monotone (see log_manager.hpp).
- Every path that latches the sticky error also `notifyAll`s the
  condvar, so waiters observe it.
-/
import Std.Sync
import JomoDB.Api
import JomoDB.Page
import JomoDB.DiskManager

namespace JomoDB

def defaultLogBufferSize : Nat := 256 * 1024

/-- All position state; only ever touched under `appendMutex`. -/
structure LogState where
  buffer : ByteArray := ByteArray.empty
  bufferBaseLsn : UInt64 := 0
  nextLsn : UInt64 := 0
  writtenLsn : UInt64 := 0
  flushedLsn : UInt64 := 0
  writeInFlight : Bool := false
  inFlightBegin : UInt64 := 0
  inFlightEnd : UInt64 := 0
  sticky : Option ErrorState := none
  deriving Inhabited

structure LogManager where
  disk : DiskManager
  capacity : Nat
  appendMutex : Std.BaseMutex
  flushMutex : Std.BaseMutex
  condvar : Std.Condvar
  state : IO.Ref LogState

namespace LogManager

/-- A consistent snapshot of the whole position state, taken
under a single hold of the append mutex. -/
structure Watermarks where
  flushed : Lsn
  written : Lsn
  next : Lsn
  bufferBase : Lsn
  writeInFlight : Bool
  inFlightBegin : Lsn
  inFlightEnd : Lsn
  deriving DecidableEq, Repr, Inhabited

def new (disk : DiskManager) (startLsn : UInt64)
    (bufferCapacity : Nat := defaultLogBufferSize) :
    IO LogManager := do
  return {
    disk
    capacity := bufferCapacity
    appendMutex := ← Std.BaseMutex.new
    flushMutex := ← Std.BaseMutex.new
    condvar := ← Std.Condvar.new
    state := ← IO.mkRef {
      bufferBaseLsn := startLsn
      nextLsn := startLsn
      writtenLsn := startLsn
      flushedLsn := startLsn
    }
  }

/-- Runs `k` under the append mutex (accessors only: `k` never
releases the mutex and never does disk I/O). -/
private def withAppendLock (lm : LogManager) (k : IO α) : IO α := do
  lm.appendMutex.lock
  let r ← try k finally lm.appendMutex.unlock
  return r

def stickyError (lm : LogManager) : IO (Option ErrorState) :=
  lm.withAppendLock do return (← lm.state.get).sticky

def nextLsn (lm : LogManager) : IO Lsn :=
  lm.withAppendLock do return (← lm.state.get).nextLsn

def writtenLsn (lm : LogManager) : IO Lsn :=
  lm.withAppendLock do return (← lm.state.get).writtenLsn

def flushedLsn (lm : LogManager) : IO Lsn :=
  lm.withAppendLock do return (← lm.state.get).flushedLsn

def watermarks (lm : LogManager) : IO Watermarks :=
  lm.withAppendLock do
    let st ← lm.state.get
    return {
      flushed := st.flushedLsn
      written := st.writtenLsn
      next := st.nextLsn
      bufferBase := st.bufferBaseLsn
      writeInFlight := st.writeInFlight
      inFlightBegin := st.inFlightBegin
      inFlightEnd := st.inFlightEnd
    }

/-- Precondition: append mutex held. -/
private def dropFlushedPrefixLocked (lm : LogManager) : IO Unit := do
  let st ← lm.state.get
  if st.flushedLsn <= st.bufferBaseLsn then
    return
  let drop := min (st.flushedLsn - st.bufferBaseLsn).toNat st.buffer.size
  lm.state.set { st with
    buffer := st.buffer.extract drop st.buffer.size
    bufferBaseLsn := st.bufferBaseLsn + drop.toUInt64 }

/-- Precondition: append mutex held. Latches the sticky error and
wakes every waiter so it observes the error too. -/
private def setStickyLocked (lm : LogManager) (e : ErrorState) :
    IO Unit := do
  let st ← lm.state.get
  lm.state.set { st with sticky := some e }
  lm.condvar.notifyAll

-- ------------------------------------------------------------------
-- append
-- ------------------------------------------------------------------

/-- The append loop. Precondition: append mutex held on entry;
postcondition: append mutex held on exit (the out-of-buffer
writes unlock and relock around the disk write, with no return
in between). -/
private partial def appendLoop (lm : LogManager) (record : ByteArray) :
    IO (Result Lsn) := do
  let st ← lm.state.get
  match st.sticky with
  | some e => return .error e
  | none => pure ()
  if record.size <= lm.capacity - st.buffer.size then
    -- Reserve + copy-in, atomically under the mutex.
    let lsn := st.nextLsn
    lm.state.set { st with
      buffer := st.buffer ++ record
      nextLsn := st.nextLsn + record.size.toUInt64 }
    return .ok lsn
  if st.writeInFlight then
    -- Claim discipline: at most one out-of-buffer write in
    -- flight; wait (releasing the mutex) and retry from the top.
    lm.condvar.wait lm.appendMutex
    return ← appendLoop lm record
  if st.buffer.size == 0 then
    -- Oversized record: written directly at its reserved offset.
    let lsn := st.nextLsn
    let endLsn := lsn + record.size.toUInt64
    lm.state.set { st with
      nextLsn := endLsn
      writeInFlight := true
      inFlightBegin := lsn
      inFlightEnd := endLsn }
    lm.appendMutex.unlock
    let written ← lm.disk.walWriteAt lsn record
    lm.appendMutex.lock
    let st2 ← lm.state.get
    lm.state.set { st2 with writeInFlight := false }
    match written with
    | .error e =>
      lm.setStickyLocked e
      return .error e
    | .ok () =>
      let st3 ← lm.state.get
      lm.state.set { st3 with
        writtenLsn := max st3.writtenLsn endLsn
        bufferBaseLsn := endLsn }
      lm.condvar.notifyAll
      return .ok lsn
  -- Spill: claim the whole current buffer; the write happens
  -- outside the mutex.
  let claimed := st.buffer
  let claimBegin := st.bufferBaseLsn
  let claimEnd := claimBegin + claimed.size.toUInt64
  lm.state.set { st with
    buffer := ByteArray.empty
    bufferBaseLsn := claimEnd
    writeInFlight := true
    inFlightBegin := claimBegin
    inFlightEnd := claimEnd }
  lm.appendMutex.unlock
  let written ← lm.disk.walWriteAt claimBegin claimed
  lm.appendMutex.lock
  let st2 ← lm.state.get
  lm.state.set { st2 with writeInFlight := false }
  match written with
  | .error e =>
    lm.setStickyLocked e
    return .error e
  | .ok () =>
    let st3 ← lm.state.get
    -- Monotone advance with max, never assignment (a flush
    -- copy-write may already have carried writtenLsn further).
    lm.state.set { st3 with writtenLsn := max st3.writtenLsn claimEnd }
    lm.condvar.notifyAll
    return ← appendLoop lm record

def append (lm : LogManager) (record : ByteArray) :
    IO (Result Lsn) := do
  lm.appendMutex.lock
  let r ← appendLoop lm record
  lm.appendMutex.unlock
  return r

-- ------------------------------------------------------------------
-- flushUpTo
-- ------------------------------------------------------------------

/-- Waits while an in-flight out-of-buffer write's range
intersects (flushedLsn, goal) and writtenLsn < goal.
Precondition: append mutex held; postcondition: held. -/
private partial def waitForInFlight (lm : LogManager) (goal : UInt64) :
    IO (Option ErrorState) := do
  let st ← lm.state.get
  if st.writtenLsn < goal && st.writeInFlight &&
      st.inFlightBegin < goal && st.inFlightEnd > st.flushedLsn then
    lm.condvar.wait lm.appendMutex
    let st2 ← lm.state.get
    match st2.sticky with
    | some e => return some e
    | none => return ← waitForInFlight lm goal
  return none

/-- The flush body. Precondition: flush mutex AND append mutex
held on entry; postcondition: append mutex held on exit (writes
and the sync unlock and relock around them, with no return in
between). -/
private def flushInner (lm : LogManager) (target : Lsn) :
    IO (Result Unit) := do
  let st ← lm.state.get
  match st.sticky with
  | some e => return .error e
  | none => pure ()
  if st.flushedLsn >= target then return .ok ()
  let goal := min target st.nextLsn
  if goal <= st.flushedLsn then return .ok ()
  match ← lm.waitForInFlight goal with
  | some e => return .error e
  | none => pure ()
  let st ← lm.state.get
  if st.writtenLsn >= goal then
    -- Everything up to the goal is already in the file; the sync
    -- still runs (written is not durable until synced).
    lm.appendMutex.unlock
    let synced ← lm.disk.walFlush
    lm.appendMutex.lock
    match synced with
    | .error e =>
      lm.setStickyLocked e
      return .error e
    | .ok () =>
      let st2 ← lm.state.get
      lm.state.set { st2 with
        flushedLsn := max st2.flushedLsn (min goal st2.writtenLsn) }
      lm.dropFlushedPrefixLocked
      return .ok ()
  -- Copy out [bufferBaseLsn, goal) under the mutex, then write
  -- and sync without it.
  let copyBase := st.bufferBaseLsn
  let copyLen := (goal - copyBase).toNat
  let bytes := st.buffer.extract 0 copyLen
  lm.appendMutex.unlock
  let written ← lm.disk.walWriteAt copyBase bytes
  let synced ← match written with
    | .ok () => lm.disk.walFlush
    | .error _ => pure (.ok ())
  lm.appendMutex.lock
  match written, synced with
  | .error e, _ =>
    lm.setStickyLocked e
    return .error e
  | _, .error e =>
    lm.setStickyLocked e
    return .error e
  | .ok (), .ok () =>
    let st2 ← lm.state.get
    let newWritten := max st2.writtenLsn (copyBase + copyLen.toUInt64)
    lm.state.set { st2 with
      writtenLsn := newWritten
      flushedLsn := max st2.flushedLsn (min goal newWritten) }
    lm.dropFlushedPrefixLocked
    return .ok ()

def flushUpTo (lm : LogManager) (target : Lsn) :
    IO (Result Unit) := do
  -- The flush mutex is held for the whole call, including waits
  -- and the sync; appends never take it.
  lm.flushMutex.lock
  lm.appendMutex.lock
  let r ← flushInner lm target
  lm.appendMutex.unlock
  lm.flushMutex.unlock
  return r

end LogManager

end JomoDB

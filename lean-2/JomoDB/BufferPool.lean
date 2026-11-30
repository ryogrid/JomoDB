/-
Buffer pool — port of `src/buffer_pool.hpp` / `src/buffer_pool.cpp`
(04-buffer-pool.md): the only path between the B-link tree and the
DB file. Frames are split in two per section 2 — bookkeeping
(`FrameMeta`) under the pool mutex, page images behind one shared
mutex latch per frame — because the latch must be acquirable after
the pool mutex is released.

The algorithm reproduces `buffer_pool.cpp` step for step, including
the Phase 4 audit fixes: F1 (the new page is claimed in the page
table at victim-reservation time, before the victim write-back, so
a concurrent miss for the same page waits instead of loading a
duplicate copy) and F3 (a write-back clears the dirty flag under the
pool mutex while still holding the frame's read latch).

Lean notes: there is no RAII, so `PageGuard.release` is explicit and
idempotent (a released guard is inert, like a moved-from C++ guard).
Latch acquisition cannot throw here the way `std::shared_lock` can,
so the C++ try/catch pin-leak guards around `guard.acquire()` have
no counterpart; the pin protocol itself is unchanged.
-/
import Std.Sync
import Std.Data.HashMap
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.DiskManager

namespace JomoDB

/-- Latch mode for a fetch (C++ `LatchMode`). -/
inductive LatchMode where
  | read
  | write
  deriving DecidableEq, Repr, Inhabited

/-- Bookkeeping for one frame; only ever touched under the pool
mutex (04 section 2). -/
structure FrameMeta where
  pageId : Option PageId := none
  pinCount : Nat := 0
  dirty : Bool := false
  refBit : Bool := false
  loading : Bool := false
  evicting : Bool := false
  deriving Inhabited

/-- One frame: a stable latch plus the page image behind it. The
image is accessed only under the latch, as in the C++; the
reference keeps the pair at a stable identity for the pool's life
(the role of the C++ `unique_ptr<Frame>`). -/
structure BufferFrame where
  latch : Std.BaseSharedMutex
  image : IO.Ref ByteArray

-- Frame lookup note: indices come from the page table or from
-- Clock, so they are always in range. Frames cannot have an
-- `Inhabited` default — a latch and a reference can only be created
-- in `IO` — so indexing goes through `BufferPool.frameAt` (in the
-- BufferPool namespace below) instead of the `[]!` notation.

/-- The pool-mutex state: per-frame metas, the page table and the
Clock hand (04 section 2). -/
structure PoolState where
  metas : Array FrameMeta
  pageTable : Std.HashMap PageId Nat
  clockHand : Nat := 0
  deriving Inhabited

/-- The buffer pool (C++ `BufferPool`). -/
structure BufferPool where
  disk : DiskManager
  walFlushHook : Lsn → IO (Result Unit)
  frames : Array BufferFrame
  mutex : Std.BaseMutex
  condvar : Std.Condvar
  state : IO.Ref PoolState

namespace BufferPool

/-- Creates a pool with `frameCount` empty frames over `disk`.
`walFlushHook` is the WAL-rule hook of 04 section 5. -/
def new (disk : DiskManager) (frameCount : Nat)
    (walFlushHook : Lsn → IO (Result Unit)) : IO BufferPool := do
  let mut frames : Array BufferFrame := #[]
  for _ in [0:frameCount] do
    frames := frames.push
      { latch := ← Std.BaseSharedMutex.new, image := ← IO.mkRef zeroPage }
  return {
    disk, walFlushHook, frames
    mutex := ← Std.BaseMutex.new
    condvar := ← Std.Condvar.new
    state := ← IO.mkRef
      { metas := Array.replicate frameCount {}, pageTable := ∅,
        clockHand := 0 }
  }

/-- Runs `k` under the pool mutex (the C++ `std::lock_guard` /
`std::unique_lock` scopes). Never held across disk I/O or latch
acquisition in the callers, exactly as in the C++. -/
def withLock (pool : BufferPool) (k : IO α) : IO α := do
  pool.mutex.lock
  try k finally pool.mutex.unlock

/-- The frame at `frame` (see the note on `BufferFrame`). -/
def frameAt (pool : BufferPool) (frame : Nat) : IO BufferFrame := do
  match pool.frames[frame]? with
  | some f => return f
  | none => throw (IO.userError "buffer pool frame index out of range")

private def getMeta (st : PoolState) (frame : Nat) : FrameMeta :=
  st.metas[frame]!

private def setMeta (st : PoolState) (frame : Nat) (m : FrameMeta) :
    PoolState :=
  { st with metas := st.metas.set! frame m }

/-- Clock sweep (04 section 4), pure on the pool state.
Precondition: pool mutex held. At most two revolutions: skip pinned
frames leaving `refBit` untouched; clear `refBit` for a second
chance; select the first unpinned frame with `refBit = false`. -/
def pickVictim (st : PoolState) : Option (Nat × PoolState) := Id.run do
  let fc := st.metas.size
  if fc == 0 then return none
  let mut s := st
  for _ in [0:2 * fc] do
    let idx := s.clockHand
    s := { s with clockHand := (idx + 1) % fc }
    let m := getMeta s idx
    if m.pinCount > 0 then
      continue  -- in use; ref_bit untouched
    if m.refBit then
      s := setMeta s idx { m with refBit := false }  -- second chance
      continue
    return some (idx, s)
  return none

/-- Unpin a frame, applying a requested dirty flag under the pool
mutex together with the unpin (04 section 3). -/
def unpin (pool : BufferPool) (frame : Nat) (markDirty : Bool) :
    IO Unit :=
  pool.withLock do
    let st ← pool.state.get
    let m := getMeta st frame
    -- The C++ asserts pin_count > 0; Nat subtraction saturates at 0.
    let m' := { m with dirty := m.dirty || markDirty,
                             pinCount := m.pinCount - 1 }
    pool.state.set (setMeta st frame m')

/-- Writes the frame's current page back: WAL hook, seal checksum,
positioned write, clear dirty. Precondition: the frame is pinned by
the caller and its FrameMeta still names the page. -/
def writeBackFrame (pool : BufferPool) (frame : Nat) :
    IO (Result Unit) := do
  let pageIdOpt ← pool.withLock do
    let st ← pool.state.get
    return (getMeta st frame).pageId
  match pageIdOpt with
  | none => return .ok ()
  | some pageId =>
    let fr ← pool.frameAt frame
    -- The frame is read-latched during the write (04 section 5):
    -- the copy, the WAL hook, the checksum seal and the disk write
    -- all happen under the read latch.
    fr.latch.read
    let result ← try
      let copy ← fr.image.get
      match ← pool.walFlushHook (TreePage.pageLsn copy) with
      | .error e => pure (.error e)
      | .ok () =>
        match ← pool.disk.writePage pageId (TreePage.sealChecksum copy) with
        | .error e => pure (.error e)
        | .ok () => do
          -- Finding F3: the dirty flag is cleared under the pool
          -- mutex while the read latch is still held, so a later
          -- writer's mark-dirty (applied at unpin, after it can
          -- acquire the write latch) always lands after the clear.
          pool.withLock do
            let st ← pool.state.get
            let m := getMeta st frame
            if m.pageId == some pageId then
              pool.state.set (setMeta st frame { m with dirty := false })
          pure (.ok ())
    finally
      fr.latch.unlockRead
    return result

/-- Writes back every dirty frame (Db::close path, 04 section 5).
Attempts all frames; returns the first error encountered. -/
def flushAll (pool : BufferPool) : IO (Result Unit) := do
  let mut firstError : Option ErrorState := none
  for frame in [0:pool.frames.size] do
    -- writeBackFrame requires the frame pinned by the caller, so
    -- pin it here. Frames being loaded or evicted are skipped:
    -- their write-back (if any) is owned by the fetch in progress.
    let pinned ← pool.withLock do
      let st ← pool.state.get
      let m := getMeta st frame
      if m.pageId.isSome && m.dirty && !m.loading &&
          !m.evicting then
        let m' := { m with pinCount := m.pinCount + 1 }
        pool.state.set (setMeta st frame m')
        return true
      return false
    if pinned then
      match ← writeBackFrame pool frame with
      | .error e =>
        if firstError.isNone then firstError := some e
      | .ok () => pure ()
      pool.withLock do
        let st ← pool.state.get
        let m := getMeta st frame
        let m' := { m with pinCount := m.pinCount - 1 }
        pool.state.set (setMeta st frame m')
  return match firstError with
    | some e => .error e
    | none => .ok ()

end BufferPool

-- ------------------------------------------------------------------
-- PageGuard
-- ------------------------------------------------------------------

/-- Mutable guard bookkeeping behind a reference: whether the guard
has been released, and whether dirty was requested. -/
structure PageGuardState where
  released : Bool := false
  dirtyRequested : Bool := false
  deriving Inhabited

/-- RAII-style handle for a latched, pinned page (04 section 3).
Lean has no destructor, so `release` is explicit; it unlatches,
then unpins, and is idempotent — a released guard is inert, like a
moved-from C++ guard. -/
structure PageGuard where
  pool : BufferPool
  frame : Nat
  pageId : PageId
  mode : LatchMode
  guardState : IO.Ref PageGuardState

namespace PageGuard

/-- The frame's current page image (accessed under the latch the
guard holds). -/
def bytes (g : PageGuard) : IO ByteArray := do
  let fr ← g.pool.frameAt g.frame
  let img ← fr.image.get
  return img

/-- Replaces the frame's page image (write guards; under the
latch). Page operations are pure functions on `ByteArray`, so
callers compute the new image from `bytes` and store it back with
this — the analogue of mutating the C++ guard's byte span in
place. -/
def setBytes (g : PageGuard) (img : ByteArray) : IO Unit := do
  (← g.pool.frameAt g.frame).image.set img

/-- Write guards only: asks for the frame's dirty flag to be set
under the pool mutex when the guard is released. -/
def markDirty (g : PageGuard) : IO Unit := do
  let s ← g.guardState.get
  if !s.released then
    g.guardState.set { s with dirtyRequested := true }

/-- Whether the guard still holds its latch and pin. -/
def active (g : PageGuard) : IO Bool := do
  return !(← g.guardState.get).released

/-- Unlatch, then unpin (04 section 3); the dirty flag is applied
under the pool mutex together with the unpin. Idempotent. -/
def release (g : PageGuard) : IO Unit := do
  let s ← g.guardState.get
  if s.released then return
  g.guardState.set { s with released := true }
  let fr ← g.pool.frameAt g.frame
  match g.mode with
  | .read => fr.latch.unlockRead
  | .write => fr.latch.unlockWrite
  g.pool.unpin g.frame s.dirtyRequested

end PageGuard

namespace BufferPool

private def acquireLatch (pool : BufferPool) (frame : Nat)
    (mode : LatchMode) : IO Unit := do
  let fr ← pool.frameAt frame
  match mode with
  | .read => fr.latch.read
  | .write => fr.latch.write

private def mkGuard (pool : BufferPool) (frame : Nat) (pageId : PageId)
    (mode : LatchMode) : IO PageGuard :=
  return { pool, frame, pageId, mode, guardState := ← IO.mkRef {} }

/-- The outcome of one lookup pass under the pool mutex. -/
private inductive Lookup where
  | hit (frame : Nat)
  | restart
  | miss (frame : Nat) (oldPage : Option PageId) (oldDirty : Bool)
  | full

/-- One lookup pass; the pool mutex must be held on entry and is
still held on return (a condvar wait releases and reacquires it, as
in the C++). On a hit whose frame is loading or evicting, waits for
the load/eviction to finish and reports `restart`, mirroring the
C++ `continue` that restarts the lookup from scratch — the frame
may have been remapped meanwhile. -/
private def lookupLocked (pool : BufferPool) (pageId : PageId) :
    IO Lookup := do
  let st ← pool.state.get
  match st.pageTable.get? pageId with
  | some frame =>
    let m := getMeta st frame
    if m.loading || m.evicting then
      -- Another fetch is loading this page (or evicting its frame's
      -- old page): wait, then start over.
      pool.condvar.waitUntil pool.mutex do
        let s ← pool.state.get
        let m := getMeta s frame
        return !(m.loading || m.evicting)
      return .restart
    let m' := { m with pinCount := m.pinCount + 1, refBit := true }
    pool.state.set (setMeta st frame m')
    return .hit frame
  | none =>
    match pickVictim st with
    | none => return .full
    | some (frame, st1) =>
      let m := getMeta st1 frame
      let oldPage := m.pageId
      let oldDirty := m.dirty
      -- Reserve the victim: evicting, pinned by us, and — finding
      -- F1 — claim the new page in the page table immediately,
      -- before the write-back. The victim's old page stays mapped
      -- while eviction is in progress, so a concurrent fetch of
      -- that page waits on the evicting flag instead of loading a
      -- second, stale copy; a fetch of the new page finds the claim
      -- and waits on the same flags.
      let m' := { m with evicting := true, pinCount := 1 }
      let st2 := setMeta st1 frame m'
      pool.state.set { st2 with pageTable := st2.pageTable.insert pageId frame }
      return .miss frame oldPage oldDirty

/-- The shared fetch/new_page path (`BufferPool::get_frame`). -/
partial def getFrame (pool : BufferPool) (pageId : PageId)
    (mode : LatchMode) (create : Bool) : IO (Result PageGuard) := do
  let lookup ← pool.withLock (lookupLocked pool pageId)
  match lookup with
  | .restart => getFrame pool pageId mode create
  | .full => return .error (ErrorState.of .BufferFull)
  | .hit frame =>
    -- Pin taken under the mutex; latch only after releasing it.
    let guard ← mkGuard pool frame pageId mode
    acquireLatch pool frame mode
    if create then
      -- Defensive: new_page on an already-cached page. Zero it
      -- under the write latch; the dirty flag goes through the
      -- guard, like any other write.
      guard.setBytes zeroPage
      guard.markDirty
    return .ok guard
  | .miss frame oldPage oldDirty =>
    -- Eviction (no pool mutex held): write back the victim's old
    -- page first if it was dirty.
    if oldPage.isSome && oldDirty then
      match ← writeBackFrame pool frame with
      | .error e =>
        -- Release the claim and the reservation, and wake waiters.
        pool.withLock do
          let st ← pool.state.get
          let m := getMeta st frame
          let m' := { m with evicting := false, pinCount := 0 }
          let st1 := setMeta st frame m'
          pool.state.set { st1 with pageTable := st1.pageTable.erase pageId }
          pool.condvar.notifyAll
        return .error e
      | .ok () => pure ()
    -- Remap under the mutex: erase the old page's mapping, name the
    -- new page, mark the frame loading.
    pool.withLock do
      let st ← pool.state.get
      let st1 := match oldPage with
        | some old => { st with pageTable := st.pageTable.erase old }
        | none => st
      let st2 := { st1 with pageTable := st1.pageTable.insert pageId frame }
      let m := getMeta st2 frame
      let m' := { m with pageId := some pageId, loading := true,
                               evicting := false, dirty := false,
                               refBit := false }
      pool.state.set (setMeta st2 frame m')
    -- Fill the frame (no pool mutex held).
    let mut loaded : Result Unit := .ok ()
    if create then
      (← pool.frameAt frame).image.set zeroPage
    else
      match ← pool.disk.readPage pageId with
      | .error e => loaded := .error e
      | .ok img =>
        (← pool.frameAt frame).image.set img
        if !TreePage.verifyChecksum img then
          loaded := .error (ErrorState.of .Corrupt)
    -- Finish under the mutex; notify waiters either way.
    pool.withLock do
      let st ← pool.state.get
      let m := getMeta st frame
      match loaded with
      | .ok () =>
        let m' := { m with loading := false, refBit := true,
                                 dirty := m.dirty || create }
        pool.state.set (setMeta st frame m')
      | .error _ =>
        let st1 := { st with pageTable := st.pageTable.erase pageId }
        let m' := { m with loading := false, pageId := none,
                                 pinCount := 0 }
        pool.state.set (setMeta st1 frame m')
      pool.condvar.notifyAll
    match loaded with
    | .error e => return .error e
    | .ok () =>
      let guard ← mkGuard pool frame pageId mode
      acquireLatch pool frame mode
      return .ok guard

/-- The single entry point used by the tree (04 section 3). -/
def fetch (pool : BufferPool) (pageId : PageId) (mode : LatchMode) :
    IO (Result PageGuard) :=
  getFrame pool pageId mode false

/-- Like `fetch`, but skips the disk read: the frame is zero-filled
and marked dirty; the caller is about to overwrite the page. Write
latch only — any other mode returns `Error.InvalidArgument`. -/
def newPage (pool : BufferPool) (pageId : PageId) (mode : LatchMode) :
    IO (Result PageGuard) := do
  if mode != .write then
    return .error (ErrorState.of .InvalidArgument)
  getFrame pool pageId mode true

end BufferPool

end JomoDB

/-
DbInner — port of `src/db_inner.hpp` / `src/db_inner.cpp` (the
state parts): the shared internal state behind the `Db` handle
(decision D12). Holds the disk manager, the log manager, the
buffer pool and the lock manager; the page allocator lives here
(02 section 6), the root latch guards the in-memory root PageId
(01 section 4), and a registry tracks live transactions so close
can force-roll-back the ones still active and shutdown can abort
and account for every one of them (06 section 1).

The create / open paths of db_inner.cpp live in `JomoDB.Open`,
and the close / shutdown protocols (which need the abort
procedure) live in `JomoDB.Tx`, because Lean imports are acyclic.
See PORTING.md.
-/
import Std.Sync
import Std.Data.HashMap
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.DiskManager
import JomoDB.BufferPool
import JomoDB.Tree
import JomoDB.LogRecord
import JomoDB.LogManager
import JomoDB.LockManager
import JomoDB.TxState

namespace JomoDB

/-- The shared internal state behind the `Db` handle (C++
`DbInner`). The C++ atomics become `IO.Ref Bool`s (every access
here is a plain load/store, as in the C++); `nextTxId` keeps a
real mutex because allocation is a fetch-add. `closeAttempted`
and `shutdownDone` are only ever touched under `closeMutex`, as
in the C++. -/
structure DbInner where
  disk : DiskManager
  log : LogManager
  pool : BufferPool
  locks : LockManager
  path : String
  metaRef : IO.Ref MetaPage
  rootId : IO.Ref PageId
  rootLatch : Std.BaseSharedMutex
  allocatorMutex : Std.BaseMutex
  closeMutex : Std.BaseMutex
  closed : IO.Ref Bool
  closing : IO.Ref Bool
  closeAttempted : IO.Ref Bool
  shutdownDone : IO.Ref Bool
  nextTxId : Std.Mutex UInt64
  registry : IO.Ref (Array (TxId × IO.Ref TxState))
  registryMutex : Std.BaseMutex

/-- The database handle: a small copyable handle over shared
internal state (decision D12), as in the C++. -/
structure Db where
  inner : DbInner

namespace DbInner

/-- `logStart` is the log manager's starting offset (0 for a new
database, recovery's valid_log_end when reopening) and
`txIdSeed` the first transaction ID to hand out (past every ID
the WAL already mentions, so IDs never repeat while their
records are in the never-truncated log). -/
def new (disk : DiskManager) (frameCount : Nat) (metaPg : MetaPage)
    (path : String) (logStart : Lsn) (txIdSeed : UInt64) :
    IO DbInner := do
  let log ← LogManager.new disk logStart
  -- The WAL rule (04 section 5): before a dirty page is written
  -- back, the WAL is flushed up to the page's LSN.
  let pool ← BufferPool.new disk frameCount (fun lsn => log.flushUpTo lsn)
  return {
    disk, log, pool
    locks := ← LockManager.new
    path
    metaRef := ← IO.mkRef metaPg
    rootId := ← IO.mkRef metaPg.rootPageId
    rootLatch := ← Std.BaseSharedMutex.new
    allocatorMutex := ← Std.BaseMutex.new
    closeMutex := ← Std.BaseMutex.new
    closed := ← IO.mkRef false
    closing := ← IO.mkRef false
    closeAttempted := ← IO.mkRef false
    shutdownDone := ← IO.mkRef false
    nextTxId := ← Std.Mutex.new txIdSeed
    registry := ← IO.mkRef #[]
    registryMutex := ← Std.BaseMutex.new
  }

/-- Runs `k` under a base mutex, unlocking exactly once (the C++
`std::lock_guard` scopes). Locked bodies are separate actions so
their `return`s never cross the lock boundary. -/
private def withBaseLock (m : Std.BaseMutex) (k : IO α) : IO α := do
  m.lock
  let r ← try k finally m.unlock
  return r

/-- Precondition: allocator mutex held (or the object is still
being constructed). Keeps the persisted counter fresh from the
live one, so a reopen resumes past every ID handed out so far
(the WAL scan at open is the other, dominant term of the seed).
The write is `DiskManager.writePage` — the direct positioned
write, not through the buffer pool — as in the C++. -/
def writeMetaLocked (inner : DbInner) : IO (Result Unit) := do
  let nt ← inner.nextTxId.atomically get
  let m ← inner.metaRef.get
  let m' := { m with nextTxId := nt }
  inner.metaRef.set m'
  inner.disk.writePage metaPageId (encodeMetaPage m')

/-- Page allocator (02 section 6): hands out `meta.pageCount` as
the new PageId, increments it and rewrites the meta page. On a
meta-write error the increment is rolled back — the allocation
did not happen. -/
def allocatePage (inner : DbInner) : IO (Result PageId) := do
  if ← inner.closed.get then
    return .error (ErrorState.of .DbClosed)
  withBaseLock inner.allocatorMutex do
    -- Re-check under the mutex: close may have run between the
    -- fast-path check above and taking the allocator lock, and
    -- allocating into a closing database must not slip through.
    if ← inner.closed.get then
      return .error (ErrorState.of .DbClosed)
    let m ← inner.metaRef.get
    let id := m.pageCount
    inner.metaRef.set { m with pageCount := id + 1 }
    match ← inner.writeMetaLocked with
    | .error e =>
      let m2 ← inner.metaRef.get
      inner.metaRef.set { m2 with pageCount := m2.pageCount - 1 }
      return .error e
    | .ok () => return .ok id

/-- The in-memory root copy is authoritative while the DB is open;
copied out under the root latch's shared lock (01 section 4). -/
def rootPageId (inner : DbInner) : IO PageId := do
  inner.rootLatch.read
  let r ← try inner.rootId.get finally inner.rootLatch.unlockRead
  return r

/-- Root installation (03 section 5): under the root latch's
exclusive lock, if the current root is still `expected`, swap it
to `newRoot` and rewrite the meta page; ok(true) if the swap
happened, ok(false) if the root had already changed. Lock order
is root latch → allocator mutex; no path takes them in the
reverse order. -/
def swapRootPageId (inner : DbInner) (expected newRoot : PageId) :
    IO (Result Bool) := do
  inner.rootLatch.write
  let r ← try
    (do
      if (← inner.rootId.get) != expected then
        return .ok false
      let swapped : Result Unit ← withBaseLock inner.allocatorMutex do
        let m ← inner.metaRef.get
        inner.metaRef.set { m with rootPageId := newRoot }
        match ← inner.writeMetaLocked with
        | .error e =>
          let m2 ← inner.metaRef.get
          inner.metaRef.set { m2 with rootPageId := expected }
          return .error e
        | .ok () => return .ok ()
      match swapped with
      | .error e => return .error e
      | .ok () =>
        inner.rootId.set newRoot
        return .ok true)
    finally inner.rootLatch.unlockWrite
  return r

def pageCount (inner : DbInner) : IO UInt64 :=
  withBaseLock inner.allocatorMutex do
    return (← inner.metaRef.get).pageCount

/-- Transaction IDs come from this counter (06 section 1): a
fetch-add inside the mutex, the analogue of the C++ atomic. -/
def allocateTxId (inner : DbInner) : IO TxId :=
  inner.nextTxId.atomically do
    let v ← get
    set (v + 1)
    return v

def isClosed (inner : DbInner) : IO Bool := inner.closed.get

def isClosing (inner : DbInner) : IO Bool := inner.closing.get

/-- Live-transaction registry (06 section 1). Registration
re-checks the closing / closed state under the registry mutex:
shutdown stores `closing` before it snapshots the registry under
this same mutex, so a registration either lands in that snapshot
(and is aborted with the rest) or observes the closing state and
fails — a begin that loses that race fails with DbClosed. -/
def tryRegisterTx (inner : DbInner) (sref : IO.Ref TxState) :
    IO Bool := do
  let id := (← sref.get).id
  withBaseLock inner.registryMutex do
    if (← inner.closing.get) || (← inner.closed.get) then
      return false
    inner.registry.modify (·.push (id, sref))
    return true

def unregisterTx (inner : DbInner) (txId : TxId) : IO Unit :=
  withBaseLock inner.registryMutex do
    inner.registry.modify (·.filter (fun p => p.1 != txId))

def activeTxCount (inner : DbInner) : IO Nat :=
  withBaseLock inner.registryMutex do
    let entries ← inner.registry.get
    let mut count := 0
    for (_, sref) in entries do
      if (← sref.get).phase == .Active then
        count := count + 1
    return count

/-- The registry snapshot close / shutdown abort from (taken
under the registry mutex, aborted outside it, as in the C++). -/
def registrySnapshot (inner : DbInner) :
    IO (Array (TxId × IO.Ref TxState)) :=
  withBaseLock inner.registryMutex do
    return ← inner.registry.get

/-- The `Tree.Env` the tree layer runs over (PORTING.md P2). -/
def treeEnv (inner : DbInner) : Tree.Env :=
  { pool := inner.pool
    rootPageId := inner.rootPageId
    allocatePage := inner.allocatePage
    swapRoot := inner.swapRootPageId
    isClosed := inner.isClosed }

end DbInner

end JomoDB

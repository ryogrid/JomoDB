# 04. Buffer Pool

## 1. Role and configuration

The buffer pool caches DB file pages in memory. It is the only path
between the B-link tree and the DB file: the tree never calls the disk
manager directly.

- Number of frames: fixed at `OpenDB` time. The public API is
  `OpenDB(filepath)` with no size parameter (R18), so the frame count is
  the compiled-in default `DEFAULT_FRAME_COUNT = 1024` (4 MiB of page
  data). Making it configurable is decision D4 in `10-open-decisions.md`.
- Frame size is exactly `PAGE_SIZE` (4096) bytes of page data, plus
  bookkeeping stored outside the page bytes.

## 2. Frame and page table

Each frame holds:

| Field | Meaning |
|---|---|
| `pageID` | which page is cached; invalid when the frame is empty |
| `data` | the 4 KiB page bytes |
| `pinCount` | number of current users; a pinned page cannot be evicted |
| `dirty` | page bytes differ from the DB file |
| `refBit` | Clock reference bit: set on every fetch |
| `latch` | per-frame read/write latch protecting `data` |

The page table is a hash map `PageID -> frame index`, guarded together
with the Clock hand by the buffer pool mutex (`poolMutex`). `poolMutex`
is held only for in-memory bookkeeping (lookup, pin/unpin, hand movement,
ref-bit updates) — never across disk I/O and never while acquiring a page
latch (the latch is acquired after `poolMutex` is released; the pin taken
under `poolMutex` guarantees the frame cannot be evicted or reused in
between).

## 3. Fetch protocol

`fetch(pageID, latchMode) -> frame` is the single entry point used by the
tree:

1. Under `poolMutex`: look up `pageID`.
   - Hit: increment `pinCount`, set `refBit`, record the frame index,
     release `poolMutex`, acquire the frame latch in `latchMode`, return.
   - Miss: choose a victim frame (section 4). If none is available (all
     frames pinned), release `poolMutex` and return `BufferFull`. Mark
     the victim frame as reserved for `pageID` (insert into the page
     table with a loading flag, `pinCount = 1`), release `poolMutex`.
2. Loading path (no `poolMutex` held): if the victim is dirty, write it
   back first (section 5). Then read the requested page from the DB file
   into the frame. Verify the page checksum; a mismatch is `Corrupt`.
   Clear the loading flag under `poolMutex`.
3. Acquire the frame latch in `latchMode` and return the frame.

Concurrent fetches of the same missing page: the loading flag makes the
second fetcher wait on a per-frame condition (or spin-retry on the page
table) until the load completes, then proceed as a hit. The design uses a
condition variable associated with the pool for this; waiters re-check
the page table after being signalled. (This wait is on an in-memory
condition, bounded by one page read, and is not a lock-manager wait — it
does not interact with SS2PL-NoWait.)

`newPage(pageID, latchMode)`: like fetch, but skips the disk read — the
caller (a split) is about to overwrite the whole page. The frame is
zero-filled, marked dirty, page LSN set by the caller.

`unfetch(frame, isDirty)`: if `isDirty`, set the frame's dirty flag;
decrement `pinCount`; release the frame latch. The order is: caller sets
dirty while still latched, then unfetch releases the latch and unpins.
A page is never both unpinned and exclusively owned: eviction requires
`pinCount = 0`, and latching requires a pin first, so an evictor can
never take a page out from under a latched user.

## 4. Victim selection — Clock algorithm

When a frame is needed (R6):

```
loop:
  frame = frames[clockHand]; clockHand = (clockHand + 1) mod frameCount
  if frame.pinCount > 0: continue            # in use; refBit untouched
  if frame.refBit == 1: frame.refBit = 0; continue   # second chance
  select frame as victim; break
```

- The sweep runs under `poolMutex`. If a full revolution finds every
  frame pinned, fetch returns `BufferFull` (the tree operation fails; the
  transaction layer turns this into a transaction abort, see
  `06-transactions-and-locking.md` section 5). If a full revolution finds
  frames only with `refBit = 1`, the bits have all been cleared by the
  sweep itself, so the next revolution is guaranteed to find a victim
  unless everything is pinned.
- Empty frames (never used) have `pinCount = 0` and `refBit = 0` and are
  naturally selected first as the hand reaches them.
- The reference bit is set on every fetch hit and on load completion. It
  is not set by write-back.

## 5. Write-back and the WAL rule

A dirty victim is written back before reuse; dirty pages are also written
back opportunistically at `Db.Close` (all dirty frames flushed, then the
WAL flushed — after a clean close, recovery at the next open is a no-op
verification pass). There is no background flush thread and no checkpoint
(R9).

Write-back of a page with page LSN `L` must obey the WAL rule:

1. `logManager.flushUpTo(L)` — ensure the WAL file contains and has
   fsynced all records up to LSN `L`.
2. Write the 4 KiB page to the DB file at `pageID * 4096`.
3. Clear the frame's dirty flag (under `poolMutex`, after re-acquiring
   it).

The page checksum is computed over the final bytes (with the page LSN
already stamped by the modifying operation) at write time, in a private
copy step: the frame is read-latched during the write so a concurrent
modifier cannot tear the bytes being written. In practice the evictor
holds a pin and takes the write latch for the duration of the copy/write,
which briefly blocks modifiers of that page; this is a latch wait, not a
lock wait, and is bounded by one page write.

fsync of the DB file: individual page writes are not fsynced. Durability
of committed transactions comes from the WAL (commit fsyncs the WAL,
`05-wal-and-recovery.md`); DB file pages reach stable storage eventually,
and any page lost by an OS crash is reconstructed by WAL redo at the next
open, because the WAL record for every change on that page was fsynced
before the change could be acknowledged and the WAL rule guarantees the
log was flushed before the page was ever written. A final `fsync` of the
DB file is issued at `Db.Close`. (If the OS loses a *torn* page — a
partially written 4 KiB block — the checksum detects it but the logical
WAL cannot rebuild the page's exact prior content; see the limitation in
`05-wal-and-recovery.md` section 7.)

## 6. What the buffer pool does not do

- It does not know about keys, transactions, or locks.
- It does not decide durability policy: commit flushing is the log
  manager's job, triggered by the transaction layer.
- It does not grow or shrink: the frame count is fixed for the life of
  the `Db` object.

# 04. Buffer Pool

## 1. Role and configuration

The buffer pool caches DB file pages in memory. It is the only path
between the B-link tree and the DB file: the tree never calls the disk
manager directly.

- Number of frames: fixed at `Db::open` time. The public API is
  `Db::open(filepath)` with no size parameter (R18), so the frame count
  is the compiled-in default `DEFAULT_FRAME_COUNT = 1024` (4 MiB of page
  data). Making it configurable is decision D4 in
  `10-open-decisions.md`.
- Frame size is exactly `PAGE_SIZE` (4096) bytes of page data, plus
  bookkeeping stored outside the page bytes.

## 2. Frame and page table

The pool's frames are split in two, because in safe Rust the two
halves have different synchronization (ownership design:
`01-architecture.md` section 7):

```rust
// Bookkeeping: one entry per frame, inside the pool mutex state.
struct FrameMeta {
    page_id: Option<PageId>,   // which page is cached; None when the frame is empty
    pin_count: u32,            // number of current users; a pinned page cannot be evicted
    dirty: bool,               // page bytes differ from the DB file
    ref_bit: bool,             // Clock reference bit: set on every fetch
    loading: bool,             // a disk load into this frame is in progress
    evicting: bool,            // this frame's old page is being written back for reuse
}

// Page images: outside the mutex, one latch per frame, indexed by frame id.
images: Vec<RwLock<Box<[u8; PAGE_SIZE]>>>,
```

The page latch is a plain `std::sync::RwLock` over the page image — the
standard library provides exactly the read/write latch the design
needs, so there is no custom latch implementation. (In a design
against a standard library without an RW lock this frame would need a
hand-built latch over atomics; that machinery does not exist here.)

The page table is a hash map `PageId -> frame index`, guarded together
with the Clock hand and the `FrameMeta` vector by the buffer pool
mutex (`pool_mutex: Mutex<...>`).
`pool_mutex` is held only for in-memory bookkeeping (lookup, pin/unpin,
hand movement, ref-bit updates) — never across disk I/O and never while
acquiring a page latch (the latch is acquired after `pool_mutex` is
released; the pin taken under `pool_mutex` guarantees the frame cannot
be evicted or reused in between).

## 3. Fetch protocol and the page guard

`fetch(page_id, latch_mode) -> Result<PageGuard<'_>, Error>` is the
single entry point used by the tree. The returned guard is the RAII
handle for the latched page:

```rust
pub struct PageGuard<'pool> { /* pool ref, frame index, RwLock guard */ }

impl PageGuard<'_> {
    fn mark_dirty(&mut self);          // write guards only
    // Deref to [u8; PAGE_SIZE] (DerefMut for write guards):
    // the tree reads/writes page bytes through the guard.
}
impl Drop for PageGuard<'_> { /* unlatch, then unpin */ }
```

There is no separate unfetch call: dropping the guard releases the
latch and then decrements the pin count, on every exit path including
error returns via `?`. A caller that modified the page calls
`mark_dirty()` before dropping the guard; the dirty flag itself is set
under `pool_mutex` at drop time if it was requested.

Fetch steps:

1. Under `pool_mutex`: look up `page_id`.
   - Hit: increment `pin_count`, set `ref_bit`, record the frame index,
     release `pool_mutex`, acquire the frame latch in `latch_mode`,
     return the guard.
   - Miss: choose a victim frame (section 4). If none is available (all
     frames pinned), release `pool_mutex` and return
     `Err(Error::BufferFull)`. Mark the victim `evicting = true` and
     reserve it with `pin_count = 1`, then release `pool_mutex`. The
     victim's old page **stays mapped** in the page table while
     eviction is in progress: a concurrent fetch of that old page sees
     the `evicting` flag and waits (below), instead of missing and
     loading a second, stale copy of the page from disk.
2. Eviction/loading path (no `pool_mutex` held): if the victim is
   dirty, write back its old page first (section 5) — the old mapping
   is still in place and marked `evicting`, so no other frame can load
   the same page meanwhile. Then, under `pool_mutex`, remove the old
   page's mapping, map `page_id` to this frame with `loading = true`,
   and clear `evicting`. Read the requested page from the DB file into
   the frame. Verify the page checksum; a mismatch is
   `Error::Corrupt`. Clear `loading` under `pool_mutex` and notify the
   load condition variable.
3. Acquire the frame latch in `latch_mode` and return the guard.

Concurrent fetches of the same page: the `loading` and `evicting`
flags make the second fetcher wait on the pool's `std::sync::Condvar`
(paired with `pool_mutex`) until the load or eviction completes, then
proceed as a hit. (This wait is on an in-memory condition, bounded by
one page read or write, and is not a lock-manager wait — it does not
interact with SS2PL-NoWait.)

`new_page(page_id, latch_mode)`: like fetch, but skips the disk read —
the caller (a split) is about to overwrite the whole page. The frame is
zero-filled, marked dirty, page LSN set by the caller.

A page is never both unpinned and exclusively owned: eviction requires
`pin_count = 0`, and latching requires a pin first, so an evictor can
never take a page out from under a latched user.

## 4. Victim selection — Clock algorithm

When a frame is needed (R6):

```
loop:
  frame = frames[clock_hand]; clock_hand = (clock_hand + 1) mod frame_count
  if frame.pin_count > 0: continue            # in use; ref_bit untouched
  if frame.ref_bit == 1: frame.ref_bit = 0; continue   # second chance
  select frame as victim; break
```

- The sweep runs under `pool_mutex`. If a full revolution finds every
  frame pinned, fetch returns `Error::BufferFull` (the tree operation
  fails; the transaction layer turns this into a transaction abort, see
  `06-transactions-and-locking.md` section 5). If a full revolution
  finds frames only with `ref_bit = 1`, the bits have all been cleared
  by the sweep itself, so the next revolution is guaranteed to find a
  victim unless everything is pinned.
- Empty frames (never used) have `pin_count = 0` and `ref_bit = 0` and
  are naturally selected first as the hand reaches them.
- The reference bit is set on every fetch hit and on load completion.
  It is not set by write-back.

## 5. Write-back and the WAL rule

A dirty victim is written back before reuse; dirty pages are also
written back opportunistically at `Db::close` (all dirty frames
flushed, then the WAL flushed — after a clean close, recovery at the
next open is a no-op verification pass). There is no background flush
thread and no checkpoint (R9).

Write-back of a page with page LSN `L` must obey the WAL rule:

1. `log_manager.flush_up_to(L)` — ensure the WAL file contains and has
   synced (`File::sync_all`) all records up to LSN `L`.
2. Write the 4 KiB page to the DB file at `page_id * 4096`.
3. Clear the frame's dirty flag (under `pool_mutex`, after
   re-acquiring it).

The page checksum is computed over the final bytes (with the page LSN
already stamped by the modifying operation) at write time, in a private
copy step: the evictor holds a pin and takes the frame's read latch
for the duration of the copy/write, so a concurrent modifier cannot
tear the bytes being written while other readers still proceed. This
is a latch wait, not a lock wait, and is bounded by one page write.

Sync of the DB file: individual page writes are not synced. Durability
of committed transactions comes from the WAL (commit syncs the WAL,
`05-wal-and-recovery.md`); DB file pages reach stable storage
eventually, and any page lost by an OS crash is reconstructed by WAL
redo at the next open, because the WAL record for every change on that
page was synced before the change could be acknowledged and the WAL
rule guarantees the log was flushed before the page was ever written.
A final `File::sync_all` of the DB file is issued at `Db::close`. (If
the OS loses a *torn* page — a partially written 4 KiB block — the
checksum detects it but the logical WAL cannot rebuild the page's exact
prior content; see the limitation in `05-wal-and-recovery.md`
section 7.)

## 6. What the buffer pool does not do

- It does not know about keys, transactions, or locks.
- It does not decide durability policy: commit flushing is the log
  manager's job, triggered by the transaction layer.
- It does not grow or shrink: the frame count is fixed for the life of
  the `Db` object.

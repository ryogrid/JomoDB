# 04. Buffer Pool

## 1. Role and configuration

The buffer pool caches DB file pages in memory. It is the only path
between the B-link tree and the DB file: the tree never calls the disk
manager directly.

- Number of frames: fixed when the database is opened, from
  `Options::frame_count`. `Db::open(filepath)` uses the default
  `kDefaultFrameCount = 1024` (4 MiB of page data);
  `Db::open_with_options(filepath, options)` supplies another count
  (decision D4).
- Frame size is exactly `PAGE_SIZE` (4096) bytes of page data, plus
  bookkeeping stored outside the page bytes.

## 2. Frame and page table

The pool's frames are split in two, because the two halves have
different synchronization (ownership design: `01-architecture.md`
section 7): the bookkeeping is only ever touched under the pool mutex,
while the latches must be acquirable *after* that mutex is released.

```cpp
// Bookkeeping: one entry per frame, inside the pool mutex state.
struct FrameMeta {
    std::optional<PageId> page_id;  // which page is cached; nullopt when empty
    std::uint32_t pin_count = 0;    // number of current users; a pinned page cannot be evicted
    bool dirty = false;             // page bytes differ from the DB file
    bool ref_bit = false;           // Clock reference bit: set on every fetch
    bool loading = false;           // a disk load into this frame is in progress
    bool evicting = false;          // this frame's old page is being written back for reuse
};

// Frames: heap-allocated, owned by the pool, indexed by frame id.
struct Frame {
    std::shared_mutex latch;                        // the page latch
    std::array<std::byte, PAGE_SIZE> image;         // the 4 KiB page bytes
};
std::vector<std::unique_ptr<Frame>> frames;  // one per frame id
std::vector<FrameMeta> meta;                 // parallel to frames, under pool_mutex
```

Frames are heap-allocated behind `std::unique_ptr` because
`std::shared_mutex` is neither copyable nor movable: a
`std::vector<Frame>` could not grow without moving its elements. The
`unique_ptr` layer keeps every `Frame` — and therefore every latch and
page image — at a stable address for the life of the pool.

The page latch is a plain `std::shared_mutex` over the page image —
the standard library provides exactly the read/write latch the design
needs, so there is no custom latch implementation. (In a design
against a standard library without a shared mutex this frame would
need a hand-built latch over atomics; that machinery does not exist
here.)

The page table is a hash map (`std::unordered_map<PageId,
std::size_t>`) from PageID to frame index, guarded together with the
Clock hand and the `FrameMeta` vector by the buffer pool mutex
(`pool_mutex`, a `std::mutex`).
`pool_mutex` is held only for in-memory bookkeeping (lookup, pin/unpin,
hand movement, ref-bit updates) — never across disk I/O and never while
acquiring a page latch (the latch is acquired after `pool_mutex` is
released; the pin taken under `pool_mutex` guarantees the frame cannot
be evicted or reused in between). Every operation performed under
`pool_mutex` is an O(1) metadata update — a hash lookup or a handful of
field writes; the single exception is the Clock sweep of section 4,
which is in-memory only and bounded by the frame count. Keeping this
mutex O(1), I/O-free, and latch-free is a throughput requirement
(decision D15): it is the one lock every fetch takes, so its critical
sections stay minimal by design.

## 3. Fetch protocol and the page guard

`std::expected<PageGuard, ErrorState> fetch(PageId page_id, LatchMode latch_mode)` is
the single entry point used by the tree. The returned guard is the
RAII handle for the latched page:

```cpp
class PageGuard {
  public:
    PageGuard(PageGuard&&) noexcept;             // move-only
    PageGuard(const PageGuard&) = delete;
    ~PageGuard();                                 // unlatch, then unpin

    void mark_dirty();                            // write guards only
    // Page byte access through the guard:
    std::span<std::byte, PAGE_SIZE> bytes();              // write guard
    std::span<const std::byte, PAGE_SIZE> bytes() const;  // read guard
  private:
    BufferPool* pool_;          // non-owning
    std::size_t frame_;
    // Exactly one of these holds the frame's latch:
    std::shared_lock<std::shared_mutex> read_lock_;
    std::unique_lock<std::shared_mutex> write_lock_;
};
```

There is no separate unfetch call: destroying the guard releases the
latch and then decrements the pin count, on every exit path including
early error returns. A caller that modified the page calls
`mark_dirty()` before destroying the guard; the dirty flag itself is
set under `pool_mutex` at destruction time if it was requested.

Fetch steps:

1. Under `pool_mutex`: look up `page_id`.
   - Hit: increment `pin_count`, set `ref_bit`, record the frame index,
     release `pool_mutex`, acquire the frame latch in `latch_mode`,
     return the guard.
   - Miss: choose a victim frame (section 4). If none is available (all
     frames pinned), release `pool_mutex` and return an error result
     (`Error::BufferFull`). Mark the victim `evicting = true` and
     reserve it with `pin_count = 1`, then release `pool_mutex`. The
     victim's old page **stays mapped** in the page table while
     eviction is in progress, and the reserved frame is also claimed
     for `page_id` in the page table: a concurrent fetch of either
     page sees the `evicting` flag and waits (below), instead of
     missing and loading a second copy of either page from disk.
2. Eviction/loading path (no `pool_mutex` held): if the victim is
   dirty, write back its old page first (section 5) — the old mapping
   is still in place and marked `evicting`, so no other frame can load
   the same page meanwhile. Then, under `pool_mutex`, remove the old
   page's mapping, set the frame's page to `page_id` with
   `loading = true`, and clear `evicting`. Read the requested page
   from the DB file into the frame. Verify the page checksum; a
   mismatch is `Error::Corrupt`. Clear `loading` under `pool_mutex`
   and notify the load condition variable.
3. Acquire the frame latch in `latch_mode` and return the guard.

Concurrent fetches of the same page: the `loading` and `evicting`
flags make the second fetcher wait on the pool's
`std::condition_variable` (paired with `pool_mutex`) until the load or
eviction completes, then proceed as a hit. (This wait is on an in-memory condition, bounded by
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

A dirty victim is written back before reuse. Termination also
writes back every dirty frame and syncs the DB file: `Db::shutdown`
then appends its Checkpoint record and flushes the WAL before
closing the files, while the internal close protocol instead
flushes the WAL through `next_lsn` before closing them. There is
no background flush thread and no periodic checkpoint (R9).

Write-back of a page with page LSN `L` must obey the WAL rule:

1. `log_manager.flush_up_to(L)` — ensure the WAL file contains and has
   synced (`::fsync`) all records up to LSN `L`.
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
Both termination protocols sync the DB file after writing back
dirty pages — `Db::shutdown` before it appends the Checkpoint
record, and the internal close before it flushes the WAL. (If
the OS loses a *torn* page — a partially written 4 KiB block — the
checksum detects it; the page's exact prior content is not
reconstructible, but the database is: `Db::open` rebuilds the
whole DB file by replaying the WAL, per `05-wal-and-recovery.md`
section 7.)

## 6. What the buffer pool does not do

- It does not know about keys, transactions, or locks.
- It does not decide durability policy: commit flushing is the log
  manager's job, triggered by the transaction layer.
- It does not grow or shrink: the frame count is fixed for the life of
  the `Db` object.

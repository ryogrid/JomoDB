# 01. Architecture

## 1. Component map

JomoDB is a CMake project (CMake >= 3.20; the language is C++23 —
see the toolchain policy in section 6). The
library is one target (`jomodb`: public headers under `include/jomodb/`,
sources under `src/`), the REPL client is an executable target of the
same project (`jomodb-cli`, see `08-client-repl.md`), and tests are
separate executables under `tests/`, run via CTest. All library and
client code lives in namespace `jomodb`. Dependencies point downward
only; no component reaches around a layer.

```
                +-------------------------------------------+
   public API   | Db            Tx                          |  07-public-api.md
                +-------------------+-----------------------+
                                    |
                +-------------------v-----------------------+
   transactions | Transaction manager                       |  06-transactions-and-locking.md
                |  - Tx state, write set, lock list         |
                | Lock manager (SS2PL-NoWait, key locks)    |
                +-------------------+-----------------------+
                                    |
                +-------------------v-----------------------+
   container    | B-link tree                               |  03-b-link-tree.md
                |  - search / insert / delete / scan        |
                |  - page-level operations on latched pages |
                +--------+------------------+---------------+
                         |                  |
                +--------v---------+  +-----v---------------+
   storage      | Buffer pool      |  | Log manager         |  04 / 05
                |  - frames, Clock |  |  - append, flush    |
                |  - pin / latch   |  |  - WAL rule         |
                +--------+---------+  +-----+---------------+
                         |                  |
                +--------v------------------v---------------+
   files        | Disk manager                              |  02-files-and-pages.md
                |  - DB file: positioned read/write of      |
                |    whole pages                            |
                |  - WAL file: append writes, sync          |
                +-------------------------------------------+
```

- **Disk manager**: owns the two files through a small RAII file class
  (section 7) wrapping POSIX file descriptors. Reads and writes whole
  4 KiB pages at `PageID * 4096` offsets in the DB file using positioned
  I/O (`::pread` / `::pwrite`); appends record bytes to the WAL file
  (`::pwrite` at the tracked end offset — appends are serialized by the
  log manager, so this is exactly append semantics) and syncs
  on request (the durability barrier: `::fsync` on Linux,
  `fcntl(F_FULLFSYNC)` on macOS — decision D16). ISO C++ offers no
  fsync and no portable way to obtain a file descriptor from
  `std::fstream` / `std::FILE`, so this
  one component uses the platform C interface — not a third-party
  library; see decision D2 in `10-open-decisions.md`. Contains no
  caching and no policy.
- **Log manager**: serializes WAL appends from concurrent transactions,
  assigns LSNs (byte offsets), buffers appended bytes, and flushes the WAL
  on commit and whenever the buffer pool needs to write back a dirty page
  (the WAL rule). See `05-wal-and-recovery.md`.
- **Buffer pool**: a fixed number of frames, a page table (PageID -> frame
  index), per-frame pin counts, dirty flags, reference bits for the Clock
  algorithm, and one `std::shared_mutex` per frame guarding that frame's
  page bytes. See `04-buffer-pool.md`.
- **B-link tree**: all tree logic. Operates only on pages obtained from the
  buffer pool, under the latch protocol of `03-b-link-tree.md`. Knows
  nothing about transactions except the LSN it must stamp on modified pages
  and the callbacks it uses to log changes before making them.
- **Lock manager**: a striped hash table from key to lock state (holders
  and modes) — one lock per key (entry), with the table split into
  independently locked stripes so disjoint keys do not contend on
  lock-manager internals. Grants shared/exclusive key locks under
  SS2PL-NoWait. See `06-transactions-and-locking.md`.
- **Transaction manager**: owns `Tx` objects: their state
  (active / committed / aborted), their write sets (for undo), their lock
  lists (for release), and their prev-LSN chains (for WAL linkage).
- **Db / Tx (public API)**: thin facade over the above; `Db` is safe to
  call from multiple threads, `Tx` is not (a documented contract,
  section 7 and `07-public-api.md` section 4). See `07-public-api.md`
  and the ownership/RAII design in section 7.

## 2. Where each kind of state lives

| State | Owner | Notes |
|---|---|---|
| DB file contents | disk manager | pages written only via buffer pool write-back |
| WAL file contents | log manager | append-only, never truncated (R8) |
| Cached pages, pins, dirty flags | buffer pool | page bytes behind one `std::shared_mutex` per frame; bookkeeping under the pool mutex |
| Root page ID, page count, format version | meta page (page 0) | cached in `DbInner` after open; root ID updates are serialized by the tree latch (section 4) |
| Next PageID to allocate | `DbInner` (guarded by a mutex) | allocation extends the DB file; the meta page is rewritten on allocation |
| Lock table | lock manager | striped; each stripe guarded by its own mutex (`06-transactions-and-locking.md` section 2.2) |
| Tx state, write set, held locks | the `Tx` object | a `Tx` is used by one thread at a time (documented contract, `07-public-api.md` section 4); `Tx` is move-only, so a transaction handle cannot be copied |
| Next transaction ID | `DbInner` (`std::atomic<std::uint64_t>`) | monotonically increasing |

## 3. Concurrency model at a glance

Three independent synchronization mechanisms, in three different scopes.
Keeping them separate is the central design rule of JomoDB.

1. **Page latches** (per frame, `std::shared_mutex`, held for
   microseconds): protect page bytes while the tree reads or modifies
   them. Acquired and released inside a single tree operation, following
   the B-link protocol (at most two pages latched at once; see
   `03-b-link-tree.md` section 6). Latches are held through RAII guard
   objects: destroying the guard releases the latch, including on error
   paths.
2. **Key locks** (per key, shared/exclusive, held to end of transaction):
   provide SS2PL isolation. Managed by the lock manager; acquisition is
   no-wait, so a lock request never blocks and therefore locks can never
   deadlock. See `06-transactions-and-locking.md`.
3. **Internal mutexes** (`std::mutex`, held for single
   data-structure updates): guard the page table / Clock hand, the lock
   table's stripes, the log append buffer, the page allocator, and (as a
   `std::shared_mutex`) the root pointer. These are held only for the
   duration of one in-memory structure update, never across I/O — with
   one deliberate exception: the log manager's flush mutex, whose whole
   purpose is to serialize flushers across their write+sync. The log
   manager is the sharpest case and is split accordingly: its append
   mutex covers only offset reservation and the copy into the append
   buffer and is never held across I/O, and appends never take the
   flush mutex, so a sync can never block an append; a flush's
   write+sync runs outside the append mutex, serialized among flushers
   by the flush mutex behind a durable watermark (see
   `05-wal-and-recovery.md` section 4). The buffer pool's page-loading
   wait uses a `std::condition_variable` paired with the pool mutex.

**Throughput stance (decision D15).** The three mechanisms are kept
off each other's paths so that concurrent transactions on disjoint
keys scale with the number of cores: locks are per entry and the lock
table is striped (`06-transactions-and-locking.md` section 2.2);
latches are per page, and descent couples them briefly in tree order
(`03-b-link-tree.md` sections 3 and 6); the pool mutex covers O(1)
metadata only (`04-buffer-pool.md` section 2); WAL appends reserve
and copy in under a brief mutex and syncs are batched at commit
(`05-wal-and-recovery.md` section 4); the page allocator's mutex is
taken only by splits and growth, off the hot path
(`02-files-and-pages.md` section 6). Phase 4 of the implementation
plan measures this with a scaling benchmark rather than asserting it
(`09-implementation-plan.md`).

Global lock-ordering rule: a thread may acquire resources in the order
*internal mutex -> key lock -> page latch* is **not** the rule; the actual
rule is that no thread ever holds an internal mutex while acquiring a key
lock or a page latch, and no thread holds a page latch while acquiring a
key lock. Key locks are acquired before the tree operation that needs them
begins (the tree operation then only takes latches). This makes the wait
graph acyclic by construction: key locks never wait (no-wait), latches are
only ever held in the B-link order (parent before child, left before
right), and internal mutexes are leaf resources held briefly.

**Exceptions and lock guards.** `std` mutexes have no poisoning state
(they cannot be left "poisoned" by a failure in the way some other
standard libraries' mutexes can). All internal locks are held through
RAII guards (`std::lock_guard`, `std::unique_lock`,
`std::shared_lock`), so a lock is released even if an exception — in
practice `std::bad_alloc` from an allocation — unwinds through a
critical section. The accompanying policy: internal critical sections
perform only non-allocating in-memory updates wherever the design
allows (buffers are grown outside the lock), so an unwinding exception
cannot leave a structure half-updated. Expected failures are never
thrown at all: they are reported as `std::expected` error returns (section 5).

**No library-spawned threads.** The library never creates threads: host
applications call `Db`/`Tx` methods from their own threads (R17). There
is no background flush thread, no flusher, no timer. (The Phase 4 stress
harness can simply use `std::thread` — see
`09-implementation-plan.md`.)

**Phase 4 concurrency audit (implementation review).** Each shared
structure was re-read against this section's rule — no internal mutex
held across I/O or across latch/lock acquisition — with these
verdicts. The pool mutex guards metadata only; the frame latch is
acquired after the mutex is released, and the load wait is a
condition variable on the pool mutex. Lock stripes are taken one at
a time, briefly, with no I/O inside. The log append mutex covers
reservation and copy-in only; the flush mutex is the sanctioned
exception above. The transaction registry mutex uses a snapshot
pattern (the forced-rollback pass copies the registry under the
mutex and aborts transactions after releasing it). One documented
exception beyond the flush mutex: the meta-page write in
`02-files-and-pages.md` section 6 is performed under the allocator
mutex (and, for a root swap, the root latch), exactly as that
section prescribes — a single positioned 4 KiB write with no
further acquisition inside, off the hot path, in the consistent
order root latch -> allocator mutex.

Five defects were found and fixed during the audit, and a sixth
(F6) during the pre-commit review that followed; each is covered
by the Phase 4 concurrency suite (`tests/concurrency_test.cpp`)
unless noted:

- **F1, duplicate page load (buffer pool).** The miss path inserted
  the new page into the page table only after the victim's
  write-back, so two concurrent misses for the same page each
  loaded a copy; the later remap orphaned the first frame while
  its guard was still handed out, and writes through that guard
  were silently lost. The page is now claimed in the page table at
  victim-reservation time, so a concurrent fetch finds the claim
  and waits on the frame's evicting/loading flags. (Exposed by the
  fetch-storm scenario; also covered by pool-level tests in
  `tests/buffer_pool_test.cpp`: a claim-window test that blocks
  the victim write-back through the WAL hook while a second fetch
  of the same page races it, and a concurrent per-page counter
  test whose exact totals a duplicate load would lose.)
- **F2, rollback defeated by a full pool (transactions).**
  `abort_transaction` treated `Error::BufferFull` from a rollback
  tree operation as final, leaving the aborted transaction's
  writes visible in-process — no recovery pass ever cleans those
  up, because recovery runs only at open. BufferFull is transient
  (other transactions release their pins as they finish), so the
  undo now retries it; other errors keep the best-effort semantics
  of `06-transactions-and-locking.md` section 4.
- **F3, dirty flag cleared after unlatching (buffer pool).**
  Write-back cleared the frame's dirty flag after releasing the
  frame's read latch; a modification landing in that window was
  marked clean without reaching the disk. The flag is now cleared
  under the pool mutex while the read latch is still held, so a
  later writer's mark-dirty always lands after the clear. (No
  cycle: no path holds the pool mutex while acquiring a latch.)
- **F4, scan locked after copying (transactions).**
  `Tx::scan_range` materialised the whole range and took the
  shared key locks afterwards; under concurrency it could return
  values that were never lock-protected. The tree now offers a
  visiting scan, and the transaction takes each key's shared lock
  at copy-out time, while the leaf is still read-latched — the
  lock-under-latch case `06-transactions-and-locking.md` section 5
  allows because no-wait requests are decided on the spot.
- **F5, WAL end offset race (disk manager).** The legacy
  `wal_end_` counter was read-modify-written without
  synchronisation while the log manager deliberately issues
  positioned WAL writes concurrently. It is now an atomic, and
  `wal_write_at` — the path the log manager uses — advances it
  with a compare-exchange max loop. The legacy `wal_append` still
  updates it with a plain load/store, but it has no callers in
  the library (only a disk-manager unit test exercises it), so
  that update is unreachable from production paths.

A sixth defect was found after the audit, by the concurrency
suite's log-manager monitor, and fixed in the same round:

- **F6, written watermark regression (log manager).** The
  monitor sampling `flushed <= written <= next` caught
  `flushed > written` in roughly one loaded run in forty; a
  consistent snapshot taken at the violation showed the identical
  triple, so the state was real, not a sampling artefact. Root
  cause: a spill claim's completion assigned
  `written_lsn_ = claim_end` unconditionally. A flush copy-write
  is outside the claim discipline and duplicates the claim's
  bytes from the buffer, so it can advance `written_lsn_` past
  an in-flight claim's end — and `flushed_lsn_` with it, since
  the flush wait predicate deliberately does not wait for an
  in-flight range that is already flushed. When the claim then
  completed, its assignment moved `written_lsn_` backwards,
  below `flushed_lsn_`. The bytes themselves were durable (the
  flush had synced them); the bookkeeping was wrong.
  `written_lsn_` is now advanced with a max at every assignment
  site, making all three watermarks monotone by construction.
  Covered by `tests/log_test.cpp`'s
  `watermark_claim_flush_overlap` regression test and by the
  `log_concurrency` scenario, whose monitor now checks both
  separate reads and consistent snapshots via the log manager's
  `watermarks()` accessor.

ThreadSanitizer over the concurrency suite reports no data races.
It does report lock-order-inversion warnings among the eight frame
latches; these are an artefact of frame reuse — TSan orders
*latches*, but the design orders *pages* (parent before child,
left before right, both pages unlatched before a separator is
posted by re-descent), and eight frames serve hundreds of pages,
so the frame-level acquisition graph cycles even though the
page-level order is acyclic. The warnings are recorded here rather
than suppressed.

## 4. The root pointer and the tree latch

Following the reference implementation, a single tree-level read/write
latch guards the root page ID: `DbInner` holds a `PageId` together with
a `mutable std::shared_mutex` (the root latch):

- Every tree operation reads the current root page ID under a shared
  lock (held only long enough to copy the ID), then proceeds from that
  page.
- A root split (the only operation that changes the root page ID) takes
  the exclusive lock, re-checks that the root has not changed since the
  operation started, and only then installs the new root. This mirrors
  the reference implementation's `t.mutex` and its root-identity
  re-check in `Insert`.

The root page ID is also stored in the meta page so it survives restart;
the in-memory copy in `DbInner` is authoritative while the DB is open.

## 5. Error handling model

The library reports all failures through one error taxonomy: every
public function returns `std::expected<T, ErrorState>` (decision
D11), carrying either a value or an `ErrorState` — the `Error` code
from the enum defined in `07-public-api.md` section 3, paired with
the preserved OS error — so expected failures stay out of the
exception channel. Internally, components return the same type and
propagate errors explicitly; OS errors reported by the
disk manager (`errno`) are converted into `Error::Io`, with the
`std::error_code` preserved inside the `ErrorState` for diagnostics, so no
second error type crosses a component boundary either. Nothing is
thrown across the public API for an expected failure condition; the
only exception that can escape a public function is
`std::bad_alloc` (allocation failure is not representable in the error
taxonomy — see D11).

Two error classes matter for control flow and are treated specially
throughout the design:

- **TxAborted**: a no-wait lock conflict. By the time the caller sees
  this error, the transaction has already been rolled back (R16). The
  `Tx` object is dead; further calls on it return `TxNotActive`.
- **Io / Corrupt**: storage-level failures. A transaction that hits an
  I/O error mid-operation is aborted and rolled back on a best-effort
  basis; a `Corrupt` result at open time means the DB file was
  unusable in a way the torn-page rebuild does not cover (see
  `05-wal-and-recovery.md` section 7 for the rebuild and its
  bounds).

## 6. C++ standard library mapping

Almost everything the design needs is in the standard library; the one
exception is file I/O with sync, which ISO C++ does not provide and
which therefore goes through the platform C interface (decision D2).
No facility has to be verified by a spike before the architecture can
stand on it — Phase 0 of the implementation plan is a smoke check, not a
gate.

| Design primitive | Facility |
|---|---|
| Positioned read/write of whole pages | POSIX `::pread` / `::pwrite` on a file descriptor (disk manager; D2) |
| fsync / fdatasync | POSIX `::fsync` / `::fdatasync` on Linux; on macOS `fcntl(F_FULLFSYNC)` for both (with `::fsync` as the fallback for filesystems without support), because Darwin has no `::fdatasync` and its `::fsync` does not flush the drive cache (decision D16). The library's flush paths use the full-sync entry point; see `05-wal-and-recovery.md` |
| Mutex / read-write latch / condition variable | `std::mutex`, `std::shared_mutex`, `std::condition_variable` |
| Atomics | `std::atomic` (`std::atomic<std::uint64_t>`, `std::atomic<bool>`) |
| Spawnable OS threads with shared memory | `std::thread` — used by tests and host applications only; the library spawns none |
| Error returns | `std::expected<T, ErrorState>` (the payload pairs the taxonomy code with the preserved OS error; D11) |
| Hash map, dynamic arrays, byte buffers | `std::unordered_map`, `std::vector`, `std::array<std::byte, PAGE_SIZE>`, `std::span` |
| CRC32 | std has no CRC; implemented by hand in the library (table-driven Castagnoli CRC-32C, table generated by a `constexpr` function, ~40 lines; test vector in `09-implementation-plan.md`) |

No third-party libraries are used anywhere, in the library or the
client (R2). No mmap (R4): the disk manager uses explicit positioned
reads and writes only. Toolchain policy: C++23 with GCC >= 13 or
Clang >= 17, built by CMake >= 3.20; no compiler extensions are used.
Dialect naming, stated plainly: the project is C++23, selected in
CMake as `CMAKE_CXX_STANDARD 23` (which passes `-std=c++23` to
GCC 13) with `CMAKE_CXX_EXTENSIONS OFF`.

## 7. Ownership and RAII design

C++ has no borrow checker, so ownership is expressed with RAII and the
standard smart pointers, and the rules below are the design; they exist
so that every heap object has exactly one owner, no structure is
self-referential, and no page is ever touched after its latch is
released.

- **Everything is RAII.** There are no owning raw pointers and no naked
  `new`/`delete` outside RAII wrappers (smart pointers, containers, the
  disk manager's file class, guard objects). This is the C++ analogue
  of the unsafe-code ban a design in a memory-safe language would
  state: resource release is tied to scope, deterministically,
  including on error returns and stack unwinding. Raw pointers and
  references appear only as non-owning, scope-bound observers (for
  example the buffer-pool pointer inside a page guard).
- **Pages are referenced by value, never by reference.** Cross-component
  references are `PageId` (`std::uint64_t`) and `TxId`
  (`std::uint64_t`) values, exactly as stored on disk. No component
  stores a pointer or reference to another component's page; to touch a
  page you fetch it from the buffer pool by ID. This mirrors the
  on-disk design and avoids self-referential structures entirely.
- **The buffer pool owns the frames.** Frames are heap-allocated and
  owned as `std::vector<std::unique_ptr<Frame>>` inside the buffer pool
  in `DbInner`. Heap allocation is necessary, not incidental:
  `std::shared_mutex` is neither copyable nor movable, so frames cannot
  live directly in a `std::vector` that might reallocate; the
  `unique_ptr` layer keeps every `Frame` at a stable address. Each
  `Frame` holds its latch (`std::shared_mutex`) and its page image
  (`std::array<std::byte, PAGE_SIZE>`), so page bytes have exactly one
  owner and one latch. Frame bookkeeping (pin count, dirty flag, …)
  lives separately, in the pool-mutex state (see
  `04-buffer-pool.md` section 2).
- **Latch guards are RAII.** `fetch` returns a `PageGuard` object that
  holds the frame's latch (a `std::shared_lock` or
  `std::unique_lock` on the frame's `std::shared_mutex`) plus the pin;
  its destructor unlatches and unpins, in that order, on every path
  including early error returns. There is no manual unlatch call to
  forget (see `04-buffer-pool.md` section 3).
- **The file class is RAII.** The disk manager's small `File` class
  owns one POSIX file descriptor: it opens in its factory/constructor,
  closes in its destructor, is move-only, and offers positioned
  read/write and sync as methods returning `std::expected`. No descriptor is
  ever owned by a raw `int` outside this class.
- **The `Db` handle is a shared handle to internal state.**
  `class Db { std::shared_ptr<DbInner> inner_; … }`, where `DbInner`
  holds the disk manager, buffer pool, log manager, lock manager,
  allocator, root latch, and the closed flag. `Db` is a copyable
  handle: copies share the same `DbInner`. All `Db` member functions
  are `const` and may be called concurrently from multiple threads,
  because every field of `DbInner` is internally synchronized — this
  thread-safety is a documented contract (C++ has no equivalent of
  auto-derived thread-safety traits to enforce it mechanically).
  The internal `shared_ptr` means `Tx` objects can also hold a handle
  (next point) without depending on the lifetime of the `Db` object
  they were begun from. See decision D12 in `10-open-decisions.md` for
  the alternatives considered.
- **A `Tx` owns its state and a handle to the database.**
  `class Tx { std::shared_ptr<DbInner> db_; TxState state_;
  WriteSet write_set_; std::vector<Key> locks_; … }`. `Tx` is
  **move-only**: its copy constructor and copy assignment are deleted,
  so a transaction handle cannot be accidentally duplicated. A `Tx` is
  **not thread-safe**: it may be moved to another thread, but it must
  be used by one thread at a time — its member functions are non-const
  and mutate the object, and no internal mutex is provided. Unlike in
  a language with compile-time thread-safety traits, this is a
  documented contract: the compiler enforces move-only copying, but it
  cannot stop a caller from sharing a `Tx&` between threads; doing so
  is a contract violation on the caller's side (a caller who genuinely
  wants to share one transaction between threads wraps it in a
  `std::mutex` itself). A `Tx` that is destroyed while still active is
  rolled back by its destructor `~Tx()` — destruction is deterministic
  in C++ (scope exit, including during stack unwinding), so this is a
  guarantee, not a best effort (see
  `06-transactions-and-locking.md` section 1).
- **Scan cursors own copies, never page references.** `scan_range`
  materializes owned `Entry { std::string key;
  std::vector<std::byte> value; }` values. Internally, an in-progress
  scan holds only its position as owned key copies (the last returned
  key as a `std::string`, the current leaf's `PageId`) between latch
  acquisitions — never a guard and never a pointer into a page — so no
  latch is held while the caller (or the scan loop between leaves)
  does other work. This matches the cursor discipline of
  `03-b-link-tree.md` section 8.
- **`Db::shutdown` is the only public termination; the destructor
  is the safety net.** `shutdown()` performs the strict graceful
  protocol and is idempotent on success (`07-public-api.md`
  section 1; decision D17): it enters the closing state before
  aborting, verifies that no transaction remains active before
  flushing, certifies the flushed recovery point with a Checkpoint
  record in the WAL (`05-wal-and-recovery.md` section 2), and then
  closes the files. If a `Db` handle is destroyed without
  `shutdown`, the `DbInner` destructor (run when the last
  `shared_ptr` goes away) makes a best-effort attempt at the
  internal close protocol — force-roll-back, flush, sync, file
  release — and discards errors: durability guarantees are only
  promised through `shutdown` and through commit-time WAL syncs,
  never through destruction.

# 01. Architecture

## 1. Component map

JomoDB is a single Cargo package. The library crate (`src/lib.rs`, crate
name `jomodb`) contains the components below; the REPL client is a binary
target of the same package (`src/bin/jomodb-cli.rs`, see
`08-client-repl.md`), and integration tests live under `tests/`.
Dependencies point downward only; no component reaches around a layer.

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
                |  - WAL file: append writes, sync_all      |
                +-------------------------------------------+
```

- **Disk manager**: owns the two `std::fs::File` handles. Reads and writes
  whole 4 KiB pages at `PageID * 4096` offsets in the DB file using
  positioned I/O (`std::os::unix::fs::FileExt::read_exact_at` /
  `write_all_at` — safe std APIs, so positioned I/O needs no unsafe code
  and no FFI); appends record bytes to the WAL file and syncs
  (`File::sync_all`) on request. Contains no caching and no policy.
- **Log manager**: serializes WAL appends from concurrent transactions,
  assigns LSNs (byte offsets), buffers appended bytes, and flushes the WAL
  on commit and whenever the buffer pool needs to write back a dirty page
  (the WAL rule). See `05-wal-and-recovery.md`.
- **Buffer pool**: a fixed number of frames, a page table (PageID -> frame
  index), per-frame pin counts, dirty flags, reference bits for the Clock
  algorithm, and one `std::sync::RwLock` per frame guarding that frame's
  page bytes. See `04-buffer-pool.md`.
- **B-link tree**: all tree logic. Operates only on pages obtained from the
  buffer pool, under the latch protocol of `03-b-link-tree.md`. Knows
  nothing about transactions except the LSN it must stamp on modified pages
  and the callbacks it uses to log changes before making them.
- **Lock manager**: a hash table from key to lock state (holders and modes).
  Grants shared/exclusive key locks under SS2PL-NoWait. See
  `06-transactions-and-locking.md`.
- **Transaction manager**: owns `Tx` objects: their state
  (active / committed / aborted), their write sets (for undo), their lock
  lists (for release), and their prev-LSN chains (for WAL linkage).
- **Db / Tx (public API)**: thin, thread-safe facade over the above. See
  `07-public-api.md` and the ownership design in section 7.

## 2. Where each kind of state lives

| State | Owner | Notes |
|---|---|---|
| DB file contents | disk manager | pages written only via buffer pool write-back |
| WAL file contents | log manager | append-only, never truncated (R8) |
| Cached pages, pins, dirty flags | buffer pool | page bytes behind one `RwLock` per frame; bookkeeping under the pool mutex |
| Root page ID, page count, format version | meta page (page 0) | cached in `DbInner` after open; root ID updates are serialized by the tree latch (section 4) |
| Next PageID to allocate | `DbInner` (guarded by a mutex) | allocation extends the DB file; the meta page is rewritten on allocation |
| Lock table | lock manager | guarded by the lock manager mutex |
| Tx state, write set, held locks | the `Tx` object | a `Tx` is used by one thread at a time: its methods take `&mut self`, so the borrow checker enforces this at compile time (see `07-public-api.md`) |
| Next transaction ID | `DbInner` (`AtomicU64`) | monotonically increasing |

## 3. Concurrency model at a glance

Three independent synchronization mechanisms, in three different scopes.
Keeping them separate is the central design rule of JomoDB.

1. **Page latches** (per frame, `std::sync::RwLock`, held for
   microseconds): protect page bytes while the tree reads or modifies
   them. Acquired and released inside a single tree operation, following
   the B-link protocol (at most two pages latched at once; see
   `03-b-link-tree.md` section 6). Guards are RAII values: dropping the
   guard releases the latch, including on error paths.
2. **Key locks** (per key, shared/exclusive, held to end of transaction):
   provide SS2PL isolation. Managed by the lock manager; acquisition is
   no-wait, so a lock request never blocks and therefore locks can never
   deadlock. See `06-transactions-and-locking.md`.
3. **Internal mutexes** (`std::sync::Mutex`, held for single
   data-structure updates): guard the page table / Clock hand, the lock
   table, the log append buffer, the page allocator, and (as an
   `RwLock`) the root pointer. These are held only for the duration of
   one in-memory structure update, never across I/O — with one documented
   exception: the log manager holds its mutex across the WAL write+sync
   of a flush, because appends must not interleave (see
   `05-wal-and-recovery.md` section 4). The buffer pool's page-loading
   wait uses a `std::sync::Condvar` paired with the pool mutex.

Global lock-ordering rule: a thread may acquire resources in the order
*internal mutex -> key lock -> page latch* is **not** the rule; the actual
rule is that no thread ever holds an internal mutex while acquiring a key
lock or a page latch, and no thread holds a page latch while acquiring a
key lock. Key locks are acquired before the tree operation that needs them
begins (the tree operation then only takes latches). This makes the wait
graph acyclic by construction: key locks never wait (no-wait), latches are
only ever held in the B-link order (parent before child, left before
right), and internal mutexes are leaf resources held briefly.

**Mutex poisoning.** std mutexes and rwlocks become *poisoned* when a
thread panics while holding them. JomoDB's policy: internal locks are
held only across infallible in-memory updates (the log flush is the one
exception, and an I/O failure there is returned as an error, not a
panic), so poisoning can only result from a bug (an unexpected panic).
Code therefore unwraps lock results: a poisoned internal lock is a fatal
internal error and the process should not continue on possibly torn
in-memory state. This is stated here so the `unwrap()`s in the storage
layer are a deliberate policy, not carelessness.

**No library-spawned threads.** The library never creates threads: host
applications call `Db`/`Tx` methods from their own threads (R17). There
is no background flush thread, no flusher, no timer. (The Phase 4 stress
harness can simply use `std::thread` — see
`09-implementation-plan.md`.)

## 4. The root pointer and the tree latch

Following the reference implementation, a single tree-level read/write
latch (`root_latch: RwLock<PageId>` in `DbInner`) guards the root page ID:

- Every tree operation reads the current root page ID under a read guard
  (held only long enough to copy the ID), then proceeds from that page.
- A root split (the only operation that changes the root page ID) takes
  the write guard, re-checks that the root has not changed since the
  operation started, and only then installs the new root. This mirrors
  the reference implementation's `t.mutex` and its root-identity
  re-check in `Insert`.

The root page ID is also stored in the meta page so it survives restart;
the in-memory copy in `DbInner` is authoritative while the DB is open.

## 5. Error handling model

The library reports all failures through one public error type:
every public function returns `Result<T, Error>`, where `Error` is the
enum defined in `07-public-api.md` section 3. Internally, components
return the same `Result` and propagate with `?`; `std::io::Error` is
converted into `Error::Io` (via `From`), so no second error type crosses
a component boundary either. Nothing panics across the public API for an
expected failure condition.

Two error classes matter for control flow and are treated specially
throughout the design:

- **TxAborted**: a no-wait lock conflict. By the time the caller sees
  this error, the transaction has already been rolled back (R16). The
  `Tx` object is dead; further calls on it return `TxNotActive`.
- **Io / Corrupt**: storage-level failures. A transaction that hits an
  I/O error mid-operation is aborted and rolled back on a best-effort
  basis; a `Corrupt` result at open time means recovery found the DB
  file unusable (see `05-wal-and-recovery.md` section 7 for the
  torn-page limitation).

## 6. Rust standard library mapping

Everything the design needs is in std; this is the point on which the
Rust design is simpler than a design against a younger standard library.
No facility has to be verified by a spike before the architecture can
stand on it — Phase 0 of the implementation plan is a smoke check, not a
gate.

| Design primitive | std facility |
|---|---|
| Positioned read/write of whole pages | `std::os::unix::fs::FileExt::read_exact_at` / `write_all_at` on `std::fs::File` |
| fsync / fdatasync | `File::sync_all` / `File::sync_data` (the design uses `sync_all`; see `05-wal-and-recovery.md`) |
| Mutex / read-write latch / condition variable | `std::sync::{Mutex, RwLock, Condvar}` |
| Atomics | `std::sync::atomic` (`AtomicU64`, `AtomicBool`) |
| Spawnable OS threads with shared memory | `std::thread` — used by tests and host applications only; the library spawns none |
| Hash map, dynamic arrays, byte buffers | `HashMap`, `Vec`, `Box<[u8; PAGE_SIZE]>` |
| CRC32 | std has no CRC; implemented by hand in the library (table-driven Castagnoli CRC-32C, ~40 lines; test vector in `09-implementation-plan.md`) |

No external crates are used anywhere in the library (R2), and the
library is `#![forbid(unsafe_code)]`: every facility above is a safe
API. No mmap (R4): the disk manager uses explicit positioned reads and
writes only. Toolchain policy: recent stable Rust, edition 2021; no
nightly features.

## 7. Ownership and lifetime design

Rust's ownership rules shape how the components hold each other. The
rules below are the design; they exist so that no structure is
self-referential and no page is ever referenced after its latch is
released.

- **Pages are referenced by value, never by reference.** Cross-component
  references are `PageId` (u64) and `TxId` (u64) values, exactly as
  stored on disk. No component stores a reference to another component's
  page; to touch a page you fetch it from the buffer pool by ID. This
  mirrors the on-disk design and avoids self-referential structures
  entirely.
- **The buffer pool owns the frames.** Frames live in a
  `Vec<Frame>` owned by the buffer pool inside `DbInner`. Each frame
  owns its page image as a `Box<[u8; PAGE_SIZE]>` behind the frame's
  `RwLock`, so page bytes have exactly one owner and one latch.
- **Latch guards are RAII.** `fetch` returns a guard object that owns
  the `RwLock` guard plus the pin; dropping it unlatches and unpins, in
  that order, on every path including early `?` returns. There is no
  manual unlatch call to forget (see `04-buffer-pool.md` section 3).
- **The `Db` handle is a shared handle to internal state.**
  `pub struct Db { inner: Arc<DbInner> }`, where `DbInner` holds the
  disk manager, buffer pool, log manager, lock manager, allocator, root
  latch, and the closed flag. All `Db` methods take `&self`; `Db` is
  `Send + Sync` because every field of `DbInner` is internally
  synchronized. Callers share a `Db` across threads either by reference
  (scoped threads) or by wrapping it in their own `Arc<Db>` — the
  internal `Arc` means `Tx` objects can also hold a handle (next point)
  without borrowing the `Db`. See decision D12 in
  `10-open-decisions.md` for the alternatives considered.
- **A `Tx` owns its state and a handle to the database.**
  `struct Tx { db: Arc<DbInner>, state: TxState, write_set: Vec<...>,
  locks: Vec<...>, _not_sync: PhantomData<*mut ()> }`. `Tx` is `Send`
  (it can move to another thread) but not `Sync`: its methods take
  `&mut self`, so concurrent use of one `Tx` from two threads is a
  compile error rather than a runtime hazard, and no per-`Tx` mutex
  is needed. The `PhantomData<*mut ()>` marker is what makes the
  `!Sync` bound real: `Sync` is an auto trait derived from the
  fields, and the plain fields above would make `Tx` automatically
  `Sync` — the `&mut self` methods alone do not change that. A `Tx` that is
  dropped while still active is rolled back by its `Drop`
  implementation (see `06-transactions-and-locking.md` section 1).
- **Scan cursors own copies, never page references.** `ScanRange`
  materializes owned `Entry { key: String, value: Vec<u8> }` values.
  Internally, an in-progress scan holds only its position as owned key
  copies (the last returned key, the current leaf's `PageId`) between
  latch acquisitions — never a guard and never a reference into a page —
  so no latch is held while the caller (or the scan loop between
  leaves) does other work. This matches the cursor discipline of
  `03-b-link-tree.md` section 8.
- **`Db::close` is explicit; `Drop` is the safety net.** `close(&self)`
  performs the full flush-and-close protocol and is idempotent
  (`07-public-api.md` section 1). If a `Db` is dropped without
  `close`, its `Drop` makes a best-effort attempt at the same protocol
  and discards errors — durability guarantees are only promised through
  `close` and through commit-time WAL syncs, never through `Drop`.

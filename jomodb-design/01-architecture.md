# 01. Architecture

## 1. Component map

JomoDB is a single Mojo package (`jomodb`) with the following internal
components. Dependencies point downward only; no component reaches around a
layer.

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
                |  - DB file: pread / pwrite of whole pages |
                |  - WAL file: append writes, fsync         |
                +-------------------------------------------+
```

- **Disk manager**: owns the two file handles. Reads and writes whole 4 KiB
  pages at `PageID * 4096` offsets in the DB file; appends record bytes to
  the WAL file and flushes (fsync) on request. Contains no caching and no
  policy.
- **Log manager**: serializes WAL appends from concurrent transactions,
  assigns LSNs (byte offsets), buffers appended bytes, and flushes the WAL
  on commit and whenever the buffer pool needs to write back a dirty page
  (the WAL rule). See `05-wal-and-recovery.md`.
- **Buffer pool**: a fixed number of frames, a page table (PageID -> frame
  index), per-frame pin counts, dirty flags, reference bits for the Clock
  algorithm, and one read/write latch per frame. See `04-buffer-pool.md`.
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
  `07-public-api.md`.

## 2. Where each kind of state lives

| State | Owner | Notes |
|---|---|---|
| DB file contents | disk manager | pages written only via buffer pool write-back |
| WAL file contents | log manager | append-only, never truncated (R8) |
| Cached pages, pins, dirty flags | buffer pool | one latch per frame |
| Root page ID, page count, format version | meta page (page 0) | cached in `Db` after open; root ID updates are serialized by the tree latch (section 4) |
| Next PageID to allocate | `Db` (guarded by a mutex) | allocation extends the DB file; the meta page is rewritten on allocation |
| Lock table | lock manager | guarded by the lock manager mutex |
| Tx state, write set, held locks | the `Tx` object | a `Tx` is used by one thread at a time by contract, but all its methods are internally synchronized so accidental sharing is safe (see `07-public-api.md`) |
| Next transaction ID | `Db` (atomic counter) | monotonically increasing u64 |

## 3. Concurrency model at a glance

Three independent synchronization mechanisms, in three different scopes.
Keeping them separate is the central design rule of JomoDB.

1. **Page latches** (per frame, read/write, held for microseconds): protect
   page bytes while the tree reads or modifies them. Acquired and released
   inside a single tree operation, following the B-link protocol (at most
   two pages latched at once; see `03-b-link-tree.md` section 6).
2. **Key locks** (per key, shared/exclusive, held to end of transaction):
   provide SS2PL isolation. Managed by the lock manager; acquisition is
   no-wait, so a lock request never blocks and therefore locks can never
   deadlock. See `06-transactions-and-locking.md`.
3. **Internal mutexes** (held for single data-structure updates): guard the
   page table / Clock hand, the lock table, the log append buffer, the
   page allocator, and the root pointer. These are plain mutexes held only
   for the duration of one in-memory structure update, never across I/O —
   with one documented exception: the log manager holds its mutex across
   the WAL write+fsync of a flush, because appends must not interleave
   (see `05-wal-and-recovery.md` section 4).

Global lock-ordering rule: a thread may acquire resources in the order
*internal mutex -> key lock -> page latch* is **not** the rule; the actual
rule is that no thread ever holds an internal mutex while acquiring a key
lock or a page latch, and no thread holds a page latch while acquiring a
key lock. Key locks are acquired before the tree operation that needs them
begins (the tree operation then only takes latches). This makes the wait
graph acyclic by construction: key locks never wait (no-wait), latches are
only ever held in the B-link order (parent before child, left before
right), and internal mutexes are leaf resources held briefly.

## 4. The root pointer and the tree latch

Following the reference implementation, a single tree-level read/write
latch (`rootLatch`) guards the root page ID:

- Every tree operation reads the current root page ID under a read latch
  (held only long enough to copy the ID), then proceeds from that page.
- A root split (the only operation that changes the root page ID) takes the
  write latch, re-checks that the root has not changed since the operation
  started, and only then installs the new root. This mirrors the reference
  implementation's `t.mutex` and its root-identity re-check in `Insert`.

The root page ID is also stored in the meta page so it survives restart;
the in-memory copy in `Db` is authoritative while the DB is open.

## 5. Error handling model

Following R18 ("appropriate return codes"), the library does not raise
exceptions across the public API. Every public function returns a `Code`
(see `07-public-api.md` section 3) plus its result value where applicable.
Internally, Mojo `raises` may be used between components, but the API layer
converts every internal error into a `Code` before returning.

Two error classes matter for control flow and are treated specially
throughout the design:

- **TxAborted**: a no-wait lock conflict. By the time the caller sees this
  code, the transaction has already been rolled back (R16). The `Tx`
  object is dead; further calls on it return `TxNotActive`.
- **IoError / Corrupt**: storage-level failures. A transaction that hits an
  I/O error mid-operation is aborted and rolled back on a best-effort
  basis; a `Corrupt` result at open time means recovery found the DB file
  unusable (see `05-wal-and-recovery.md` section 7 for the torn-page
  limitation).

## 6. Mojo standard library mapping

The design is expressed in terms of abstract primitives. The mapping to the
Mojo standard library, and the points that must be verified against the
pinned Mojo version before implementation starts, are Phase 0 of the
implementation plan (`09-implementation-plan.md`). Summary:

| Design primitive | Expected Mojo stdlib facility | Verification status |
|---|---|---|
| File handle with seek + read/write at offset | `FileHandle` (`open`, `seek`, `read`, `write`) | expected available; verify in Phase 0 |
| fsync of a file | `FileHandle` sync method if present, otherwise the stdlib FFI (`external_call`) to libc `fsync`/`fdatasync` on the descriptor | **must verify in Phase 0**; see decision D2 in `10-open-decisions.md` |
| Mutex / read-write lock / condition variable | stdlib synchronization primitives | **must verify in Phase 0**; the design needs a per-frame RW latch and plain mutexes |
| Spawnable OS threads with shared memory | stdlib threading / task runtime | **must verify in Phase 0**; library callers run transactions on their own threads, so the library itself only needs its primitives to be thread-safe, but the REPL client and the tests need to spawn threads |
| Hash map, dynamic arrays, byte buffers | `Dict`, `List`, `UnsafePointer` / byte spans | expected available |
| CRC32 | implemented by hand in the library (table-driven Castagnoli CRC-32C, ~40 lines) | no stdlib dependency assumed |

No third-party Mojo packages are used anywhere in the library (R2). No mmap
(R4): the disk manager uses explicit positioned reads and writes only.

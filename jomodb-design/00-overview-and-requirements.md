# 00. Overview and Requirements

## 1. Purpose

JomoDB is an embedded, on-disk key-value store library for x64 Linux and
AArch64 macOS, written in C++23. It stores one namespace of unique UTF-8 string keys mapped to byte
string values, supports concurrent transactions, and survives process crashes
through write-ahead logging. It is deliberately small: one container data
structure (a B-link tree), one buffer pool, one lock manager, one log.

## 2. Requirements

The design in these documents answers the following requirements, restated
without embellishment.

### 2.1 Platform and implementation constraints

- R1. Implementation language is C++23.
- R2. Only the C++ standard library (including the standard templates) may
  be used: no third-party libraries, in the library or in the client
  application. (ISO C++ provides no fsync and no portable file-descriptor
  access, so file I/O uses the POSIX file-descriptor interface of the
  fixed target platform; this is recorded as decision D2 in
  `10-open-decisions.md`, not treated as a third-party library.)
- R3. Target platforms are x64 Linux and AArch64 macOS (decision
  D16 in `10-open-decisions.md`).
- R4. mmap must not be used. All file access goes through explicit
  read/write system calls on file descriptors.

### 2.2 Storage

- R5. The container is a concurrent B-link tree whose nodes are pages of
  4 KiB. The algorithm reference is
  https://github.com/ryogrid/bptree-with-cursor.
- R6. Pages are cached by a buffer pool that selects victims with the Clock
  algorithm.
- R7. JomoDB creates exactly two files: the DB file and the WAL log file.
- R8. The log file is append-only and is never truncated.
- R9. Periodic checkpoints are not implemented.
- R10. WAL is performed: update records are written to the log before the
  corresponding data pages may reach the DB file, and recovery restores the
  logical state of the store. Byte-identical restoration of pages is not
  required.

### 2.3 Data model

- R11. There is a single database namespace. An entry is a (key, value)
  pair.
- R12. Keys are UTF-8 strings. Duplicate keys are not allowed: putting an
  existing key overwrites its value.
- R13. A value is a byte string that fits in one page. The exact maximum
  size is to be fixed by the detailed design (done in
  `02-files-and-pages.md`, section 5).

### 2.4 Transactions and concurrency

- R14. Parallel access is supported and transactions are supported. Every
  access happens inside a transaction.
- R15. The concurrency control protocol is SS2PL-NoWait: strict two-phase
  locking (all locks held until the transaction ends) with no waiting — a
  lock request that conflicts with a lock held by another transaction aborts
  the requesting transaction instead of blocking. Deadlock detection is not
  implemented (it is unnecessary under no-wait).
- R16. When a transaction aborts, it is rolled back at that point, and the
  abort is reported to the user.
- R17. `Tx` objects are the unit of concurrency: transactions are issued in
  parallel by using multiple `Tx` objects.

### 2.5 Public API

- R18. The library exposes the following API. Errors are reported through
  a `std::expected<T, ErrorState>` return type (see
  `07-public-api.md` and decision D11). The `Db` handle is thread-safe to
  share (a documented contract backed by internal synchronization); a
  `Tx` handle is not thread-safe and is move-only.
  - `Db::open(filepath)` — opens the database if it exists, initializes
    it if it does not; returns a `Db` object.
  - `Db::open_with_options(filepath, options)` — as `Db::open`, with
    caller-chosen options (for example the buffer-pool frame count).
  - `Db::begin()` — returns a `Tx` object for a new transaction.
  - `Db::shutdown()` — the graceful stop and the only public
    termination operation: it refuses new transactions, aborts the
    active ones, flushes and syncs the database file, and appends a
    Checkpoint record to the WAL.
  - `Tx::put(key, val)` — inserts, or overwrites the value if the key
    already exists.
  - `Tx::get(key)` — returns the value for a key.
  - `Tx::delete_(key)` — removes a key. (Spelled with a trailing
    underscore because `delete` is a C++ keyword; see decision D14.)
  - `Tx::scan_range(start, end)` — returns entries in ascending key
    order (keys compared as strings) for the scanned range. It does not
    need to return a snapshot as of the call point.
  - `Tx::commit()` — commits the transaction.
  - `Tx::rollback()` — rolls the transaction back.

### 2.6 Client application

- R19. A simple client application is implemented that can open a DB,
  insert one entry, fetch one entry, and run `ScanRange`, usable through a
  REPL interface. The client is under the same standard-library-only
  constraint as the library (R2).

## 3. Non-goals

The following are explicitly out of scope. They are listed so that the
implementation does not grow them by accident.

- No SQL, no query language, no secondary indexes. The B-link tree is the
  only container and the only access path.
- No multiple namespaces / column families / tables.
- No replication, no networking, no server mode. JomoDB is an embedded
  library linked into the host process.
- No periodic checkpoints and no log truncation (R8, R9): the WAL file grows without
  bound for the life of the database. This is an accepted consequence of the
  requirements, recorded here so it is a decision and not a surprise.
- No page compaction or merge-on-delete: as in the reference implementation,
  delete removes the entry from its leaf and underfull pages are tolerated.
  (Splits do occur on insert.)
- No snapshot isolation and no snapshot reads for `ScanRange` (R18).
- No deadlock detection (R15).
- No support for platforms other than x64 Linux and AArch64 macOS,
  and no general portability layer:
  the design uses the POSIX file-descriptor interface for file I/O
  (decision D2) without abstraction, because the platforms are fixed by R3;
  the single platform-specific call is the durability barrier
  (decision D16).
- No encryption, no compression, no access control.

## 4. Terminology

- **Page**: a fixed 4 KiB block of the DB file; the unit of I/O, of buffer
  pool management, and of B-link tree nodes. Identified by a **PageID**
  (`std::uint64_t`), which is its index in the DB file: page `n` occupies
  bytes `[n * 4096, (n + 1) * 4096)`.
- **Frame**: a buffer pool slot holding one cached page, its pin count, its
  dirty flag, and its page latch.
- **Latch**: a short-term, per-page read/write lock that protects the
  in-memory contents of a page while an operation inspects or modifies it.
  Latches are held for the duration of one tree operation step, never for a
  whole transaction. Latches are the analogue of the per-node
  `sync.RWMutex` in the reference implementation; in JomoDB each frame's
  latch is a `std::shared_mutex` (see `04-buffer-pool.md`).
- **Lock**: a transaction-duration, per-key shared/exclusive lock granted by
  the lock manager under SS2PL. Locks and latches are different mechanisms
  and must not be conflated: latches protect physical page structure, locks
  provide transaction isolation.
- **LSN**: log sequence number. Because the WAL is append-only and never
  truncated, the LSN of a record is simply its byte offset in the WAL file
  (see `05-wal-and-recovery.md`).
- **WAL rule**: a dirty page may be written to the DB file only after the
  WAL has been flushed up to at least that page's LSN.
- **Steal / no-force**: the buffer pool may write a page dirtied by an
  uncommitted transaction (steal), and commit does not force data pages to
  the DB file (no-force). Recovery therefore needs both undo and redo, at
  the logical level (R10).

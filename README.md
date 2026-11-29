# JomoDB

A simple embedded on-disk key-value store written in C++22,
for x86-64 Linux.

JomoDB stores key/value pairs in a single namespace on top of a
concurrent B-link tree whose nodes are 4 KiB pages, managed by a
Clock-eviction buffer pool. All access happens inside transactions
(strict two-phase locking with no-wait conflict resolution), and a
write-ahead log provides crash recovery. The database consists of
exactly two files: the database file and its append-only WAL file
(`<dbfile>.wal`, never truncated; no checkpoints).

## Status

Implementation in progress, following the phase plan in
[`jomodb-design/09-implementation-plan.md`](jomodb-design/09-implementation-plan.md);
progress is tracked in [`TODO.md`](TODO.md).

- The design was redone for C++22 in November 2026. Earlier starts
  in Mojo and in Rust were retired before implementation (the Mojo
  standard library lacks threading primitives; both attempts remain
  in the git history).
- Phase 1 (the storage layer) is implemented: page format with
  checksums and compaction, the disk manager, the Clock buffer pool,
  the page allocator and meta page, and `Db::open` / `Db::close`.
- Phase 2 (the B-link tree) is implemented as the internal,
  transaction-less layer: descent with move-right and latch
  coupling, insert with splits and separator posting by re-descent,
  root installation, delete without merge, and range scans.
- Phase 3 (WAL and transactions) is implemented: the log manager
  with its durable-watermark flush discipline, the WAL rule wired
  into buffer-pool write-back, page LSN stamping, the striped key
  lock manager, the transaction API (`Db::begin`,
  `Tx::put/get/delete_/scan_range/commit/rollback`) with runtime
  rollback from the write set, and recovery in `Db::open`
  (analysis, redo, per-key undo) that ignores a torn WAL tail.
  Single-threaded semantics are complete and covered by unit,
  recovery, and kill -9 crash-harness tests.
- Phase 4 (concurrency hardening) is implemented: the shared
  structures were audited against the concurrency model (five
  defects found and fixed; the audit is recorded in
  `jomodb-design/01-architecture.md` section 3), and a
  multithreaded concurrency suite (serializability-checked stress,
  contention behaviour, buffer-pool fetch storms, concurrent
  log-manager appenders/flushers) passes, including 100
  consecutive stress runs and a ThreadSanitizer run with no data
  races. A throughput benchmark lives in `bench/` with results
  and a scaling analysis in `bench/RESULTS.md`.
- Phase 5 (the REPL client) is implemented: `jomodb-cli` opens
  or creates a database and runs a command session, covered by
  scripted end-to-end tests that drive it over a pipe — the
  documented example session, persistence across processes, and
  a kill -9 smoke test.

## Design

The full design and implementation plan live in
[`jomodb-design/`](jomodb-design/README.md): architecture, file and
page formats, the B-link tree, the buffer pool, WAL and recovery,
transactions and locking, the public API, and the REPL client.

Key design points:

- Keys are UTF-8 strings up to 1,024 bytes; values up to 4,025 bytes
  (1,978 bytes guaranteed for any key on any leaf).
- Public API: `jomodb::Db::open`, `Db::begin`, `Tx::put`, `Tx::get`,
  `Tx::delete_`, `Tx::scan_range`, `Tx::commit`, `Tx::rollback` —
  fallible calls return a `Result` type, and the database handle is
  safe to share across threads.
- Concurrency control: SS2PL-NoWait. A transaction that hits a lock
  conflict is rolled back immediately and reports an error.
- C++ standard library (including the STL) only; no third-party
  libraries. ISO C++ has no fsync, so file I/O goes through POSIX
  file descriptors (`::pread` / `::pwrite` / `::fsync`) behind the
  disk manager.

## REPL client

`jomodb-cli <dbfile>` opens (or creates) a database and starts a
command session:

```
$ jomodb-cli /tmp/fruit.db
JomoDB REPL — opened /tmp/fruit.db (created)
jomodb> begin
ok
jomodb> put apple red
ok
jomodb> get apple
red
jomodb> commit
ok
jomodb> quit
bye
```

Commands: `begin`, `put`, `get`, `del`, `scan`, `commit`,
`rollback`, `help`, `quit`. All access happens inside an explicit
transaction. See
[`jomodb-design/08-client-repl.md`](jomodb-design/08-client-repl.md)
for the full specification.

## Requirements

- A C++22-conforming compiler (GCC ≥ 13 or Clang ≥ 17)
- CMake ≥ 3.20
- x86-64 Linux

## Known limitations (by design)

- The WAL file grows without bound (no truncation, no checkpoints).
- A torn database page after a power loss is detected by checksum but
  cannot be repaired from the logical WAL; opening such a database
  fails with a corruption error.
- `scan_range` may observe phantoms under concurrent writers (no
  snapshot is provided).

## License

MIT — see [`LICENSE`](LICENSE).

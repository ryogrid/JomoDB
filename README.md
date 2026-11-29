# JomoDB

A simple embedded on-disk key-value store written in [Mojo](https://mojolang.org/),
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

- Phase 0 (Mojo standard library verification) is complete except
  the thread-spawning route for tests, which is deferred to Phase 4 —
  see [`PHASE0-NOTES.md`](PHASE0-NOTES.md).
- The library itself is not implemented yet.

## Design

The full design and implementation plan live in
[`jomodb-design/`](jomodb-design/README.md): architecture, file and
page formats, the B-link tree, the buffer pool, WAL and recovery,
transactions and locking, the public API, and the REPL client.

Key design points:

- Keys are UTF-8 strings up to 1,024 bytes; values up to 4,025 bytes
  (1,978 bytes guaranteed for any key on any leaf).
- Public API: `OpenDB`, `Db.Begin`, `Tx.Put`, `Tx.Get`, `Tx.Delete`,
  `Tx.ScanRange`, `Tx.Commit`, `Tx.Rollback` — every call returns a
  status code, and every function is thread-safe.
- Concurrency control: SS2PL-NoWait. A transaction that hits a lock
  conflict is rolled back immediately and reports `TxAborted`.
- Mojo standard library only; no `mmap`.

## Requirements

- Mojo 1.2.0 (pinned)
- x86-64 Linux

## Known limitations (by design)

- The WAL file grows without bound (no truncation, no checkpoints).
- A torn database page after a power loss is detected by checksum but
  cannot be repaired from the logical WAL; opening such a database
  reports `Corrupt`.
- `ScanRange` may observe phantoms under concurrent writers (no
  snapshot is provided).

## License

MIT — see [`LICENSE`](LICENSE).

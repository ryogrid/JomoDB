# JomoDB

A simple embedded on-disk key-value store written in
[Rust](https://www.rust-lang.org/), for x86-64 Linux.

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

- The design was redone for Rust in November 2026. An earlier start
  in Mojo was retired after its Phase 0 (the Mojo standard library
  has no thread-spawning API, no read-write lock and no condition
  variable); that attempt remains in the git history.
- The library itself is not implemented yet.

## Design

The full design and implementation plan live in
[`jomodb-design/`](jomodb-design/README.md): architecture, file and
page formats, the B-link tree, the buffer pool, WAL and recovery,
transactions and locking, the public API, and the REPL client.

Key design points:

- Keys are UTF-8 strings up to 1,024 bytes; values up to 4,025 bytes
  (1,978 bytes guaranteed for any key on any leaf).
- Public API: `Db::open`, `Db::begin`, `Tx::put`, `Tx::get`,
  `Tx::delete`, `Tx::scan_range`, `Tx::commit`, `Tx::rollback` —
  fallible calls return `Result`, and the database handle is safe to
  share across threads.
- Concurrency control: SS2PL-NoWait. A transaction that hits a lock
  conflict is rolled back immediately and reports an error.
- Rust standard library only for the library; no external crates,
  no `unsafe` code, no `mmap`.

## Requirements

- Recent stable Rust (edition 2021)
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

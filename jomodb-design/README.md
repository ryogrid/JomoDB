# JomoDB — Design Documents

JomoDB is a simple embedded on-disk key-value store written in C++23. Its single
container is a concurrent B-link tree whose nodes are 4 KiB disk pages, managed
by a Clock-replacement buffer pool, with write-ahead logging (WAL) for crash
recovery and strict two-phase locking with no-wait conflict resolution
(SS2PL-NoWait) for transactions.

These documents are the detailed design and the implementation plan. They are
written to be implementation-ready: file formats, page layouts, algorithms,
locking rules, API signatures, and error types are specified concretely, and
every point that the requirements leave open is collected in
`10-open-decisions.md` with options and a recommended default.

## Document map

| File | Contents |
|---|---|
| `00-overview-and-requirements.md` | Purpose, scope, non-goals, terminology, and the full requirement list this design answers. |
| `01-architecture.md` | Component map, layering, ownership of state, the ownership/RAII design, and how the pieces interact at runtime. |
| `02-files-and-pages.md` | The two files (DB file, WAL file), the meta page, and the exact 4 KiB page layouts. Derives the maximum key and value sizes. |
| `03-b-link-tree.md` | The B-link tree container: invariants, search / insert / delete / scan procedures, latch protocol, splits, root handling. Based on the reference implementation `ryogrid/bptree-with-cursor`. |
| `04-buffer-pool.md` | Buffer pool frames, page table, pinning and latching rules, Clock victim selection, write-back and the WAL rule. |
| `05-wal-and-recovery.md` | WAL record format, LSN assignment, commit protocol, and the recovery procedure (analysis / logical redo / logical undo). No log truncation. |
| `06-transactions-and-locking.md` | Transaction lifecycle and the SS2PL-NoWait lock manager: lock modes, no-wait abort semantics, interaction with page latches, phantom behaviour. |
| `07-public-api.md` | The library API (`Db::open`, `Db::begin`, `Tx::put/get/delete_/scan_range/commit/rollback`), the public error type, and the thread-safety contract. |
| `08-client-repl.md` | The simple client application with a REPL interface: commands, behaviour, example session. |
| `09-implementation-plan.md` | Phased implementation plan with tasks, acceptance criteria, testing strategy, and risks. |
| `10-open-decisions.md` | Points not fixed by the requirements, each with options, trade-offs, and a recommended default. |

## Fixed points from the requirements

- Implementation language: C++23 (a C++23-conforming compiler: GCC >= 13 or
  Clang >= 17), built with CMake (>= 3.20). Only the C++ standard library
  (including the STL) is used — no third-party libraries anywhere, in the
  library or in the client. The single exception is the platform C interface
  (POSIX file descriptors: `::open`, `::pread`, `::pwrite`, `::fsync`) used
  for file I/O and sync-to-disk, which ISO C++ does not provide; see decision
  D2 in `10-open-decisions.md`.
- Platform: x86-64 Linux and AArch64 macOS.
- One database namespace; entries are (key, value) pairs; keys are unique.
- Keys are UTF-8 strings, compared bytewise (UTF-8 byte order equals
  code-point order). Values are byte strings that fit in one page; the exact
  maximum is derived in `02-files-and-pages.md` (absolute ceiling 4,025 bytes;
  guaranteed minimum capacity 1,978 bytes for any legal key).
- Storage: exactly two files — the DB file and the append-only WAL file. The
  WAL file is never truncated; Checkpoint records mark the recovery
  point inside the log without shortening it. No mmap.
- All access goes through transactions. Transactions run concurrently, one
  `Tx` object per transaction. The `Db` handle is safe to share between
  threads (a documented contract backed by internal synchronization); a `Tx`
  is used by one thread at a time and is move-only.
- Concurrency control: SS2PL-NoWait. On a lock conflict the transaction is
  aborted and rolled back immediately, and the caller is told it aborted.
  No deadlock detection (none is needed under no-wait).
- Recovery only has to restore the *logical* state of the store (the set of
  committed key/value pairs), not byte-identical pages.

## Reference algorithm

The B-link tree procedures in `03-b-link-tree.md` follow the structure of
https://github.com/ryogrid/bptree-with-cursor (Go, in-memory): per-node
read/write latches, a `highKey` fence and a `rightLink` sibling pointer per
node, move-right on `key >= highKey`, split propagation on the way back up
from an insert, a tree-level latch guarding the root pointer, and range scans
that descend once and then walk right links. JomoDB adapts that structure to
disk pages: node pointers become page IDs, node latches become page latches
held through the buffer pool, and node capacity is determined by the page
layout instead of a fixed entry order.

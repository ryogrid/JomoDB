# 09. Implementation Plan

The implementation proceeds in phases. Each phase ends with its
acceptance criteria green before the next begins. Estimated sizes are
rough line counts of Mojo code, given for orientation only.

## Phase 0 — Mojo standard library verification (spike)

The design rests on a small set of stdlib facilities
(`01-architecture.md` section 6). Before any real code, verify each one
against the pinned Mojo version with throwaway programs:

1. File I/O: open/create a file, write at an offset, seek, read back,
   get file size, close. Confirm positioned write/read (or seek+write)
   semantics and error behaviour.
2. Durability: how to fsync. Try, in order: a sync method on the file
   handle; the stdlib FFI (`external_call`) to libc `fsync` on the
   descriptor obtained from the handle. Record which route works —
   decision D2.
3. Synchronization: mutex, read/write lock, condition variable — confirm
   the exact stdlib types and their APIs; write a 8-thread counter test
   (increments under a mutex must total exactly).
4. Threads: spawn and join OS threads running closures over shared
   memory (needed by the tests and the REPL stress modes, and by any
   host application pattern the library must support).
5. Collections/bytes: `Dict`, `List`, byte span manipulation, and a
   hand-written CRC-32C checked against the standard test vector
   (CRC-32C of the ASCII string `123456789` is `0xE3069283`).

**Acceptance:** a short `PHASE0-NOTES.md` in the repo recording, for each
item, the exact stdlib API used, with the spike programs committed under
`spikes/`. If any of items 2–4 has no stdlib route, stop and resolve
decision D1/D2/D3 with the project owner before Phase 1 — the
architecture assumes these primitives exist in some stdlib form.

## Phase 1 — Storage skeleton (single-threaded)

Components: disk manager, page format, buffer pool with Clock, page
allocator, meta page.

Tasks:
- Constants and page layout encode/decode (`02-files-and-pages.md`),
  including checksum computation/verification and page compaction.
- Disk manager: DB file page read/write; WAL file append + flush (the
  log manager comes in Phase 3, but the raw append primitive lands
  here).
- Buffer pool: page table, pin/unpin, fetch/newPage, Clock victim
  selection, dirty write-back (without the WAL rule for now — write-back
  calls a no-op flush hook that Phase 3 replaces).
- `OpenDB` for the create path and the plain open path (no recovery
  yet): initialize meta + empty root leaf; reopen and read them back.

**Acceptance:** unit tests — page encode/decode round-trips; buffer pool
evicts in Clock order under a scripted access pattern; a database file
created, closed, and reopened has identical meta and root page;
checksum catches a flipped byte.

Size estimate: ~1,200 lines + tests.

## Phase 2 — B-link tree (single-threaded)

Components: tree operations on top of the buffer pool.

Tasks:
- Descent with move-right, leaf search, insert with in-place overwrite,
  split (leaf and internal), separator posting by re-descent, root
  installation with the root re-check, delete (no merge), range scan by
  right-link walk — all per `03-b-link-tree.md`.
- Tree invariant checker (test-only code): walks the whole tree from the
  root verifying I1–I4, I6 (sorted cells, high-key ranges, right-link
  chains cover each level exactly, uniform leaf depth).

**Acceptance:** model-based test — random put/get/delete/scan sequences
against an in-memory sorted-map model must agree on every operation,
with the invariant checker run after each batch; forced tiny buffer
pool (e.g. 4 frames) and a forced small split threshold via many keys
to exercise eviction and splits; keys of length 1..1024 and values up
to `MAX_VALUE_SIZE` included in the random distribution.

Size estimate: ~1,000 lines + tests.

## Phase 3 — WAL and transactions (still single-threaded)

Components: log manager, transaction manager, lock manager, public API
facade.

Tasks:
- WAL record encode/decode, append buffer, LSN assignment,
  `flushUpTo`, commit flush; wire the buffer pool's write-back to the
  WAL rule (replace the Phase 1 no-op hook).
- Lock manager (key locks, grant rule, release-all) and `Tx` objects
  with write sets; `Put/Get/Delete/ScanRange/Commit/Rollback` per
  `06`/`07`, including forced-abort plumbing (a lock conflict in a
  single-threaded test is triggered by interleaving two `Tx` objects on
  one thread — the API allows this and it must behave identically to
  the multithreaded case).
- Runtime rollback from the write set; Abort records.
- Recovery: analysis / redo / undo per `05-wal-and-recovery.md`,
  called from `OpenDB`.

**Acceptance:**
- Two interleaved transactions on one thread: writer/reader and
  writer/writer conflicts abort the second transaction with
  `TxAborted` and leave the first's view intact; strictness verified
  (no dirty reads possible — the reader aborts instead).
- Crash tests: a test harness runs a child process that performs a
  scripted mix of committed and uncommitted transactions and is killed
  with `kill -9` at randomized points; the parent reopens the database
  and compares its full content (via `ScanRange` over everything)
  against the model of exactly the committed prefix. Repeated for
  hundreds of seeds.
- Rollback restores overwritten and deleted values and removes inserted
  keys, including multiple writes to the same key in one transaction.

Size estimate: ~1,300 lines + tests.

## Phase 4 — Concurrency hardening

Tasks:
- Audit every shared structure against the concurrency model in
  `01-architecture.md` section 3: page table/Clock under `poolMutex`,
  lock table under its mutex, log appends serialized, allocator and
  root latch. Confirm no internal mutex is held across I/O or across a
  latch/lock acquisition.
- Multithreaded stress test: N threads (e.g. 8) × M transactions each
  over a shared key space with deliberate contention; clients retry
  aborted transactions; at the end, the database content must equal the
  result of some serial execution of the committed transactions (check
  via per-key version counters embedded in values: each committed
  increment must be reflected exactly once). Run under the Mojo
  equivalent of a race detector if the toolchain provides one
  (Phase 0 notes will say).
- Contention behaviour test: a long-lived writer transaction holding a
  hot key causes concurrent transactions touching that key to abort
  promptly (no-wait — assert wall-clock boundedness, i.e. nobody
  blocks).
- Buffer pool under concurrency: fetch storms on a working set larger
  than the pool; assert no lost pins, no eviction of pinned pages, and
  eventual completion.

**Acceptance:** stress suite passes 100 consecutive runs; invariant
checker clean after each run.

Size estimate: ~300 lines of fixes + tests.

## Phase 5 — REPL client and end-to-end tests

Tasks:
- `jomodb-cli` per `08-client-repl.md`, including the acceptance
  behaviours listed there (verbatim example session, persistence across
  processes, kill -9 smoke test).
- Line-editing route per decision D7 (or the plain-input fallback).

**Acceptance:** the `08-client-repl.md` section 6 checks scripted as an
automated test driving the REPL over a pipe.

Size estimate: ~250 lines.

## Phase 6 — Hardening and documentation

- Fuzz the WAL scanner with truncated/corrupted log tails (must stop
  cleanly at the first invalid record and recover the committed
  prefix).
- Boundary tests: maximum key (1,024 bytes) and value (1,978 bytes
  guaranteed; larger per-operation values near the ceiling), empty
  value, single-entry database, root split and multi-level growth
  (insert enough keys for a 3-level tree and verify scans), scan edge
  cases (empty range, start > end, open-ended).
- README for the repo: build/run instructions, API summary, and the
  known limitations (unbounded WAL growth, torn-page limitation,
  phantom behaviour of scans).

## Testing strategy (summary)

| Layer | Technique |
|---|---|
| Page / WAL formats | encode-decode round-trips, golden byte vectors, CRC test vector |
| Buffer pool | scripted access patterns with known Clock outcomes |
| B-link tree | model-based random testing vs a sorted map + invariant checker |
| Transactions | deterministic interleavings of 2–3 Tx objects on one thread |
| Recovery | kill -9 child-process harness vs committed-prefix model, many seeds |
| Concurrency | multithreaded stress with retry + serializability check via version counters |

## Risks

| Risk | Impact | Mitigation |
|---|---|---|
| Mojo stdlib lacks a needed primitive (fsync route, RW latch, spawnable threads) in the pinned version | architecture change | Phase 0 spike gates everything; decisions D1–D3 record fallbacks, including stdlib FFI to libc (still no third-party code) |
| Mojo stdlib APIs churn between versions | build breakage | pin the Mojo version for the project; keep all stdlib touchpoints inside the disk manager / sync wrapper modules so a version bump has a small blast radius |
| No-wait abort rates under hot-key contention make the stress test flaky | test noise | contention tests assert bounded completion with retries, not zero aborts; aborts are correct behaviour |
| Unbounded WAL growth surprises users | operational | documented as a requirement consequence (R8/R9) in README and in `00-overview-and-requirements.md`; no silent fix attempted |
| Torn DB page after power loss is unrecoverable | data loss in a rare path | documented limitation (`05-wal-and-recovery.md` section 7); decision D8 records the full-rebuild fallback as possible future work |

# JomoDB TODO

Progress is tracked here. The design documents under `jomodb-design/`
are the specification; `jomodb-design/09-implementation-plan.md` is the
phase plan this list follows.

## Phase 0 — Mojo standard library verification

- [x] Set up the Mojo 1.2.0 toolchain and verify it runs
- [x] Spike: file I/O (open modes, seek, positioned write, read back, file size)
- [x] Spike: fsync via `std.ffi` on the public `FileHandle.handle` fd
- [x] Spike: `BlockingSpinLock` mutex and `Atomic` counters
- [x] Spike: hand-written CRC-32C against the standard test vector
- [x] Record findings in `PHASE0-NOTES.md`, spikes under `spikes/`
- [ ] Thread spawning for tests: no stdlib API in Mojo 1.2.0 — settle the route in Phase 4 (see `PHASE0-NOTES.md` item 4); the plan's 8-thread mutex counter test rides on this. This deferral re-scopes the Phase 0 gate in `09-implementation-plan.md` and is recorded here for the project owner
- [ ] Owner confirmation: the FFI-to-libc reading of the "standard library only" constraint (open decisions D1/D2)

## Phase 1 — Storage skeleton (single-threaded)

- [ ] Constants and page layout encode/decode, incl. checksum and page compaction
- [ ] Disk manager: DB file page read/write; WAL raw append + flush primitives
- [ ] Buffer pool: page table, pin/unpin, fetch/newPage, Clock victim selection, dirty write-back (no-op WAL flush hook for now)
- [ ] Page allocator and meta page
- [ ] `OpenDB` create path and plain open path (no recovery yet)
- [ ] Unit tests: page round-trips, Clock order under scripted access, create/close/reopen identity, checksum catches a flipped byte

## Phase 2 — B-link tree (single-threaded)

- [ ] Descent with move-right; leaf search; insert with in-place overwrite
- [ ] Splits (leaf and internal); separator posting by re-descent; root installation with root re-check
- [ ] Delete (no merge); range scan by right-link walk
- [ ] Tree invariant checker (test-only)
- [ ] Model-based random tests vs an in-memory sorted map (invariant checker run after each batch), incl. tiny buffer pool and boundary key/value sizes

## Phase 3 — WAL and transactions (single-threaded)

- [ ] Log manager: record encode/decode, append buffer, LSN assignment, `flushUpTo`, commit flush
- [ ] Wire buffer-pool write-back to the WAL rule (replace the Phase 1 hook)
- [ ] Lock manager (key S/X locks, grant rule, release-all) and `Tx` write sets
- [ ] Public API: `Put/Get/Delete/ScanRange/Commit/Rollback` with return codes and forced-abort plumbing
- [ ] Runtime rollback from the write set; Abort records
- [ ] Recovery (analysis / redo / undo) called from `OpenDB`
- [ ] Tests: interleaved transactions on one thread; kill -9 crash harness vs committed-prefix model (hundreds of seeds); rollback correctness incl. multiple writes to the same key in one transaction

## Phase 4 — Concurrency hardening

- [ ] Audit shared structures against the concurrency model (no internal mutex held across I/O or latch/lock acquisition)
- [ ] Settle the thread-spawning route for tests (Phase 0 leftover)
- [ ] Multithreaded stress test with retries and a serializability check via per-key version counters
- [ ] Contention behaviour test (no-wait aborts are prompt, wall-clock bounded)
- [ ] Buffer-pool fetch storms under concurrency
- [ ] Run the stress suite under `mojo build --sanitize thread` (confirmed available in Phase 0)
- [ ] Acceptance: stress suite passes 100 consecutive runs; invariant checker clean after each run

## Phase 5 — REPL client and end-to-end tests

- [ ] `jomodb-cli` per `jomodb-design/08-client-repl.md`
- [ ] Scripted end-to-end test driving the REPL over a pipe (example session, persistence across processes, kill -9 smoke test)

## Phase 6 — Hardening and documentation

- [ ] WAL scanner fuzzing (truncated/corrupted tails)
- [ ] Boundary tests: max key/value sizes, empty value, single-entry database, 3-level tree growth, scan edge cases
- [ ] README: build/run instructions, API summary, known limitations

## Housekeeping

- [x] Replace the placeholder `.gitignore` (Rust template) with a Mojo one

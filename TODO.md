# JomoDB TODO

Progress is tracked here. The design documents under `jomodb-design/`
are the specification; `jomodb-design/09-implementation-plan.md` is the
phase plan this list follows.

The project was originally designed for Mojo and restarted in Rust in
November 2026 (design redone for Rust; the Mojo Phase 0 results remain
in the git history at commit `a0232846`).

## Phase 0 — Rust environment

- [x] Set up the Rust toolchain (stable, edition 2021) and verify it runs
- [x] Cargo project skeleton (library + `jomodb-cli` binary, `#![forbid(unsafe_code)]` in the library)
- [x] Smoke test: `File::sync_all` / `sync_data`, `RwLock` / `Condvar`, 8-thread `Mutex` counter via `std::thread`, hand-written CRC-32C against the standard test vector
- [x] Record the toolchain and smoke results in `PHASE0-NOTES.md`

## Phase 1 — Storage skeleton (single-threaded)

- [ ] Constants and page layout encode/decode, incl. checksum and page compaction
- [ ] Disk manager: DB file page read/write; WAL raw append + flush primitives
- [ ] Buffer pool: page table, pin/unpin, fetch/newPage, Clock victim selection, dirty write-back (no-op WAL flush hook for now)
- [ ] Page allocator and meta page
- [ ] `Db::open` create path and plain open path (no recovery yet)
- [ ] Unit tests: page round-trips, Clock order under scripted access, create/close/reopen identity, checksum catches a flipped byte

## Phase 2 — B-link tree (single-threaded)

- [ ] Descent with move-right; leaf search; insert with in-place overwrite
- [ ] Splits (leaf and internal); separator posting by re-descent; root installation with root re-check
- [ ] Delete (no merge); range scan by right-link walk
- [ ] Tree invariant checker (test-only)
- [ ] Model-based random tests vs an in-memory sorted map (invariant checker run after each batch), incl. tiny buffer pool and boundary key/value sizes

## Phase 3 — WAL and transactions (single-threaded)

- [ ] Log manager: record encode/decode, append buffer, LSN assignment, `flush_up_to`, commit flush
- [ ] Wire buffer-pool write-back to the WAL rule (replace the Phase 1 hook)
- [ ] Lock manager (key S/X locks, grant rule, release-all) and `Tx` write sets
- [ ] Public API: `put/get/delete/scan_range/commit/rollback` with `Result`-based errors and forced-abort plumbing
- [ ] Runtime rollback from the write set; Abort records
- [ ] Recovery (analysis / redo / undo) called from `Db::open`
- [ ] Tests: interleaved transactions on one thread; kill -9 crash harness vs committed-prefix model (hundreds of seeds); rollback correctness incl. multiple writes to the same key in one transaction

## Phase 4 — Concurrency hardening

- [ ] Audit shared structures against the concurrency model (no internal lock held across I/O or latch/lock acquisition)
- [ ] Multithreaded stress test (`std::thread`) with retries and a serializability check via per-key version counters
- [ ] Contention behaviour test (no-wait aborts are prompt, wall-clock bounded)
- [ ] Buffer-pool fetch storms under concurrency
- [ ] Acceptance: stress suite passes 100 consecutive runs; invariant checker clean after each run (neither ThreadSanitizer nor Miri is available on stable Rust — both need nightly — so acceptance rests on the stress suite and the invariant checker; a Miri pass is an optional extra)

## Phase 5 — REPL client and end-to-end tests

- [ ] `jomodb-cli` per `jomodb-design/08-client-repl.md`
- [ ] Scripted end-to-end test driving the REPL over a pipe (example session, persistence across processes, kill -9 smoke test)

## Phase 6 — Hardening and documentation

- [ ] WAL scanner fuzzing (truncated/corrupted tails)
- [ ] Boundary tests: max key/value sizes, empty value, single-entry database, 3-level tree growth, scan edge cases
- [ ] README: build/run instructions, API summary, known limitations

## Housekeeping

- [x] Redo the design for Rust; retire the Mojo spikes; replace `PHASE0-NOTES.md` with the Rust Phase 0 record
- [x] Replace `.gitignore` with a Rust one

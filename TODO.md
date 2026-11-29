# JomoDB TODO

Progress is tracked here. The design documents under `jomodb-design/`
are the specification; `jomodb-design/09-implementation-plan.md` is the
phase plan this list follows.

The project was originally designed for Mojo, redone for Rust, and
then restarted in C++22 in November 2026 (design redone for C++22;
the earlier attempts remain in the git history — Mojo Phase 0 at
commit `a0232846`, the Rust design at commit `0ac1dbcd`).

## Phase 0 — C++22 environment

- [x] Set up the C++22 toolchain (GCC ≥ 13 or Clang ≥ 17) and CMake ≥ 3.20, and verify they run
- [x] CMake project skeleton (library + `jomodb-cli` binary + smoke test under CTest)
- [x] Smoke test: positioned I/O and durability via POSIX fds (`::pread` / `::pwrite` / `::fsync` / `::fdatasync`), `std::mutex` / `std::shared_mutex` / `std::condition_variable`, 8-thread counter via `std::thread`, hand-written CRC-32C (constexpr table) against the standard test vector
- [x] Record the compiler and smoke results in `PHASE0-NOTES.md`

## Phase 1 — Storage skeleton (single-threaded)

- [x] Constants and page layout encode/decode, incl. checksum and page compaction
- [x] Disk manager: DB file page read/write; WAL raw append + flush primitives
- [x] Buffer pool: page table, pin/unpin, fetch/new_page, Clock victim selection, dirty write-back (no-op WAL flush hook for now)
- [x] Page allocator and meta page
- [x] `Db::open` create path and plain open path (no recovery yet)
- [x] Unit tests: page round-trips, Clock order under scripted access, create/close/reopen identity, checksum catches a flipped byte

## Phase 2 — B-link tree (single-threaded)

- [x] Descent with move-right; leaf search; insert with in-place overwrite
- [x] Latch coupling on descent (child latched before parent released; ancestors shared for readers and writers, exclusive latch only on the target leaf via re-fetch); root latch for root-ID read/swap (D15)
- [x] Splits (leaf and internal); separator posting by re-descent; root installation with root re-check
- [x] Delete (no merge); range scan by right-link walk
- [x] Tree invariant checker (test-only)
- [x] Model-based random tests vs an in-memory sorted map (invariant checker run after each batch), incl. tiny buffer pool and boundary key/value sizes

## Phase 3 — WAL and transactions (single-threaded)

- [x] Log manager: record encode/decode, append buffer, LSN assignment (reserve + copy-in under a brief append mutex), `flush_up_to` behind the durable watermark, commit flush — no sync per append
- [x] Wire buffer-pool write-back to the WAL rule (replace the Phase 1 hook)
- [x] Lock manager: striped key lock table (`LOCK_STRIPES` = 64 stripes, one mutex each), key S/X locks, grant rule, release-all; `Tx` write sets
- [x] Public API: `put/get/delete_/scan_range/commit/rollback` with `Result`-based errors and forced-abort plumbing
- [x] Runtime rollback from the write set; Abort records
- [x] Recovery (analysis / redo / undo) called from `Db::open`
- [x] Tests: interleaved transactions on one thread; kill -9 crash harness vs committed-prefix model (hundreds of seeds); rollback correctness incl. multiple writes to the same key in one transaction

## Phase 4 — Concurrency hardening

- [x] Audit shared structures against the concurrency model (no internal lock held across I/O or latch/lock acquisition) — written up in `jomodb-design/01-architecture.md` section 3; five defects found and fixed (F1–F5)
- [x] Multithreaded stress test (`std::thread`) with retries and a serializability check via per-key version counters
- [x] Contention behaviour test (no-wait aborts are prompt, wall-clock bounded)
- [x] Buffer-pool fetch storms under concurrency
- [x] Throughput benchmark: disjoint-key and shared-key workloads, committed ops/sec at 1/2/4/8 threads — numbers in `bench/RESULTS.md`
- [ ] Acceptance: stress suite passes 100 consecutive runs (done — 100/100, invariant checker clean after each run); the stress suite also passes under `-fsanitize=thread` (done — no data races; frame-latch lock-order warnings documented in the audit note, not suppressed); disjoint-key benchmark scales near-linearly up to the core count (D15) — **not demonstrable on this VM**: throughput plateaus from 2 threads because the VM's shared ~1.5-CPU quota is already saturated there (CPU/wall ≈ 1.5, per-op CPU constant, no-sync read control plateaus identically; see `bench/RESULTS.md`). Left unchecked pending a run on an unquota'd machine.

## Phase 5 — REPL client and end-to-end tests

- [ ] `jomodb-cli` per `jomodb-design/08-client-repl.md`
- [ ] Scripted end-to-end test driving the REPL over a pipe (example session, persistence across processes, kill -9 smoke test)

## Phase 6 — Hardening and documentation

- [ ] WAL scanner fuzzing (truncated/corrupted tails)
- [ ] Sanitizer pass: `-fsanitize=address,undefined` over the test suites
- [ ] Boundary tests: max key/value sizes, empty value, single-entry database, 3-level tree growth, scan edge cases
- [ ] README: build/run instructions, API summary, known limitations

## Housekeeping

- [x] Redo the design for C++22; retire the Rust skeleton (Cargo files, `src/lib.rs`, `src/bin/jomodb-cli.rs`, `tests/smoke.rs`)
- [x] Replace `.gitignore` with a C++ one

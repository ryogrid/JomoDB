# 09. Implementation Plan

The implementation proceeds in phases. Each phase ends with its
acceptance criteria green before the next begins. Estimated sizes are
rough line counts of Rust code, given for orientation only.

## Phase 0 — Toolchain setup and smoke check

Rust's standard library covers every primitive the design needs
(`01-architecture.md` section 6), so Phase 0 is no longer a research
spike that gates the architecture — it is environment setup plus a
smoke check that the pinned toolchain behaves as documented.

Tasks:
- Install/pin a recent stable Rust toolchain (edition 2021); create the
  Cargo package skeleton: library crate in `src/lib.rs` with
  `#![forbid(unsafe_code)]`, REPL binary stub in
  `src/bin/jomodb-cli.rs`, integration tests under `tests/`.
- Smoke tests (committed as tests, kept for the life of the project):
  1. File I/O: open/create a file, write at an offset with
     `FileExt::write_all_at`, read back with `read_exact_at`, get the
     file size, close.
  2. Durability: `File::sync_all` and `File::sync_data` on a scratch
     file complete without error.
  3. Synchronization: `Mutex`, `RwLock` (multiple readers / single
     writer), `Condvar` wait/notify round-trip.
  4. Threads: spawn 8 `std::thread` workers incrementing a
     mutex-guarded counter; the total must be exact after joining.
     (Only the tests need threads — the library spawns none.)
  5. Collections/bytes: `HashMap`, `Vec<u8>` manipulation, and a
     hand-written CRC-32C checked against the standard test vector
     (CRC-32C of the ASCII string `123456789` is `0xE3069283`).

**Acceptance:** `cargo build` and `cargo test` are green on the
skeleton with the five smoke tests passing, and a short
`PHASE0-NOTES.md` records the toolchain version. No decision needs
owner escalation from this phase: the facilities are all stable std
APIs (decisions D1 and D2 in `10-open-decisions.md` are resolved by
std).

## Phase 1 — Storage skeleton (single-threaded)

Components: disk manager, page format, buffer pool with Clock, page
allocator, meta page.

Tasks:
- Constants and page layout encode/decode (`02-files-and-pages.md`),
  including checksum computation/verification and page compaction.
- Disk manager: DB file page read/write; WAL file append + flush (the
  log manager comes in Phase 3, but the raw append primitive lands
  here).
- Buffer pool: page table, pin/unpin via the RAII page guard, fetch /
  new_page, Clock victim selection, dirty write-back (without the WAL
  rule for now — write-back calls a no-op flush hook that Phase 3
  replaces).
- `Db::open` for the create path and the plain open path (no recovery
  yet): initialize meta + empty root leaf; reopen and read them back.

**Acceptance:** unit tests — page encode/decode round-trips; buffer
pool evicts in Clock order under a scripted access pattern; a database
file created, closed, and reopened has identical meta and root page;
checksum catches a flipped byte.

Size estimate: ~1,200 lines + tests.

## Phase 2 — B-link tree (single-threaded)

Components: tree operations on top of the buffer pool.

Tasks:
- Descent with move-right, leaf search, insert with in-place overwrite,
  split (leaf and internal), separator posting by re-descent, root
  installation with the root re-check, delete (no merge), range scan by
  right-link walk — all per `03-b-link-tree.md`.
- Tree invariant checker (test-only code): walks the whole tree from
  the root verifying I1–I4, I6 (sorted cells, high-key ranges,
  right-link chains cover each level exactly, uniform leaf depth).

**Acceptance:** model-based test — random put/get/delete/scan
sequences against an in-memory sorted-map model (`BTreeMap`) must
agree on every operation, with the invariant checker run after each
batch; forced tiny buffer pool (e.g. 4 frames) and a forced small
split threshold via many keys to exercise eviction and splits; keys of
length 1..1024 and values up to `MAX_VALUE_SIZE` included in the
random distribution.

Size estimate: ~1,000 lines + tests.

## Phase 3 — WAL and transactions (still single-threaded)

Components: log manager, transaction manager, lock manager, public API
facade.

Tasks:
- WAL record encode/decode, append buffer, LSN assignment,
  `flush_up_to`, commit flush; wire the buffer pool's write-back to the
  WAL rule (replace the Phase 1 no-op hook).
- Lock manager (key locks, grant rule, release-all) and `Tx` objects
  with write sets; `put/get/delete/scan_range/commit/rollback` per
  `06`/`07`, including forced-abort plumbing (a lock conflict in a
  single-threaded test is triggered by interleaving two `Tx` objects
  on one thread — the API allows this and it must behave identically
  to the multithreaded case) and `Drop`-based rollback of a forgotten
  `Tx`.

**Acceptance:**
- Two interleaved transactions on one thread: writer/reader and
  writer/writer conflicts abort the second transaction with
  `Error::TxAborted` and leave the first's view intact; strictness
  verified (no dirty reads possible — the reader aborts instead).
- Crash tests: a test harness runs a child process that performs a
  scripted mix of committed and uncommitted transactions and is killed
  with `kill -9` at randomized points; the parent reopens the database
  and compares its full content (via `scan_range` over everything)
  against the model of exactly the committed prefix. Repeated for
  hundreds of seeds.
- Rollback restores overwritten and deleted values and removes
  inserted keys, including multiple writes to the same key in one
  transaction.

Size estimate: ~1,300 lines + tests.

## Phase 4 — Concurrency hardening

Tasks:
- Audit every shared structure against the concurrency model in
  `01-architecture.md` section 3: page table/Clock under `pool_mutex`,
  lock table under its mutex, log appends serialized, allocator and
  root latch. Confirm no internal mutex is held across I/O or across a
  latch/lock acquisition, and confirm the `Send`/`Sync` bounds the
  design promises (`Db`: `Send + Sync`; `Tx`: `Send`, not `Sync`) hold
  — a compile-time assertion test states the positive bounds
  explicitly so a refactor that breaks one fails the build; the
  negative bound (`Tx: !Sync`) cannot be asserted directly on stable
  Rust and is enforced by construction, via the `PhantomData<*mut ()>`
  marker in `Tx` (`01-architecture.md` section 7).
- Multithreaded stress test (using `std::thread` directly — no harness
  problem exists in Rust): N threads (e.g. 8) × M transactions each
  over a shared key space with deliberate contention; clients retry
  aborted transactions; at the end, the database content must equal
  the result of some serial execution of the committed transactions
  (check via per-key version counters embedded in values: each
  committed increment must be reflected exactly once).
- On race detection, honestly: stable Rust has no ThreadSanitizer.
  A nightly toolchain offers `-Zsanitizer=thread`, but the project
  does not depend on nightly; the acceptance below therefore rests on
  the stress suite and the invariant checker. Miri is nightly-only
  too: when a nightly toolchain is available, `cargo miri test` may
  be run over the single-threaded suites (page format, tree over an
  in-memory pool, lock manager interleavings) as an optional,
  non-gating pass — with an unsafe-free library there is almost no
  undefined behaviour for it to find, so its value is a cheap check
  over test code and logic, never an acceptance criterion.
  File-backed tests are excluded under Miri because positioned I/O
  and `sync_all` are not modelled there. Data races in safe Rust are
  impossible by construction short of a std bug — the residual risk
  this phase hunts is logic races (wrong latch/lock composition), which
  the stress suite plus invariant checker addresses.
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
  behaviours listed there (verbatim example session, persistence
  across processes, kill -9 smoke test).
- Line editing via the `rustyline` crate per decision D7, with the
  plain-stdin fallback configuration also building and passing.

**Acceptance:** the `08-client-repl.md` section 6 checks scripted as an
automated test driving the REPL over a pipe.

Size estimate: ~250 lines.

## Phase 6 — Hardening and documentation

- Fuzz the WAL scanner with truncated/corrupted log tails (must stop
  cleanly at the first invalid record and recover the committed
  prefix). Fuzzing is hand-rolled (random truncation/corruption in a
  test loop) — tests use std only, so no fuzzing framework crate is
  introduced.
- Boundary tests: maximum key (1,024 bytes) and value (1,978 bytes
  guaranteed; larger per-operation values near the ceiling), empty
  value, single-entry database, root split and multi-level growth
  (insert enough keys for a 3-level tree and verify scans), scan edge
  cases (empty range, start > end, open-ended).
- If a nightly toolchain is available, re-run the optional Miri pass
  from Phase 4 over the final tree.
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
| Concurrency | multithreaded stress with retry + serializability check via version counters; optional Miri pass (nightly only) over the single-threaded suites |

## Risks

| Risk | Impact | Mitigation |
|---|---|---|
| std `RwLock` writer starvation under read-heavy latch traffic (std gives no fairness guarantee) | latency outliers, theoretical latch convoying | latch holds are microseconds and the B-link protocol bounds readers per page; if the Phase 4 stress test shows pathological behaviour, revisit with a fairness-aware latch built on `Mutex`+`Condvar` inside the buffer pool only |
| Mutex poisoning after a panic turns a single bug into a process-wide failure | availability | policy stated in `01-architecture.md` section 3: locks are held only across infallible in-memory updates, so poisoning implies a bug and failing fast is intended |
| No stable ThreadSanitizer (and Miri is nightly-only) | a class of race evidence is unavailable on the pinned toolchain | safe Rust excludes data races by construction; logic races are hunted by the stress suite (100 consecutive runs) and the invariant checker; an optional Miri pass on the single-threaded suites when a nightly toolchain is available |
| No-wait abort rates under hot-key contention make the stress test flaky | test noise | contention tests assert bounded completion with retries, not zero aborts; aborts are correct behaviour |
| Unbounded WAL growth surprises users | operational | documented as a requirement consequence (R8/R9) in README and in `00-overview-and-requirements.md`; no silent fix attempted |
| Torn DB page after power loss is unrecoverable | data loss in a rare path | documented limitation (`05-wal-and-recovery.md` section 7); decision D8 records the full-rebuild fallback as possible future work |

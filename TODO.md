# JomoDB TODO

Progress is tracked here. The design documents under `jomodb-design/`
are the specification; `jomodb-design/09-implementation-plan.md` is the
phase plan this list follows.

The project was originally designed for Mojo, redone for Rust, and
then restarted in C++23 in November 2026 (design redone for C++23;
the earlier attempts remain in the git history — Mojo Phase 0 at
commit `a0232846`, the Rust design at commit `0ac1dbcd`). The
language was initially recorded as "C++22"; that designation was
wrong (there is no C++22 standard) and was corrected on
2026-11-29 — the build setting, `CMAKE_CXX_STANDARD 23`, never
changed.

## Phase 0 — C++23 environment

- [x] Set up the C++23 toolchain (GCC ≥ 13 or Clang ≥ 17) and CMake ≥ 3.20, and verify they run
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
- [x] Public API: `put/get/delete_/scan_range/commit/rollback` with `std::expected`-based errors and forced-abort plumbing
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

- [x] `jomodb-cli` per `jomodb-design/08-client-repl.md`
- [x] Scripted end-to-end test driving the REPL over a pipe (example session, persistence across processes, kill -9 smoke test)

## Phase 6 — Hardening and documentation

- [x] WAL scanner fuzzing (truncated/corrupted tails) — `tests/wal_fuzz_test.cpp`: 400 seeded scanner rounds over `analyze_wal` (truncation, byte flips, zeroed spans, garbage tails; valid prefix and committed/loser sets checked against an independent walk, truncation also against the construction), 3,000 codec mutation rounds (accepted records re-encode byte-exactly), and 150 seeded `Db::open` recovery rounds plus 6 structured tail cases (recovered state equals the valid prefix's committed state; the database keeps working on the overwritten tail). No defects found.
- [x] Sanitizer pass: `-fsanitize=address,undefined` over the test suites — full suite 19/19 under ASan+UBSan with `-fno-sanitize-recover=all` (2026-11-29, re-run after the shutdown addition), no reports
- [x] Boundary tests: max key/value sizes, empty value, single-entry database, 3-level tree growth, scan edge cases — `tests/boundary_test.cpp` at the public API level with close/reopen persistence (1,024-byte key with the guaranteed 1,978-byte value incl. after splits; per-operation ceiling 4,025 / exact 3,002 limit for a max-size key and one-over rejections that leave the transaction active; empty value lifecycle; single-entry and empty databases; 6,000 entries through transactions verified by full scans across a reopen; scan edges)
- [x] README: build/run instructions, API summary, known limitations
- [x] Graceful shutdown API (added at the owner's request during Phase 6): `Db::shutdown()` — closing state first (no new transactions), abort of every active transaction, verified zero-active count, dirty-page flush + DB-file sync, and only then a CHECKPOINT record (new WAL record type 4; payload = recovery-point LSN = the record's own LSN) appended and flushed, so the certificate is true when it lands; recovery accepts the record and is unchanged by it (no truncation) — `tests/shutdown_test.cpp` (abort at shutdown, DB-file sufficiency after the WAL of a shut-down database is emptied, begin/Tx-after-shutdown `DbClosed`, the shutdown/close matrix, poisoned-Db shutdown reporting `Error::Io`, CHECKPOINT presence and payload verified through the codec and `analyze_wal`, post-checkpoint work surviving a frozen crash state); WAL fuzz scripts now interleave Checkpoint records; the REPL's quit/EOF path calls `shutdown()` before `close()` (transcripts unchanged, REPL suite green)
- [x] `std::expected` migration (owner's direction, 2026-11-29): the hand-written `Result<T>` / `Result<void>` classes are removed; every fallible return across the public header, `src/`, `src/cli/`, `bench/`, and `tests/` is now `std::expected<T, ErrorState>` with the `ErrorState` payload (taxonomy code + preserved OS error) unchanged — decision D11 rewritten to record the adoption, and 00 R18 / 01 §5–§6 / 07 §3 / README updated to match. Fresh build 0 warnings, ctest 19/19

## Phase 7 — Torn-page rebuild (D8(b), post-plan addition)

- [x] Resolve D8 with option (b), automatic fallback (owner's direction, 2026-11-29): `Db::open` detects a torn DB page — meta page failing to decode, root page failing its checksum pre-check, or a checksum failure inside recovery's redo/undo — and rebuilds instead of returning `Error::Corrupt`; corruption during normal operation stays an error, and non-page corruption (file geometry, structural inconsistency in a checksum-valid meta page) does not engage the fallback. Design rewritten: 05 section 7 is now the rebuild specification, D8 records the decision, 07 section 1 and the 01/04 cross-references updated, README status and known limitations updated
- [x] Rebuild procedure: fresh DB file at `<path>.rebuild` (stale leftovers discarded), redo-only replay of the valid prefix through a temporary `DbInner` (`replay_committed`, factored out of recovery's redo pass — losers never applied, no undo phase, no new WAL records), write-back + DB-file sync, atomic rename over the original plus a directory sync, then a normal open of the rebuilt file; the rebuild itself never modifies the original in place (a failed open attempt may already have flushed valid recovery output into it — 05 section 7), a failed rebuild returns its own error, and only one rebuild is attempted per open
- [x] Rebuild gate and bound: the WAL must certify a non-empty valid prefix (`valid_log_end > 0`); an emptied WAL or corruption at offset 0 still returns `Error::Corrupt` — open never fabricates an empty database. The rebuilt database is exactly the committed state of the valid prefix; rebuilt pages carry the redo pass's record-end LSNs (≤ `valid_log_end`, already durable, so the WAL rule admits them and appends continue into the same never-truncated WAL); transaction IDs continue from the WAL scan's maximum
- [x] Tests — `tests/rebuild_test.cpp` (CTest test `rebuild`): torn data page, torn meta page, torn internal (root) page of a multi-level tree, verified internal through the page layer before corruption, torn non-root page, stale `.rebuild` residue (ignored by a healthy open, discarded by a rebuilding one), torn page + torn WAL tail together, the refusal cases (emptied WAL, missing WAL with torn and with healthy DB), transaction-ID freshness after a rebuild (hand-appended tx 1,000,000; a post-rebuild rollback stays rolled back), and CHECKPOINT-after-rebuild (exactly one record, last in the WAL, payload == its own LSN). Fresh Release build 0 warnings, full ctest 20/20, ASan+UBSan pass 20/20 with no reports

## Phase 8 — AArch64 macOS target (D16, post-plan addition)

- [x] Durability barrier port: Darwin has no `::fdatasync` and its `::fsync` does not flush the drive's volatile write cache, so `File::sync` / `File::sync_data` route through `sync_fd` in `src/file.cpp` — `fcntl(F_FULLFSYNC)` on macOS with an `::fsync` fallback for filesystems without support (EINVAL / ENOTSUP); Linux unchanged. The Phase 0 smoke test's direct `::fdatasync` check is platform-shaped the same way. The rest of the POSIX surface was already portable, CRC-32C is table-based software (no ISA intrinsics), and the on-disk formats are fixed-width little-endian, so no other code change was needed
- [x] Docs: decision D16 recorded; R3, the out-of-scope list, 02 section 1 and the README Requirements now name both platforms
- [x] macOS verification: full build + ctest on the M1 MacBook Air (owner's machine; the Linux side stays green — fresh build 0 warnings, ctest 20/20). First M1 run (2026-11-29): the build passes with the barrier fix; ctest failed only in `log` — `tests/log_test.cpp`'s sticky-error test injected its write failure via `/dev/full`, which macOS does not have. The test now injects via RLIMIT_FSIZE on Darwin (expecting EFBIG), `/dev/full` unchanged on Linux; second M1 run (2026-11-29): all 20 tests pass

## Phase 9 — Shutdown unification and checkpoint-start recovery (D17, D18; post-plan addition)

Both changes apply to the C++ implementation and the Lean port alike, with identical semantics.

- [x] D17 — `Db::shutdown()` is the only public termination operation: the public `Db::close()` is removed (the close protocol remains internal — destructor and `open` cleanup), and a successful shutdown now releases the files as its final step (the `close_attempted_` guard keeps the destructor's internal close from flushing to closed files). A failed shutdown leaves the files open and stays retryable; a successful one stays idempotent. REPL, benchmark, and test call sites migrated; the close/shutdown matrix tests reworked as shutdown-only tests (shutdown idempotency + file release + begin-after-shutdown → DbClosed). Scenario setups whose premise is a checkpoint-free WAL (rebuild detection scenarios, the WAL-corruption flip setups) end their setup sessions by handle destruction / the internal close instead, with the reason recorded in the test files
- [x] D18 — recovery starts replay at the last checkpoint: `analyze_wal` additionally records `last_checkpoint_lsn` (the scan, `valid_log_end`, and the tx-id seed are unchanged), `run_recovery`'s redo pass and undo-fact collection cover only records at LSN >= that point, and the D8(b) rebuild path (`replay_committed`) always replays from offset 0 through the same shared redo pass. Soundness (checkpoint = shutdown's certificate: no transaction spans it, all pre-checkpoint effects durable) and the narrowed open-time torn-page detection are documented in 05 sections 5–7
- [x] New tests in both suites: checkpoint-start correctness (clean shutdown, then committed + uncommitted post-checkpoint work, crash, reopen), a crafted-WAL discriminator proving pre-checkpoint records are not replayed (mutation-checked: forcing replay start 0 fails exactly that assertion in both suites), and torn page + checkpoint → D8(b) rebuild still recovering pre-checkpoint data. The WAL fuzz rounds no longer insert mid-script Checkpoint records (a script checkpoint against a frozen baseline file would be a false certificate no real execution produces; Part A codec fuzz keeps them)
- [x] Docs: decisions D17 and D18 recorded in 10 (D3 amended); 05 sections 1, 2, 5, 6, 7; 07 section 1; 01 section 7; 06 section 1; 08 sections 1–2; README; header and code comments
- [x] Verification: C++ fresh out-of-source build (0 warnings) + ctest 20/20; Lean `lake build` green + full suite 1,281,104 checks, 0 failures (was 1,281,062); cross-implementation scripted CLI session (clean shutdown → reopen → more work → kill -9) produces identical observable output under both CLIs, byte-identical DB and WAL files for the shutdown-terminated session, and the same recovered state after the kill

## Housekeeping

- [x] Redo the design for C++23; retire the Rust skeleton (Cargo files, `src/lib.rs`, `src/bin/jomodb-cli.rs`, `tests/smoke.rs`)
- [x] Replace `.gitignore` with a C++ one

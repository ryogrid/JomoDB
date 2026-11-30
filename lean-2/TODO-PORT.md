# JomoDB Lean port — progress

Ground truth: the C++23 implementation in `../src`, `../include`, and
the design documents in `../jomodb-design/` (decisions D1–D16).
Governing instruction: preserve the original semantics as far as
possible. Deviations are recorded in `PORTING.md`.

Toolchain: leanprover/lean4:v4.36.0 (Lake 5.0.0). Build/test:

```
export PATH="$HOME/.elan/bin:$PATH"
cd lean-2 && lake build
./.lake/build/bin/jomodb-test    # prints "N checks, M failures"
./.lake/build/bin/jomodb-cli     # REPL
```

## Milestones

- [x] M1 skeleton + Api types/Error + Crc32c + Page + tests green
      (73 checks, 0 failures — page_test port incl. CRC vector)
- [x] M2 File + DiskManager + BufferPool + tests green
      (235 checks, 0 failures — buffer_pool_test port incl. both
      threaded tests, stable across repeated runs)
- [x] M3 Tree + tests green (1,247,263 checks, 0 failures — all
      scripted cases + invariant checker + randomized model tests
      for seeds 1/7/12345 with reopen; see PORTING.md P2 for the
      Tree.Env parameterization)
- [x] M4 LogRecord + LogManager + LockManager + Tx + Recovery + Db + tests
      green (1,281,006 checks, 0 failures — incl. recovery/crash-model/
      rebuild/boundary/WAL-fuzz suites; see PORTING.md P3 for the Tx
      destructor difference)
- [x] M5 CLI + full suite + PORTING.md + README.md

## Status log

- Project skeleton created (lakefile, toolchain pin, module layout).
- M1 done: Api + Crc32c + Page, page tests green (73 checks).
- File + DiskManager done early (foundation risk): POSIX shim in
  native/posix_io.c (see PORTING.md P1), disk tests green
  (91 checks total).
- M2 done: BufferPool ported with F1 claim-at-reservation and F3
  dirty-clear-under-read-latch preserved; PageGuard is an
  explicit-release value (no RAII in Lean). 235 checks total.
- M4c steal-scenario finding (investigated by the coordinator
  against the C++ original built in a probe copy): the C++
  crash_helper's steal_mode returns normally, so its local Db is
  destroyed and ~DbInner runs the close protocol before ::_exit —
  the scenario ends with a graceful close, not a crash. The Lean
  CrashTest now mirrors that ending (DbInner.close) and matches the
  C++ end state exactly (24/24 pages on disk, 61 entries,
  shared=base). A true abandonment can leave a stolen page
  referencing a page that never reached the file (recovery then
  fails with Error.Io, not Corrupt) — a latent hazard of the
  original design, shared by both implementations, exercised by
  neither's steal scenario; the run-mode kill rounds are the
  crash coverage in both.
- M3 design note: Lean imports are acyclic, so Tree takes an
  operations record (Tree.Env: pool, rootPageId, allocatePage,
  swapRoot, isClosed) instead of a DbInner reference; Db.lean (M4)
  builds the Env from the real DbInner. The tree test's
  create/reopen fixture is test-side over DiskManager+BufferPool
  (the WAL is empty for tree-only use; the production open path
  and recovery are M4).

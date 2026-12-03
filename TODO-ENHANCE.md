# TODO-ENHANCE — mvcc-and-super-enhance

Enhancement round on branch `mvcc-and-super-enhance` (base: master
b408a39a; the branch was re-cut from master on 2026-12-03 at Ryo's
instruction — its first incarnation pointed at the openrouter-lene line).

## Ground rules (from the commission)

- The public embedded API (`include/jomodb/jomodb.hpp`) stays unchanged.
  Everything internal may be redesigned.
- Concurrency control becomes MVCC combined with 2PL, with deadlock
  detection. The WAL/recovery becomes ARIES (with an active transaction
  table). The log is truncated; checkpoints write full page images (FPI);
  a meta page persists restart information so startup never rescans the
  whole log; a free space map is maintained; vacuum and checkpoints run
  on a background schedule.
- Embedded only (decided 2026-12-03): no server mode and no Redis wire
  protocol. The library still reads a config file with shipped defaults
  and can write a human-readable text log file (separate from the WAL).
- Readability over performance. Thorough, clear comments. C++23,
  standard library + STL only in principle; no discouraged classical C++
  features. Source files are organised in a hierarchical directory layout.
- Design documents (English Markdown) live in `design-mvcc/`.
- Every design batch and every implementation batch gets an independent
  agent review before commit. Commit + push at each small task boundary.

## Phase D — design (`design-mvcc/`)

- [x] D1 `design-mvcc/00-overview.md` — architecture, source layout,
      config file, text log, background scheduler framework
- [x] D2 `design-mvcc/01-mvcc-2pl.md` — version storage, visibility,
      2PL integration, write/write and read/write conflict rules
- [x] D3 `design-mvcc/02-deadlock-detection.md` — wait-for graph,
      detection cycle, victim selection, interaction with lock timeouts
- [x] D4 `design-mvcc/03-wal-checkpoint-meta.md` — WAL record set, FPI,
      checkpoint protocol, log truncation rule, meta page format and the
      fast-restart path
- [x] D5 `design-mvcc/04-aries-recovery.md` — analysis (ATT/DPT), redo,
      undo with CLR, restart cases incl. crash during recovery
- [x] D6 `design-mvcc/05-vacuum-and-fsm.md` — free space map structure
      and persistence, vacuum algorithm and scheduling
- [ ] D7 (dropped 2026-12-03) server/RESP design — removed at Ryo's
      instruction; the system stays an embedded library
- [x] D8 Design review by an independent agent; findings applied

## Phase 0 — groundwork

- [ ] Reorganise `src/` into hierarchical directories per D1, keeping the
      build green (ctest 20/20) at every step
- [ ] Config file loader with the shipped default config
- [ ] Text logger (levels, rotation policy per D1)

## Phase 1 — WAL and recovery (ARIES)

- [ ] WAL record set per D4 (incl. FPI and checkpoint records)
- [ ] Meta page: format, update points, double-write/torn-write safety
- [ ] Checkpoint implementation with FPI; log truncation after checkpoint
- [ ] ARIES recovery per D5: analysis building ATT/DPT from the meta
      page + the retained log tail only; redo; undo with CLR
- [ ] Restart tests: graceful, crash, crash during recovery, torn meta

## Phase 2 — MVCC + 2PL + deadlock detection

- [ ] Version storage and visibility per D2
- [ ] Lock manager rework: 2PL over versioned entries per D2
- [ ] Deadlock detector per D3 (background + on-wait checks)
- [ ] Concurrency tests: snapshot reads, write conflicts, deadlock cycles

## Phase 3 — FSM, vacuum, scheduler

- [ ] Free space map per D6 (in-memory + persisted)
- [ ] Vacuum per D6 (version garbage collection bounded by oldest
      active snapshot)
- [ ] Background scheduler running checkpoint and vacuum per D1/D6

## Phase 4 — finish

- [ ] README.md updated (concise; new features, config)
- [ ] Full gates: ctest all green on Linux; new suites for Phases 1–3
- [ ] Final independent review of the whole branch diff

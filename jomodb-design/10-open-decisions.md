# 10. Open Decisions

Points the requirements do not fix. Each entry gives the options, the
trade-off, and the recommended default that the design documents have
already assumed. Changing a decision means editing the listed sections.

## D1. Thread and synchronization primitives

**Question.** Which Mojo stdlib facilities provide spawnable threads,
mutexes, read/write latches, and condition variables in the pinned Mojo
version?

**Options.**
- (a) Whatever the pinned stdlib exposes natively; the library wraps
  them in its own thin `sync` module so the rest of the code never names
  stdlib types directly.
- (b) If native threads are unavailable: use the stdlib FFI
  (`external_call`) to libc pthread for thread creation and implement
  mutex/RW-lock wrappers over pthread primitives. Still standard-library
  only in the sense of R2 (no third-party packages), but it is FFI to
  the OS, which some readings of R2 might exclude.

**Recommendation:** (a), with (b) as the fallback if Phase 0 shows a
gap. The Phase 0 spike (`09-implementation-plan.md`) must settle this
before Phase 1; if only (b) is possible, confirm with the project owner
that FFI-to-libc is within the "standard library only" constraint.

Affects: `01-architecture.md` section 6, all phases.

## D2. fsync mechanism

**Question.** How does the log manager fsync the WAL file (and the disk
manager fsync the DB file at close)?

**Options.**
- (a) A sync method on the stdlib file handle, if the pinned version
  has one.
- (b) stdlib FFI to libc `fsync` / `fdatasync` on the handle's
  descriptor. `fdatasync` is sufficient for the WAL (file size changes
  are metadata, but `fdatasync` does flush size changes needed to read
  the data back; to be safe against subtle semantics, plain `fsync` is
  the conservative choice).

**Recommendation:** (a) if present, else (b) with `fsync`. Same
R2-reading caveat as D1(b).

Affects: `05-wal-and-recovery.md` section 4, `04-buffer-pool.md`
section 5.

## D3. Db.Close in the API

**Question.** The required API (R18) has no close operation. The design
adds `Db.Close()` because a real program must flush and release the
files.

**Options.** (a) Keep `Close()` as an addition (current design).
(b) Omit it and rely on object finalization — rejected in the design
because finalization timing is not a durability strategy.

**Recommendation:** (a). Flagged here only because it is an addition to
the specified API surface.

Affects: `07-public-api.md` section 1.

## D4. Buffer pool size configurability

**Question.** `OpenDB(filepath)` has no size parameter, so the frame
count is the compiled-in default of 1,024 frames (4 MiB).

**Options.**
- (a) Fixed default only (current design).
- (b) Add an optional second open function, e.g.
  `OpenDBWithOptions(filepath, options)`, keeping `OpenDB` as the
  default-options wrapper.
- (c) Read an environment variable at open.

**Recommendation:** (a) for the first implementation; (b) if tuning is
ever needed. (c) is rejected: hidden configuration in a library is a
debugging trap.

Affects: `04-buffer-pool.md` section 1, `07-public-api.md`.

## D5. Value size limit: constant vs dynamic

**Question.** The design publishes `MAX_VALUE_SIZE = 1978` as the
guaranteed limit and also permits larger values (up to 4,025 bytes)
when the specific key and target leaf allow
(`02-files-and-pages.md` section 5).

**Options.**
- (a) Both: guarantee the constant, accept more when it fits (current
  design). Callers who need a hard rule use the constant.
- (b) Constant only: reject every value > 1,978 bytes. Simpler contract,
  wastes up to ~2 KB per value of capacity in the common short-key case.

**Recommendation:** (a).

Affects: `02-files-and-pages.md` section 5, `07-public-api.md`
(`ValueTooLarge`).

## D6. ScanRange end-bound convention

**Question.** The requirement says `ScanRange(start, end)` returns data
in ascending key order but does not state whether `end` is inclusive.

**Options.** (a) Half-open `[start, end)` with empty `end` meaning
unbounded (current design — matches the reference implementation's
`RangeScan`, which uses `[startKey, endKey)`). (b) Inclusive
`[start, end]`.

**Recommendation:** (a).

Affects: `03-b-link-tree.md` section 8, `07-public-api.md`,
`08-client-repl.md`.

## D7. REPL line editing

**Question.** Which third-party route gives the REPL line editing
(R19 permits a third-party library for the client only)?

**Options.**
- (a) A Mojo-native readline-style package, if one exists for the
  pinned version.
- (b) Mojo's Python interoperability to use Python's `readline`
  module. Zero extra dependencies beyond a Python runtime, but couples
  the client to Python availability.
- (c) No editing: plain stdlib line input. The REPL works identically,
  just less comfortably.

**Recommendation:** (c) for the first implementation (the REPL is a
smoke-test tool), upgrade to (a) or (b) if it becomes a daily driver.

Affects: `08-client-repl.md` section 5.

## D8. Torn-page recovery by full log replay

**Question.** If a DB page is torn by a power loss, the checksum
detects it but the page cannot be repaired from the WAL in the current
design (`05-wal-and-recovery.md` section 7). Because the WAL is never
truncated, a full replay of the log onto a fresh tree would rebuild the
entire logical content.

**Options.**
- (a) Accept the limitation (current design): `OpenDB` returns
  `Corrupt` if recovery trips over a torn page.
- (b) Implement the rebuild fallback: on torn-page detection during
  recovery, construct a fresh DB file by replaying all committed
  transactions from the WAL in order, then continue. Cost: recovery
  time proportional to total history (already true of the analysis
  scan) plus a full tree rebuild; the code path is rarely exercised and
  would need its own crash tests.

**Recommendation:** (a) for the first implementation; revisit if the
store is ever used for data that matters beyond development.

Affects: `05-wal-and-recovery.md` section 7.

## D9. Group commit

**Question.** Should concurrent committers be explicitly batched into
one fsync?

**Options.** (a) No explicit batching (current design): committers
serialize on the log mutex, and a flush often carries several
transactions' records along incidentally. (b) A short batching window
or a dedicated flusher thread.

**Recommendation:** (a). The incidental batching captures most of the
benefit at none of the complexity; measure before optimizing.

Affects: `05-wal-and-recovery.md` section 4.

## D10. WAL file naming

**Question.** The requirement says JomoDB creates the DB file and a log
file, without naming the log file. The design uses `filepath + ".wal"`.

**Options.** (a) `filepath + ".wal"` (current design). (b) A fixed
name in the same directory derived differently (e.g. `filepath` is a
directory containing `data` and `wal` files) — rejected: `OpenDB`
takes a file path in the requirement's wording ("filepath"), so the
two-file layout keeps the path semantics literal.

**Recommendation:** (a).

Affects: `02-files-and-pages.md` section 1, `07-public-api.md`.

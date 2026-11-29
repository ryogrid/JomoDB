# 10. Open Decisions

Points the requirements do not fix. Each entry gives the options, the
trade-off, and the recommended default that the design documents have
already assumed. Changing a decision means editing the listed sections.

Two entries (D1, D2) are recorded as **resolved**: they were open while
the implementation language's standard library could not be assumed to
provide threads or fsync. Under Rust both are plain std facilities, so
the questions are closed — they are kept here, with the reason, rather
than silently dropped.

## D1. Thread and synchronization primitives — RESOLVED (by Rust std)

**Question.** Which standard library facilities provide spawnable
threads, mutexes, read/write latches, and condition variables?

**Resolution.** All of them are in std: `std::thread`,
`std::sync::{Mutex, RwLock, Condvar}`, and `std::sync::atomic`. Page
latches are `RwLock` directly — no custom synchronization wrapper is
needed anywhere in the design. The library itself still spawns no
threads (host applications call it from their own threads); only the
tests use `std::thread`, which is unproblematic. Phase 0 of the
implementation plan is a smoke check of these APIs, not a gate.

Affects: `01-architecture.md` sections 3 and 6, all phases. No further
action.

## D2. fsync mechanism — RESOLVED (by Rust std)

**Question.** How does the log manager fsync the WAL file (and the disk
manager fsync the DB file at close)?

**Resolution.** `std::fs::File::sync_all` (fsync) — a safe std API, no
FFI anywhere in the library. `sync_data` (fdatasync) would be
sufficient for the WAL, but `sync_all` is the conservative choice and
is what the design specifies. There is no "does FFI count as standard
library" reading question anymore: nothing in the library calls outside
std, and the library is `#![forbid(unsafe_code)]`.

Affects: `05-wal-and-recovery.md` section 4, `04-buffer-pool.md`
section 5. No further action.

## D3. Db::close in the API

**Question.** The required API (R18) has no close operation. The design
adds `Db::close()` because a real program must flush and release the
files.

**Options.** (a) Keep `close()` as an addition (current design), shaped
for Rust: `close(&self) -> Result<(), Error>`, idempotent, with `Drop`
for `Db` as a best-effort fallback that performs the same protocol and
discards errors. (b) Omit it and rely on `Drop` alone — rejected:
`Drop` cannot return an error, so a failed final flush would be
invisible, and durability must never rest on a destructor.

**Recommendation:** (a). Flagged here only because it is an addition to
the specified API surface.

Affects: `07-public-api.md` section 1.

## D4. Buffer pool size configurability

**Question.** `Db::open(filepath)` has no size parameter, so the frame
count is the compiled-in default of 1,024 frames (4 MiB).

**Options.**
- (a) Fixed default only (current design).
- (b) Add an options struct with a builder-style open:
  `Db::open_with_options(filepath, Options { frame_count, .. })`,
  keeping `Db::open` as the default-options wrapper. This is the
  idiomatic Rust shape for growing an open API without breaking the
  required signature.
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
(`Error::ValueTooLarge`).

## D6. ScanRange end-bound convention

**Question.** The requirement says `ScanRange(start, end)` returns data
in ascending key order but does not state whether `end` is inclusive.

**Options.** (a) Half-open `[start, end)` with empty `end` meaning
unbounded (current design — matches the reference implementation's
`RangeScan`, which uses `[startKey, endKey)`, and matches Rust's own
range conventions). (b) Inclusive `[start, end]`.

**Recommendation:** (a).

Affects: `03-b-link-tree.md` section 8, `07-public-api.md`,
`08-client-repl.md`.

## D7. REPL line editing

**Question.** Which route gives the REPL line editing (R19 permits
third-party crates for the client only)?

**Options.**
- (a) The `rustyline` crate: a mature readline implementation
  (history, cursor movement) used by many Rust CLI tools. One small
  dependency, confined to the `jomodb-cli` binary target.
- (b) No crate: plain std line input (`std::io::Stdin::lines`). The
  REPL works identically, just less comfortably, and the client then
  has zero dependencies like the library.

**Recommendation:** (a). (An earlier version of this design, written
against a language ecosystem where no suitable readline package could
be assumed to exist, recommended the plain-input route; in Rust the
crate exists and the client is explicitly allowed it, so the
recommendation flips. The plain-input configuration must still build
and pass acceptance, as a fallback.)

Affects: `08-client-repl.md` section 5.

## D8. Torn-page recovery by full log replay

**Question.** If a DB page is torn by a power loss, the checksum
detects it but the page cannot be repaired from the WAL in the current
design (`05-wal-and-recovery.md` section 7). Because the WAL is never
truncated, a full replay of the log onto a fresh tree would rebuild the
entire logical content.

**Options.**
- (a) Accept the limitation (current design): `Db::open` returns
  `Err(Error::Corrupt)` if recovery trips over a torn page.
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
or a dedicated flusher thread (which would also break the
no-library-spawned-threads rule of `01-architecture.md` section 3).

**Recommendation:** (a). The incidental batching captures most of the
benefit at none of the complexity; measure before optimizing.

Affects: `05-wal-and-recovery.md` section 4.

## D10. WAL file naming

**Question.** The requirement says JomoDB creates the DB file and a log
file, without naming the log file. The design uses `filepath + ".wal"`.

**Options.** (a) `filepath + ".wal"` (current design; in Rust, formed
by appending `.wal` to the path's `OsStr`). (b) A fixed name in the
same directory derived differently (e.g. `filepath` is a directory
containing `data` and `wal` files) — rejected: `Db::open` takes a file
path in the requirement's wording ("filepath"), so the two-file layout
keeps the path semantics literal.

**Recommendation:** (a).

Affects: `02-files-and-pages.md` section 1, `07-public-api.md`.

## D11. Public error type shape (new, Rust-specific)

**Question.** What exactly is the public `Error` type that replaces the
return codes?

**Options.**
- (a) A `#[non_exhaustive]` enum with one variant per former code, the
  `Io` variant carrying the `io::Error`, implementing
  `std::error::Error` + `Display` (current design,
  `07-public-api.md` section 3). Callers match on variants; the
  `#[non_exhaustive]` attribute reserves the right to add variants.
- (b) A struct wrapping a `kind` enum plus an optional source error
  (the `io::Error` style). More extensible internally, but matching at
  call sites is clumsier and the taxonomy is fixed by the requirements
  anyway.
- (c) Several small error types (one for open, one for transactions).
  Most precise signatures, but callers juggling `?` across API layers
  end up converting constantly, and the requirements' single taxonomy
  argues for one type.

**Recommendation:** (a).

Affects: `07-public-api.md` section 3, all call sites.

## D12. Db handle sharing model (new, Rust-specific)

**Question.** How do callers hold and share the database handle, and
how do `Tx` objects relate to it?

**Options.**
- (a) `Db` is a small handle wrapping `Arc<DbInner>`; all methods take
  `&self`; `Db: Send + Sync` via internal synchronization; a `Tx` owns
  an `Arc<DbInner>` clone plus its own state, so a `Tx` never borrows
  the `Db` and can outlive the handle it was begun from (its operations
  then return `Error::DbClosed` once the database is closed). This is
  the current design (`01-architecture.md` section 7).
- (b) `Tx<'db>` borrows `&'db Db`. Zero reference counting and the
  borrow checker ties transaction lifetime to the handle, but a `Tx`
  cannot be stored or sent anywhere the borrow cannot follow, and
  `close` while transactions are outstanding has to be policed at
  runtime anyway (shared borrows do not exclude it), so the registry
  and the closed flag are still needed — the borrow buys less than it
  appears to.
- (c) `Db` methods take `&mut self` (single-threaded handle, like a
  plain connection object). Rejected outright: R17 requires concurrent
  transactions from multiple threads against one database.

**Recommendation:** (a).

Affects: `01-architecture.md` sections 2 and 7, `07-public-api.md`
section 4.

## D13. Should commit/rollback consume the Tx? (new, Rust-specific)

**Question.** Do `commit`/`rollback` take `&mut self` (current design)
or `self` by value?

**Options.**
- (a) `&mut self` for all `Tx` methods (current design). Calls after
  the terminal transition return `Err(Error::TxNotActive)` at runtime,
  exactly as the specified contract states. Uniform, and matches the
  fact that a `Tx` can also become finished *without* the caller
  calling commit/rollback (a forced abort inside `put`), so runtime
  state checks exist regardless.
- (b) Consuming `commit(self)` / `rollback(self)`: use-after-finish on
  the success paths becomes a compile error. But the forced-abort path
  still leaves a live-but-dead `Tx` value in the caller's hands, so
  `TxNotActive` and the state field cannot be eliminated — the
  type-level win is partial, and it makes the API asymmetric (two
  methods consume, four do not).

**Recommendation:** (a), for uniformity and fidelity to the specified
post-finish contract. Revisit if a future API revision drops the
`TxNotActive` requirement.

Affects: `07-public-api.md` section 2.

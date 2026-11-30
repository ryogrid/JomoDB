# 10. Open Decisions

Points the requirements do not fix. Each entry gives the options, the
trade-off, and the recommended default that the design documents have
already assumed. Changing a decision means editing the listed sections.

Eight entries (D1, D2, D7, D14, D15, D16, D17, D18) are recorded as
**resolved**: the question is closed by the standard library, by a
stated platform route, by the owner's standard-library-only
constraint, by the language itself, or by an owner directive. They
are kept here, with the reason, rather than silently dropped.

## D1. Thread and synchronization primitives — RESOLVED (by C++ std)

**Question.** Which facilities provide spawnable threads, mutexes,
read/write latches, and condition variables?

**Resolution.** All of them are in the C++ standard library:
`std::thread`, `std::mutex`, `std::shared_mutex`,
`std::condition_variable`, and `std::atomic`. Page latches are
`std::shared_mutex` directly — no custom synchronization wrapper is
needed anywhere in the design. The library itself still spawns no
threads (host applications call it from their own threads); only the
tests use `std::thread`, which is unproblematic. Phase 0 of the
implementation plan is a smoke check of these APIs, not a gate.

Affects: `01-architecture.md` sections 3 and 6, all phases. No further
action.

## D2. fsync mechanism — RESOLVED (via the POSIX file-descriptor route)

**Question.** How does the log manager fsync the WAL file (and the
disk manager fsync the DB file at close)?

**Resolution.** File I/O goes through POSIX file descriptors behind
the disk manager's small RAII file class: `::open`, `::pread`,
`::pwrite`, `::fsync`, `::fdatasync`. This must be stated openly: ISO
C++ provides **no** sync-to-disk operation, and no portable way to
obtain a file descriptor from `std::fstream` or `std::FILE`, so a
pure-ISO-C++ implementation cannot make commit durability promises at
all. The route taken is the platform C interface of the fixed targets
(x86-64 Linux and AArch64 macOS; R3 as extended by D16) — it is
part of the operating system's ABI, not a
third-party library, and it is the same class of solution an earlier
version of this design used via FFI in a language whose standard
library likewise lacked fsync. Positioned I/O (`::pread`/`::pwrite`)
comes with the same choice and is a natural fit for the disk manager:
whole pages at computed offsets, no shared seek position to race over.
`::fsync` is the specified sync call; `::fdatasync` would be
sufficient for the WAL, but `::fsync` is the conservative choice.

The owner's constraint (R2) is "standard library and standard
templates only, no third-party libraries"; this entry records that
file I/O is the single, deliberate exception at the *language*
boundary, forced by a genuine gap in ISO C++, and that everything
above the disk manager is standard C++.

Affects: `01-architecture.md` sections 1 and 6,
`02-files-and-pages.md` section 1, `05-wal-and-recovery.md` section 4,
`04-buffer-pool.md` section 5. No further action.

## D3. Db::close in the API

**Question.** The required API (R18) has no close operation. The design
adds `Db::close()` because a real program must flush and release the
files.

**Options.** (a) Keep `close()` as an addition (current design),
shaped for C++: a `const` member function on the handle,
`std::expected<void, ErrorState> close()`, idempotent, with destruction of the internal
state as a best-effort fallback that performs the same protocol and
discards errors. (b) Omit it and rely on destruction alone —
rejected: a destructor cannot return an error, so a failed final
flush would be invisible, and durability must never rest on a
destructor.

**Recommendation:** (a). Flagged here only because it is an addition to
the specified API surface.

**Amended by D17 (owner directive, 2026-11-30):** the public
`close()` this entry added no longer exists — `shutdown()` is the
only public termination operation, and the close protocol survives
only as an internal operation (destructor, `open` cleanup). The
concern that motivated (a) over (b) — a failed final flush must be
reportable — is met by `shutdown()`, which reports its errors and
is retryable on failure; see D17.

Affects: `07-public-api.md` section 1.

## D4. Buffer pool size configurability

**Question.** `Db::open(filepath)` has no size parameter, so the frame
count is the compiled-in default of 1,024 frames (4 MiB).

**Options.**
- (a) Fixed default only.
- (b) Add an options struct with a second open function:
  `Db::open_with_options(filepath, Options{ .frame_count = N })`,
  where `Options` is a plain struct with default member initializers,
  keeping `Db::open` as the default-options wrapper. This is the
  idiomatic C++ shape for growing an open API without breaking the
  required signature.
- (c) Read an environment variable at open.

**Recommendation:** (b): `Db::open` keeps the required signature as
the default-options wrapper, and tuning uses `Db::open_with_options`
with `Options{ .frame_count = N }` (default 1,024 frames). (c) is
rejected: hidden configuration in a library is a debugging trap.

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
`RangeScan`, which uses `[startKey, endKey)`, and matches the half-open
range convention idiomatic in C++, from iterator pairs to
`std::map` key ranges). (b) Inclusive `[start, end]`.

**Recommendation:** (a).

Affects: `03-b-link-tree.md` section 8, `07-public-api.md`,
`08-client-repl.md`.

## D7. REPL line editing — RESOLVED (by the std-only constraint)

**Question.** Which route gives the REPL line editing (history, cursor
movement)?

**Resolution.** None: plain `std::getline` input. Earlier versions of
this design left the question open because the client was allowed
third-party dependencies (a readline-style library was the recommended
route in one of them). The owner's current constraint (R2) covers the
client as well as the library, and the C++ standard library contains
no line-editing facility, so the question is closed by the constraint
itself. The REPL's command behaviour is identical; only interactive
comfort is reduced, which is acceptable for a development and
smoke-test tool, and scripted input over a pipe — how the end-to-end
tests drive the REPL — is unaffected.

Affects: `08-client-repl.md` section 5. No further action.

## D8. Torn-page recovery by full log replay

**Question.** If a DB page is torn by a power loss, the checksum
detects it but the page cannot be repaired from the WAL in the current
design (`05-wal-and-recovery.md` section 7). Because the WAL is never
truncated, a full replay of the log onto a fresh tree would rebuild the
entire logical content.

**Options.**
- (a) Accept the limitation (current design): `Db::open` returns an
  error result (`Error::Corrupt`) if recovery trips over a torn page.
- (b) Implement the rebuild fallback: on torn-page detection during
  recovery, construct a fresh DB file by replaying all committed
  transactions from the WAL in order, then continue. Cost: recovery
  time proportional to total history (already true of the analysis
  scan) plus a full tree rebuild; the code path is rarely exercised and
  would need its own crash tests.

**Recommendation:** (a) for the first implementation; revisit if the
store is ever used for data that matters beyond development.

**Decision (2026-11-29, Ryo's direction):** (b), with automatic
fallback, implemented as Phase 7. When `Db::open`'s recovery detects
a torn DB page — a meta page that fails to decode, a root page that
fails its checksum pre-check, or a checksum failure inside
recovery's redo/undo — the open does not fail: it builds a fresh DB
file beside the original (`<filepath>.rebuild`), replays the WAL's
valid prefix into it (committed transactions only, in log order —
the redo pass, with no undo phase, since losers never touch the
fresh tree), syncs it, atomically renames it over the original
(with a directory sync), and continues opening normally against the
rebuilt file. The rule's edges:

- The fallback engages only at open. A checksum failure during
  normal operation still returns `Error::Corrupt` to the caller.
- The WAL must certify a non-empty valid prefix
  (`valid_log_end > 0`); with an empty prefix the log attests no
  committed state, a rebuild could only fabricate an empty
  database, and the open returns `Error::Corrupt` — as it does for
  non-page corruption (file geometry, structural inconsistency in
  a checksum-valid meta page) and for a missing WAL file.
- The rebuilt database is exactly the committed state of the
  valid prefix — the same bound normal recovery guarantees.
- The original file is never modified in place, a crash before
  the rename leaves it untouched for a retry, and the WAL is
  neither rotated nor truncated: appends continue into the same
  log, and rebuilt pages carry the redo pass's record-end LSNs.

The full specification is `05-wal-and-recovery.md` section 7,
rewritten by the same change from "known limitation" to the
rebuild procedure.

Affects: `05-wal-and-recovery.md` section 7.

## D9. Group commit

**Question.** Should concurrent committers be explicitly batched into
one fsync?

**Options.** (a) No explicit batching (current design): flushers
serialize on the log manager's flush mutex behind the durable
watermark, and a flush often carries several transactions' records
along incidentally. (b) A short batching window
or a dedicated flusher thread (which would also break the
no-library-spawned-threads rule of `01-architecture.md` section 3).

**Recommendation:** (a). The incidental batching captures most of the
benefit at none of the complexity; measure before optimizing.

Affects: `05-wal-and-recovery.md` section 4.

## D10. WAL file naming

**Question.** The requirement says JomoDB creates the DB file and a log
file, without naming the log file. The design uses `filepath + ".wal"`.

**Options.** (a) `filepath + ".wal"` (current design; formed by
appending `".wal"` to the path string). (b) A fixed name in the
same directory derived differently (e.g. `filepath` is a directory
containing `data` and `wal` files) — rejected: `Db::open` takes a file
path in the requirement's wording ("filepath"), so the two-file layout
keeps the path semantics literal.

**Recommendation:** (a).

Affects: `02-files-and-pages.md` section 1, `07-public-api.md`.

## D11. Error reporting shape (C++-specific)

**Question.** How are failures reported?

**Decision (2026-11-29, Ryo's direction):** adopt the standard
type — every fallible function returns
`std::expected<T, ErrorState>`, where `ErrorState` is the design's
error payload: the public `enum class Error` carrying the fixed
taxonomy, plus the OS `std::error_code` preserved alongside for
`Error::Io` (`07-public-api.md` section 3). The payload survives
the adoption unchanged, so no diagnostic information is lost:
`std::expected<T, Error>` alone would not carry the pair, but
`std::expected<T, ErrorState>` does. Callers still check
explicitly — the taxonomy is routine control flow (see option (d)
below), and the no-exceptions discipline for expected failures
stands.

History, briefly: the decision was originally framed under a
self-imposed "C++22-era feature ceiling" that treated
`std::expected` as forgone, and a minimal hand-written `Result<T>`
over `std::variant<T, ErrorState>` was implemented instead. When
the language designation was corrected to C++23 on 2026-11-29, the
hand-written type was first retained on its merits; Ryo then
directed the migration to `std::expected` the same day, and this
decision records that adoption. Both earlier positions are
superseded.

**Options.**
- (a) `std::expected<T, ErrorState>` (decided, see above). The
  standard value-or-error type with the design's own payload; the
  interface (`has_value`, `value`, `error`) is the one the
  hand-written type modelled, so call sites read the same, with
  `.error()` yielding the whole `ErrorState` (`.error().error` is
  the taxonomy code, `.error().os_error` the preserved OS error).
- (b) A minimal hand-written `Result<T>` class template over
  `std::variant<T, ErrorState>` (the original implementation,
  superseded). It worked, but it re-implements a standard type to
  carry a payload the standard type carries equally well.
- (c) A plain status enum returned from every function, with results
  delivered through out-parameters (the RocksDB `Status` style).
  Simple and C-like, but value-returning operations (`get`,
  `scan_range`, `begin`) all grow out-parameters, an ignored status is
  easy and silent, and composing calls is noticeably clumsier.
- (d) Exceptions as the primary mechanism. Idiomatic in much C++
  code, but most of this taxonomy is routine control flow, not
  exceptional conditions: `NotFound` is an ordinary answer, and
  `TxAborted` is the *expected* outcome of contention under no-wait.
  Making them exceptions also puts a burden on every throw path to
  have completed the rollback protocol before unwinding. (The library
  does not throw for expected failures under any option; note that
  `std::bad_alloc` can still escape from allocations — it is not
  representable in the taxonomy and no option changes that.)

**Recommendation:** (a).

Affects: `07-public-api.md` section 3, `01-architecture.md` section 5,
all call sites.

## D12. Db handle sharing model (C++-specific)

**Question.** How do callers hold and share the database handle, and
how do `Tx` objects relate to it?

**Options.**
- (a) `Db` is a small copyable handle wrapping
  `std::shared_ptr<DbInner>`; its member functions are `const`;
  thread-safety comes from internal synchronization (a documented
  contract, `07-public-api.md` section 4); a `Tx` owns a
  `std::shared_ptr<DbInner>` plus its own state, so a `Tx` never
  depends on the lifetime of the `Db` object it was begun from and
  can outlive that handle (its operations then return
  `Error::DbClosed` once the database is closed). This is the current
  design (`01-architecture.md` section 7).
- (b) `Tx` holds a raw pointer / reference back to the `Db` object.
  Zero reference counting, but C++ has no borrow checker to police
  the lifetime: destroying the `Db` first leaves the `Tx` dangling,
  and `close` while transactions are outstanding has to be policed at
  runtime anyway (a reference does not exclude it), so the registry
  and the closed flag are still needed — the raw pointer buys less
  than it appears to, at real risk.
- (c) `Db` member functions take the handle by unique ownership /
  non-const access (single-threaded handle, like a plain connection
  object). Rejected outright: R17 requires concurrent transactions
  from multiple threads against one database.

**Recommendation:** (a).

Affects: `01-architecture.md` sections 2 and 7, `07-public-api.md`
section 4.

## D13. Should commit/rollback consume the Tx? (C++-specific)

**Question.** Do `commit`/`rollback` behave as ordinary member
functions (current design), or as consuming operations?

**Options.**
- (a) Ordinary member functions with runtime state checks (current
  design). Calls after the terminal transition return
  `Error::TxNotActive` at runtime, exactly as the specified contract
  states. Uniform, and matches the fact that a `Tx` can also become
  finished *without* the caller calling commit/rollback (a forced
  abort inside `put`), so runtime state checks exist regardless.
- (b) Consuming member functions via `&&`-ref-qualification
  (`std::expected<void, ErrorState> commit() &&`): the C++ analogue of a by-value
  consuming method — use-after-finish on the success paths becomes a
  compile error. But the forced-abort path still leaves a
  live-but-dead `Tx` value in the caller's hands, so `TxNotActive`
  and the state field cannot be eliminated — the type-level win is
  partial, and it makes the API asymmetric (two methods callable
  only on rvalues, four callable normally), which surprises callers.

**Recommendation:** (a), for uniformity and fidelity to the specified
post-finish contract. Revisit if a future API revision drops the
`TxNotActive` requirement.

Affects: `07-public-api.md` section 2.

## D14. Spelling of the delete operation — RESOLVED (by the language)

**Question.** The requirement-level operation is `Delete`; what is the
C++ member function called?

**Resolution.** `Tx::delete_`, with a trailing underscore. `delete` is
a C++ keyword and cannot name a member function, so the exact
snake_case spelling used by the other operations is unavailable.
Alternatives considered: `erase` (the standard containers' removal
verb — idiomatic, but a gratuitous rename of a requirement-level
operation) and `Delete` (breaks the naming convention of the rest of
the API). `delete_` stays closest to the specified name while being
legal C++. The REPL command remains `del`, as before.

Affects: `00-overview-and-requirements.md` section 2.5,
`07-public-api.md` section 2, `08-client-repl.md` section 3. No
further action.

## D15. Concurrency granularity for throughput — RESOLVED (owner directive, 2026-11-29)

**Question.** Are the granularity choices of the concurrency design —
lock granularity, the lock manager's internal structure, latch scope
and descent protocol, WAL append serialization — fixed requirements,
or implementation freedom?

**Resolution.** Fixed by owner directive (2026-11-29): JomoDB's
internals are to be designed and implemented with entry-level locks
and fine-grained latches so that concurrent transactions achieve
throughput. The design therefore specifies, and the implementation
must preserve:

- Locks are logical and entry-level: one lock per key, with no
  page-level or table-level lock modes in the lock manager
  (`06-transactions-and-locking.md` section 2.1).
- The lock table is striped — `LOCK_STRIPES` stripes (default 64, a
  tunable compile-time constant), each guarded by its own mutex — so
  transactions locking disjoint keys do not contend on lock-manager
  internals (`06-transactions-and-locking.md` section 2.2).
- Latches are per page only; there is no tree-wide latch. Descent
  uses latch coupling: shared latches on ancestors for readers and
  writers alike, an exclusive latch only on the target leaf, and
  exclusive ancestor latches only briefly during separator posting
  and root installation. The root page ID is guarded by a dedicated
  latch held only to read or swap the ID (`03-b-link-tree.md`
  sections 3, 5, 6; `01-architecture.md` section 4).
- The buffer pool mutex covers O(1) metadata only — never disk I/O,
  never latch acquisition; the Clock sweep is the single
  frame-count-bounded exception to the O(1) summary
  (`04-buffer-pool.md` section 2).
- WAL appends reserve their offset and copy in under a brief append
  mutex; syncs happen at commit, under the WAL rule, and at close —
  batched incidentally across concurrent committers, never per append
  (`05-wal-and-recovery.md` section 4; see also D9).
- The page allocator's single brief mutex is accepted as-is:
  allocation is off the hot path (`02-files-and-pages.md` section 6).
- The claim is measured, not asserted: Phase 4 of the implementation
  plan includes a throughput benchmark whose disjoint-key workload
  must scale near-linearly with thread count up to the core count
  (`09-implementation-plan.md`, Phase 4).

Affects: `01-architecture.md` sections 1–3, `02-files-and-pages.md`
section 6, `03-b-link-tree.md` sections 1, 3, 5, 6, 8,
`04-buffer-pool.md` section 2, `05-wal-and-recovery.md` section 4,
`06-transactions-and-locking.md` sections 2 and 5,
`09-implementation-plan.md` Phases 2–4. No further action.

## D16. Second target platform: AArch64 macOS — RESOLVED (owner directive, 2026-11-29)

R3 originally fixed the platform as x64 Linux only. At the owner's
direction (2026-11-29) AArch64 macOS is a supported target alongside
x64 Linux, with the same durability and format guarantees:

- The POSIX surface the design uses (D2) is shared: positioned
  `pread`/`pwrite`, `fsync`, directory sync after rename. The one
  non-portable call is `::fdatasync`, which Darwin does not have
  (the Phase 0 smoke test's direct `::fdatasync` check is
  platform-shaped for the same reason).
- Darwin's `::fsync` does not flush the drive's volatile write
  cache, so on macOS both `File::sync` and `File::sync_data` use
  `fcntl(F_FULLFSYNC)` — the barrier Darwin's fsync(2) documents
  for data-integrity-critical applications — falling back to
  `::fsync` on filesystems that do not support it (EINVAL /
  ENOTSUP). The WAL rule of `05-wal-and-recovery.md` and the
  shutdown certificate of `07-public-api.md` section 1 therefore
  mean the same on both platforms (`src/file.cpp`, `sync_fd`).
- No format port is needed: both targets are little-endian, and
  every on-disk integer has a fixed width (02 section 1). CRC-32C
  is a table-based software implementation with no ISA intrinsics
  (`src/crc32c.hpp`), so a DB/WAL file pair is interchangeable
  between the two platforms.

Affects: `00-overview-and-requirements.md` R3 and section 1,
`02-files-and-pages.md` section 1, README (Requirements),
`src/file.cpp` / `src/file.hpp`. Verification is the full test
suite on each platform (Phase 8 of TODO.md).

## D17. Public termination is shutdown() alone — RESOLVED (owner directive, 2026-11-30)

The API originally grew two termination operations (D3): `close()`,
the plain flush-and-release, and `shutdown()`, the verified graceful
protocol that appends the Checkpoint record but deliberately left
the files open for `close()` to release. At the owner's direction
(2026-11-30) the surface is unified:

- `shutdown()` is the only public termination operation. The public
  `close()` is removed from `Db` (and from the Lean port's public
  `Db` API).
- `shutdown()` gains the file release as its final step, on the
  clean-success path only: after the Checkpoint record is appended
  and flushed (or the pre-existing first-error semantics end the
  protocol), a successful shutdown closes both files and marks the
  instance fully closed, so the internal state's destructor never
  flushes to already-closed files. A failed shutdown leaves the
  files open and stays retryable, exactly as before; a successful
  one stays idempotent.
- The close protocol survives as an internal operation — private
  on the internal state, run by its destructor and by `open`'s
  failure cleanup (and, in the Lean port, by the same internal
  paths). The former `shutdown`-after-`close` asymmetry disappears
  with the public `close`.

Nothing about durability changes: shutdown was already a superset
of close's flush-and-sync work, and recovery's outcome is the same
whether the last session ended by shutdown, by destruction, or by
a crash.

Affects: `07-public-api.md` section 1 (and the D3 entry above),
`01-architecture.md` section 7, `06-transactions-and-locking.md`
section 1, `08-client-repl.md` sections 1 and 2, README (the
example and the repository layout), `include/jomodb/jomodb.hpp`,
`src/db_inner.*`, the REPL, and the test suite (the
close/shutdown matrix tests are reworked as shutdown-only tests).

## D18. Recovery starts replay at the last checkpoint — RESOLVED (owner directive, 2026-11-30)

Recovery originally replayed the WAL in full: the analysis scanned
from offset 0 and so did the redo pass, and Checkpoint records were
explicitly not an input to recovery (`05-wal-and-recovery.md`
section 6, pre-amendment). At the owner's direction (2026-11-30)
the normal recovery path starts its replay at the last checkpoint:

- Analysis still scans the whole valid prefix — `valid_log_end`,
  the transaction-ID seed, and the committed/loser sets are
  computed exactly as before — and additionally records
  `last_checkpoint_lsn`, the offset of the last valid Checkpoint
  record (0 when there is none).
- `run_recovery`'s redo pass, and its collection of undo facts,
  cover only records at LSN >= `last_checkpoint_lsn`. The D8(b)
  rebuild path (`replay_committed`) always starts at 0: the fresh
  file it builds holds none of the pre-checkpoint state. Both
  paths share the one redo-pass implementation, parameterized by
  the start offset.
- Soundness: a Checkpoint record is appended only by `shutdown`,
  after every active transaction was aborted (their Abort records
  precede it) and the DB file was synced through the record's own
  LSN. No transaction spans a checkpoint, the transaction table
  is empty there, and all pre-checkpoint effects are durable in
  the DB file — so the post-checkpoint segment replays against a
  certified base, and the recovered state is identical to a full
  replay's.
- Documented consequence: open-time torn-page detection narrows.
  Pages that only pre-checkpoint redo would have read are no
  longer read at open, so a torn page there surfaces as
  `Error::Corrupt` at first access rather than triggering the
  open-time D8(b) rebuild. The rebuild still triggers on meta
  decode failure, root pre-check failure, and any
  `Error::Corrupt` out of the (shortened) replay — and always
  replays the full log, so pre-checkpoint committed data is
  recovered by it exactly as before.

Affects: `05-wal-and-recovery.md` sections 1, 2, 5, 6, 7,
`src/recovery.*`, `src/db_inner.cpp` (the shutdown step-3
comment), the Lean port's `Recovery.lean`, and the test suites of
both implementations (checkpoint-start correctness, a crafted-WAL
discriminator that pre-checkpoint records are not replayed, and a
torn-page-with-checkpoint rebuild test).

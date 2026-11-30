# JomoDB Lean port — porting notes

The C++23 implementation in `../src` and `../include` is the ground
truth; the design documents in `../jomodb-design/` explain intent
and record decisions D1–D16. This file records the module mapping
and every deliberate deviation from the C++ semantics, with reasons.
The governing instruction is to preserve the original semantics as
far as possible: anything not listed here is intended to behave
exactly as the C++ does.

## Module mapping

| C++ | Lean | Notes |
|---|---|---|
| `include/jomodb/jomodb.hpp`, `src/jomodb.cpp` | `JomoDB/Api.lean` (+ `Db`, `Tx`) | Api carries the taxonomy, `ErrorState`, `Options`, `Entry`, constants. The `Db`/`Tx` operations live in `JomoDB/Db.lean` / `JomoDB/Tx.lean` because Lean needs `DbInner` defined before the handles; the C++ header forward-declares it. |
| `src/crc32c.hpp` | `JomoDB/Crc32c.lean` | Table-driven CRC-32C, byte-identical. |
| `src/page.hpp`, `src/page.cpp` | `JomoDB/Page.lean` | Byte-identical formats. |
| `src/file.hpp`, `src/file.cpp` | `JomoDB/File.lean` | See P1. |
| `src/disk_manager.hpp/.cpp` | `JomoDB/DiskManager.lean` | |
| `src/buffer_pool.hpp/.cpp` | `JomoDB/BufferPool.lean` | |
| `src/tree.hpp/.cpp` | `JomoDB/Tree.lean` | |
| `src/log_record.hpp/.cpp` | `JomoDB/LogRecord.lean` | |
| `src/log_manager.hpp/.cpp` | `JomoDB/LogManager.lean` | |
| `src/lock_manager.hpp/.cpp` | `JomoDB/LockManager.lean` | |
| `src/tx.cpp`, `src/tx_state.hpp` | `JomoDB/TxState.lean`, `JomoDB/Tx.lean` | `TxState` is its own module (it needs nothing from DbInner — see P3's note on the back-pointer). `tx.cpp`'s `Db::begin` and the `DbInner::close` / `DbInner::shutdown` protocols of `db_inner.cpp` also live in `Tx.lean`, because they need the abort procedure and Lean imports are acyclic. |
| `src/db_inner.hpp/.cpp` | `JomoDB/Db.lean` + `JomoDB/Open.lean` | `Db.lean` is the DbInner state and its allocator / root / registry operations plus the `Db` handle type; the create / open-existing / D8(b) rebuild paths of `db_inner.cpp` and the `Db::open` dispatch of `jomodb.cpp` live in `Open.lean` (they need Recovery, which needs Db). |
| `src/recovery.hpp/.cpp` | `JomoDB/Recovery.lean` | |
| `src/cli/main.cpp` | `Cli/Main.lean` (`jomodb-cli`) | Lean's compiled `main` receives the argument list without the program name (verified empirically on this toolchain), so `argc != 2` is `args.length != 1`. The prompt decision uses the shim's `::isatty` binding (see P1/P6). |

Tests: `../tests/*.cpp` → `Test/*Test.lean`, run by the
`jomodb-test` executable with counted checks ("N checks, M
failures"), mirroring the C++ `CHECK` macro discipline.
`../tests/repl_test.cpp` → `Test/ReplTest.lean` (drives the real
CLI binary as a subprocess; see P4) and
`../tests/concurrency_test.cpp` → `Test/ConcurrencyTest.lean`
in the reduced form of P5.

## Representation choices (semantics preserved)

- **Page images are pure values.** The C++ `TreePage` is a mutable
  view over a caller-owned 4 KiB image; the Lean `TreePage`
  operations are pure functions `ByteArray → ByteArray` (mutators
  return the updated image). Byte formats are identical, so pages
  written by either implementation are interchangeable. The buffer
  pool's frames hold the mutable reference, as in the C++.
- **Insert failure is `Option`.** The C++ page insert returns
  `bool` for "does not fit even after compaction"; the Lean insert
  returns `Option PageImage` (`none` = does not fit), keeping "page
  full" out of the error taxonomy at this layer, exactly as the C++
  comment in `page.hpp` prescribes.
- **Keys and values are `ByteArray`.** The C++ API takes keys as
  `std::string_view` / `std::string` (UTF-8 byte strings, validated
  at runtime) and values as byte spans. Lean `ByteArray` is the same
  byte-string model; UTF-8 validation happens at the same API
  boundary points and key comparison is the same unsigned bytewise
  lexicographic order (02 section 4).
- **`ErrorState.osError` is an `Int`.** The C++ payload is a
  `std::error_code`; on the POSIX targets (D2) its value is the
  `errno`. The Lean payload preserves that integer (0 when the
  error is not `Error.Io`, matching the C++ default-empty code).

## Deviations

### P1 — The File layer wraps the platform C interface (as in D2)

Lean's standard library cannot express this layer at all:
`IO.FS.Handle` has no seek (so no positioned reads/writes) and no
`fsync`/`fdatasync`. The C++ design already anticipates exactly
this situation — ISO C++ has no fsync or portable descriptors
either, so decision D2 confines the platform C interface to one
class, `File`. The port does the same: `native/posix_io.c` is a
small C shim, compiled into the package through Lake's
`extern_lib` mechanism and bound only from `JomoDB/File.lean`,
providing the very operations the C++ `File` wraps (`::open`,
`::close`, `::pread`, `::pwrite`, `::fsync`, `::fdatasync`,
`::fstat`) plus `::rename` and a directory fsync for the D8(b)
rebuild swap. Everything above the File layer is pure Lean.

Consequences: positioned I/O and the durability barriers are
*exact* — unlike a pure-`IO.FS.Handle` approximation, no
durability gap remains (the JisakuDB Lean port, which stayed
pure-Lean, had to document an fsync gap; this port does not have
one). The costs are a C compiler at build time and a Linux target:
the macOS `F_FULLFSYNC` branch (D16) is platform-specific to the
C++ and is not ported; the shim uses the Linux calls, matching the
C++'s Linux branch.

Two smaller File-layer differences remain. (a) There is no RAII
destructor in Lean, so `File.close` is explicit (the Db close
protocol and the tests call it, as they call the C++ `close`);
a descriptor never closed is released by the OS at process exit.
(b) `ErrorState.osError` preserves the `errno` integer, as in the
C++ (see Representation choices). The shim also binds
`::isatty` (used only by the REPL for its prompt decision; see
P6) — a query, not a file operation, in the same binding style.
It also binds a test-only pair, `jomo_posix_cap_fsize` /
`jomo_posix_restore_fsize` (RLIMIT_FSIZE get/set, exposed from
`File.lean` as `capFileSize`/`restoreFileSize`), used solely by
the log/tx/shutdown tests for fault injection — the same
technique as the C++ tests; no library code calls them.

### P2 — The tree is parameterized over an operations record

The C++ `Tree` holds a `DbInner&`; Lean imports are acyclic, and
the Db layer needs the tree, so `Tree` cannot reference `DbInner`.
Instead `JomoDB/Tree.lean` defines `Tree.Env`, a small record of
exactly the DbInner operations tree.cpp uses — the buffer pool,
`rootPageId`, `allocatePage`, `swapRoot`, `isClosed` — and the
tree operations run over a `Tree` wrapping that record. `Db.lean`
(M4) builds the record from the real DbInner, so observable
semantics are unchanged.

The tree tests' fixture is correspondingly a test-side
mini-DbInner (DiskManager + BufferPool + locked meta state)
providing the same `Tree.Env`, with `DbInner::create`'s initial
meta values (page_count 2, root_page_id 1). Its reopen path reads
the meta page back directly; the WAL is empty for tree-only use,
so no recovery runs there — the production open path, with
recovery, is M4's.

### P3 — Tx has no destructor in Lean (no RAII)

The C++ `Tx` is move-only RAII: destroying a still-active `Tx`
rolls it back (`~Tx` runs the abort procedure and unregisters
the state from DbInner's live-transaction registry). Lean has
no destructor, so a dropped active `Tx` is *not* rolled back at
drop time. Its state stays registered (and its locks held) until
`Db.close` / `Db.shutdown` force-rolls back every registered
active transaction — which is exactly the C++ close protocol's
job — or, if the process exits first, until recovery finishes
the loser's undo from the WAL at the next open (06 section 4).
Callers must therefore commit or roll back explicitly; relying
on scope exit is not available. The C++ `TxState.db`
back-pointer is likewise absent: the `Tx` handle pairs the
`DbInner` with an `IO.Ref TxState`, and the transaction
operations take the inner explicitly. Observable semantics are
unchanged apart from the drop-time rollback itself; the
`destructor_rolls_back` test is adapted accordingly (abandon the
handle, then let `Db.close`'s force-rollback abort it, and check
the same end state).

### P4 — The REPL test's kill is SIGTERM, not SIGKILL

`Test/ReplTest.lean` drives the real `jomodb-cli` binary as a
subprocess through Lean core's `IO.Process` (piped
stdin/stdout/stderr via `IO.Process.spawn`; `IO.Process.output`
for the run-to-completion sessions). All transcripts are
byte-exact, including the invocation-failure stderr lines. The
one deviation is the kill scenario: `IO.Process.Child.kill`
sends SIGTERM — Lean core offers no SIGKILL — whereas
`repl_test.cpp` uses `kill(pid, SIGKILL)`. The CLI installs no
SIGTERM handler, so the process dies without running its
shutdown path, which is the observable property the scenario
checks (restart shows the uncommitted key absent and the
committed key intact, under a `(recovered)` banner). The C++
test's assertion that the child died *by SIGKILL specifically*
(`WIFSIGNALED && WTERMSIG == SIGKILL`) has no analogue and is
not checked; the exit code of a signal-killed child is likewise
not asserted.

### P5 — The concurrency test is the specified reduced form

`../tests/concurrency_test.cpp` is a multi-scenario suite
(stress / contention / storm / logmt). `Test/ConcurrencyTest.lean`
implements only the reduced load check specified for this port:
8 dedicated tasks × 250 transactions against one shared Db,
each transaction a get-then-put (read-modify-write under
SS2PL-NoWait, aborted transactions retried whole) on one of 4
shared keys plus a write to a task-private key, with versioned
text values `t<task>:<seq>`. Verification: a lock-protected
history records each successful commit's (key, task, seq),
tagged with a commit index taken under the history lock just
before committing; for each shared key the final stored value
must equal the value of the history entry with the largest
index for that key (index order is commit order per key — a
second writer cannot take the key's exclusive lock until the
first writer's commit has finished and released it), each
private key must hold its owner's final sequence, the total
commit count must equal the sum over tasks, and all of it is
re-verified after close + reopen. The C++ binary
counter-encoding of values (24-byte counter/writer/tombstone
records) and its gapless-{1..N} counter check are not carried
over: the reduced form's (task, seq) versioning and
last-committed-write rule are the corresponding witnesses for
this workload, in which every key's writes are totally ordered
by the key lock. The contention, storm, and logmt scenarios are
not ported; the log manager's concurrent-append/flush behaviour
is covered in-process by `Test/LogTest.lean`'s overlap rounds,
and buffer-pool concurrency by `Test/BufferPoolTest.lean`'s
threaded tests.

### P6 — REPL line input and TTY detection in Lean terms

Two main.cpp mechanisms map onto Lean core as follows, with no
observable difference. (a) Line input: `std::getline` strips the
'\n'; Lean's `IO.FS.Stream.getLine` keeps it (verified
empirically on this toolchain), so the REPL strips one trailing
'\n' and then ONE trailing '\r' — main.cpp's CRLF tolerance —
before dispatch. EOF is getLine's empty return, as getline's
failure is in the C++. (b) The prompt: main.cpp tests
`::isatty(STDIN_FILENO)`; the REPL calls the POSIX shim's
`::isatty` binding (`JomoDB.posixIsatty`, P1) on fd 0. (Lean's
own `IO.FS.Stream.isTty` would also work; the shim binding was
chosen so the CLI's platform queries live in the same one place
as the library's, per D2.) `get`/`scan` output is written as raw
bytes through the stream, so non-UTF-8 values print
byte-faithfully as the C++ prints its byte strings.

### P7 — Test-suite notes collected (backoff, PRNG, crash model)

Three smaller adaptations, each also documented where it lives:

- *Abort backoff granularity* (`JomoDB/Tx.lean`): the abort
  procedure's BufferFull retry backs off in the C++ from 100 µs
  doubling to 2 ms; `IO.sleep` is millisecond-granular, so the
  Lean backoff starts at 1 ms and doubles to the same 2 ms cap.
  The 10-second deadline and the cap — the observable bounds —
  are unchanged.
- *Test PRNG streams* (`Test/TreeTest.lean`, `CrashTest.lean`,
  `WalFuzzTest.lean`): the C++ tests' `std::mt19937_64` /
  splitmix64 streams cannot be reproduced in Lean, so the
  randomized suites use a deterministic xorshift64* PRNG with
  the same seeds, op mixes, and scenario structure. The exact
  operation streams differ; the checked properties are the
  same. Round counts are reduced where the C++ count bought
  process-spawn coverage the in-process form gets cheaper
  (crash seeds 16 vs the C++ default 120 kill rounds; WAL-fuzz
  60 vs 150 rounds).
- *Crash model is in-process* (`Test/CrashTest.lean`): instead
  of forking a helper and killing it with SIGKILL, the port
  simulates a crash by abandoning the Db value without close or
  shutdown at chosen points. This is faithful because all file
  writes are direct syscalls and commit ends with a WAL fsync,
  so the files at the abandonment point hold exactly what a
  killed process would leave. One consequence: there is no
  "commit ACK lost" window in-process, so the checked model is
  exactly the committed prefix (the C++ check's
  model-or-model-plus-in-flight disjunction cannot arise);
  the mid-transaction crash points pin the atomicity half.
  Genuine process-kill coverage exists in `Test/ReplTest.lean`
  (P4).

### P8 — D8(b) recovery-trigger path does not flush before rebuilding

On the recovery-trigger path of a torn-page rebuild, the C++'s
failed first open flushes valid redo output into the original
DB file (the `DbInner` destructor runs its close protocol)
before the rebuild begins; the Lean failure path closes the
file handles without flushing. The end states converge — the
rebuild replays committed transactions from the WAL and redo
is idempotent — so this is an outcome-equivalent difference in
intermediate file contents only, recorded here for completeness.

## Addendum (2026-11-30): D17 / D18 applied to both implementations

After the port was completed, the owner directed two changes to
the C++ original and this port together (decisions D17 and D18 in
`jomodb-design/10-open-decisions.md`):

- **D17** — `shutdown` is the only public termination operation.
  The public `Db.close` is removed (the P2-era mentions above are
  superseded); `DbInner.close` remains as the internal protocol
  used by open-failure cleanup. A successful `Db.shutdown` now
  also closes the File handles as its final step; a failed one
  leaves them open and stays retryable, mirroring the C++.
- **D18** — recovery starts its replay at the last Checkpoint
  record: `analyzeWal` records `lastCheckpointLsn`, `runRecovery`
  passes it to the shared redo pass, and the rebuild path
  (`replayCommitted`) always passes 0. The soundness argument and
  the narrowed torn-page detection are in design doc 05.

Both suites gained the same tests (checkpoint-start correctness,
a crafted-WAL stale-replay discriminator, torn page + checkpoint
rebuild). Verified after the change: `lake build` green, full
suite 1,281,104 checks / 0 failures, and the cross-implementation
CLI check (identical output; byte-identical files for a
shutdown-terminated session) still passes.

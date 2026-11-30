# JomoDB — Lean 4 port

> Copy note (2026-12-01): this directory is a copy of the `lean/` tree of branch `openrouter-lene` at commit `4af2056c65e081bbb26975529a29ec43d3f92fbd`, placed on master at Ryo's direction. Development of that line continues on the branch; the only changes made in copying are the `lean/` → `lean-2/` self-reference fixes.

A Lean 4 port of JomoDB, the simple embedded on-disk key-value
store whose ground-truth implementation is the C++23 code in
`../src` / `../include`, specified by the design documents in
`../jomodb-design/` (decisions D1–D16). The port preserves the
C++ semantics — on-disk formats, WAL/recovery protocol,
SS2PL-NoWait locking, buffer pool, B-link tree — as far as
possible; every deliberate deviation is recorded in
[PORTING.md](PORTING.md).

## Layout

| Path | What |
|---|---|
| `JomoDB/` | The library: `Api` (error taxonomy, options, entry), `Page`, `File` (POSIX shim bindings), `DiskManager`, `BufferPool`, `Tree`, `LogRecord`, `LogManager`, `LockManager`, `TxState`, `Db`, `Tx`, `Recovery`, `Open` (create / open / D8(b) rebuild). Module-by-module mapping to the C++ files is in PORTING.md. |
| `Cli/Main.lean` | `jomodb-cli`, the REPL client (port of `src/cli/main.cpp`). |
| `Test/` | The behavioral test suite: one module per C++ test program, plus `ReplTest` (subprocess transcripts) and `ConcurrencyTest` (reduced multithreaded load check). |
| `native/posix_io.c` | The small POSIX C shim behind `JomoDB/File.lean` (positioned I/O, fsync/fdatasync, rename, directory fsync, isatty) — the one place the platform C interface is wrapped, exactly the role decision D2 assigns to the C++ `File` class. See PORTING.md (P1). |
| `PORTING.md` | Module mapping and every deviation from the C++. |
| `TODO-PORT.md` | Milestone progress log. |
| `TODO-PROOF.md` | The formal-proof plan, per-round progress, and the axiom audit log. |
| `PROOF_ABSTRACT_JA.md` | 証明の全体像（日本語・非専門家向け）: what is proved, what is not, and the theorem ↔ Lean module ↔ C++ file correspondence. |

## Toolchain

Pinned by `lean-toolchain`: **Lean v4.36.0** (Lake 5.0.0), via
elan. A C compiler is needed at build time for the POSIX shim.

```sh
export PATH="$HOME/.elan/bin:$PATH"
```

## Build

```sh
cd lean-2
lake build
```

This builds the library, the `jomodb-test` executable, and the
`jomodb-cli` executable (under `.lake/build/bin/`).

## Run the tests

Run from `lean-2/` (test scratch files go to
`.lake/test-scratch/`, and the REPL suite locates `jomodb-cli`
as a sibling of the test binary):

```sh
./.lake/build/bin/jomodb-test
# prints "N checks, 0 failures" and exits nonzero on any failure
```

## Run the REPL

```sh
./.lake/build/bin/jomodb-cli <dbfile>
```

Opens (or creates) the database at `<dbfile>`, prints a
`(created)` / `(recovered)` banner, and reads one command per
line (`begin`, `put`, `get`, `del`, `scan`, `commit`,
`rollback`, `help`, `quit`). The prompt `jomodb> ` is shown
only when stdin is a terminal, so scripted input over a pipe
produces clean, byte-exact transcripts.

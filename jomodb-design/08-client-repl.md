# 08. Client Application (REPL)

## 1. Purpose and scope

A simple command-line client (`jomodb-cli`) that demonstrates and
exercises the library: open a database, insert entries, fetch entries,
delete entries, and run range scans, all from a REPL (R19). It is a
development and smoke-test tool, not a production interface. This client
alone may use a third-party library (R19) — see section 5.

The client links the `jomodb` library and keeps at most one `Db` open
and at most one `Tx` active at a time (the REPL is single-threaded;
concurrency is exercised by the library's tests, not by the REPL).

## 2. Invocation

```
jomodb-cli <dbfile>
```

Opens (or creates) the database at `<dbfile>` via `OpenDB`, prints a
one-line banner with the path and whether the database was created or
recovered, and enters the REPL. On exit it closes the `Db` cleanly.

## 3. Commands

Input is one command per line. Keys and values are typed as text; values
are stored as their UTF-8 bytes (the REPL is a text tool — binary values
are out of scope for it, though the library supports them). A value may
contain spaces: for `put`, everything after the key is the value.

| Command | Effect |
|---|---|
| `begin` | start a transaction (error if one is already active) |
| `put <key> <value...>` | `Tx.Put(key, value)`; requires an active transaction |
| `get <key>` | `Tx.Get(key)`; prints the value, or `(not found)` |
| `del <key>` | `Tx.Delete(key)`; prints `ok` or `(not found)` |
| `scan <start> <end>` | `Tx.ScanRange(start, end)`; prints one `key = value` line per entry, then a count line. `scan <start>` scans to the end of the tree; `scan` alone scans everything |
| `commit` | `Tx.Commit()` |
| `rollback` | `Tx.Rollback()` |
| `help` | print the command list |
| `quit` / `exit` | roll back any active transaction, close the DB, exit |

Behaviour rules:

- Data commands (`put`, `get`, `del`, `scan`) require an active
  transaction, because every access in JomoDB happens inside one (R14).
  Without one, the REPL prints `error: no active transaction (use
  'begin')` and does not implicitly start one — the point of the tool is
  to make transaction boundaries visible.
- Every library `Code` is printed verbatim in brackets when it is not
  `Ok`, e.g. `put` returning an abort prints
  `[TxAborted] transaction aborted and rolled back`. After a `TxAborted`
  the REPL notes that no transaction is active anymore.
- If the process receives EOF (Ctrl-D) with a transaction active, it
  rolls back before exiting, matching the library's drop semantics.
- Read-only usage is just `begin`, some `get`/`scan`, then `commit`
  (or `rollback` — equivalent for a read-only transaction).

## 4. Example session

```
$ jomodb-cli /tmp/fruit.db
JomoDB REPL — opened /tmp/fruit.db (created)
jomodb> begin
ok
jomodb> put apple red
ok
jomodb> put banana yellow
ok
jomodb> put cherry dark red
ok
jomodb> get apple
red
jomodb> scan a c
apple = red
banana = yellow
(2 entries)
jomodb> commit
ok
jomodb> begin
ok
jomodb> del banana
ok
jomodb> scan
apple = red
cherry = dark red
(2 entries)
jomodb> rollback
ok
jomodb> begin
ok
jomodb> get banana
yellow
jomodb> commit
ok
jomodb> quit
bye
```

## 5. Third-party library allowance

The REPL may use a third-party library (R19); the design uses it for
exactly one thing: line editing (history, cursor movement) at the
prompt, e.g. a readline-style package, or Mojo's Python interoperability
to reach Python's `readline` module. If no suitable package is available
for the pinned Mojo version, the fallback is plain standard-library
line input (`input()` equivalent) with no editing features — the REPL's
command behaviour is identical either way. The library proper never
depends on this choice. Which route to take is decision D7 in
`10-open-decisions.md`.

## 6. Acceptance behaviour

The client is considered working when the example session above runs
verbatim against a fresh database, when a second invocation on the same
file shows the committed data (persistence across processes), and when
killing the client mid-transaction (e.g. `kill -9` between `put` and
`commit`) followed by a restart shows the uncommitted change absent and
the previously committed data intact (end-to-end WAL recovery smoke
test).

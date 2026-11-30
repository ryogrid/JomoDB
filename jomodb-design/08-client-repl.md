# 08. Client Application (REPL)

## 1. Purpose and scope

A simple command-line client (`jomodb-cli`) that demonstrates and
exercises the library: open a database, insert entries, fetch entries,
delete entries, and run range scans, all from a REPL (R19). It is a
development and smoke-test tool, not a production interface. The
standard-library-only constraint (R2) covers the client exactly as it
covers the library: no third-party code anywhere — see section 5.

The client is the `jomodb-cli` executable target of the JomoDB CMake
project (`src/cli/main.cpp`); it links the `jomodb` library target and
keeps at most one `Db` open and at most one `Tx` active at a time
(the REPL is single-threaded; concurrency is exercised by the library's
tests, not by the REPL).

## 2. Invocation

```
jomodb-cli <dbfile>
```

Opens (or creates) the database at `<dbfile>` via `Db::open`, prints a
one-line banner with the path and whether the database was created or
recovered, and enters the REPL. On exit it shuts the `Db` down
cleanly (`Db::shutdown`).

## 3. Commands

Input is one command per line. Keys and values are typed as text; values
are stored as their UTF-8 bytes (the REPL is a text tool — binary values
are out of scope for it, though the library supports them). A value may
contain spaces: for `put`, everything after the key is the value.

| Command | Effect |
|---|---|
| `begin` | start a transaction (error if one is already active) |
| `put <key> <value...>` | `tx.put(key, value)`; requires an active transaction |
| `get <key>` | `tx.get(key)`; prints the value, or `(not found)` |
| `del <key>` | `tx.delete_(key)`; prints `ok` or `(not found)` |
| `scan <start> <end>` | `tx.scan_range(start, end)`; prints one `key = value` line per entry, then a count line. `scan <start>` scans to the end of the tree; `scan` alone scans everything |
| `commit` | `tx.commit()` |
| `rollback` | `tx.rollback()` |
| `help` | print the command list |
| `quit` / `exit` | roll back any active transaction, shut the DB down, exit |

Behaviour rules:

- Data commands (`put`, `get`, `del`, `scan`) require an active
  transaction, because every access in JomoDB happens inside one (R14).
  Without one, the REPL prints `error: no active transaction (use
  'begin')` and does not implicitly start one — the point of the tool is
  to make transaction boundaries visible.
- Every library error is printed by enumerator name in brackets when an
  operation fails (via `jomodb::to_string(Error)`), e.g. `put`
  returning an abort prints
  `[TxAborted] transaction aborted and rolled back`. After a
  `TxAborted` the REPL notes that no transaction is active anymore.
- If the process receives EOF (Ctrl-D) with a transaction active, it
  rolls back before exiting — explicitly, though the library's `Tx`
  destructor would do the same if the handle simply went out of scope.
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

## 5. Line input: standard library only

The std-only constraint (R2) covers the client, and the C++ standard
library has no line-editing facility — there is no readline analogue
in std, and third-party line-editing libraries are excluded by the
constraint. Line input is therefore plain `std::getline(std::cin,
line)`: no history, no cursor movement beyond what the terminal
itself provides. This is a deliberate consequence of the owner's
constraint, recorded as decision D7 in `10-open-decisions.md` (which
earlier designs, written when the client was allowed dependencies,
had left open). The REPL's command behaviour is unaffected: scripted
input over a pipe — which is how the end-to-end tests drive it — works
identically, and interactive use remains adequate for a smoke-test
tool.

## 6. Acceptance behaviour

The client is considered working when the example session above runs
verbatim against a fresh database, when a second invocation on the same
file shows the committed data (persistence across processes), and when
killing the client mid-transaction (e.g. `kill -9` between `put` and
`commit`) followed by a restart shows the uncommitted change absent and
the previously committed data intact (end-to-end WAL recovery smoke
test).

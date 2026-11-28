# 07. Public API

The API is specified in Mojo-flavoured pseudocode. Signatures follow R18;
every function returns a `Code` (section 3). Types: `String` for keys
(UTF-8, R12), `List[UInt8]` (a byte list) for values. All functions and
methods are thread-safe (section 4).

## 1. Opening and closing

```mojo
fn OpenDB(filepath: String) -> (Db, Code)
```

- Opens the database at `filepath` if it exists (running recovery first,
  `05-wal-and-recovery.md`), or initializes a new one if it does not
  (R18). The WAL file is `filepath + ".wal"`.
- On success returns the `Db` object and `Code.Ok`. On failure returns
  `Code.IoError` (files cannot be created/opened) or `Code.Corrupt`
  (exactly one of the two files exists, bad meta magic/version, or a
  torn page found during recovery).
- `Db` also has a `Close() -> Code` method (an addition to the required
  API, needed by any real program): it force-rolls-back any still-active
  transactions, writes back all dirty pages, fsyncs the DB file, flushes
  and fsyncs the WAL, and closes both files. After `Close`, every method
  on the `Db` and on its `Tx` objects returns `DbClosed`. Calling
  `Close` twice is harmless and returns `Ok`.

## 2. Transactions

```mojo
fn Db.Begin(self) -> (Tx, Code)

fn Tx.Put(self, key: String, val: List[UInt8]) -> Code
fn Tx.Get(self, key: String) -> (List[UInt8], Code)
fn Tx.Delete(self, key: String) -> Code
fn Tx.ScanRange(self, start: String, end: String) -> (List[Entry], Code)
fn Tx.Commit(self) -> Code
fn Tx.Rollback(self) -> Code

struct Entry { var key: String; var value: List[UInt8] }
```

Semantics per function:

- **Db.Begin**: always succeeds on an open `Db` (allocates a transaction
  ID and an empty `Tx`); returns `DbClosed` on a closed `Db`. Any number
  of `Tx` objects may be alive concurrently, used from any threads (R17).
- **Tx.Put**: inserts or overwrites (R18). Validates the key (non-empty,
  valid UTF-8, <= 1,024 bytes -> else `InvalidArgument` / `KeyTooLarge`)
  and the value (<= `MAX_VALUE_SIZE` guaranteed limit, with the
  per-operation limit of `02-files-and-pages.md` section 5 applied ->
  else `ValueTooLarge`). Takes the exclusive key lock; on conflict the
  transaction is rolled back and `TxAborted` is returned. On success the
  change is visible to this transaction immediately and to others only
  after commit (its X lock enforces this).
- **Tx.Get**: takes the shared key lock (conflict -> rollback +
  `TxAborted`). Returns `(value, Ok)` — a copy of the value bytes — or
  `(empty, NotFound)` if the key does not exist. An existing key with an
  empty value returns `(empty, Ok)`; the code distinguishes the two.
- **Tx.Delete**: takes the exclusive key lock (conflict -> rollback +
  `TxAborted`). Returns `Ok` if the key existed and was removed,
  `NotFound` if it did not exist (deleting an absent key is not an
  abort-worthy error; the transaction continues).
- **Tx.ScanRange**: returns all entries with `start <= key < end` in
  ascending key order (R18). An empty `end` string means "no upper
  bound" (scan to the end of the tree) — since the empty key is not a
  legal key, this overloads nothing. `start` must be a legal key or
  empty (empty `start` = from the first key). If `start >= end` (both
  non-empty), the result is an empty list with `Ok`. Shared locks are
  taken on returned keys as described in `06-transactions-and-locking.md`
  section 6; a conflict mid-scan rolls the transaction back, discards
  the partial result, and returns `TxAborted`. The result is a
  materialized list of copies; the caller owns it.
- **Tx.Commit**: appends the Commit record and flushes the WAL (the
  durability point). Returns `Ok` once the transaction is durable and
  its locks are released. If the flush fails, returns `IoError` and the
  transaction is aborted (its outcome is then decided by the WAL content
  at the next recovery — if the Commit record did reach the file intact,
  recovery treats it as committed; the caller cannot distinguish, which
  is the standard ambiguity of a failed commit and is stated here
  deliberately).
- **Tx.Rollback**: undoes the write set, appends an Abort record,
  releases locks, returns `Ok`. Rolling back an already-finished
  transaction returns `TxNotActive`.

Calling any `Tx` method after the transaction has finished (committed,
rolled back, or aborted) returns `TxNotActive`, except that `Get` /
`ScanRange` return `(empty, TxNotActive)`.

## 3. Return codes

```mojo
enum Code {
  Ok,            # success
  NotFound,      # Get/Delete of a non-existent key; transaction continues
  TxAborted,     # no-wait lock conflict: the transaction was rolled back (R16)
  TxNotActive,   # the Tx already finished (committed / rolled back / aborted)
  DbClosed,      # the Db is closed
  InvalidArgument, # empty key, malformed UTF-8, start/end misuse
  KeyTooLarge,   # key longer than 1,024 bytes
  ValueTooLarge, # value longer than the applicable limit (02-files-and-pages.md §5)
  BufferFull,    # no evictable buffer pool frame; the transaction was rolled back
  IoError,       # a file operation failed; the transaction (if any) was rolled back
  Corrupt,       # checksum failure / inconsistent files; at OpenDB or on a page read
}
```

Only `Ok` and `NotFound` leave an active transaction alive. Every other
code returned from a `Tx` method means the transaction is finished
(aborted and rolled back) — with the exception of the argument-validation
codes (`InvalidArgument`, `KeyTooLarge`, `ValueTooLarge`), which are
detected before any lock is taken or any change is made and therefore
leave the transaction active and untouched. This rule is part of the API
contract: a caller that sees `TxAborted`, `BufferFull`, `IoError`, or
`Corrupt` from a `Tx` method must start a new transaction to continue.

## 4. Thread-safety contract

- `Db` methods (`Begin`, `Close`) may be called from any thread at any
  time.
- Distinct `Tx` objects are fully independent and are expected to be used
  from different threads concurrently — that is the intended parallel
  mode (R17).
- A single `Tx` object is also internally synchronized (a per-`Tx` mutex
  serializes its method calls), so sharing one `Tx` between threads is
  safe in the mechanical sense; the operations simply take effect in
  mutex order. This is a safety net, not a programming model: one `Tx`
  per thread is the intended use.
- Values returned by `Get`/`ScanRange` are copies owned by the caller;
  no returned object aliases page memory, so callers can hold results
  across subsequent operations without pinning anything.

## 5. Usage example

```mojo
var (db, code) = OpenDB("/tmp/shop.db")
if code != Code.Ok: ... 

var (tx, _) = db.Begin()
code = tx.Put("apple", bytes_of("red"))
code = tx.Put("banana", bytes_of("yellow"))
var (val, gcode) = tx.Get("apple")        # (bytes_of("red"), Ok)
var (entries, scode) = tx.ScanRange("a", "b")   # [("apple", "red")]
code = tx.Commit()

var (tx2, _) = db.Begin()
code = tx2.Delete("apple")
code = tx2.Rollback()                     # "apple" survives

db.Close()
```

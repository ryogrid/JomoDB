# 07. Public API

The API is specified in Rust. The requirement-level operations of R18
map to idiomatic Rust names: `OpenDB` -> `Db::open`, `Db.Begin` ->
`Db::begin`, and the `Tx` operations to snake_case methods. Every
fallible function returns `Result<T, Error>` (section 3). Types: `&str`
for keys (UTF-8, R12), `&[u8]` for value inputs and `Vec<u8>` for
returned values. Thread-safety is expressed in the type system
(section 4): `Db` is `Send + Sync`, `Tx` is `Send` but not `Sync`.

## 1. Opening and closing

```rust
impl Db {
    pub fn open(filepath: impl AsRef<Path>) -> Result<Db, Error>;
    pub fn close(&self) -> Result<(), Error>;
}
```

- `Db::open` opens the database at `filepath` if it exists (running
  recovery first, `05-wal-and-recovery.md`), or initializes a new one
  if it does not (R18). The WAL file is `filepath + ".wal"`.
- On failure it returns `Err(Error::Io(..))` (files cannot be
  created/opened) or `Err(Error::Corrupt)` (exactly one of the two
  files exists, bad meta magic/version, or a torn page found during
  recovery).
- `Db::close` (an addition to the required API, needed by any real
  program — decision D3): force-rolls-back any still-active
  transactions, writes back all dirty pages, syncs the DB file,
  flushes and syncs the WAL, and closes both files. After `close`,
  every method on the `Db` and on its `Tx` objects returns
  `Err(Error::DbClosed)`. Calling `close` twice is harmless and
  returns `Ok(())`.
- If a `Db` is dropped without `close`, its `Drop` implementation
  attempts the same protocol on a best-effort basis and discards any
  error (a `Drop` cannot report one). Programs that care about the
  final flush being confirmed call `close`.

## 2. Transactions

```rust
impl Db {
    pub fn begin(&self) -> Result<Tx, Error>;
}

impl Tx {
    pub fn put(&mut self, key: &str, val: &[u8]) -> Result<(), Error>;
    pub fn get(&mut self, key: &str) -> Result<Vec<u8>, Error>;
    pub fn delete(&mut self, key: &str) -> Result<(), Error>;
    pub fn scan_range(&mut self, start: &str, end: &str)
        -> Result<Vec<Entry>, Error>;
    pub fn commit(&mut self) -> Result<(), Error>;
    pub fn rollback(&mut self) -> Result<(), Error>;
}

pub struct Entry {
    pub key: String,
    pub value: Vec<u8>,
}
```

Semantics per function:

- **Db::begin**: always succeeds on an open `Db` (allocates a
  transaction ID and an empty `Tx`); returns `Err(Error::DbClosed)` on
  a closed `Db`. Any number of `Tx` objects may be alive concurrently,
  used from any threads (R17).
- **Tx::put**: inserts or overwrites (R18). Validates the key
  (non-empty, <= 1,024 bytes -> else `Error::InvalidArgument` /
  `Error::KeyTooLarge`) and the value (<= `MAX_VALUE_SIZE` guaranteed
  limit, with the per-operation limit of `02-files-and-pages.md`
  section 5 applied -> else `Error::ValueTooLarge`). Key parameters
  are `&str`, so malformed UTF-8 cannot be passed at all — the
  `InvalidArgument` case for bad UTF-8 from the requirements is
  discharged by the type system. Takes the exclusive key lock; on
  conflict the transaction is rolled back and `Err(Error::TxAborted)`
  is returned. On success the change is visible to this transaction
  immediately and to others only after commit (its X lock enforces
  this).
- **Tx::get**: takes the shared key lock (conflict -> rollback +
  `Err(Error::TxAborted)`). Returns `Ok(value)` — an owned copy of the
  value bytes — or `Err(Error::NotFound)` if the key does not exist.
  An existing key with an empty value returns `Ok(vec![])`; the two
  cases are distinct.
- **Tx::delete**: takes the exclusive key lock (conflict -> rollback +
  `Err(Error::TxAborted)`). Returns `Ok(())` if the key existed and
  was removed, `Err(Error::NotFound)` if it did not exist (deleting an
  absent key is not an abort-worthy error; the transaction continues).
- **Tx::scan_range**: returns all entries with `start <= key < end` in
  ascending key order (R18), as an owned `Vec<Entry>`. An empty `end`
  string means "no upper bound" (scan to the end of the tree) — since
  the empty key is not a legal key, this overloads nothing. `start`
  must be a legal key or empty (empty `start` = from the first key).
  If `start >= end` (both non-empty), the result is an empty vector
  with `Ok`. Shared locks are taken on returned keys as described in
  `06-transactions-and-locking.md` section 6; a conflict mid-scan
  rolls the transaction back, discards the partial result, and returns
  `Err(Error::TxAborted)`. The result is materialized owned copies; no
  latch is held and no page memory is aliased after the call returns.
- **Tx::commit**: appends the Commit record and flushes the WAL (the
  durability point). Returns `Ok(())` once the transaction is durable
  and its locks are released. If the flush fails, returns
  `Err(Error::Io(..))` and the transaction is aborted (its outcome is
  then decided by the WAL content at the next recovery — if the Commit
  record did reach the file intact, recovery treats it as committed;
  the caller cannot distinguish, which is the standard ambiguity of a
  failed commit and is stated here deliberately).
- **Tx::rollback**: undoes the write set, appends an Abort record,
  releases locks, returns `Ok(())`. Rolling back an already-finished
  transaction returns `Err(Error::TxNotActive)`.
- **Dropping a `Tx`** that is still active rolls it back (see
  `06-transactions-and-locking.md` section 1). `Drop` cannot report
  errors; a rollback failure at drop time is silently left for recovery
  to finish, which is safe by the argument in
  `06-transactions-and-locking.md` section 4.

Calling any `Tx` method after the transaction has finished (committed,
rolled back, or aborted) returns `Err(Error::TxNotActive)`.

## 3. The error type

The C-style return codes of a language-neutral API become a single
public enum. Each variant corresponds to exactly one former code:

```rust
#[non_exhaustive]
#[derive(Debug)]
pub enum Error {
    /// Get/Delete of a non-existent key; transaction continues.
    NotFound,
    /// No-wait lock conflict: the transaction was rolled back (R16).
    TxAborted,
    /// The Tx already finished (committed / rolled back / aborted).
    TxNotActive,
    /// The Db is closed.
    DbClosed,
    /// Empty key, start/end misuse. (Malformed UTF-8 is impossible:
    /// keys are `&str`.)
    InvalidArgument,
    /// Key longer than 1,024 bytes.
    KeyTooLarge,
    /// Value longer than the applicable limit
    /// (02-files-and-pages.md section 5).
    ValueTooLarge,
    /// No evictable buffer pool frame; the transaction was rolled back.
    BufferFull,
    /// A file operation failed; the transaction (if any) was rolled back.
    Io(io::Error),
    /// Checksum failure / inconsistent files; at open or on a page read.
    Corrupt,
}

impl std::error::Error for Error { /* source() returns the io::Error for Io */ }
impl fmt::Display for Error { /* one line per variant */ }
impl From<io::Error> for Error { /* Error::Io */ }
```

The enum is `#[non_exhaustive]`: future variants may be added without
breaking callers, who must therefore keep a wildcard match arm. The
shape of this type is decision D11 in `10-open-decisions.md`.

Only `Ok` results and `Err(Error::NotFound)` leave an active
transaction alive. Every other error returned from a `Tx` method means
the transaction is finished (aborted and rolled back) — with the
exception of the argument-validation errors (`InvalidArgument`,
`KeyTooLarge`, `ValueTooLarge`), which are detected before any lock is
taken or any change is made and therefore leave the transaction active
and untouched. This rule is part of the API contract: a caller that
sees `TxAborted`, `BufferFull`, `Io(..)`, `Corrupt`, or `DbClosed`
from a `Tx` method must start a new transaction to continue.

## 4. Thread-safety contract

Thread safety is stated as trait bounds, and the compiler enforces it:

- `Db` is `Send + Sync`. Its methods (`begin`, `close`) take `&self`
  and may be called from any thread at any time; all shared state is
  behind the internal synchronization of `01-architecture.md`
  section 3. Share one `Db` across threads by reference, or wrap it in
  an `Arc<Db>` if shared ownership is needed.
- `Tx` is `Send` but not `Sync`. Distinct `Tx` objects are fully
  independent and are expected to be used from different threads
  concurrently — that is the intended parallel mode (R17). A `Tx` may
  be *moved* to another thread, but its methods take `&mut self`, so
  using one `Tx` from two threads at once does not compile; the former
  design's per-`Tx` mutex safety net is unnecessary in Rust, because
  the borrow checker provides the same guarantee statically. The
  `!Sync` bound itself is enforced by a `PhantomData<*mut ()>` marker
  field in `Tx` (`01-architecture.md` section 7): without it, `Tx`'s
  plain data fields would make it automatically `Sync`. (A caller
  who genuinely wants to share one transaction between threads can
  wrap it in a `Mutex<Tx>` itself.)
- Values returned by `get`/`scan_range` are owned copies; no returned
  object aliases page memory, so callers can hold results across
  subsequent operations without pinning anything.

## 5. Usage example

```rust
use jomodb::{Db, Error};

fn main() -> Result<(), Error> {
    let db = Db::open("/tmp/shop.db")?;

    let mut tx = db.begin()?;
    tx.put("apple", b"red")?;
    tx.put("banana", b"yellow")?;
    let val = tx.get("apple")?;                    // b"red"
    let entries = tx.scan_range("a", "b")?;        // [("apple", "red")]
    tx.commit()?;

    let mut tx2 = db.begin()?;
    tx2.delete("apple")?;
    tx2.rollback()?;                               // "apple" survives

    db.close()
}
```

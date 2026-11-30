# 07. Public API

The API is specified in C++23; all declarations are in namespace
`jomodb` (header `jomodb/jomodb.hpp`). The requirement-level operations
of R18 map to member functions that keep the design's snake_case
names: `OpenDB` -> `Db::open`, `Db.Begin` -> `Db::begin`, and the `Tx`
operations likewise. Every fallible function returns
`std::expected<T, ErrorState>` (section 3). Types: `std::string_view` for keys (UTF-8, R12 —
validated at runtime, since `std::string_view` carries no UTF-8
guarantee), `std::span<const std::byte>` for value inputs and
`std::vector<std::byte>` for returned values. Thread safety is a
documented contract (section 4): `Db` may be shared between threads;
a `Tx` may not.

## 1. Opening and closing

```cpp
class Db {
  public:
    static std::expected<Db, ErrorState> open(std::string_view filepath);
    static std::expected<Db, ErrorState> open_with_options(
        std::string_view filepath, const Options& options);
    std::expected<void, ErrorState> shutdown() const;
    // Db is a copyable handle (shared_ptr inside); all member
    // functions are const and thread-safe (section 4).
};

struct Options {
    std::size_t frame_count = 1024;  // buffer pool frames
};
```

- `Db::open` opens the database at `filepath` if it exists (running
  recovery first, `05-wal-and-recovery.md`), or initializes a new one
  if it does not (R18). The WAL file is `filepath + ".wal"`.
- `Db::open_with_options` is the same open with explicit options
  (decision D4): `Options` is a plain struct with default member
  initializers whose one field, `frame_count`, sets the buffer pool
  size (`04-buffer-pool.md` section 1). `Db::open` is the wrapper
  that uses the defaults.
- On failure it returns an error result: `Error::Io` (files cannot be
  created/opened) or `Error::Corrupt` (exactly one of the two files
  exists, or the files are inconsistent in a way the rebuild below
  does not cover). One failure is repaired instead of reported: if
  recovery detects a torn DB page (a meta page that fails to
  decode, a root page that fails its checksum, or an
  `Error::Corrupt` out of recovery's redo/undo), `open` automatically
  rebuilds the DB file by replaying the WAL's valid prefix into a
  fresh file and atomically swapping it in, then opens the rebuilt
  file (decision D8(b); the full procedure and its bounds are
  `05-wal-and-recovery.md` section 7). The rebuild is refused —
  and `Error::Corrupt` returned — when the WAL certifies no
  committed state (an empty valid prefix), so `open` never
  fabricates an empty database over a corrupt file.
- Termination is `Db::shutdown` alone (decision D17, superseding
  the two-operation surface of decision D3): there is no public
  `close`. An internal close protocol still exists — it
  force-rolls-back any still-active transactions, writes back all
  dirty pages, syncs the DB file, flushes the WAL, and closes both
  files — but it runs only from the internal state's destructor
  and from `open`'s failure cleanup, never as a public operation.
- `Db::shutdown` (graceful shutdown; an addition to the required
  API): the strict form of the closing protocol, in this order:
  (1) the `Db` enters the closing state — from this moment `begin`
  returns `Error::DbClosed`, no new transaction can start, and
  every `Tx` operation returns `Error::DbClosed`; (2) every
  still-active transaction is aborted by the ordinary procedure
  (Abort record, write-set undo, lock release — the
  `Tx::rollback` path); (3) the implementation verifies that no
  active transaction remains — a checked step, not an assumption;
  (4) all dirty pages are written back (the WAL rule applies as
  usual) and the DB file is synced; (5) a Checkpoint record
  (`05-wal-and-recovery.md` section 2) is appended to the WAL and
  the WAL is flushed, certifying the recovery point step 4
  reached; (6) the two files are closed. After a successful
  `shutdown` the DB file alone holds the full committed state,
  durable, the files are released, and using the database again
  means a fresh `Db::open`. The edge cases are part of the
  contract:
  - Idempotency: once a `shutdown` has succeeded, later calls
    return success without redoing the protocol. A *failed*
    `shutdown` returns the first error it encountered, leaves the
    `Db` in the closing state with the files still open, and may
    be retried; a retry re-runs the remaining steps and may append
    a further Checkpoint record. Step 6 belongs to the success
    path for exactly this reason: releasing the files is what
    would make a failure unretryable.
  - A `Tx` handle that `shutdown` aborted is finished; calling
    its methods returns `Error::DbClosed` (the closing state is
    reported before the transaction's own phase), and destroying
    the handle is safe.
  - On a poisoned `Db` (a latched WAL I/O error, section 2),
    `shutdown` still performs every step it can — the aborts, the
    verification, the flush attempt — and returns the error
    rather than claiming success. No Checkpoint record is written
    unless step 4 succeeded: a certificate for a flush that
    failed would be false, while a missing certificate costs only
    a longer replay at the next open (recovery starts further
    back, `05-wal-and-recovery.md` section 5).
- If the last `Db` handle is destroyed without `shutdown`, the
  internal state's destructor runs the internal close protocol on
  a best-effort basis and discards any error (a destructor cannot
  report one). Programs that care about the final flush being
  confirmed — and about the Checkpoint record — call `shutdown`.

## 2. Transactions

```cpp
class Db {
  public:
    std::expected<Tx, ErrorState> begin() const;
};

class Tx {
  public:
    Tx(Tx&&) noexcept;                    // move-only
    Tx(const Tx&) = delete;
    ~Tx();                                // rolls back if still active

    std::expected<void, ErrorState> put(std::string_view key,
                                        std::span<const std::byte> val);
    std::expected<std::vector<std::byte>, ErrorState> get(std::string_view key);
    std::expected<void, ErrorState> delete_(std::string_view key);
    std::expected<std::vector<Entry>, ErrorState> scan_range(
        std::string_view start, std::string_view end);
    std::expected<void, ErrorState> commit();
    std::expected<void, ErrorState> rollback();
};

struct Entry {
    std::string key;
    std::vector<std::byte> value;
};
```

(`delete_` is spelled with a trailing underscore because `delete` is
a C++ keyword and cannot name a member function; see decision D14.
The REPL command remains `del`.)

Semantics per function:

- **Db::begin**: always succeeds on an open `Db` (allocates a
  transaction ID and an empty `Tx`); returns `Error::DbClosed` on
  a closed `Db`. Any number of `Tx` objects may be alive concurrently,
  used from any threads (R17).
- **Tx::put**: inserts or overwrites (R18). Validates the key
  (non-empty, valid UTF-8, <= 1,024 bytes -> else
  `Error::InvalidArgument` / `Error::KeyTooLarge`) and the value
  (<= `MAX_VALUE_SIZE` guaranteed limit, with the per-operation limit
  of `02-files-and-pages.md` section 5 applied -> else
  `Error::ValueTooLarge`). Takes the exclusive key lock; on conflict
  the transaction is rolled back and `Error::TxAborted` is returned.
  On success the change is visible to this transaction immediately
  and to others only after commit (its X lock enforces this).
- **Tx::get**: takes the shared key lock (conflict -> rollback +
  `Error::TxAborted`). Returns the value — an owned copy of the value
  bytes — or `Error::NotFound` if the key does not exist. An existing
  key with an empty value returns success with a zero-length vector;
  the two cases are distinct.
- **Tx::delete_**: takes the exclusive key lock (conflict -> rollback
  + `Error::TxAborted`). Returns success if the key existed and was
  removed, `Error::NotFound` if it did not exist (deleting an absent
  key is not an abort-worthy error; the transaction continues).
- **Tx::scan_range**: returns all entries with `start <= key < end` in
  ascending key order (R18), as an owned `std::vector<Entry>`. An
  empty `end` string means "no upper bound" (scan to the end of the
  tree) — since the empty key is not a legal key, this overloads
  nothing. `start` must be a legal key or empty (empty `start` = from
  the first key); malformed UTF-8 in either bound is
  `Error::InvalidArgument`. If `start >= end` (both non-empty), the
  result is an empty vector with success. Shared locks are taken on
  returned keys as described in `06-transactions-and-locking.md`
  section 6; a conflict mid-scan rolls the transaction back, discards
  the partial result, and returns `Error::TxAborted`. The result is
  materialized owned copies; no latch is held and no page memory is
  aliased after the call returns.
- **Tx::commit**: appends the Commit record and flushes the WAL (the
  durability point). Returns success once the transaction is durable
  and its locks are released. If the flush fails, returns
  `Error::Io` and the transaction is aborted (its outcome is
  then decided by the WAL content at the next recovery — if the Commit
  record did reach the file intact, recovery treats it as committed;
  the caller cannot distinguish, which is the standard ambiguity of a
  failed commit and is stated here deliberately). Once a WAL I/O
  failure has occurred the database is poisoned: `Db::begin` and
  every further `Tx` operation fail with `Error::Io`, and only
  closing and reopening the database — which runs recovery over the
  surviving WAL — restores service.
- **Tx::rollback**: appends an Abort record, undoes the write set,
  releases locks, returns success. Rolling back an already-finished
  transaction returns `Error::TxNotActive`.
- **Destroying a `Tx`** that is still active rolls it back (see
  `06-transactions-and-locking.md` section 1). A destructor cannot
  report errors; a rollback failure at destruction time is silently
  left for recovery to finish, which is safe by the argument in
  `06-transactions-and-locking.md` section 4.

Calling any `Tx` method after the transaction has finished (committed,
rolled back, or aborted) returns `Error::TxNotActive`.

## 3. The error type and std::expected

The C-style return codes of a language-neutral API become a single
public enum class. Each enumerator corresponds to exactly one former
code:

```cpp
enum class Error {
    NotFound,        // Get/Delete of a non-existent key; transaction continues
    TxAborted,       // No-wait lock conflict: the transaction was rolled back (R16)
    TxNotActive,     // The Tx already finished (committed / rolled back / aborted)
    DbClosed,        // The Db is closed
    InvalidArgument, // Empty key, malformed UTF-8, start/end misuse
    KeyTooLarge,     // Key longer than 1,024 bytes
    ValueTooLarge,   // Value longer than the applicable limit (02-files-and-pages.md section 5)
    BufferFull,      // No evictable buffer pool frame; the transaction was rolled back
    Io,              // A file operation failed; the transaction (if any) was rolled back
    Corrupt,         // Checksum failure / inconsistent files; at open or on a page read
};

// The enumerator's name without the qualifier ("TxAborted"), for
// logging and for the REPL's bracketed error display.
const char* to_string(Error e) noexcept;
```

Fallible functions return the standard value-or-error type,
`std::expected<T, ErrorState>` (decision D11). Its error payload is
`ErrorState`, pairing the taxonomy code with the OS error preserved
alongside it — the pair `std::expected<T, Error>` would not carry by
itself — and explicit checking keeps expected failures out of the
exception channel entirely:

```cpp
// The error payload of every std::expected<T, ErrorState> return.
struct ErrorState {
    Error error;
    std::error_code os_error{};  // meaningful only when error == Error::Io
};
```

So `.error()` on a failed result yields the whole `ErrorState`:
`.error().error` is the taxonomy code and `.error().os_error` the
preserved OS error. Success is returned by implicit conversion from
the value (from `{}` for `std::expected<void, ErrorState>`), and
failure as `std::unexpected(ErrorState{...})`.

Calling `value()` on an error result (or `error()` on a value result)
is a contract violation by the caller; `std::expected` reports it by
throwing `std::bad_expected_access`. When the code is `Error::Io`,
the failing operation's `errno` is preserved as a `std::error_code`
inside the `ErrorState`, so no diagnostic information is lost by
collapsing OS errors into one enumerator. The enum is a plain `enum class`: it is a closed set
fixed by the requirements' taxonomy, and callers switching over it
should keep a `default` arm so that a future enumerator degrades
gracefully. The shape of this mechanism is decision D11 in
`10-open-decisions.md`.

Only success results and `Error::NotFound` leave an active
transaction alive. Every other error returned from a `Tx` method means
the transaction is finished (aborted and rolled back) — with the
exception of the argument-validation errors (`InvalidArgument`,
`KeyTooLarge`, `ValueTooLarge`), which are detected before any lock is
taken or any change is made and therefore leave the transaction active
and untouched. This rule is part of the API contract: a caller that
sees `TxAborted`, `BufferFull`, `Io`, `Corrupt`, or `DbClosed`
from a `Tx` method must start a new transaction to continue. One
refinement (Phase 3): the per-operation form of `ValueTooLarge`
(`02-files-and-pages.md` section 5) depends on the high key of the
leaf the key lands in, so it can only be detected after the key lock
is taken and the before-image read — still before any WAL record is
appended or any change is made. The transaction likewise stays
active; the only residue is the key lock, which strict 2PL would
have it hold until it ends in any case.

## 4. Thread-safety contract

C++ has no mechanism comparable to compile-time thread-safety traits:
nothing in the type system proves a class thread-safe or thread-hostile.
The contract below is therefore **documented**, and is enforced only
where the language allows (move-only `Tx`) — the rest is on the caller,
exactly as with the standard library's own containers.

- `Db` is thread-safe. Its member functions (`begin`, `shutdown`)
  are `const` and may be called from any thread at any time; all
  shared state is behind the internal synchronization of
  `01-architecture.md` section 3. Share one `Db` across threads by
  reference, or copy the handle (copies share the same internal
  state) if shared ownership is needed.
- `Tx` is **not** thread-safe. Distinct `Tx` objects are fully
  independent and are expected to be used from different threads
  concurrently — that is the intended parallel mode (R17). A `Tx` may
  be *moved* to another thread, but it must be used by one thread at a
  time: its member functions are non-const, no internal mutex
  protects it, and the deleted copy operations prevent accidental
  duplication of the handle — but the compiler cannot stop a caller
  from sharing a `Tx&` between threads. Doing so violates this
  contract, in the same way that concurrently mutating one
  `std::vector` from two threads violates the standard library's
  contract. (A caller who genuinely wants to share one transaction
  between threads wraps it in a `std::mutex` itself.)
- Values returned by `get`/`scan_range` are owned copies; no returned
  object aliases page memory, so callers can hold results across
  subsequent operations without pinning anything.

## 5. Usage example

```cpp
#include "jomodb/jomodb.hpp"

#include <cstdio>
#include <span>
#include <string>

static std::span<const std::byte> bytes_of(std::string_view s) {
    return std::as_bytes(std::span<const char>(s.data(), s.size()));
}

int main() {
    auto db_r = jomodb::Db::open("/tmp/shop.db");
    if (!db_r) return 1;
    jomodb::Db db = std::move(db_r).value();

    auto tx_r = db.begin();
    if (!tx_r) return 1;
    jomodb::Tx tx = std::move(tx_r).value();
    if (!tx.put("apple", bytes_of("red"))) return 1;
    if (!tx.put("banana", bytes_of("yellow"))) return 1;
    auto val = tx.get("apple");                 // "red"
    if (!val) return 1;
    auto entries = tx.scan_range("a", "b");     // [("apple", "red")]
    if (!entries) return 1;
    if (!tx.commit()) return 1;

    auto tx2_r = db.begin();
    if (!tx2_r) return 1;
    jomodb::Tx tx2 = std::move(tx2_r).value();
    if (!tx2.delete_("apple")) return 1;
    if (!tx2.rollback()) return 1;              // "apple" survives

    return db.shutdown() ? 0 : 1;
}
```

(The example checks every result and bails out with a bare status
for brevity; real callers would inspect `error().error` /
`error().os_error`.)

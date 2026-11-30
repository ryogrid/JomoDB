# 06. Transactions and Locking

## 1. Transaction lifecycle

A transaction is created by `Db::begin`, which allocates a transaction
ID from the `DbInner` atomic counter
(`std::atomic<std::uint64_t>`) and returns a `Tx`
object in state **active**. From active, exactly one terminal transition
happens:

- `tx.commit()` -> **committed**: append the Commit record, flush the
  WAL past it, release all locks, discard the write set.
- `tx.rollback()` -> **aborted**: for a transaction with a write
  set, append an Abort record (its end offset is the stamp the undo
  applies to the pages it dirties, section 4), undo the write set
  (section 4), and release all locks. A transaction with no write
  set appends no Abort record.
- A no-wait lock conflict, an `Error::BufferFull` from the buffer pool,
  or an I/O error during a data operation -> **aborted**, forced: the
  library performs the same steps as rollback immediately (R16), and the
  operation that triggered the abort returns an error result
  (`Error::TxAborted`) (or the specific I/O error) instead of its
  normal result.

Commit failure is the exception to forced rollback: if appending or
flushing the Commit record fails, `tx.commit()` marks the
transaction aborted and releases its locks, but runs no runtime
undo and leaves its changes applied in memory. The WAL content at
the next recovery decides the transaction's outcome. The failure
latches the log manager's sticky I/O error, so the `Db` is
poisoned: `Db::begin` fails with `Error::Io` and every operation
on a still-active transaction returns `Error::Io` until the
database is reopened.

After the terminal transition the `Tx` object is inert: every method on
it returns an error result (`Error::TxNotActive`). A `Tx` object is
never reused for a second transaction; `Db::begin` makes a new one. If
a `Tx` object is destroyed while still active (the owner forgot to
finish it), its destructor `~Tx()` rolls it back — an active
transaction must never leak locks. C++ destruction is deterministic
(it runs when the object goes out of scope, including during stack
unwinding), so this is a guarantee, not a best effort; the only ways a
`Tx` can escape its destructor are leaking the object (a heap-allocated
`Tx` that is never deleted) and process abort, and for those
`Db::shutdown` (and the internal close protocol behind it) also
force-rolls-back every still-active transaction it knows about:
`DbInner` keeps a registry of live transaction IDs for this
purpose.

## 2. The lock manager

### 2.1 What is locked

Locks are per **key** (the exact key byte string). There are no range
locks, no table locks, and no intention locks — the single namespace and
key-level granularity keep the lock table simple:

- `Get(key)`: **shared** lock on `key`.
- `Put(key, ...)`, `Delete(key)`: **exclusive** lock on `key`.
- `ScanRange(start, end)`: **shared** lock on each key actually returned,
  acquired as the scan visits it (see section 6 for the phantom
  consequence).
- Existence checks inside `Put`/`Delete` are covered by the exclusive
  lock on that key; no separate lock is taken for "the gap".

The granularity is the **entry**: one key is one lockable entry, and
the lock manager has no page-level or table-level lock modes at all —
a lock request names a key, never a page and never the whole
namespace. This is a throughput requirement (decision D15), not just
simplicity: transactions touching disjoint keys must not be serialized
by locking, and section 2.2 keeps the lock manager's own internals
from serializing them either.

### 2.2 Lock table (striped)

The lock table is **striped**, so the lock manager is not itself a
global bottleneck (decision D15). It is an array of `LOCK_STRIPES`
stripes — a tunable compile-time constant, default 64 — where each
stripe is an independent hash map from key bytes to a lock entry,
guarded by its own `std::mutex`:

```cpp
inline constexpr std::size_t LOCK_STRIPES = 64;  // tunable

struct LockEntry {
    std::vector<std::pair<TxId, LockMode>> holders;  // LockMode::{Shared, Exclusive}
    // no wait queue exists — no-wait means nobody ever queues,
    // so no condition variable is needed in the lock manager
};

struct LockStripe {
    std::mutex mutex;
    std::unordered_map<std::string, LockEntry> entries;  // key byte string -> entry
};
std::array<LockStripe, LOCK_STRIPES> stripes;
```

A key's stripe is `hash(key) % LOCK_STRIPES`, where `hash` is a hash
of the key's bytes (a small FNV-1a over the byte string in the
implementation; `std::hash<std::string>` over the same bytes is
equally acceptable). Every grant check, acquisition, and release
touches exactly one stripe and is a single critical section on that
stripe's mutex. Two transactions locking keys in different stripes
never contend on lock-manager internals at all; transactions locking
disjoint keys in the same stripe contend only for the duration of one
hash-map update. An entry with no holders is removed from its
stripe's map. Lock counts are tiny per transaction (one per key
touched), so holder lists are small vectors scanned linearly.
Release-all (section 2.4) iterates the transaction's lock list and
takes one stripe mutex at a time — it never holds two stripe mutexes
at once, so striping needs no stripe-ordering rule and adds no
deadlock surface (under no-wait, lock requests never wait in any
case).

### 2.3 Grant rule (no-wait)

A request `(txn, key, mode)` is granted iff for every current holder
`(other, otherMode)` with `other != txn`: not (mode = X or otherMode =
X). Re-requesting a lock the transaction already holds succeeds
trivially; upgrading S -> X succeeds iff the transaction is the only
holder. If the request is not grantable, it is denied **immediately** —
the requesting transaction is aborted (section 3). There is no waiting,
no queueing, and no deadlock detection, because a system in which no one
waits cannot deadlock (R15).

### 2.4 Strictness and two-phase discipline

- Locks are acquired on first access to a key and **never released
  before the transaction's terminal transition** (strict 2PL). Release
  happens in one step at commit/rollback, iterating the transaction's
  lock list and taking each key's stripe mutex in turn (section 2.2).
- Because locks are held to the end, no other transaction can read or
  write a key this transaction has written (its X lock blocks both),
  and this transaction never reads another's uncommitted data (their X
  lock blocks its S request — which under no-wait means this
  transaction aborts rather than waiting; that is the specified
  behaviour of SS2PL-NoWait, not an accident).

## 3. Abort semantics (R16)

When a data operation of an active transaction cannot proceed —
lock conflict, `Error::BufferFull`, I/O error — the library, before
returning the error to the caller:

1. Marks the transaction aborted (no further operations will run).
2. If the write set is non-empty, appends an Abort record (the
   **Rollback** passage of `05-wal-and-recovery.md` section 3 for
   the flush discipline). This comes before the undo: the record's
   end offset is the stamp the rollback applies to the pages it
   dirties. A transaction with no write set appends no Abort record.
3. Rolls back its write set (section 4).
4. Releases all its locks.
5. Returns an error result (`Error::TxAborted`) for a lock conflict
   (the caller is told the transaction aborted, per R16), or the
   specific error for other causes (`Error::BufferFull`,
   `Error::Io`), with the transaction equally dead.

The caller may then start a fresh transaction with `Db::begin` and retry
the whole unit of work if it wishes; retry policy is the application's
business, the library never retries internally. A latched WAL I/O
error is the exception: the `Db` is poisoned and `Db::begin`
returns `Error::Io` until the database is reopened.

Tree errors during `Put`/`Delete` take the same abort path. This
includes a separator posting that fails after the triggering key was
already inserted into its leaf, and the residual `Error::ValueTooLarge`
of `03-b-link-tree.md` section 5 (a value that passed the per-operation
limit but whose split has no fitting placement). Because the
operation's write-set entry — with its before-image — is appended
before the apply (`05-wal-and-recovery.md` section 3, step 3), the
rollback undoes the partial application: a partially applied operation
never survives as a silent success. (Rule settled in Phase 3; it is
what makes the Phase 2 split machinery's error returns safe to
propagate.)

## 4. Runtime rollback (undo)

The transaction's write set is the in-memory list of (key, before-image)
pairs recorded at each `Put`/`Delete` (`05-wal-and-recovery.md` section
3, step 3). Rollback processes it in reverse order and for each entry
applies the before-image through the tree: restore the old value, or
delete the key if it did not exist before. Reverse order matters when a
transaction wrote the same key several times: the earliest before-image
is the true pre-transaction state.

Rollback uses raw tree operations (no lock acquisition — the transaction
still holds all its locks, so no other transaction can be touching these
keys) and does not write new Update records; the Abort record covers
recovery. Pages dirtied by rollback are stamped with the Abort
record's end offset; if that record cannot be appended, they are
stamped with the end offset of the transaction's last appended
record, as described in `05-wal-and-recovery.md`.

This runtime undo is not used for a failed commit (section 1):
the failed transaction's changes stay applied in memory, and
recovery resolves its outcome from the WAL.

If rollback itself hits an I/O error, the transaction is still released
(locks released, state = aborted) and the error is reported; recovery at
the next open will finish the undo from the WAL, since the transaction
has no Commit record. Correctness never depends on runtime rollback
having succeeded.

## 5. Interaction between locks and latches

The two mechanisms meet at one rule, already stated in
`01-architecture.md`: **the key lock is acquired before the tree
operation starts; the tree operation then works with latches only.**

Order inside `tx.put(key, val)`:

1. Validate arguments (key/value size, UTF-8) — no locks needed.
2. Lock manager: request X lock on `key`. Denied -> abort path.
3. Tree search under latches to read the before-image (safe: the X lock
   guarantees no concurrent writer; concurrent readers holding S locks
   from before are excluded by the X grant, so the value read is the
   latest committed-or-own value).
4. WAL append (log append mutex only).
5. Tree modification under latches; stamp page LSN; unpin dirty.

The composition rule is about *waiting*, not about touching: no
thread ever holds a page latch while **waiting** for a key lock, and
key locks never wait (no-wait), so no such wait can exist. Point
operations request their key lock before the tree operation takes any
latch (the order above). A scan is the one exception in shape, not in
substance: it requests each key's shared lock while holding only the
current leaf's read latch (section 6), which is safe precisely
because the request is decided immediately — granted or denied on the
spot, never queued behind the latch.

When a lock request is denied while a latch is held (the scan case),
the abort path releases the two mechanisms in a fixed order: the
operation unwinds first, destroying its latch guards, so **latches
are released first**; rollback then runs under latches only (section
4); **key locks are released last**, at the terminal transition
(section 3, step 4). The lock/latch composition therefore has no
deadlock cycle: latch waits form a DAG by tree order
(`03-b-link-tree.md` section 6), key "waits" do not exist, and
internal mutexes are held only for in-memory updates.

## 6. ScanRange locking and phantoms

`ScanRange` acquires a shared lock on each key at the moment the scan
copies that entry out of its leaf. Keys are locked in ascending order as
the scan proceeds. Consequences, stated plainly:

- Every returned entry is protected: its value cannot be changed by
  another transaction until the scanning transaction ends (strict 2PL).
- The scan does **not** lock keys that do not exist, and does not lock
  the range as such. A concurrent transaction can insert a key inside
  the scanned range after the scan has passed it (a phantom), or into a
  part of the range the scan has not reached yet (in which case the scan
  will see it, and lock it, when it arrives — or abort if the inserter
  still holds its X lock at that moment, per no-wait).
- This matches R18: `ScanRange` is not required to return a
  call-point snapshot. It also matches the reference semantics of SS2PL
  with record locks, in which phantoms are the known and accepted gap.

## 7. Read-only transactions

A transaction that only calls `Get`/`ScanRange` takes shared locks,
writes no WAL records, and its commit is a no-op apart from lock
release. It can still abort: a `Get` on a key exclusively locked by an
active writer aborts the reader under no-wait. Applications that cannot
tolerate reader aborts should retry; this is inherent to the specified
protocol.

## 8. What the transaction layer does not do

- No deadlock detection (unnecessary, R15).
- No lock escalation, no timeouts (no waiting exists to time out).
- No savepoints; rollback is whole-transaction only.
- No distributed transactions; one `Db`, one process.

# 05. WAL and Recovery

## 1. Design stance

- WAL is performed (R10), with steal / no-force buffer management: dirty
  pages may reach the DB file before their transaction commits, and commit
  does not force data pages out.
- Recovery restores the **logical** state of the store — the set of
  key/value pairs produced by committed transactions — not byte-identical
  pages (R10). This permits a purely logical WAL: records describe key
  operations (put this key to this value / delete this key), and
  recovery replays them through the tree's normal key-based operations.
  No page numbers, no byte ranges, and no structural (split) records
  appear in the log.
- There are no checkpoints (R9) and the log is never truncated (R8).
  Recovery therefore always scans the WAL from offset 0. The cost of an
  open grows with the total history of the database; that is an accepted
  consequence of the requirements.
- Because the log is append-only and never truncated, a record's byte
  offset in the WAL file is unique forever and is used as its **LSN**.

## 2. Record format

All integers little-endian. Each record:

| Offset | Size | Field | Notes |
|---|---|---|---|
| 0 | 4 | total length | length of the whole record including this field and the CRC; lets a scanner step record to record |
| 4 | 1 | record type | 1 = Update, 2 = Commit, 3 = Abort |
| 5 | 8 | transaction ID | |
| 13 | 8 | prev LSN | LSN of this transaction's previous record; 0 = none (first record of the transaction). Chains a transaction's records for undo |
| 21 | … | type-specific body | below |
| len-4 | 4 | CRC-32C | over all preceding bytes of the record |

Update record body (one key operation):

| Size | Field | Notes |
|---|---|---|
| 2 | key length K | 1..1024 |
| K | key bytes | |
| 1 | before-image kind | 0 = key did not exist, 1 = key existed with the value below |
| 2 | before value length | present only if kind = 1 |
| … | before value bytes | present only if kind = 1 |
| 1 | after-image kind | 0 = key deleted, 1 = key set to the value below |
| 2 | after value length | present only if kind = 1 |
| … | after value bytes | present only if kind = 1 |

A `Put` produces (before = old state of the key, after = new value). A
`Delete` produces (before = old state, after = deleted). Commit and Abort
records have empty bodies.

There is no Begin record: a transaction's first Update record implicitly
begins it, and a transaction that performs no updates writes nothing to
the WAL at all (read-only transactions are invisible to recovery, which
is correct because they change nothing).

## 3. Runtime logging protocol

For each `tx.put` / `tx.delete_`, in this order:

1. Acquire the key lock (exclusive) — `06-transactions-and-locking.md`.
   On conflict the transaction aborts before anything is logged for this
   operation.
2. Read the current value of the key (through the tree, under the key
   lock, so the before-image is the value this transaction is entitled
   to see and replace).
3. Append the Update record to the log buffer (log manager, section 4).
   The record's LSN is the offset it will occupy. Append the operation
   to the transaction's in-memory write set (key + before-image) for
   runtime rollback.
4. Apply the change to the tree page; stamp the page's page LSN with
   this record's LSN; mark the page dirty.

**Commit**: append a Commit record, then flush the WAL (write +
`::fsync`) up to and including the Commit record's end. Only
then report success to the caller and release locks. This is the durability point of the
transaction: after `tx.commit()` returns success, the transaction's changes
survive a crash, because recovery will find the Commit record and redo
the updates.

**Rollback** (explicit, or forced by an abort): undo the write set in
reverse order using the before-images (through normal tree operations,
each stamped with a fresh page LSN — but no new WAL records are written
for the undo itself at runtime; instead an Abort record is appended so
recovery knows the transaction's updates must be undone if any of its
pages reached disk). Flush policy for the Abort record: it is appended
to the buffer but not synced synchronously — the WAL rule still
protects correctness, because any page dirtied by this transaction can
only be written back after the WAL is flushed up to that page's LSN,
which is <= the Abort record's position... with one exception: pages
dirtied by the *undo* carry fresh page LSNs that have no records. Those
page LSNs are set to the LSN of the transaction's Abort record (stamped
before the undo begins), so the WAL rule forces the Abort record out
before any undo-dirtied page. If a crash loses both the Abort record and
the undo (neither reached disk), the DB file still shows the
transaction's original updates and no Abort record — recovery then
treats the transaction as a loser (no Commit record) and undoes it from
the Update records' before-images. Both paths converge to the same
logical state.

## 4. Log manager mechanics

- Appends are serialized by the log mutex (a `std::mutex` guarding
  the log state). The mutex protects an in-memory append buffer (a
  `std::vector<std::byte>`, default 256 KiB) and the `next_lsn`
  counter (the offset the next record will occupy = flushed size +
  buffered size).
- `Result<Lsn> append(record)`: under the mutex, if the
  record does not fit the buffer's free space, first write the buffer
  out (without sync) to make room — a record larger than the whole
  buffer (possible: an update record is at most ~ 21 + 1024 + 3 + 4025
  + 3 + 4025 ≈ 9 KiB, so in practice records always fit) is written
  directly. Copy the record in, return its LSN.
- `flush_up_to(lsn)`: write out buffered bytes until the file size >=
  the end offset of `lsn`, then sync the WAL file with `::fsync`
  (`::fdatasync` would suffice for the data but `::fsync` is the
  conservative choice and the cost difference is irrelevant at this
  design's scale). Called (a) at commit, (b) by the buffer pool before
  writing back a dirty page (WAL rule), (c) at `Db::close`. Concurrent
  flushers serialize on the log mutex; a flusher whose target is
  already durable returns immediately. Holding the log mutex across
  write+sync is deliberate: appends must not interleave with a flush,
  and flushes are the only long critical sections in the system. Group
  commit (batching concurrent committers into one sync) falls out
  naturally when committers queue on the mutex, though no explicit
  batching logic is implemented. The sync is `::fsync` on the WAL
  file descriptor — the one place the design steps outside ISO C++
  into the platform C interface (decision D2 in
  `10-open-decisions.md`); everything else in the log manager is
  standard C++.

## 5. Recovery procedure

Runs inside `Db::open`, before the `Db` object is returned. The DB file may
contain arbitrary steal/no-force state: pages of committed, uncommitted,
and partially undone transactions, in any mix. The WAL is the only
authority on what committed.

**Phase 1 — analysis (one forward scan of the WAL from offset 0).**
Walk record to record using the length field; verify each record's CRC.
Stop at the first record that is incomplete (length runs past the file
size) or whose CRC fails: that is the torn tail of the log from the
crash — everything from there on is ignored (appends are serialized and
flushed in order, so a torn record can only be at the very end, and any
transaction whose Commit record is torn away is a loser). Build:

- `committed`: set of transaction IDs with a Commit record.
- For undo: nothing needs to be precomputed; undo walks the log
  backwards using prev-LSN chains.

Also record `valid_log_end` = offset just past the last valid record. New
appends after recovery start at `valid_log_end` (the torn tail is simply
overwritten by the next append — the file is not truncated as an
operation, the write position is set to `valid_log_end`; stale bytes
beyond it are never read because scanning stops at the first invalid
record, and the first append overwrites from `valid_log_end`).

**Phase 2 — redo (forward).** Replay the log from offset 0 in order.
For each Update record whose transaction is in `committed`, apply its
after-image through the tree (`put(key, value)` or `delete(key)` as a
raw internal operation — no locks, no new WAL records). Skip records of
other transactions. Because after-images are absolute (the full new
value, or deletion), redo is idempotent: applying it over a page state
that already contains the change is a no-op in effect. Applying redo in
log order reproduces, for every key, the value written by the last
committed transaction that touched it — write-write order between
transactions is the order their updates appear in the log, which under
SS2PL is consistent with commit order for conflicting writes.

**Phase 3 — undo (backward).** For each transaction not in `committed`
that has Update records (a loser — crashed mid-flight, or aborted at
runtime with its Abort record present or lost), walk its prev-LSN chain
from its last record backwards and apply each Update record's
before-image through the tree (restore the old value, or delete the key
if the before-image kind is "did not exist"). Transactions with an Abort
record are undone the same way (runtime rollback may not have reached
disk). Undo is also idempotent at the logical level: before-images are
absolute values.

Order note: redo runs before undo. If a loser's stolen page overwrote a
winner's value on disk, redo restores the winner's value from its
after-image, and undo then restores the loser's before-image — which,
under SS2PL, is exactly the value the loser saw when it wrote, i.e. the
winner's value if the winner committed before the loser wrote, or an
older value if the loser wrote first (in which case the winner could not
have written the key until the loser ended, so no winner after-image for
that key exists later in the log than the loser's write... the two
phases therefore cannot fight: for any key, the final state is the
after-image of the last committed writer, or the pre-transaction value
if the last writer was a loser). After phase 3, the tree's logical
content equals exactly the committed transactions' effects.

**Crash during recovery:** recovery performs no WAL writes and its tree
changes are ordinary dirty pages. A crash mid-recovery loses some of
them; the next open simply runs the same three phases again over the
same WAL. Idempotence of phases 2 and 3 makes this safe.

**After recovery:** the buffer pool starts empty, the recovered pages
flush out lazily as ordinary dirty pages, and normal operation begins.
No "recovery complete" marker is needed in the WAL: re-running recovery
on an already-recovered database is harmless by idempotence.

## 6. What recovery does not do

- It does not verify or repair tree structure beyond page checksums on
  read. Splits are not logged (by design, `03-b-link-tree.md` section
  9), so the on-disk tree shape is whatever the last flushes left; it is
  always a valid B-link tree because a split publishes the sibling link
  inside the left page before the parent separator, and both pages of a
  split carry the data change's LSN, so the WAL rule orders their
  write-back after the corresponding log records.
- It does not reclaim pages allocated by crashed transactions (they are
  unreachable garbage, `02-files-and-pages.md` section 6).

## 7. Known limitation — torn DB pages

A 4 KiB page write interrupted by an OS crash or power loss can leave a
torn page (part old, part new). The page checksum detects this on read,
but the logical WAL cannot reconstruct the page's exact lost content: the
records that built the page may belong to many transactions, and the
page may also have contained data whose only copy was on that page
(committed long ago, its WAL records still present — in fact, since the
log is never truncated, **all** records are still present, so in
principle the page's content could be rebuilt by replaying the entire
log onto an empty tree). JomoDB does not implement that rebuild: if a
checksum fails during normal operation, the operation returns
`Error::Corrupt`; if it fails during recovery's redo/undo (which read
pages through the tree), `Db::open` returns an error result
(`Error::Corrupt`).
Rebuilding the whole tree from the
log as a fallback is possible future work and is noted as decision D8
in `10-open-decisions.md`. On commodity filesystems with 4 KiB block
sizes, single-page writes are in practice rarely torn; the design
accepts the risk rather than adding a double-write buffer, in keeping
with the simplicity mandate.

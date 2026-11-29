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
| 4 | 1 | record type | 1 = Update, 2 = Commit, 3 = Abort, 4 = Checkpoint |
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

Checkpoint records are written only by `Db::shutdown`
(`07-public-api.md` section 1), never by a transaction: the transaction
ID and prev LSN fields are 0. The body is a single field:

| Size | Field | Notes |
|---|---|---|
| 8 | recovery-point LSN | the log end up to which the DB file was made durable by the shutdown — equal to the Checkpoint record's own LSN, because shutdown appends the record immediately after syncing the DB file, when the log end is exactly that watermark |

The record is a certificate, and the ordering is the point: shutdown
appends it only *after* its page flush and DB-file sync have completed
(section 3), so when the record lands, its claim is already true. A
crash anywhere before it lands leaves a durable DB file with no
certificate — the safe direction, because recovery does not use the
record (section 5) and replays the log in full either way. Written
before the flush, the same crash could instead leave a durable but
false certificate in the WAL.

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
   this record's end offset (see the convention note below); mark
   the page dirty.

Page LSN convention: the stamp is the record's **end** offset (its
LSN + its length), not the LSN itself. Section 4's `flush_up_to` is
byte-prefix — it makes durable the bytes up to its argument — so
`flush_up_to(page LSN)` covers the page's last record only if the
stamp is that record's end. The same convention applies to the
Abort record whose stamp the rollback below uses, and to the
stamps recovery's redo/undo apply in section 5. (Clarified during
the Phase 3 implementation: with a start-offset stamp, a page
could be written back while its last record was still only in the
log buffer, and a crash would lose the record but keep the page —
an uncommitted change recovery could never undo.)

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
page LSNs are set to the transaction's Abort record's end offset (the
page LSN convention above; the record is appended before the undo
begins), so the WAL rule forces the Abort record out
before any undo-dirtied page. If a crash loses both the Abort record and
the undo (neither reached disk), the DB file still shows the
transaction's original updates and no Abort record — recovery then
treats the transaction as a loser (no Commit record) and undoes it from
the Update records' before-images. Both paths converge to the same
logical state.

**Shutdown**: `Db::shutdown` (`07-public-api.md` section 1) appends
nothing while it aborts the active transactions — each is closed by
the ordinary Abort record of the rollback protocol above. Only after
the last abort, the zero-active verification, the write-back of all
dirty pages, and the DB-file sync does it append a single Checkpoint
record (section 2) and flush the WAL up to and including that record.
No other record is written at shutdown.

## 4. Log manager mechanics

Two mutexes with disjoint roles, so that a sync never blocks an
append (decision D15):

- The **append mutex** guards the in-memory append buffer (a
  `std::vector<std::byte>`, default 256 KiB) and all of the position
  state below. It is held only for in-memory work — reserving a
  record's offset and copying its pre-encoded bytes in — and never
  across a file write or a sync.
- The **flush mutex** serializes flushers. It may be held across a
  write+sync, but appends never take it, so appends never wait for a
  sync to finish.

The position state, every field guarded by the append mutex:

- `buffer_base_lsn` — the file offset that byte 0 of the append
  buffer corresponds to. The buffer holds exactly the appended bytes
  in [`buffer_base_lsn`, `next_lsn`).
- `next_lsn` — the offset the next record will occupy. It is an
  independent counter, advanced only by appends under the append
  mutex; it is not derived from flushed and buffered sizes.
- `written_lsn` — the end of the contiguous prefix of the log known
  to have been written to the file.
- `flushed_lsn` — the durable watermark: the end of the prefix known
  to be durable (written and synced).

Invariant: `flushed_lsn <= written_lsn <= next_lsn`.

- Encoding a record (including its CRC) is done by the caller,
  outside both mutexes. `std::expected<Lsn, ErrorState> append(record)`: reservation
  and copy-in are **atomic** under the append mutex — the record's
  LSN is `next_lsn`, `next_lsn` advances by the record's length, and
  the pre-encoded bytes are copied into the buffer, all in the same
  critical section — so a reservation can never be reordered against
  its copy-in. Return the LSN.
  If the record does not fit the buffer's free space, the appender
  does not carry a reservation into the spill path. It first claims
  the whole current buffer: under the append mutex it swaps the
  buffer for an empty one, advancing `buffer_base_lsn` past the
  claimed bytes; it then writes the claimed bytes to the WAL file
  (without sync) **outside** the mutex, and only then reserves and
  copies in, retrying the append from the top.
- **Claim discipline.** At most one out-of-buffer write is in flight
  at a time: either a claim write (the swapped-out buffer bytes) or
  a direct write of an oversized record at its reserved offset. The
  in-flight write's LSN range is tracked under the append mutex,
  with a condition variable; an appender that needs to spill while
  one is in flight waits on the condition variable for it to
  complete. When an out-of-buffer write completes, `written_lsn`
  advances past exactly its range, under the append mutex, and the
  condition variable is signalled (on failure, see **Write
  failure** below); because ranges are claimed in
  LSN order and only one is in flight, `written_lsn` remains the end
  of a contiguous written prefix. A record larger than the whole
  buffer — an update record is at most ~ 21 + 1024 + 3 + 4025 + 3 +
  4025 ≈ 9 KiB, so in practice records always fit — is written
  directly, under two preconditions. (i) Its range may be reserved
  only when the buffer is empty: the appender first goes through
  the normal spill path — claim the current buffer and write its
  bytes out — so that at reservation time `written_lsn` equals the
  offset the record will occupy, and the direct write starts
  exactly at the end of the written prefix, like a claim write.
  The range is then reserved under the append mutex (`next_lsn`
  advances past it), marked as the in-flight write, and the record
  is written directly at its reserved offset outside the mutex.
  (ii) On completion, `buffer_base_lsn` advances past the direct
  range together with `written_lsn`: the buffer is empty and now
  starts after the direct record, so "the buffer holds exactly the
  bytes in [`buffer_base_lsn`, `next_lsn`)" stays true, with the
  two offsets equal until the next append.
- **Write failure.** An out-of-buffer write can fail — a short
  write, or an error return from the positioned write. The writer
  then clears the in-flight marker and signals the condition
  variable *before* returning the error to its caller, and
  `written_lsn` does not advance: the failed range stays an
  unwritten hole at the end of the written prefix. At the same
  moment the log manager records a sticky I/O error. From then on
  appends and flushes fail fast with that error — `append` checks
  it under the append mutex before reserving anything, and
  `flush_up_to` checks it before waiting and after every wakeup —
  because once the log has a hole, no later byte can become part
  of the contiguous written prefix, and the database cannot safely
  continue. Waiters woken by the failure signal (an appender
  waiting to spill, a flusher waiting on the in-flight range)
  observe the sticky error and fail with it rather than waiting
  again. There is no retry: the error is sticky for the life of
  the log manager.
- `flush_up_to(lsn)`: take the flush mutex first — flushers are
  serialized before any of them looks at the position state — and
  then work under the append mutex. If the sticky I/O error (see
  **Write failure**) is set, fail with it; if `flushed_lsn`
  already covers `lsn`, return — a second flusher whose target was
  covered by the first re-checks the watermark here, once it holds
  the flush mutex, and returns without syncing again. The
  effective target is `T = min(lsn, next_lsn)`: a flush never
  reaches for bytes that have not been appended. While
  `written_lsn < T` and an out-of-buffer write is in flight whose
  range intersects `(flushed_lsn, T)`, wait on the condition
  variable, re-checking after every wakeup; the wait releases the
  append mutex, but the flush mutex stays held for the whole wait,
  so no second flusher can interleave (flushers — commit and
  buffer-pool write-back — may wait; appends never wait on a
  sync). A waiter woken by a failed out-of-buffer write finds the
  sticky error set and fails with it instead of waiting again.
  This wait is what enforces the invariant of this section: a
  flush may never sync or raise `flushed_lsn` beyond
  `written_lsn`, because bytes not yet written to the file cannot
  be made durable. Once the wait ends with `written_lsn < T`, no
  out-of-buffer write is in flight, and then `buffer_base_lsn ==
  written_lsn`: the buffer can start above `written_lsn` only
  while the gap between them is exactly an in-flight out-of-buffer
  range, and a flush never copies across such a gap — it waits for
  the gap's write to complete instead. So copy out only the bytes
  actually in the buffer, [`buffer_base_lsn`, `min(T,
  buffer_base_lsn + buffered size)`) — with `T <= next_lsn` that
  is [`buffer_base_lsn`, `T`) — into a private buffer, release the
  append mutex, write the copy at offset `buffer_base_lsn` (a
  positioned write) and sync the WAL file with `::fsync`
  (`::fdatasync` would suffice for the data but `::fsync` is the
  conservative choice and the cost difference is irrelevant at
  this design's scale). If `written_lsn` already covers `T` there
  is nothing to copy or write, but the sync still runs: written is
  not durable until synced. If the write or the sync fails, record
  the sticky I/O error the same way as for an out-of-buffer
  failure and return it. Otherwise re-acquire the append mutex and
  re-read the position state — it may have moved while the mutex
  was released, so the watermark step never reuses the values
  observed before the write — and only then advance the
  watermarks. Advance `written_lsn` to cover the range just
  written, if any, but only if that range is contiguous with the
  re-read `written_lsn`; it is, by construction, because the range
  starts at `buffer_base_lsn`, which equalled `written_lsn` when
  the copy was taken (everything below the buffer was already
  written), and `written_lsn` never moves backwards — if a claim
  completed during the write and already carried `written_lsn`
  past the range, the advance is a no-op. Then raise `flushed_lsn`
  to at most `min(T, written_lsn)` — never to the requested end
  unconditionally — and drop the flushed prefix from the append
  buffer **by offset** — `flushed_lsn - buffer_base_lsn` bytes. If a claim swapped the buffer during the
  write (`buffer_base_lsn` changed), the drop is a no-op: the claim
  path already accounted for those bytes. A claim write and a flush
  may write the same bytes to the same offsets; the bytes are
  identical, so the duplication is harmless. Called (a) at commit,
  (b) by the buffer pool before writing back a dirty page (WAL
  rule), (c) at `Db::shutdown` and `Db::close`. The WAL rule consequence, stated once
  here: a page write-back may treat an LSN
  as durable only via `flushed_lsn`, which never covers bytes not
  yet written to the file.
- Flushing is never done per append: an append by itself performs no
  sync, and flushing happens only at commit, under the WAL rule, at
  shutdown, and at close. A commit's flush carries every record
  buffered up to its Commit record — including other transactions'
  records — so
  concurrent committers are batched incidentally (group commit,
  decision D9): no explicit batching logic, no batching window, and
  no flusher thread. The sync is `::fsync` on the WAL file
  descriptor — the one place the design steps outside ISO C++ into
  the platform C interface (decision D2 in `10-open-decisions.md`);
  everything else in the log manager is standard C++.

## 5. Recovery procedure

Runs inside `Db::open`, before the `Db` object is returned. The DB file may
contain arbitrary steal/no-force state: pages of committed, uncommitted,
and partially undone transactions, in any mix. The WAL is the only
authority on what committed.

**Phase 1 — analysis (one forward scan of the WAL from offset 0).**
Walk record to record using the length field; verify each record's CRC.
Stop at the first record that is incomplete (length runs past the file
size) or whose CRC fails: that is the torn tail of the log from the
crash — everything from there on is ignored (under section 4's
discipline the file's written content is always a valid prefix up to
`written_lsn` — out-of-buffer writes complete in claim order and a
flush never overtakes `written_lsn` — so a torn or missing record can
still only appear at the very end of the durable prefix, and any
transaction whose Commit record is torn away is a loser). Build:

- `committed`: set of transaction IDs with a Commit record.
- `losers`: the remaining transaction IDs that have Update records.
  Undo's per-key facts are collected during the redo pass below,
  not here.
- Checkpoint records are stepped over like any other record and
  enter neither set: they belong to no transaction, and analysis
  records nothing about them.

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

**Phase 3 — undo (per key).** For each key that no committed
transaction ever wrote, restore the before-image of the **first**
Update record for that key in the log (restore the old value, or
delete the key if the before-image kind is "did not exist"). The
redo pass collects both facts (the committed-key set, and each
loser-written key's first before-image) on its way through. Keys
with a committed writer are already final after phase 2 and are
not touched here. Undo is idempotent at the logical level:
before-images are absolute values.

Why per key, and not the textbook prev-LSN chain walk: a loser's
before-image is the value it saw when it wrote, which is final
only if nothing committed a later write to that key. For a loser
that crashed mid-flight that is guaranteed — it held its locks to
the crash, so no later write to its keys exists. But a loser that
**aborted at runtime** released its locks when it ended: later
transactions could (and did) write its keys and commit, and its
before-images are stale for exactly those keys. Walking its chain
after redo and applying its before-images would clobber those
committed values. (This correction comes from the Phase 3 crash
harness, which produced exactly that interleaving: a rolled-back
transaction's key, rewritten and committed by a later transaction,
was erased by chain-walking undo.) The per-key rule reaches the
same final state as the chain walk wherever the chain walk is
correct, because for a key with no committed writer, every
writer's before-image chains back to the first update's
before-image — the pre-history value — through the runtime
rollbacks SS2PL forces between successive writers.

Order note: redo runs before undo, and the two cannot fight. If a
loser's stolen page overwrote a winner's value on disk, redo
restores the winner's value from its after-image; undo then only
touches keys with no committed writer at all, restoring their
pre-history value regardless of what the disk held. For any key,
the final state is the after-image of the last committed writer,
or the pre-history value if there is none. After phase 3, the
tree's logical content equals exactly the committed transactions'
effects.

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
- It does not use Checkpoint records. A checkpoint certifies a
  recovery point (section 2), but recovery replays the whole log
  regardless — no fast path, and above all no truncation: the
  never-truncated log is what the torn-tail argument above rests
  on. Redo and undo results are identical whether or not
  Checkpoint records are present; the record is a marker for
  readers of the log, not an input to recovery.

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

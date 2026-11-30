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
- There are no periodic checkpoints (R9) and the log is never truncated
  (R8). The only Checkpoint records are the ones `Db::shutdown` appends
  (section 2). Recovery's analysis always scans the WAL from offset 0,
  but its replay starts at the last Checkpoint record when one exists
  (section 5, decision D18). The cost of an open grows with the total
  history of the database; that is an accepted consequence of the
  requirements.
- Because the log is append-only and never truncated, a record's byte
  offset in the WAL file is unique forever and is used as its **LSN**.

## 2. Record format

All integers little-endian. Each record:

| Offset | Size | Field | Notes |
|---|---|---|---|
| 0 | 4 | total length | length of the whole record including this field and the CRC; lets a scanner step record to record |
| 4 | 1 | record type | 1 = Update, 2 = Commit, 3 = Abort, 4 = Checkpoint |
| 5 | 8 | transaction ID | |
| 13 | 8 | prev LSN | LSN of this transaction's previous record; 0 = none (first record of the transaction) |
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
(section 3), so when the record lands, its claim is already true.
Recovery trusts the claim: its replay starts at the last Checkpoint
record in the valid prefix (section 5). A crash anywhere before the
record lands leaves a durable DB file with an older certificate — or
none — which is still safe: replay then starts at that earlier point,
or at offset 0, and reaches the same state, because redo and undo are
idempotent. Written before the flush, the same crash could instead
leave a durable but false certificate in the WAL — and a replay that
starts at a false certificate would skip records whose effects are
not in the DB file, which is the one outcome the ordering exists to
prevent.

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

If appending the Commit record or flushing it fails, the transaction
is marked aborted and its locks are released, but no runtime rollback
is attempted: its changes remain applied in the in-memory tree state,
and the WAL content at the next recovery decides the transaction's
outcome. The failure latches the log manager's sticky I/O error, so
the `Db` is poisoned — `Db::begin` fails with `Error::Io` and every
operation on a still-active transaction returns `Error::Io` — until
the database is reopened.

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
nothing while it aborts the active transactions — each transaction
with a write set is closed by the ordinary Abort record of the
rollback protocol above, and a read-only transaction appends no
record. Only after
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
  rule), (c) at `Db::shutdown` and by the internal close protocol. The WAL rule consequence, stated once
  here: a page write-back may treat an LSN
  as durable only via `flushed_lsn`, which never covers bytes not
  yet written to the file.
- Flushing is never done per append: an append by itself performs no
  sync, and flushing happens only at commit, under the WAL rule, at
  shutdown, and in the internal close protocol. A commit's flush carries every record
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
- `last_checkpoint_lsn`: the LSN of the last Checkpoint record in
  the valid prefix (0 when there is none). Checkpoint records are
  otherwise stepped over like any other record and enter neither
  set: they belong to no transaction.
- `max_tx_id`: the largest transaction ID appearing in the valid
  prefix. `Db::open` seeds its next transaction ID above this value
  and above the meta page's counter, so an ID already present in
  the log is not reused.

Also record `valid_log_end` = offset just past the last valid record. New
appends after recovery start at `valid_log_end` (the torn tail is simply
overwritten by the next append — the file is not truncated as an
operation, the write position is set to `valid_log_end`; stale bytes
beyond it are never read because scanning stops at the first invalid
record, and the first append overwrites from `valid_log_end`).

**Phase 2 — redo (forward).** Replay the log in order, starting at
`last_checkpoint_lsn` — the last Checkpoint record, or offset 0 when
the log holds none (decision D18). Records before the start point are
not read at all; the Checkpoint record itself is stepped over as a
no-op. For each Update record whose transaction is in `committed`,
apply its after-image through the tree (`put(key, value)` or
`delete(key)` as a raw internal operation — no locks, no new WAL
records). Skip records of other transactions. Because after-images
are absolute (the full new value, or deletion), redo is idempotent:
applying it over a page state that already contains the change is a
no-op in effect. Applying redo in log order reproduces, for every
key, the value written by the last committed transaction that
touched it — write-write order between transactions is the order
their updates appear in the log, which under SS2PL is consistent
with commit order for conflicting writes.

Why the start point is sound: a Checkpoint record is appended only
by `Db::shutdown`, after every active transaction was aborted (their
Abort records precede it in the log) and the DB file was synced
through the record's own LSN (section 2). No transaction therefore
spans a checkpoint, the transaction table is empty at that point,
and every pre-checkpoint effect — committed values, and the runtime
undo of transactions aborted before it — is already durable in the
DB file. What remains for recovery is exactly the post-checkpoint
segment, replayed against that certified base state. (The D8(b)
rebuild of section 7 is the exception: it always replays from
offset 0, because the fresh file it builds holds none of the
pre-checkpoint state.)

**Phase 3 — undo (per key).** For each key that no committed
transaction wrote within the replayed segment, restore the
before-image of the **first** Update record for that key in the
replayed segment (restore the old
value, or delete the key if the before-image kind is "did not
exist"). The redo pass collects both facts (the committed-key set,
and each loser-written key's first before-image) on its way through
the segment. Keys with a committed writer are already final after
phase 2 and are not touched here. Undo is idempotent at the logical
level: before-images are absolute values. The per-key argument
below is stated over the whole log; it applies unchanged within
the post-checkpoint segment, because the segment starts from a
state with no active transactions (the soundness note above), so a
post-checkpoint loser's first before-image for a key reflects
exactly the checkpointed state or a post-checkpoint writer.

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
- It does not truncate the log at a Checkpoint record. Recovery
  starts its replay at the last checkpoint (section 5), but the
  log itself is never shortened — the never-truncated log is what
  the torn-tail argument above rests on, and the D8(b) rebuild of
  section 7 still needs the whole log. Redo and undo results are
  identical whether replay starts at a checkpoint or at offset 0:
  the start point skips work whose effects are already durable,
  it does not change the outcome.

## 7. Torn DB pages — the rebuild fallback (D8(b))

A 4 KiB page write interrupted by an OS crash or power loss can leave a
torn page (part old, part new). The page checksum detects this on read.
The torn page cannot be repaired in place: the records that built it
may belong to many transactions, and its exact lost content is no
single record's image. But since the log is never truncated, **all**
records are still present, so the page's content — and the whole
database's — can be rebuilt by replaying the entire log onto an empty
tree. Since Phase 7 (decision D8, option (b), the owner's direction
2026-11-29) `Db::open` does exactly that, automatically.

**Trigger.** The fallback engages only inside `Db::open`, when the
open attempt detects a corrupt DB page:

- the meta page fails to decode (checksum, magic, or version), or
- the root page fails its checksum pre-check, or
- recovery returns `Error::Corrupt` — in practice a page checksum
  failure inside redo/undo, but any `Error::Corrupt` out of the
  replay engages the fallback: the rebuild yields exactly the
  committed state regardless of which Corrupt fired.

A checksum failure during normal operation — after a successful
open — is unchanged: the operation returns `Error::Corrupt` and no
rebuild is attempted (a later reopen is what rebuilds). Failures
that are not torn pages do not engage the fallback either: file
geometry (a DB file whose size is not a whole number of pages) and
structural inconsistency in a checksum-valid meta page (a root ID
outside the page range) return `Error::Corrupt` directly.
Detection is limited to the pages the open actually reads — the
meta page, the root page, and the pages the replay touches; a torn
page the open never reads is not detected at open and surfaces as
`Error::Corrupt` at its first runtime access. Checkpoint-start
replay (section 5, decision D18) narrows this coverage further:
pages that only pre-checkpoint redo would have read are no longer
read at open at all, so a torn page among them is not detected at
open either — it surfaces as `Error::Corrupt` at first access
rather than triggering the rebuild. The triggers above are
unaffected: meta failure and root pre-check failure still engage
the fallback, as does any `Error::Corrupt` out of the (shortened)
replay, and the rebuild itself always replays the full log.

**Gate.** The rebuild replays the WAL, so the WAL must certify the
state it rebuilds to: analysis must have produced a non-empty valid
prefix (`valid_log_end > 0`). If the valid prefix is empty — an
emptied WAL, or corruption at offset 0 — the log attests no
committed state at all, and a rebuild could only fabricate an empty
database over a file whose corruption says it may have held data.
The open refuses and the original `Error::Corrupt` stands. (A
missing WAL file never reaches this point: exactly one of the two
files existing is `Error::Corrupt` before the open attempt,
`02-files-and-pages.md` section 1.)

**Procedure.** The rebuild itself never modifies the original DB
file in place.

1. A fresh DB file is built at `<filepath>.rebuild` — any leftover
   from an interrupted earlier attempt is discarded first —
   initialized exactly as at creation (meta page, empty root
   leaf), with the meta's `next_tx_id` seeded past the WAL's
   maximum.
2. The WAL's valid prefix is replayed from offset 0 — always,
   even when the WAL holds Checkpoint records: the fresh file
   contains none of the pre-checkpoint state, so the checkpoint
   start point of section 5 does not apply here. The replay is
   the redo pass of section 5, applying only committed transactions'
   after-images in log order through the tree. Losers are never
   applied to the fresh tree, so there is no undo phase: the
   rebuilt file's logical content is exactly the committed state
   of the valid prefix. No new WAL records are written.
3. All dirty pages of the rebuilt file are written back and the
   file is synced.
4. The fresh file is atomically renamed over the original and the
   containing directory is synced.
5. The open then proceeds normally against the rebuilt file: the
   recovery of section 5 runs over it, its replay starting at the
   last Checkpoint record as usual — sound here because the
   rebuild has just made the file durable through
   `valid_log_end`, past any checkpoint (redo is idempotent,
   and the per-key undo is a no-op in effect on a file losers
   never wrote). The rebuilt meta's `next_tx_id` is seeded at the
   WAL scan's maximum + 1: every transaction ID that ever wrote a
   record is therefore never reused. (A normal open seeds
   `max(meta.next_tx_id, wal_max + 1)`; the rebuilt file has no
   meta history to preserve, and an ID used solely by a pre-crash
   read-only transaction — which leaves no WAL trace — may be
   reissued, which is safe because such a transaction wrote
   nothing.)

**What a failed attempt may already have written.** The rebuild
procedure never writes the original file, but the failed open
attempt that triggered it may have: when the trigger is a Corrupt
out of recovery, the attempt's `DbInner` is destroyed before the
rebuild starts, and its close flushes the pages recovery had
already redone into the original file — the same flush-on-close
protocol as any close. Those pages are valid, checksummed
committed after-images, and recovery is idempotent over the
resulting mix, so this is progress, not damage: the torn page
itself is never loaded and stays torn. A crash before the rename
therefore leaves the original file either untouched or advanced
by valid recovery output; in both cases the next open detects the
same torn page and the rebuild is retried. A crash after the
rename leaves the complete rebuilt file (and if the directory
sync after a successful rename fails, the open returns
`Error::Io` with the rebuilt file already in place). If the
rebuild itself fails (disk full during replay, an I/O error on
the fresh file), the open returns the rebuild's error and the
partial `.rebuild` file is left for the next attempt to discard.
Only one rebuild is attempted per open: if the rebuilt file
itself fails the subsequent open, that error is returned as-is.

**Page LSNs.** Rebuilt pages are stamped exactly as recovery's
redo stamps them — with the end offset of the record applied to
them (the undo phase's `valid_log_end` stamp has no counterpart
here; there is no undo). Every rebuilt page's LSN is therefore at
most `valid_log_end` and already covered by the durable prefix, so
the WAL rule admits the pages for write-back with no flush, and
appends continue at `valid_log_end` into the same WAL. The WAL is
neither rotated nor truncated: the never-truncate invariant the
fallback itself rests on is preserved, and Checkpoint records keep
their section 2 meaning across a rebuild.

**Bound.** The rebuilt database is the committed state of the
WAL's valid prefix — the same bound normal recovery guarantees. A
torn WAL tail costs exactly what it costs any recovery: the
transactions whose records fell in the tail. What the fallback
removes is only the DB file's veto: previously one torn page made
the whole log's worth of committed data unreachable.

On commodity filesystems with 4 KiB block sizes, single-page
writes are in practice rarely torn; the design still declines a
double-write buffer, in keeping with the simplicity mandate — the
rebuild is the cheaper insurance, paid only when a page is
actually lost.

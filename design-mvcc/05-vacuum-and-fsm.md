# 05. Free Space Map and Vacuum

This document specifies two cooperating pieces of the enhanced
JomoDB: the **free space map (FSM)**, which tracks how much usable
space every tree page has, and **vacuum**, the background process
that reclaims the garbage MVCC leaves behind. Both are new; the old
design had neither (deletes left holes that only a later insert into
the same page compacted away, and pages were never reused).

## 1. What the FSM is for — and what it is not for

In a B-link tree an insert must go to the one leaf whose key range
contains the key. Free space elsewhere is irrelevant to it, so —
unlike a heap store — the FSM **never redirects an insert** to a
different page. Its consumers are exactly three:

1. **Vacuum targeting** (section 4): finding the pages where
   reclaimable garbage is concentrated.
2. **Page reuse** (section 5): knowing which pages have been
   unlinked and may be handed out again by the allocator.
3. **The fragmentation trigger** (section 6): deciding, from totals,
   when a vacuum round is worth running.

Stating this up front matters for the safety design: because no
correctness-critical path *follows* the FSM to find data, the FSM is
a **hint structure**. A stale entry can cause a missed vacuum
opportunity or a suboptimal split; it can never cause a wrong
lookup. The one exception is the free-page list (consumer 2), where
a wrong entry could hand out a live page. Section 5 therefore
builds the free list from logged unlink operations only, never from
FSM space figures.

## 2. FSM contents and granularity

For every tree page (PageID ≥ 2 — pages 0 and 1 are the meta page
copies of `03-wal-checkpoint-meta.md` — leaf or internal) the FSM
stores:

| Field | Type | Meaning |
|---|---|---|
| `freeBytes` | `uint16_t` | bytes an insert could use after compaction: the free gap **plus** hole bytes (`free_space() + (content region size − live_content_bytes())` in the page layer's terms) |
| `garbageBytes` | `uint16_t` | estimated reclaimable bytes *within* the used region: dead versions, collectable tombstones, and holes — the part of `freeBytes` that is not already a clean gap, plus dead bytes still counted as live content. This is vacuum's targeting figure |
| `state` | enum | `InTree`, `Empty` (in tree, zero live entries), `Free` (unlinked, reusable), `Quarantined` (unlinked, not yet reusable — section 5.3) |

Granularity is the **exact byte count**, not buckets or fractions.
A page is 4 KiB, so a `uint16_t` holds any figure exactly; exact
counts keep the code and the tests simple (a page's FSM entry can be
asserted equal to a recomputation from its image), and at this
store's scale the memory cost — 5 bytes per page, ~1.25 MB per
million pages before alignment — is irrelevant. Bucketed schemes
exist to save memory in much larger systems; readability wins here.

**In-memory structure.** One `std::vector<FsmEntry>` indexed by
PageID (slots 0 and 1 unused — the meta pages), plus a
`std::unordered_set<PageId>` for the
`Free`/`Quarantined` lists' membership queries (the vector's `state`
field is authoritative; the sets are accelerators rebuilt from it).
A single `std::mutex` guards the FSM. Every access is a short
in-memory update or lookup; no FSM lock is ever held across page
I/O or while holding a page latch (updates are published *after*
the page operation completes and its latch is released — section
3). The FSM lives in `DbInner` next to the buffer pool.

Internal pages are tracked identically. Their `garbageBytes` is
normally 0 (separators are not versioned), but splits and separator
postings change their `freeBytes`, and an internal page can become
`Empty`-adjacent in one specific sense: it can end up routing to a
single child after unlinks (section 5.4).

## 3. Update points

An FSM entry is **recomputed from the page image**, never
incrementally adjusted: after any operation that dirties a page, the
code that holds the page fetches its post-operation figures from the
`TreePage` accessors and publishes them. Recompute-don't-delta is
slightly more work per operation and eliminates an entire class of
drift bugs; it also gives the design its self-healing property —
any page touched for any reason gets a correct entry.

| Event | FSM action |
|---|---|
| Insert / update / delete in a leaf (incl. MVCC version creation, per `01-mvcc-2pl.md`) | recompute the leaf's entry after the operation |
| Leaf or internal split | recompute both pages; create the new page's entry |
| Separator posting (insert into internal page) | recompute the internal page |
| Page freshly allocated and formatted | create entry (`freeBytes` = empty-page capacity, state `InTree`) |
| Vacuum rewrites a page (section 4) | recompute; possibly transition state |
| Vacuum unlinks a page (section 5) | state → `Quarantined`, `freeBytes`/`garbageBytes` = 0 |
| Buffer pool eviction / write-back | **none** — eviction does not change content |
| Redo applies a record to a page during recovery | recompute at the end of recovery for every page redo touched (section 7) |

The tree layer reports the figures through the same call that marks
the page dirty (the stamp path in `Tree::put`/`erase`), so no
operation site can forget: dirtying a page and updating its FSM
entry are one combined step from the caller's point of view.

## 4. Vacuum: what it collects

Vacuum reclaims three kinds of garbage, all inside leaf pages:

1. **Dead MVCC versions.** Under `01-mvcc-2pl.md`, a key's versions
   form a chain, newest first. A non-newest version V, superseded by
   version V′, is dead when V′'s commit sequence is **at or below
   the vacuum horizon** (section 4.1): every active snapshot is then
   guaranteed to see V′ or something newer, so no reader can still
   need V.
2. **Tombstones.** A tombstone is the newest version of a deleted
   key. It is collectable when its delete commit sequence is at or
   below the horizon: every active snapshot already sees the key as
   deleted, so the marker itself can go and the key becomes simply
   absent. A tombstone that is *not* the newest version is just a
   dead version under rule 1.
3. **Aborted versions.** A version whose creator transaction aborted
   (at runtime or in recovery) was never visible to anyone. It is
   collectable as soon as the creator's finished outcome is
   published as `aborted` in the status table of
   `01-mvcc-2pl.md` section 4.3 — which happens only after the
   abort's undo has completed, so nothing the abort still has to
   compensate can be collected from under it. No horizon
   comparison is needed, because no snapshot could ever have seen
   the version.

Vacuum also compacts each page it rewrites (holes disappear — the
page layer already rewrites contents contiguously on compaction),
and it is the only process that transitions a page to `Empty` and
beyond (section 5).

Vacuum does **not**: move live entries between pages (no merge, no
redistribution — the tree's standing policy), touch internal pages'
separators (a separator naming a collected key remains as a routing
fence, exactly as after an ordinary delete), or collect anything in
internal pages.

### 4.1 The horizon — the safety rule everything hangs on

The **vacuum horizon** H is the oldest snapshot sequence number
among currently active transactions, or the current commit sequence
if none is active. The transaction manager maintains the active
snapshot set (it must, for visibility), and exposes
`oldest_active_snapshot()`. Vacuum reads H **once, at the start of
a round**, and uses that value for the whole round. This is safe
because snapshot sequences only move forward: a transaction that
begins after the read has a snapshot ≥ H, so collecting everything
invisible at H cannot affect it either.

The rules of section 4 are then the whole safety argument:

- Never collect the newest version of a key (it is what current
  readers see; if it is a tombstone, rule 2 applies instead).
- Never collect a version whose successor committed after H.
- Never collect any version created by a transaction that is still
  active, committed-or-not: its fate and its successors are not
  final.
- A page is rewritten only while holding its **exclusive latch**,
  and the rewrite is WAL-logged before the page is dirtied (section
  4.2), so a crash mid-vacuum leaves either the old page (vacuum's
  records not durable — page write-back was ordered after them by
  the WAL rule) or the new one, never a mix.

### 4.2 How a vacuum rewrite is logged

Vacuum is a system operation, not a user transaction. Its page
rewrites are logged as **nested top actions** (the mechanism of
`04-aries-recovery.md` section 2): the first modification of a page
after a checkpoint carries an FPI, and a vacuum round that rewrites
a page writes a single **PageRewrite** record — the post-image
system record of `03-wal-checkpoint-meta.md` section 2.6,
transaction ID 0 — rather than one record per collected version.
One record per page per round keeps the log small and the redo
trivial — redo installs the image if the page's `pageLSN` is
older, exactly as for a PageImage during normal redo. There is nothing to
undo: collecting garbage that satisfied section 4.1 is never
reversed, so no undo payload exists. If the crash interrupts a
round, the next round simply re-derives its candidates from the
FSM; partially vacuumed state is a valid state.

## 5. Page reclamation and PageID reuse

### 5.1 The policy change, stated plainly

The old design never reused PageIDs: the file grew by one page per
split, forever. **Vacuum changes that.** A page that has become
empty *and* has been unlinked from the tree may be handed out again
by the allocator — as a split sibling or a new root — instead of
extending the file. Everything else about allocation is unchanged:
the allocator still extends the file (via the meta page's
`pageCount`) when no reusable page is available.

Reuse is deliberately conservative, in three stages — a page must
pass all three before its ID is recycled:

### 5.2 Stage 1 — becoming empty

A leaf whose last live entry is collected (by vacuum) or deleted
(by a transaction) becomes `Empty` in the FSM. An empty leaf is a
legal tree member (invariant I6 of the tree design) and can stay
linked indefinitely; nothing is forced. Only vacuum proceeds
further, and only for leaves — see 5.4 for internal pages.

### 5.3 Stage 2 — unlink, and stage 3 — quarantine

**Unlink.** For an `Empty` non-root leaf L, vacuum removes it from
the tree as one nested top action:

1. Re-descend to L's parent P (ordinary descent; write-latch P),
   then write-latch L's left sibling S (or note L is P's leftmost
   child), then write-latch L — latch order: top-down, then
   left-to-right, as everywhere in the tree.
2. Re-verify under the latches: L is still empty, S's right link
   still names L, P's separator for L is unchanged. Any mismatch:
   release and skip L this round (a concurrent split or insert
   invalidated the plan; the FSM will offer L again later).
3. Splice out: S.rightLink := L.rightLink; remove L's separator
   from P (if L was the leftmost child, P's leftmost child becomes
   L's right sibling and the separator that bounded that sibling is
   removed instead — the standard leftmost-child adjustment). L's
   own bytes are left untouched.
4. Log the changes to S and P as Update records under transaction
   ID 0 (the structural system records of
   `03-wal-checkpoint-meta.md` section 2.6), closed by a dummy
   CLR; stamp both pages, mark dirty, update the FSM:
   L → `Quarantined`.

A reader mid-descent is safe throughout: until step 3 it can still
reach L normally; after step 3 it reaches L only if it latched L
(or read S's old right link) before the splice — and L is still a
valid, formatted, *empty* page whose right link leads onward, so
the reader moves right and finds its key range, exactly as B-link
move-right handles a split. This is the same argument that makes
half-finished splits safe, run in reverse.

**Quarantine.** The hazard is *reuse while a straggler still holds
L's PageID* — a descent that read the old parent separator before
the unlink and arrives at L after L has been reformatted as a
sibling somewhere else in the tree. Its high-key check would move
it right from a page whose range no longer relates to its search,
which can misroute it. So a quarantined page is **not** handed out
until every tree operation that began before the unlink has
completed, tracked by an **operation-epoch counter** in `DbInner`:

- Every tree operation (a search, insert, delete, or scan step)
  takes a ticket on entry — `ticket = op_tickets_issued.fetch_add(1)`
  — and deregisters on exit. Under a small mutex, `DbInner`
  maintains the set of in-flight tickets and from it
  `oldest_active_ticket`: the smallest ticket still in flight, or
  the current `op_tickets_issued` when none is.
- The unlink records `release_after = op_tickets_issued` at the
  moment of the splice — the count of tickets issued so far.
- The page becomes `Free` when
  `oldest_active_ticket > release_after`: every operation that
  could have read the old separator has deregistered, and any
  operation that began after the splice descends the current tree,
  which no longer names L in its old position.

The release check runs wherever FSM transitions are already
re-evaluated (vacuum rounds, allocator calls), so it needs no new
thread or timer. The rule is strictly safe — it does not depend on
descents being short or on how long a checkpoint takes — at the
price of a counter update on operation entry and exit, on paths
that already take latches. (Release at the completion of the next
checkpoint was considered and rejected: its argument is
operational — "a descent cannot span a checkpoint" — not a proof.
See open decision O1.)

### 5.4 Internal pages and the root

Vacuum unlinks **leaves only**. An internal page whose subtree has
shrunk to one child is left in place (the tree is one level taller
than strictly necessary on that path — harmless, and the next root
split or a future internal unlink policy can address it). The root
is never unlinked or reused while it is the root; if the root leaf
becomes empty, the database is simply empty. Root *collapse* (an
internal root with one child being replaced by that child) is not
performed — stated here so the omission is a decision, not an
oversight (open decision O3).

### 5.5 Allocator interaction

```
allocate_page():
    if FSM has a Free page:  take the lowest such PageID, state → InTree
    else:                    take meta.pageCount, increment it (meta rewrite as today)
```

The FSM free list is the allocator's only new input. Allocation
still happens only where it happens today: split siblings and new
roots, never on a search path — so the FSM mutex joins the existing
allocator mutex on a cold path, and the two are always taken in the
order allocator → FSM (the one place both are held) to keep the
lock order total.

## 6. Scheduling

Vacuum and checkpoints are both run by the background scheduler of
`00-overview.md`. The scheduler serialises maintenance tasks: at
most one of {checkpoint, vacuum round} runs at a time, and a due
checkpoint pre-empts a *pending* (not running) vacuum round.
Quarantine release (section 5.3) does not depend on this
serialisation — the operation-epoch counter governs it — but
serialisation keeps the two tasks' page choices from overlapping.

A vacuum round is **due** when any of these holds:

1. **Interval**: `vacuum.interval_seconds` (config, default 600)
   has elapsed since the last round finished.
2. **Garbage ratio**: the FSM's totals say garbage has reached
   `vacuum.dead_percent_threshold` percent (config, default 20)
   of the file's bytes:
   `total garbageBytes × 100 / total file bytes ≥ threshold`.
   Garbage accumulates exactly where overwrites and deletes
   concentrate, so this trigger fires when there is something
   worth collecting, even between intervals.
3. **Delete pressure**: the count of committed deletes since the
   last round exceeds `vacuum.delete_threshold` (config, default
   10 000) — a cheap counter the transaction layer increments,
   catching tombstone pile-up in workloads whose byte ratio stays
   low because values are small.

A round's **work quantum** bounds its cost so vacuum never stalls
foreground work for long: at most `vacuum.max_pages` pages
(config, default 64) rewritten, or `vacuum.max_ms` milliseconds
(config, default 25) elapsed, whichever comes first. Candidates are chosen by
`garbageBytes` descending — most garbage first — from the FSM, with
one exception: `Empty` pages are always processed first (unlinking
them shrinks the tree and feeds the free list). A round that hits
its quantum stops cleanly between pages; the next round re-derives
candidates from the FSM, so no cursor state needs to survive — the
FSM *is* the progress record. A round that finds nothing to do
still counts as a round for the interval timer.

**Ordering with checkpoints.** When both are due, the scheduler
runs vacuum *first*, then the checkpoint (the same rule is stated
in `00-overview.md` section 6.1): the checkpoint then persists
vacuum's compacted pages, and its DPT snapshot reflects the
post-vacuum state. The reverse order would write garbage to disk
and then immediately rewrite the same pages clean.

## 7. Persistence and restart

The FSM is derived state: every figure in it can be recomputed from
the page it describes. Persistence is therefore an optimisation,
with a rebuild as the always-correct fallback — the same stance the
old design took toward the meta page's fields.

- **Checkpoint persistence.** Each checkpoint writes an **FSM
  snapshot**: the full `FsmEntry` array, as one FsmSnapshot record
  (the dedicated record type of `03-wal-checkpoint-meta.md`
  section 2.6), appended as part of the checkpoint, and the meta
  page records its LSN. Two bytes of figures plus one
  state byte per page keeps the snapshot at ~5 bytes/page.
- **Restart.** Open loads the snapshot named by the meta page,
  then — after ARIES recovery (`04-aries-recovery.md`) — recomputes
  the entry of every page redo touched and every page vacuum or the
  allocator touched after the snapshot, from the recovered page
  images. Pages untouched since the snapshot keep their snapshot
  entries, which are exact: nothing changed them. `Free` pages from
  the snapshot are trusted only if recovery did not touch them and
  the snapshot's checkpoint is the one recovery started from — the
  unlink that freed them is durable (it was logged and the
  checkpoint completed after it), so this is a check, not a hope.
- **Rebuild fallback.** If the snapshot is missing, fails its CRC,
  or names a page count different from the meta page's, the FSM is
  rebuilt by scanning every page's header and slot array (headers
  alone do not suffice: `garbageBytes` needs cell-level version
  information) and computing each entry. This is O(file size) and
  is the *only* full scan left in the open path; it runs only when
  the snapshot is unusable, and the text log records that it
  happened (when one is configured). A torn page during the rebuild scan fails the open with
  `Error::Corrupt`, consistently with recovery's stance.

## 8. Interpretations and open decisions

Interpretations made in this document:

- **I1.** The FSM's role is hints + vacuum targeting + the free
  list; it never redirects inserts (section 1). This follows from
  B-tree key routing, but it is worth stating because "free space
  map" in heap stores usually *does* choose insert targets.
- **I2.** Vacuum's page rewrites are logged as whole-page
  PageRewrite records (one per page per round), not per-version
  records. This treats vacuum as a nested top action, consistent
  with `04-aries-recovery.md`'s split handling.
- **I3.** Vacuum changes the never-reuse rule for PageIDs (section
  5.1). The commission asks for an FSM and page reclamation is its
  natural completion; the old rule is explicitly superseded, not
  silently dropped.

Open decisions for the owner:

- **O1.** Quarantine release condition. Section 5.3 specifies the
  operation-epoch counter: a quarantined page is released only
  when every tree operation that began before its unlink has
  completed. Strictly safe, at the price of ticket bookkeeping on
  operation entry/exit. The simpler alternative — release at the
  completion of the next checkpoint — was rejected because its
  safety argument is operational, not a proof. Never reusing
  PageIDs at all remains the fallback if the bookkeeping proves
  intrusive; the design isolates the choice behind the
  `Quarantined → Free` transition, which is the only place it
  matters.
- **O2.** FSM snapshot placement: a WAL record written by the
  checkpoint (this document's choice) versus a reserved region of
  the DB file. The WAL record keeps the two-file, log-is-authority
  structure and inherits the checkpoint's durability ordering; the
  DB-file region avoids log space proportional to page count.
  Needs agreement with `03-wal-checkpoint-meta.md`'s record set.
- **O3.** Root collapse and internal-page unlink: out of scope here
  (section 5.4). If file shrinkage after mass deletes matters, a
  later round can add internal unlink using the same
  unlink/quarantine machinery. Recommendation: defer.
- **O4.** The trigger thresholds and quantum defaults of section 6
  are config keys, registered in `00-overview.md` section 4.4
  under the names section 6 uses (`vacuum.interval_seconds`,
  `vacuum.dead_percent_threshold`, `vacuum.delete_threshold`,
  `vacuum.max_pages`, `vacuum.max_ms`).

## 9. Assumptions about sibling documents

- B1 (from `01-mvcc-2pl.md`). Versions of a key are stored as a
  chain associated with the key's leaf entry, each version carrying
  its creator transaction and commit sequence; the transaction
  manager can report the oldest active snapshot sequence. If 01
  instead stores versions elsewhere (e.g. an undo area outside the
  pages), section 4's *rules* stand but `garbageBytes` accounting
  and the rewrite mechanics move to that store.
- B2 (from `00-overview.md`). A background scheduler exists that
  runs periodic and triggered tasks, serialises maintenance work,
  and is stopped before `Db::shutdown`'s final checkpoint.
- B3 (from `03-wal-checkpoint-meta.md`). The record set includes
  an FSM snapshot record and the system records of section 2.6
  there (structural Update records under transaction ID 0, dummy
  CLRs, PageRewrite) written outside a user transaction —
  vacuum's rewrites and unlinks, sections 4.2 / 5.3.
- B4 (from `04-aries-recovery.md`). Recovery exposes the set of
  pages redo touched, so section 7's post-recovery FSM recompute
  knows its work list.

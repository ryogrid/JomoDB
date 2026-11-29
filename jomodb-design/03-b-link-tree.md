# 03. The B-Link Tree Container

The container is a B-link tree (Lehman & Yao) over disk pages, following
the structure of the reference implementation
https://github.com/ryogrid/bptree-with-cursor. This section first states
what carries over from the reference and what changes for disk, then
specifies invariants and each operation.

## 1. From the in-memory reference to disk pages

| Reference (Go, in-memory) | JomoDB (C++22, on-disk) |
|---|---|
| `Node` object | one 4 KiB page (layout in `02-files-and-pages.md`) |
| `*Node` pointer | PageID (`std::uint64_t`); 0 = none |
| `entries []*Entry` in a node | slotted cells in the page, sorted by key |
| `children []*Node` | child PageIDs in internal cells (slot 0 = leftmost child) |
| `rightLink *Node` | `rightLink` PageID in the page header |
| `highKey []byte` (nil = none) | high key bytes after the header; length 0 = none |
| per-node `sync.RWMutex` | per-frame page latch in the buffer pool: a `std::shared_mutex` over the frame's page image, held through an RAII `PageGuard` |
| tree `sync.RWMutex` on the root | a `std::shared_mutex` in `DbInner` guarding the root PageID (the root latch) |
| node capacity = `order` entries | capacity = what fits in 4 KiB (variable, key-size dependent) |
| keys/values are `[]byte` | keys are UTF-8 strings (compared bytewise), values are byte strings fitting one page |
| insert splits on overflow, delete never merges | identical policy |
| no persistence, no transactions | WAL logging of every change; tree operations are invoked by the transaction layer with an LSN context |

What does **not** change: the search discipline (move right whenever the
target key is >= the node's high key), the split discipline (split on the
way back up, publish the sibling through the right link and the parent
separator), the scan discipline (descend once to the start key's leaf,
then follow right links), and the no-merge delete policy.

## 2. Invariants

For every node (page) `N` at level `L`:

- I1. Cells in `N` are sorted strictly ascending by key. Keys in the whole
  tree are unique (R12); internal separator keys may duplicate a leaf key
  (a separator is a copy of the first key of the child it bounds).
- I2. Every key `k` stored in `N` (for internal nodes: every key in the
  subtree routed through `N`'s range) satisfies `low(N) <= k < highKey(N)`,
  where `low(N)` is the separator in the parent that routes to `N` (or
  minus infinity for the leftmost node on a level) and `highKey(N)` is
  plus infinity when the high key length is 0.
- I3. `N.rightLink` is the next node on the same level in key order, or 0
  if `N` is the rightmost node on its level. The high key of `N` equals
  the low bound of `N.rightLink`.
- I4. An internal node at level `L > 0` has children only at level
  `L - 1`. All leaves are at level 0. The tree height is uniform.
- I5. A node may be *temporarily* overfull inside an insert operation
  (before its split completes) but is never written to disk overfull in a
  state another operation can observe: the overfull page is exclusively
  write-latched by the splitting operation until the split finishes.
- I6. Underfull nodes are legal at all times (delete never merges), down
  to and including an empty non-root leaf. An empty root leaf is the empty
  database.
- I7. The root PageID, read under the root latch, always names a valid node.
  During a root split there is a moment when the old root's right link
  already points at the new sibling but the root PageID still names the
  old root; searches remain correct because of I2/I3 (they move right).

## 3. Common descent procedure

All operations start by locating the leaf for a target key. The descent
follows the reference's `searchNode` loop, with pages fetched and latched
through the buffer pool:

```cpp
Result<PageGuard> locate_leaf(std::span<const std::byte> key, LatchMode mode) {
    PageId page_id = read_root_page_id();   // root latch shared lock, copied, released
    for (;;) {
        Result<PageGuard> fetched = buffer_pool.fetch(page_id, mode);  // pin + latch
        if (!fetched) return fetched;       // propagate the error (BufferFull, ...)
        PageGuard page = std::move(fetched).value();
        if (auto high = page.high_key(); high && key >= *high) {
            page_id = page.right_link();    // move right (B-link step)
            continue;                       // guard destroyed: unlatch + unpin
        }
        if (page.is_leaf()) {
            return Result<PageGuard>::ok(std::move(page));
        }
        page_id = child_page_id(page, key);  // binary search: first separator > key
    }                                        // guard destroyed each iteration
}
```

Notes:

- Only one page is latched at a time during descent (no latch coupling).
  This is safe in a B-link tree precisely because of the move-right step:
  if a concurrent split moved the target range to a sibling, the high key
  check detects it after latching the sibling candidate. This matches the
  reference implementation, which also latches one node at a time.
- `childPageID` binary-searches the separator cells for the first
  separator strictly greater than `key` and returns that separator's left
  child (slot 0 pseudo-cell for "before the first separator").
- Internal pages are latched in read mode for pure searches and in write
  mode during insert/delete descent only if the implementation chooses
  the conservative variant; the specified protocol latches internal pages
  in read mode during descent for all operations, because splits are
  handled bottom-up after the leaf operation (section 5), as in the
  reference — but where the reference's recursive `insertIntoNode`
  posts the separator into the parent while unwinding, this design
  posts it by re-descent from the root (section 5, step 4), so no
  parent latch is held or re-acquired on the way up.

## 4. Search (for Tx::get)

1. `locate_leaf(key)` with read latches.
2. In the leaf, binary-search the slot array for `key`.
3. Found: copy the value bytes out of the page, destroy the guard,
   return the value. Not found: destroy the guard, return an error
   result (`Error::NotFound`).

The copy-out under the read latch is required: after unlatching, the page
may be modified or evicted at any time.

## 5. Insert (for Tx::put)

The transaction layer has already acquired the exclusive key lock and
appended the WAL update record (see `06-transactions-and-locking.md` for
ordering) before the tree is touched. The tree procedure mirrors the
reference's `Insert` / `insertIntoNode`:

1. `locate_leaf(key)` with a **write** latch on the leaf (internal pages
   read-latched during descent, released as in section 3).
2. Binary-search the leaf.
   - Key present: overwrite the value in place if the new value fits the
     existing cell's space; otherwise delete the cell and re-insert it
     (which may then split, step 3). Stamp the page LSN, mark dirty,
     unlatch. Done, no split.
   - Key absent and the new cell fits (after compaction if needed):
     insert the cell in sorted position, stamp LSN, mark dirty, unlatch.
     Done, no split.
   - Key absent and the cell does not fit even after compaction: split
     (step 3).
3. **Split.** With the leaf still write-latched:
   - Allocate a new page `S` from the page allocator; fetch it into the
     buffer pool and write-latch it (two pages latched: leaf + sibling —
     the only two-latch case besides root installation, always in
     left-to-right order).
   - Form the merged sorted sequence of the leaf's cells plus the new
     cell; split it at the midpoint by count (as in the reference:
     `mid = len / 2`).
   - The lower half stays in the leaf; the upper half is written into `S`.
     `S.highKey = leaf.highKey`, `S.rightLink = leaf.rightLink`,
     `leaf.highKey = first key of S` (the split key), `leaf.rightLink = S`.
   - Stamp both pages with the operation's LSN, mark both dirty, unlatch
     both.
   - Post the separator to the parent (step 4). Until the parent is
     updated, the tree is still correct: searches for keys in `S` reach
     the leaf and move right (I7-style reasoning at every level).
4. **Posting a separator** (`postSeparator(parentKeyRange, splitKey, newPageID)`):
   re-descend from the root to the parent of the split node (locate the
   internal node whose range contains `splitKey` at the split level + 1,
   using the standard descent with the move-right rule), write-latch it,
   insert the separator cell `(splitKey -> newPageID)` in sorted position.
   - If it fits: stamp, dirty, unlatch, done.
   - If not: split the internal node the same way (the separator at the
     midpoint moves up and is *not* copied into either half — as in the
     reference's `splitInternalNode`, which drops `entries[mid]` from
     both children and returns it as the split key), then recurse to post
     the new separator one level up.
   - If the node that split was the root: **root installation**. Take
     the root latch's exclusive lock; if the current root PageID is still the
     node that split, allocate a new root page containing one separator
     (the split key) with leftmost child = old root and second child =
     new sibling, set the meta root PageID and the in-memory root, and
     release. If the root has changed meanwhile (another insert installed
     a root first), discard the prepared root page (it becomes an
     unreachable allocated page) and instead post the separator by the
     normal re-descent. This is exactly the reference implementation's
     root re-check under `t.mutex`.

Delete-time note: there is no corresponding merge or redistribution
procedure (section 7).

## 6. Latch protocol summary

- Latches are per frame, read/write (`std::shared_mutex`), and are
  acquired only through the buffer pool's fetch operation
  (`04-buffer-pool.md`). A latch is held by an RAII guard object: every
  "unlatch" in the procedures above is a guard destruction, which also
  happens automatically on early error returns, so the release points
  of this protocol cannot be skipped by an early exit.
- At most two pages are latched simultaneously: a node and its new
  sibling during a split, and (briefly, in sequence, not nested) a node
  and the root-installation path. When two are held, they are always a
  left node and its right sibling, latched in that order.
- No latch is ever held while acquiring a key lock, waiting for I/O on
  another page, or calling into the log manager's flush. (Appending a WAL
  record does not flush; the buffer copy under the log mutex is allowed
  while holding a page latch — it is a short in-memory operation. The
  WAL-rule flush happens at page write-back time, when no latch on that
  page is held by the flushing thread in a conflicting mode; see
  `04-buffer-pool.md` section 5.)
- Latch acquisition is blocking (a latch waits for the current holder).
  Latch waits cannot deadlock: the wait graph follows the tree order
  (parent released before child is latched on descent; left before right
  for siblings) and is therefore acyclic. This is the standard B-link
  argument and matches the reference's use of blocking `sync.RWMutex`.

## 7. Delete (for Tx::delete_)

1. `locate_leaf(key)` with a write latch on the leaf.
2. Binary-search. Absent: unlatch, return an error result
   (`Error::NotFound`). Present: remove the slot (contents become a
   hole; no compaction), stamp LSN, mark dirty, unlatch, return
   success.
3. No merge, no redistribution, no parent update: separators that name the
   deleted key may remain in internal nodes as routing keys. That is
   correct — a separator is a fence, not an existence claim; the leaf
   search decides existence. (The reference implementation behaves the
   same way.)

## 8. Range scan (for Tx::scan_range)

`ScanRange(start, end)` returns entries with `start <= key < end`, in
ascending key order. An empty `end` means "to the end of the tree" (see
decision D6 in `10-open-decisions.md` for the end-bound convention).

1. `locate_leaf(start)` with read latches.
2. From that leaf, collect cells with `key >= start` (and `key < end`),
   copying key and value bytes out under the leaf's read latch.
3. While the last collected key may not be the end of the range — i.e.
   the current leaf's high key exists and `highKey < end` (or `end` is
   open) — move to `rightLink` and repeat from step 2. Stop at the
   rightmost leaf or as soon as a key `>= end` is seen.
4. Release the latch between leaves (latch one leaf at a time, as in the
   reference's `RangeScan`).

Consistency: the scan is **not** a snapshot (R18 explicitly does not
require one). Concurrent inserts may or may not appear; a key may be
missed if a split moves it between the scan's current leaf and its right
link while the scan is between latches — the move-right rule bounds this:
the scan re-checks each newly latched leaf's high key against the last
returned key and skips forward while `lastKey >= highKey`, so it never
returns keys out of order and never returns the same key twice; it may
skip a concurrently inserted key. The transaction's shared key locks
(section 6 of `06-transactions-and-locking.md`) narrow this further for
keys the scan has already read: those are locked shared until the
transaction ends, so their values cannot change under the scanning
transaction. Keys not yet reached are not locked — phantoms are possible,
as under SS2PL with key locks generally.

Cursor: the scan is materialized into a list of entries and returned in
one call (no persistent cursor object in the API, R18). Internally the
implementation may stream leaf by leaf into the result list; the result
list is bounded by the range size, not by the database size. The
internal cursor state carried between leaves is owned data — the last
returned key as a `std::string` copy and the next leaf's PageID — never a
latch guard or a reference into a page, so no latch is held between
leaves (see also `01-architecture.md` section 7).

## 9. Structural modification (SMO) summary

The only SMO is the split. Splits are not transactions: they are physical
reorganizations performed inside whichever `Put` triggered them, they are
not undone by transaction rollback (a rolled-back insert's split stays —
the tree is still correct, just one node fuller/emptier), and they are not
WAL-logged as separate records. Recovery replays logical operations only
(`05-wal-and-recovery.md`), so it does not need SMO records: the on-disk
tree is always a valid B-link tree (splits write both pages before the
parent separator, and the WAL rule orders page writes after the log
records of the data change), and logical redo/undo operate through key
lookups, which are correct on any valid tree shape.

# 02. Files and Pages

## 1. The two files

JomoDB creates exactly two files (R7). Given the path passed to `Db::open`,
say `/data/mydb`:

| File | Path | Contents |
|---|---|---|
| DB file | `/data/mydb` (the path itself) | an array of 4 KiB pages; page `n` at byte offset `n * 4096` |
| WAL file | `/data/mydb` + `.wal` | the append-only write-ahead log (R8) |

`Db::open` behaviour:

- Neither file exists: create both, initialize the DB file with a meta page
  and one empty leaf page as the initial root, and create an empty WAL file.
- Both files exist: open them and run recovery (`05-wal-and-recovery.md`).
- Exactly one of the two exists: this is an inconsistent state (a crash
  between the two creations, or a partially deleted database). Return
  `Error::Corrupt`. (Deleting a database means deleting both files.)

Neither file is ever memory-mapped (R4). All file access uses positioned
reads and writes (`::pread` / `::pwrite` on the files' descriptors,
through the disk manager — decision D2); the WAL path is formed by
appending `.wal` to the DB path string. The DB file grows by whole pages
only, when the page allocator hands out a new PageID. The WAL file grows by
appends only and is never truncated (R8), so a byte offset in the WAL file
is a stable, never-reused identifier for a log record — JomoDB uses the
offset itself as the record's LSN.

All multi-byte integers in both files are little-endian (both target
platforms are little-endian, R3). All offsets and sizes below are in bytes.

## 2. Meta page (page 0)

Page 0 of the DB file is not a tree node. It holds the database header:

| Offset | Size | Field | Notes |
|---|---|---|---|
| 0 | 8 | magic | ASCII `JomoDB01` |
| 8 | 4 | format version | 1 |
| 12 | 4 | page size | 4096; must match the compiled-in constant |
| 16 | 8 | root page ID | page ID of the current B-link tree root |
| 24 | 8 | page count | number of pages in the DB file (next PageID to allocate) |
| 32 | 8 | next transaction ID | informational; a fresh counter may also be seeded from the WAL at recovery |
| 40 | 8 | created-with version | library version that created the file |
| 48 | 4036 | reserved | zero |
| 4084 | 4 | checksum | CRC-32C of bytes [0, 4084) |
| 4088 | 8 | reserved | zero |

The meta page is rewritten (a) when a new page is allocated (page count
changes) and (b) when the root page ID changes. It is not WAL-logged; its
fields are reconstructible or conservative after a crash:

- If a crash loses the last meta write, `page count` may be smaller than
  the actual file size. At open, the effective page count is
  `max(meta.pageCount, fileSize / 4096)`. Pages beyond the meta count are
  unreachable garbage (a split that used them was necessarily uncommitted
  or is redone logically; see `05-wal-and-recovery.md`).
- If a crash loses a root-ID update, the meta page may name the old root.
  The old root is still a valid node whose high key and right link lead to
  the new root (a split installs the sibling link before the new root is
  published), so searches starting from the old root remain correct; the
  tree is one level shorter than the in-memory state believed. Recovery
  does not need to repair this: the first subsequent root split publishes
  a fresh root. (This is a standard B-link property and one reason the
  algorithm was chosen.)

## 3. Tree page layout (pages >= 1)

Every tree page is one B-link tree node. The layout is a slotted page:

```
 offset 0                          64        64+HK                 4096
   |                                |          |                     |
   v                                v          v                     v
   +--------------------------------+----------+---------------------+
   | page header (64 bytes)         | high key | slot array ->       |
   |                                |  bytes   |   (u16 offsets)     |
   +--------------------------------+----------+----------+----------+
                                                          | free space
   +-----------------------------------+------------------+----------+
   |                        <- cell contents (grow down)             |
   +----------------------------------------------------------------+
```

- The **header** is fixed at 64 bytes.
- The **high key** (fence key) of the node is stored immediately after the
  header, at offset 64, with its length in the header. Length 0 means "no
  high key": this is the rightmost node on its level, its key range is
  unbounded above. The high key only changes when the node is split, and a
  split rewrites the whole page, so placing a variable-length field between
  the header and the slot array never forces cell movement at other times.
- The **slot array** holds one u16 per cell: the offset of the cell's
  content from the start of the page. Slots are kept in key order, so
  binary search over slots gives binary search over cells. The slot array
  starts at offset `64 + highKeyLen` and grows upward.
- **Cell contents** grow downward from offset 4096. The header field
  `contentStart` is the lowest offset in use. Free space is the gap
  between the end of the slot array and `contentStart`.
- Inserting a cell writes its content at `contentStart - cellSize`, adds a
  slot, and shifts slots as needed. Deleting a cell removes its slot; the
  reclaimed content space is *not* compacted immediately (the bytes become
  a hole). When an insert does not fit in the free gap but the total live
  bytes would fit, the page is compacted in memory (contents rewritten
  contiguously) before retrying. Splits always rewrite both pages fully
  compacted.

### 3.1 Page header (64 bytes)

| Offset | Size | Field | Notes |
|---|---|---|---|
| 0 | 1 | page type | 1 = leaf, 2 = internal |
| 1 | 1 | flags | bit 0: page is initialized (always 1 in a written page) |
| 2 | 2 | level | 0 = leaf; internal nodes count up from 1 |
| 4 | 2 | cell count | number of slots |
| 6 | 2 | content start | lowest offset used by cell contents |
| 8 | 8 | page LSN | LSN of the last WAL record that modified this page; drives the WAL rule |
| 16 | 8 | right link | PageID of the next node on the same level; 0 = none (rightmost) |
| 24 | 2 | high key length | 0 = no high key |
| 26 | 2 | reserved | zero |
| 28 | 4 | checksum | CRC-32C of the whole page with this field zeroed; verified on read from disk |
| 32 | 32 | reserved | zero; room for future fields |

PageID 0 is the meta page, so PageID 0 doubles as the null page ID in the
right-link field. Real tree pages have PageID >= 1.

### 3.2 Leaf cell content

| Size | Field |
|---|---|
| 2 | key length `K` (1..1024, see section 5) |
| 2 | value length `V` (0..4025, see section 5) |
| K | key bytes (UTF-8) |
| V | value bytes |

Cell content size = `4 + K + V`.

### 3.3 Internal cell content

| Size | Field |
|---|---|
| 2 | key length `K` (1..1024) |
| 8 | child PageID |
| K | separator key bytes |

Cell content size = `10 + K`. As in the reference implementation, an
internal node with `n` separator cells has `n + 1` children: cell `i`
stores the separator key that is the lower bound of child `i + 1`, and the
leftmost child PageID is stored separately in the page, in the first cell
slot position convention below.

To keep the slotted layout uniform, the leftmost child is stored as a
pseudo-cell with key length 0: content = `2 (K=0) + 8 (child PageID)` = 10
bytes, always slot 0 of an internal page. Separator cells follow in slots
1..n. The tree code treats slot 0 of an internal page specially and never
binary-searches it as a separator.

## 4. Key comparison

Keys are compared as raw byte strings (lexicographic, unsigned bytes).
UTF-8 has the property that bytewise lexicographic order equals Unicode
code-point order, so this satisfies "compare keys as strings" (R18) for
`ScanRange` ordering and for key equality. No normalization is performed:
two different UTF-8 encodings of visually equal text are different keys
(canonical UTF-8 encodings of the same code-point sequence are of course
byte-identical). Keys must be valid UTF-8. At the public API this is a
runtime check, not a type-level one: key parameters are
`std::string_view`, a byte string with no UTF-8 guarantee, so the API
validates every key (and scan bound) for UTF-8 well-formedness and
rejects malformed input with `Error::InvalidArgument`. The empty key is
likewise rejected with `Error::InvalidArgument` (matching the reference
implementation's `ErrEmptyKey`). Keys read back from disk are trusted —
they were written through the same validation — and are handled as byte
strings internally, converted to `std::string` only at the API
boundary.

## 5. Size limits — derivation

Fixed constants:

- `PAGE_SIZE = 4096`
- `HEADER_SIZE = 64`
- `SLOT_SIZE = 2` (one u16 offset per cell)
- `LEAF_CELL_OVERHEAD = 4` (key length + value length fields)
- `MAX_KEY_SIZE = 1024` (a design decision; see below)

A single leaf entry must fit in an otherwise empty leaf page, together
with the page's high key, because a put may have to insert into a leaf
whose high key is as long as the longest legal key:

```
HEADER_SIZE + highKeyLen + SLOT_SIZE + LEAF_CELL_OVERHEAD + K + V <= 4096
64 + HK + 2 + 4 + K + V <= 4096
V <= 4026 - K - HK
```

From this, three numbers define the value size limit:

- **Absolute ceiling: 4,025 bytes.** With the shortest legal key (K = 1)
  in a rightmost leaf (HK = 0): `V <= 4026 - 1 - 0 = 4025`.
- **Per-operation limit:** a `Put` is legal iff
  `V <= 4026 - K - HK` for the leaf it lands in. The implementation checks
  the simpler sufficient condition below and returns
  `Error::ValueTooLarge` when it fails; it never splits a value across
  pages (R13). (Passing this limit does not by itself guarantee that a
  split can place the cell — see the split-point note in
  `03-b-link-tree.md` section 5.)
- **Guaranteed capacity: 1,978 bytes.** With `MAX_KEY_SIZE = 1024`, the
  worst legal case is K = 1024 and HK = 1024, giving
  `V <= 4026 - 1024 - 1024 = 1978`. Therefore:
  **`MAX_VALUE_SIZE = 1978`** is the published constant — any value of at
  most 1,978 bytes is accepted for any legal key in any leaf. Values
  between 1,979 and the per-operation limit may also succeed depending on
  the actual key and the target leaf's high key; the API contract only
  guarantees the constant. (Whether to expose the dynamic limit instead is
  decision D5 in `10-open-decisions.md`.)

`MAX_KEY_SIZE = 1024` is imposed for three reasons: it bounds high keys
(which are copies of separator keys) to a quarter of a page; it keeps the
minimum internal-node fanout acceptable (an internal page of maximum-size
separators still holds `(4096 - 64) / (2 + 10 + 1024) = 3` separators plus
the leftmost child — low but legal; typical keys are far shorter, e.g.
32-byte keys give a fanout of about 91); and it makes the guaranteed value
capacity above a usable size. Keys longer than 1,024 bytes are rejected
with `Error::KeyTooLarge`.

An empty value (V = 0) is legal and is distinct from the key not existing:
`get` succeeds with a zero-length value; a missing key returns an error
result with `Error::NotFound`.

## 6. Page allocation

- PageIDs are handed out sequentially from `meta.pageCount`. Freed pages
  are never reused (delete does not free pages, and splits only allocate;
  there is no merge, so the tree never gives a page back). The DB file
  therefore grows monotonically, by one page per split. This matches the
  no-merge simplification of the reference implementation and keeps the
  allocator trivial.
- Allocation procedure: take the allocator mutex
  (a `std::mutex` in `DbInner`), read `pageCount` as the
  new PageID, increment it, rewrite the meta page, release the mutex. The
  new page is formatted in the buffer pool and becomes durable through the
  normal write-back path; the meta write itself is a direct positioned
  write by the disk manager (it is not cached in the buffer pool — the
  meta page is read once at open and kept in memory).
- Allocation is off the hot path: it happens only when a split (or the
  initial creation) needs a new page — never during a search, an in-place
  update, or a delete — so this single brief mutex is acceptable as-is
  and needs no striping or lock-free scheme (decision D15).
- A crash between the meta write and the first write of the new page
  leaves a zero page in the file. Zero pages are unreachable (nothing
  references them yet — a split publishes a new page by linking it from an
  existing page, and that link write is WAL-ordered after the allocation),
  so recovery ignores them.

/-
Page layer — port of `src/page.hpp` / `src/page.cpp`: constants, the
meta page codec, and the slotted tree page layout of
02-files-and-pages.md. This layer knows byte formats only — no
files, no buffer pool, no tree logic.

The C++ `TreePage` is a mutable view over a caller-owned page image.
Here every operation is a pure function over the 4 KiB `ByteArray`
image: accessors read it, mutators return the updated image. The
byte format is identical (fixed-width little-endian throughout), so
pages written by either implementation are interchangeable.
-/
import JomoDB.Api
import JomoDB.Crc32c

namespace JomoDB

/-- Page identifier: the page's index in the DB file. -/
abbrev PageId := UInt64
/-- Log sequence number: a record's byte offset in the WAL file. -/
abbrev Lsn := UInt64
/-- Transaction identifier. -/
abbrev TxId := UInt64

/-- Fixed constants (02-files-and-pages.md section 5). -/
def pageSize : Nat := 4096
def headerSize : Nat := 64
def slotSize : Nat := 2
/-- key len + value len -/
def leafCellOverhead : Nat := 4
/-- key len + child -/
def internalCellOverhead : Nat := 10
def absoluteMaxValueSize : Nat := 4025

def metaPageId : PageId := 0
/-- Null PageId (right link "none"). -/
def noPage : PageId := 0

/-- A 4 KiB page image. -/
abbrev PageImage := ByteArray

/-- An all-zero page image. -/
def zeroPage : PageImage := ⟨Array.replicate pageSize 0⟩

/-- Copy `len` bytes of `src` starting at `sOff` into `dst` at
`dOff`, returning the updated `dst`. -/
def copyRange (src : ByteArray) (sOff : Nat) (dst : ByteArray)
    (dOff len : Nat) : ByteArray := Id.run do
  let mut d := dst
  for i in [0:len] do
    d := d.set! (dOff + i) src[sOff + i]!
  return d

-- ------------------------------------------------------------------
-- Little-endian load/store helpers (page.cpp). All multi-byte
-- integers in both files are little-endian (02 section 1); the
-- helpers assemble/disassemble byte by byte.
-- ------------------------------------------------------------------

def loadU16 (img : ByteArray) (off : Nat) : UInt16 :=
  (img[off]!.toUInt16) ||| (img[off + 1]!.toUInt16 <<< 8)

def loadU32 (img : ByteArray) (off : Nat) : UInt32 :=
  (loadU16 img off).toUInt32 ||| ((loadU16 img (off + 2)).toUInt32 <<< 16)

def loadU64 (img : ByteArray) (off : Nat) : UInt64 :=
  (loadU32 img off).toUInt64 ||| ((loadU32 img (off + 4)).toUInt64 <<< 32)

def storeU16 (img : ByteArray) (off : Nat) (v : UInt16) : ByteArray :=
  let img := img.set! off (v &&& 0xFF).toUInt8
  img.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8

def storeU32 (img : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  let img := storeU16 img off (v &&& 0xFFFF).toUInt16
  storeU16 img (off + 2) ((v >>> 16) &&& 0xFFFF).toUInt16

def storeU64 (img : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  let img := storeU32 img off (v &&& 0xFFFFFFFF).toUInt32
  storeU32 img (off + 4) ((v >>> 32) &&& 0xFFFFFFFF).toUInt32

-- Header field offsets (02 section 3.1).
private def offType : Nat := 0
private def offFlags : Nat := 1
private def offLevel : Nat := 2
private def offCellCount : Nat := 4
private def offContentStart : Nat := 6
private def offPageLsn : Nat := 8
private def offRightLink : Nat := 16
private def offHighKeyLen : Nat := 24
private def offChecksum : Nat := 28

private def flagInitialized : UInt8 := 1

/-- CRC-32C of the whole page with the checksum field treated as
zero (02 section 3.1): three spans, the field contributes four zero
bytes. -/
private def pageChecksum (img : ByteArray) : UInt32 :=
  let crc := Crc32c.fresh.updateRange img 0 offChecksum
  let crc := crc.updateRange ⟨#[0, 0, 0, 0]⟩ 0 4
  let crc := crc.updateRange img (offChecksum + 4)
    (pageSize - (offChecksum + 4))
  crc.value

-- ------------------------------------------------------------------
-- Meta page (page 0), 02-files-and-pages.md section 2.
-- ------------------------------------------------------------------

/-- The meta page fields. -/
structure MetaPage where
  rootPageId : UInt64 := 0
  pageCount : UInt64 := 0
  nextTxId : UInt64 := 0
  createdWithVersion : UInt64 := 0
  deriving DecidableEq, Repr, Inhabited

private def metaChecksumOff : Nat := 4084

/-- Writes the fields into a fresh image (fully overwritten) and
seals the checksum (CRC-32C of bytes [0, 4084), stored at 4084). -/
def encodeMetaPage (mp : MetaPage) : PageImage := Id.run do
  let mut img := zeroPage
  img := copyRange "JomoDB01".toByteArray 0 img 0 8
  img := storeU32 img 8 1  -- format version
  img := storeU32 img 12 pageSize.toUInt32
  img := storeU64 img 16 mp.rootPageId
  img := storeU64 img 24 mp.pageCount
  img := storeU64 img 32 mp.nextTxId
  img := storeU64 img 40 mp.createdWithVersion
  let crc := crc32c (img.extract 0 metaChecksumOff)
  img := storeU32 img metaChecksumOff crc
  return img

/-- Verifies the checksum, magic, format version and page size; any
mismatch is `Error.Corrupt`. -/
def decodeMetaPage (image : PageImage) : Result MetaPage :=
  let stored := loadU32 image metaChecksumOff
  let actual := crc32c (image.extract 0 metaChecksumOff)
  if stored != actual then Except.error (ErrorState.of .Corrupt)
  else if image.extract 0 8 != "JomoDB01".toByteArray then
    Except.error (ErrorState.of .Corrupt)
  else if loadU32 image 8 != 1 then  -- format version
    Except.error (ErrorState.of .Corrupt)
  else if loadU32 image 12 != pageSize.toUInt32 then
    Except.error (ErrorState.of .Corrupt)
  else
    Except.ok {
      rootPageId := loadU64 image 16
      pageCount := loadU64 image 24
      nextTxId := loadU64 image 32
      createdWithVersion := loadU64 image 40
    }

-- ------------------------------------------------------------------
-- Tree page (pages >= 1), 02-files-and-pages.md section 3.
-- ------------------------------------------------------------------

/-- Page type byte: 1 = leaf, 2 = internal. -/
inductive PageType where
  | leaf
  | internal
  deriving DecidableEq, Repr, Inhabited

namespace PageType

def toByte : PageType → UInt8
  | .leaf => 1
  | .internal => 2

def ofByte (b : UInt8) : PageType :=
  if b == 2 then .internal else .leaf

end PageType

/- Operations on a tree page image (the C++ `TreePage` view).
Mutators return the updated image; the two insert operations return
`none` when the cell does not fit even after compaction — the tree
treats that as the split trigger (03 section 5), so it is not an
error at this layer. -/
namespace TreePage

/-- Formats the image as an empty page of the given type and level
with the given high key (empty = no high key, the rightmost node on
its level). The checksum field is left zero; whoever writes the page
to disk seals it first. Precondition: `highKey.size ≤ maxKeySize`. -/
def init (type : PageType) (level : UInt16) (highKey : ByteArray) :
    PageImage := Id.run do
  let mut img := zeroPage
  img := img.set! offType type.toByte
  img := img.set! offFlags flagInitialized
  img := storeU16 img offLevel level
  img := storeU16 img offCellCount 0
  img := storeU16 img offContentStart pageSize.toUInt16
  img := storeU16 img offHighKeyLen highKey.size.toUInt16
  img := copyRange highKey 0 img headerSize highKey.size
  return img

/-- The checksum covers the whole page with the checksum field
treated as zero (02 section 3.1). -/
def verifyChecksum (image : ByteArray) : Bool :=
  loadU32 image offChecksum == pageChecksum image

/-- Seals the checksum field over the current bytes. -/
def sealChecksum (img : PageImage) : PageImage :=
  storeU32 img offChecksum (pageChecksum img)

-- Header fields.

def type (img : ByteArray) : PageType := PageType.ofByte img[offType]!

def level (img : ByteArray) : UInt16 := loadU16 img offLevel

def cellCount (img : ByteArray) : Nat := (loadU16 img offCellCount).toNat

def contentStart (img : ByteArray) : Nat :=
  (loadU16 img offContentStart).toNat

def pageLsn (img : ByteArray) : Lsn := loadU64 img offPageLsn

def setPageLsn (img : PageImage) (lsn : Lsn) : PageImage :=
  storeU64 img offPageLsn lsn

def rightLink (img : ByteArray) : PageId := loadU64 img offRightLink

def setRightLink (img : PageImage) (page : PageId) : PageImage :=
  storeU64 img offRightLink page

def highKeyLength (img : ByteArray) : Nat :=
  (loadU16 img offHighKeyLen).toNat

def highKey (img : ByteArray) : ByteArray :=
  img.extract headerSize (headerSize + highKeyLength img)

private def slotsBegin (img : ByteArray) : Nat :=
  headerSize + highKeyLength img

/-- The free gap between the end of the slot array and
content_start. Holes left by erased cells are not included. -/
def freeSpace (img : ByteArray) : Nat :=
  contentStart img - (slotsBegin img + slotSize * cellCount img)

private def slotOffset (img : ByteArray) (slot : Nat) : Nat :=
  (loadU16 img (slotsBegin img + slotSize * slot)).toNat

private def writeSlot (img : PageImage) (slot : Nat) (offset : Nat) :
    PageImage :=
  storeU16 img (slotsBegin img + slotSize * slot) offset.toUInt16

private def cellSizeAt (img : ByteArray) (offset : Nat) : Nat :=
  let k := (loadU16 img offset).toNat
  if type img == .leaf then
    let v := (loadU16 img (offset + 2)).toNat
    leafCellOverhead + k + v
  else
    internalCellOverhead + k

/-- Sum of the live cell content sizes (holes excluded). -/
def liveContentBytes (img : ByteArray) : Nat := Id.run do
  let mut total := 0
  for i in [0:cellCount img] do
    total := total + cellSizeAt img (slotOffset img i)
  return total

/-- Would a cell of this content size fit, compacting first if
needed? (02 section 5's fit rule, at page granularity.) -/
def fits (img : ByteArray) (cellContentSize : Nat) : Bool :=
  let used := headerSize + highKeyLength img +
    slotSize * (cellCount img + 1) + liveContentBytes img +
    cellContentSize
  decide (used ≤ pageSize)

/-- The content bytes of the cell in `slot`. -/
def cellContent (img : ByteArray) (slot : Nat) : ByteArray :=
  let off := slotOffset img slot
  img.extract off (off + cellSizeAt img off)

/-- A leaf cell's key and value views. -/
structure LeafCell where
  key : ByteArray
  value : ByteArray
  deriving Inhabited

def leafCell (img : ByteArray) (slot : Nat) : LeafCell :=
  let content := cellContent img slot
  let k := (loadU16 content 0).toNat
  let v := (loadU16 content 2).toNat
  { key := content.extract leafCellOverhead (leafCellOverhead + k)
    value := content.extract (leafCellOverhead + k)
      (leafCellOverhead + k + v) }

/-- An internal cell's separator key and child. Slot 0 is the
pseudo-cell: its key is empty. -/
structure InternalCell where
  key : ByteArray
  child : PageId := 0
  deriving Inhabited

def internalCell (img : ByteArray) (slot : Nat) : InternalCell :=
  let content := cellContent img slot
  let k := (loadU16 content 0).toNat
  { key := content.extract internalCellOverhead
      (internalCellOverhead + k)
    child := loadU64 content 2 }

/-- Rewrites cell contents contiguously against the end of the page,
in slot order, reclaiming holes. -/
def compact (img : PageImage) : PageImage := Id.run do
  let count := cellCount img
  let mut newOffsets : Array Nat := #[]
  let mut scratch := zeroPage
  let mut write := pageSize
  for i in [0:count] do
    let off := slotOffset img i
    let size := cellSizeAt img off
    write := write - size
    scratch := copyRange img off scratch write size
    newOffsets := newOffsets.push write
  let mut out := copyRange scratch write img write (pageSize - write)
  for i in [0:count] do
    out := writeSlot out i newOffsets[i]!
  out := storeU16 out offContentStart write.toUInt16
  return out

private def insertCell (img : PageImage) (pos : Nat)
    (content : ByteArray) : Option PageImage := Id.run do
  let mut img := img
  if content.size + slotSize > freeSpace img then
    if !fits img content.size then return none
    img := compact img
  let newStart := contentStart img - content.size
  img := copyRange content 0 img newStart content.size
  -- Shift slots at and above `pos` one up, from the top down.
  let count := cellCount img
  let mut i := count
  let mut out := img
  while i > pos do
    out := writeSlot out i (slotOffset out (i - 1))
    i := i - 1
  out := writeSlot out pos newStart
  out := storeU16 out offCellCount (count + 1).toUInt16
  out := storeU16 out offContentStart newStart.toUInt16
  return some out

/-- Inserts a leaf cell at slot position `pos` (0..cell_count),
shifting later slots up. Compacts the page first if the free gap is
too small but the live bytes fit. Returns `none` if the cell does
not fit even after compaction. -/
def insertLeafCell (img : PageImage) (pos : Nat) (key value : ByteArray) :
    Option PageImage :=
  let content := ⟨Array.replicate
    (leafCellOverhead + key.size + value.size) 0⟩
  let content := storeU16 content 0 key.size.toUInt16
  let content := storeU16 content 2 value.size.toUInt16
  let content := copyRange key 0 content leafCellOverhead key.size
  let content := copyRange value 0 content (leafCellOverhead + key.size)
    value.size
  insertCell img pos content

/-- Inserts a separator cell at slot position `pos`. Separator cells
live in slots 1..n; slot 0 is the pseudo-cell (see
`setLeftmostChild`). Precondition: pos ≥ 1. -/
def insertInternalCell (img : PageImage) (pos : Nat) (key : ByteArray)
    (child : PageId) : Option PageImage :=
  let content := ⟨Array.replicate
    (internalCellOverhead + key.size) 0⟩
  let content := storeU16 content 0 key.size.toUInt16
  let content := storeU64 content 2 child
  let content := copyRange key 0 content internalCellOverhead key.size
  insertCell img pos content

/-- Writes slot 0's pseudo-cell (key length 0, child only). Creates
it if the page is empty; afterwards overwrites the child in place
(the content size is fixed at 10 bytes). -/
def setLeftmostChild (img : PageImage) (child : PageId) :
    Option PageImage :=
  if cellCount img > 0 then
    some (storeU64 img (slotOffset img 0 + 2) child)
  else
    let content := ⟨Array.replicate internalCellOverhead 0⟩
    let content := storeU16 content 0 0
    let content := storeU64 content 2 child
    insertCell img 0 content

/-- Removes the slot; the content bytes become a hole until the next
compaction (02 section 3). -/
def eraseCell (img : PageImage) (pos : Nat) : PageImage := Id.run do
  let count := cellCount img
  let mut out := img
  let mut i := pos
  while i + 1 < count do
    out := writeSlot out i (slotOffset out (i + 1))
    i := i + 1
  out := storeU16 out offCellCount (count - 1).toUInt16
  return out

end TreePage

end JomoDB

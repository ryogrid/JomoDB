/-
Port of `tests/page_test.cpp`: page format encode/decode
round-trips, compaction, and checksum behaviour, plus the CRC-32C
test vector from `src/crc32c.hpp`. Check-for-check correspondence
with the C++ file.
-/
import JomoDB.Api
import JomoDB.Crc32c
import JomoDB.Page
import Test.Harness

namespace Test.PageTest

open JomoDB

private def metaRoundTrip (h : Harness) : IO Unit := do
  let mp : MetaPage :=
    { rootPageId := 7, pageCount := 42, nextTxId := 9,
      createdWithVersion := 3 }
  let image := encodeMetaPage mp
  match decodeMetaPage image with
  | .ok decoded =>
    check h true "meta: decode ok"
    checkEq h decoded.rootPageId 7 "meta: root"
    checkEq h decoded.pageCount 42 "meta: page count"
    checkEq h decoded.nextTxId 9 "meta: next tx id"
    checkEq h decoded.createdWithVersion 3 "meta: version"
  | .error _ => check h false "meta: decode ok"
  -- A flipped byte anywhere in the covered range breaks the checksum.
  let flipped := image.set! 100 (image[100]! ^^^ 0xFF)
  checkErr h (decodeMetaPage flipped) .Corrupt "meta: flipped byte"
  -- So does a corrupted magic (the checksum catches it first).
  let badMagic := image.set! 0 'X'.toNat.toUInt8
  check h (match decodeMetaPage badMagic with
    | .error _ => true | .ok _ => false) "meta: bad magic rejected"

private def leafRoundTrip (h : Harness) : IO Unit := do
  let hk := bytesOf "m"
  let mut img := TreePage.init .leaf 0 hk
  check h (TreePage.type img == .leaf) "leaf: type"
  checkEq h (TreePage.level img) 0 "leaf: level"
  checkEq h (TreePage.cellCount img) 0 "leaf: empty count"
  checkEq h (TreePage.highKeyLength img) 1 "leaf: high key len"
  checkBytes h (TreePage.highKey img) hk "leaf: high key"
  checkEq h (TreePage.contentStart img) pageSize "leaf: content start"
  -- Insert in sorted slot order: b, then a before it, then c after.
  match TreePage.insertLeafCell img 0 (bytesOf "b") (bytesOf "two") with
  | none => check h false "leaf: insert b"
  | some img1 =>
    img := img1
    check h true "leaf: insert b"
  match TreePage.insertLeafCell img 0 (bytesOf "a") (bytesOf "one") with
  | none => check h false "leaf: insert a"
  | some img1 =>
    img := img1
    check h true "leaf: insert a"
  match TreePage.insertLeafCell img 2 (bytesOf "c") (bytesOf "three") with
  | none => check h false "leaf: insert c"
  | some img1 =>
    img := img1
    check h true "leaf: insert c"
  checkEq h (TreePage.cellCount img) 3 "leaf: count 3"
  checkBytes h (TreePage.leafCell img 0).key (bytesOf "a") "leaf: [0] key"
  checkBytes h (TreePage.leafCell img 0).value (bytesOf "one") "leaf: [0] val"
  checkBytes h (TreePage.leafCell img 1).key (bytesOf "b") "leaf: [1] key"
  checkBytes h (TreePage.leafCell img 1).value (bytesOf "two") "leaf: [1] val"
  checkBytes h (TreePage.leafCell img 2).key (bytesOf "c") "leaf: [2] key"
  checkBytes h (TreePage.leafCell img 2).value (bytesOf "three")
    "leaf: [2] val"
  -- Free space: 4096 - header(64) - high key(1) - 3 slots(6)
  -- - contents ((4+1+3) + (4+1+3) + (4+1+5) = 26).
  checkEq h (TreePage.freeSpace img) (4096 - 64 - 1 - 6 - 26)
    "leaf: free space"
  -- An empty value is legal and distinct from absence.
  match TreePage.insertLeafCell img 3 (bytesOf "d") ByteArray.empty with
  | none => check h false "leaf: insert d (empty value)"
  | some img1 =>
    img := img1
    check h true "leaf: insert d (empty value)"
  checkEq h (TreePage.cellCount img) 4 "leaf: count 4"
  check h (TreePage.leafCell img 3).value.isEmpty "leaf: empty value"
  -- Header fields round-trip.
  img := TreePage.setPageLsn img 12345
  img := TreePage.setRightLink img 77
  checkEq h (TreePage.pageLsn img) 12345 "leaf: page lsn"
  checkEq h (TreePage.rightLink img) 77 "leaf: right link"

private def leafCapacityBoundary (h : Harness) : IO Unit := do
  -- Worst legal case of 02 section 5: a 1,024-byte high key, a
  -- 1,024-byte key and the guaranteed 1,978-byte value fill the page
  -- exactly; one byte more does not fit.
  let hk := filled maxKeySize 'h'.toNat.toUInt8
  let img := TreePage.init .leaf 0 hk
  let key := filled maxKeySize 'k'.toNat.toUInt8
  let value := filled maxValueSize 'v'.toNat.toUInt8
  match TreePage.insertLeafCell img 0 key value with
  | none => check h false "capacity: exact fill inserts"
  | some img =>
    check h true "capacity: exact fill inserts"
    checkEq h (TreePage.freeSpace img) 0 "capacity: free space 0"
    let key2 := filled maxKeySize 'x'.toNat.toUInt8
    check h (TreePage.insertLeafCell img 1 key2 value).isNone
      "capacity: second max cell rejected"
  -- The same insert with a 1,979-byte value fails on an empty page.
  let img2 := TreePage.init .leaf 0 hk
  let value2 := filled (maxValueSize + 1) 'v'.toNat.toUInt8
  check h (TreePage.insertLeafCell img2 0 key value2).isNone
    "capacity: 1979-byte value rejected"

private def eraseAndCompact (h : Harness) : IO Unit := do
  let mut img := TreePage.init .leaf 0 ByteArray.empty
  let keys := ["a", "b", "c", "d"]
  for i in [0:4] do
    let v := filled 900 ('0'.toNat.toUInt8 + i.toUInt8)
    match TreePage.insertLeafCell img i (bytesOf keys[i]!) v with
    | none => check h false s!"compact: insert {keys[i]!}"
    | some img1 =>
      img := img1
      check h true s!"compact: insert {keys[i]!}"
  -- Erase b and c: their content bytes become holes (905 bytes each)
  -- inside the content region; the free gap does not grow.
  img := TreePage.eraseCell img 1  -- b
  img := TreePage.eraseCell img 1  -- c (shifted into slot 1)
  checkEq h (TreePage.cellCount img) 2 "compact: count 2"
  checkBytes h (TreePage.leafCell img 0).key (bytesOf "a") "compact: [0]=a"
  checkBytes h (TreePage.leafCell img 1).key (bytesOf "d") "compact: [1]=d"
  checkEq h (TreePage.liveContentBytes img) (2 * (4 + 1 + 900))
    "compact: live bytes"
  let gapBefore := TreePage.freeSpace img
  checkEq h gapBefore (4096 - 64 - 2 * 2 - 4 * (4 + 1 + 900))
    "compact: gap before"
  -- A 500-byte value does not fit in the gap (holes do not count)
  -- but fits after compaction reclaims the holes.
  let big := filled 500 'z'.toNat.toUInt8
  check h (big.size + 4 + 1 + slotSize > gapBefore)
    "compact: big cell exceeds gap"
  match TreePage.insertLeafCell img 2 (bytesOf "e") big with
  | none => check h false "compact: insert e after compaction"
  | some img1 =>
    img := img1
    check h true "compact: insert e after compaction"
  checkEq h (TreePage.cellCount img) 3 "compact: count 3"
  checkBytes h (TreePage.leafCell img 0).key (bytesOf "a") "compact: [0]=a'"
  checkBytes h (TreePage.leafCell img 1).key (bytesOf "d") "compact: [1]=d'"
  checkEq h (TreePage.leafCell img 1).value.size 900 "compact: d value size"
  checkBytes h (TreePage.leafCell img 2).key (bytesOf "e") "compact: [2]=e"
  checkEq h (TreePage.leafCell img 2).value.size 500 "compact: e value size"
  -- After compaction the contents are contiguous.
  checkEq h (TreePage.contentStart img)
    (pageSize - TreePage.liveContentBytes img) "compact: contiguous"

private def internalRoundTrip (h : Harness) : IO Unit := do
  let mut img := TreePage.init .internal 1 ByteArray.empty
  check h (TreePage.type img == .internal) "internal: type"
  checkEq h (TreePage.level img) 1 "internal: level"
  match TreePage.setLeftmostChild img 5 with
  | none => check h false "internal: set leftmost"
  | some img1 =>
    img := img1
    check h true "internal: set leftmost"
  checkEq h (TreePage.cellCount img) 1 "internal: count 1"
  checkEq h (TreePage.internalCell img 0).child 5 "internal: leftmost child"
  check h (TreePage.internalCell img 0).key.isEmpty "internal: pseudo key"
  match TreePage.insertInternalCell img 1 (bytesOf "k") 9 with
  | none => check h false "internal: insert k"
  | some img1 =>
    img := img1
    check h true "internal: insert k"
  match TreePage.insertInternalCell img 1 (bytesOf "a") 7 with
  | none => check h false "internal: insert a"
  | some img1 =>
    img := img1
    check h true "internal: insert a"
  checkEq h (TreePage.cellCount img) 3 "internal: count 3"
  checkEq h (TreePage.internalCell img 0).child 5 "internal: [0] child"
  checkBytes h (TreePage.internalCell img 1).key (bytesOf "a")
    "internal: [1] key"
  checkEq h (TreePage.internalCell img 1).child 7 "internal: [1] child"
  checkBytes h (TreePage.internalCell img 2).key (bytesOf "k")
    "internal: [2] key"
  checkEq h (TreePage.internalCell img 2).child 9 "internal: [2] child"
  -- The leftmost child can be re-pointed in place.
  match TreePage.setLeftmostChild img 6 with
  | none => check h false "internal: re-point leftmost"
  | some img1 =>
    img := img1
    check h true "internal: re-point leftmost"
  checkEq h (TreePage.internalCell img 0).child 6 "internal: re-pointed"
  checkEq h (TreePage.cellCount img) 3 "internal: count still 3"

private def checksumBehaviour (h : Harness) : IO Unit := do
  let img0 := TreePage.init .leaf 0 ByteArray.empty
  match TreePage.insertLeafCell img0 0 (bytesOf "key") (bytesOf "value") with
  | none => check h false "checksum: insert"
  | some img1 =>
    check h true "checksum: insert"
    let img := TreePage.sealChecksum img1
    check h (TreePage.verifyChecksum img) "checksum: sealed verifies"
    -- A flipped byte in the cell area is caught.
    let flipped := img.set! (pageSize - 1) (img[pageSize - 1]! ^^^ 1)
    check h (!TreePage.verifyChecksum flipped) "checksum: cell flip caught"
    -- And one in the header.
    let flippedHeader := img.set! 8 (img[8]! ^^^ 1)
    check h (!TreePage.verifyChecksum flippedHeader)
      "checksum: header flip caught"

def run (h : Harness) : IO Unit := do
  -- CRC-32C test vector (crc32c.hpp).
  checkEq h (crc32c (bytesOf "123456789")) 0xE3069283 "crc32c: vector"
  metaRoundTrip h
  leafRoundTrip h
  leafCapacityBoundary h
  eraseAndCompact h
  internalRoundTrip h
  checksumBehaviour h

end Test.PageTest

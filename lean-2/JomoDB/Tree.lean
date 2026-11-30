/-
B-link tree layer — port of `src/tree.hpp` / `src/tree.cpp`
(03-b-link-tree.md): point lookup, insert, erase and range scan
over the buffer pool, following the latch protocol of 03 sections
3 and 6 (coupled descent, shared latches on ancestors, the
exclusive latch only on the target leaf or the separator-posting
node, root changes only through the environment's root swap).

Lean imports are acyclic, so the tree cannot reference `DbInner`
(the Db layer needs the tree). The tree is therefore parameterized
over an operations record, `Tree.Env` — the small slice of DbInner
it actually uses (buffer pool, root page id, page allocator, root
swap, closed flag). `JomoDB.Db` builds the record from the real
DbInner; see PORTING.md (P2). Observable semantics are unchanged.

Guard discipline: Lean has no RAII, so every `PageGuard` acquired
here is released explicitly at exactly the point the corresponding
C++ guard leaves scope — including on error paths (a C++ early
return destroys the guards it holds; the Lean code releases them
before returning the same error).
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.BufferPool

namespace JomoDB

-- ------------------------------------------------------------------
-- Byte-string helpers and argument validation (tree.cpp).
-- ------------------------------------------------------------------

/-- memcmp semantics: lexicographic over unsigned bytes; when one
is a proper initial segment of the other, the shorter is smaller. -/
def compareBytes (a b : ByteArray) : Int := Id.run do
  let n := min a.size b.size
  for i in [0:n] do
    let x := a[i]!
    let y := b[i]!
    if x < y then return -1
    if x > y then return 1
  if a.size < b.size then return -1
  if a.size > b.size then return 1
  return 0

/-- The C++ `valid_utf8`, byte for byte: overlong lead bytes C0/C1
rejected via the `cp < 2` check, 3-byte overlongs via `cp < 0x800`,
surrogates D800–DFFF rejected, 4-byte range 0x10000–0x10FFFF, lead
bytes F5–F7 rejected via `cp > 4`. -/
def validUtf8 (s : ByteArray) : Bool := Id.run do
  let n := s.size
  let mut i := 0
  while i < n do
    let c := s[i]!
    if c < 0x80 then
      i := i + 1
      continue
    let mut cp : UInt32 := 0
    let mut len : Nat := 0
    if (c &&& 0xE0) == 0xC0 then
      cp := (c &&& 0x1F).toUInt32
      len := 2
      if cp < 2 then return false  -- overlong lead C0/C1
    else if (c &&& 0xF0) == 0xE0 then
      cp := (c &&& 0x0F).toUInt32
      len := 3
    else if (c &&& 0xF8) == 0xF0 then
      cp := (c &&& 0x07).toUInt32
      len := 4
      if cp > 4 then return false  -- would exceed U+10FFFF
    else
      return false
    if i + len > n then return false
    for j in [1:len] do
      let cc := s[i + j]!
      if (cc &&& 0xC0) != 0x80 then return false
      cp := (cp <<< 6) ||| (cc &&& 0x3F).toUInt32
    if len == 3 then
      if cp < 0x800 then return false  -- overlong
      if cp >= 0xD800 && cp <= 0xDFFF then return false  -- surrogate
    if len == 4 && (cp < 0x10000 || cp > 0x10FFFF) then return false
    i := i + len
  return true

/-- A key parameter of the public API shape (07-public-api.md;
02 section 4): non-empty unless `allowEmpty` (the open scan bounds
of decision D6), at most `maxKeySize` bytes, valid UTF-8. Shared by
the tree layer and the transaction layer, which must reject the
same arguments before taking any lock. Order: empty, then size,
then UTF-8 — exactly the C++ `validate_key`. -/
def validateKeyArg (key : ByteArray) (allowEmpty : Bool) : Result Unit :=
  if key.isEmpty then
    if allowEmpty then .ok () else .error (ErrorState.of .InvalidArgument)
  else if key.size > maxKeySize then
    .error (ErrorState.of .KeyTooLarge)
  else if !validUtf8 key then
    .error (ErrorState.of .InvalidArgument)
  else
    .ok ()

namespace Tree

/-- The operations record the tree runs over: the slice of the
C++ `DbInner&` that tree.cpp uses. -/
structure Env where
  pool : BufferPool
  rootPageId : IO PageId
  allocatePage : IO (Result PageId)
  swapRoot : PageId → PageId → IO (Result Bool)
  isClosed : IO Bool

/-- The transaction layer's before-image read result (tree.hpp
`Tree::Lookup`). -/
structure Lookup where
  value : Option ByteArray := none
  highKeyLength : Nat := 0
  deriving Inhabited

/-- Cell sequences as owned data, used by the split machinery. -/
structure LeafData where
  key : ByteArray
  value : ByteArray
  deriving Inhabited

structure SepData where
  key : ByteArray
  child : PageId := 0
  deriving Inhabited

end Tree

/-- The tree handle: a wrapper over its environment, mirroring
`class Tree { DbInner& inner_; }`. -/
structure Tree where
  env : Tree.Env

namespace Tree

-- ------------------------------------------------------------------
-- Page reading helpers (call with the page's guard held; here the
-- guard's image is passed as a pure value).
-- ------------------------------------------------------------------

/-- First slot whose cell key is >= `key` (binary search). -/
def leafLowerBound (img : ByteArray) (key : ByteArray) : Nat := Id.run do
  let mut lo := 0
  let mut hi := TreePage.cellCount img
  while lo < hi do
    let mid := lo + (hi - lo) / 2
    if compareBytes (TreePage.leafCell img mid).key key < 0 then
      lo := mid + 1
    else
      hi := mid
  return lo

/-- The child to descend to for `key` (03 section 3): the first
separator strictly greater than `key` selects the child stored in
the slot just before it; slot 0's pseudo-cell covers "before the
first separator". With no key it is always the leftmost child. -/
def childForKey (img : ByteArray) (key : ByteArray) (hasKey : Bool) :
    PageId := Id.run do
  let count := TreePage.cellCount img
  if !hasKey then return (TreePage.internalCell img 0).child
  let mut lo := 1
  let mut hi := count
  while lo < hi do
    let mid := lo + (hi - lo) / 2
    if compareBytes (TreePage.internalCell img mid).key key <= 0 then
      lo := mid + 1
    else
      hi := mid
  return (TreePage.internalCell img (lo - 1)).child

def readLeafCells (img : ByteArray) : Array LeafData := Id.run do
  let mut cells : Array LeafData := #[]
  for i in [0:TreePage.cellCount img] do
    let cell := TreePage.leafCell img i
    cells := cells.push { key := cell.key, value := cell.value }
  return cells

/-- Separators only: slots 1..cellCount (slot 0 is the pseudo-cell). -/
def readSeparators (img : ByteArray) : Array SepData := Id.run do
  let mut seps : Array SepData := #[]
  for i in [1:TreePage.cellCount img] do
    let cell := TreePage.internalCell img i
    seps := seps.push { key := cell.key, child := cell.child }
  return seps

-- ------------------------------------------------------------------
-- Split-point choice (tree.cpp, including the NOTES on the
-- multi-page chain fallback).
-- ------------------------------------------------------------------

def leafCellTotal (cell : LeafData) : Nat :=
  slotSize + leafCellOverhead + cell.key.size + cell.value.size

def leafHalfFits (cells : Array LeafData) (begin end_ highKeyLen : Nat) :
    Bool := Id.run do
  let mut used := headerSize + highKeyLen
  for i in [begin:end_] do
    used := used + leafCellTotal cells[i]!
  return used <= pageSize

/-- Split position p: left = cells[0, p), right = cells[p, size).
The left page's high key becomes cells[p].key; the right page
keeps the old high key. The position nearest the count midpoint
at which both halves fit wins. -/
def chooseLeafSplit (cells : Array LeafData) (oldHighKeyLen : Nat) :
    Option Nat := Id.run do
  let m := cells.size
  let mut best : Option Nat := none
  let mut bestDist := 0
  for p in [1:m] do
    if !leafHalfFits cells 0 p cells[p]!.key.size then continue
    if !leafHalfFits cells p m oldHighKeyLen then continue
    let dist := if 2 * p >= m then 2 * p - m else m - 2 * p
    match best with
    | none => best := some p; bestDist := dist
    | some _ =>
      if dist < bestDist then
        best := some p; bestDist := dist
  return best

def sepCellTotal (sep : SepData) : Nat :=
  slotSize + internalCellOverhead + sep.key.size

def internalHalfFits (seps : Array SepData) (begin end_ highKeyLen : Nat) :
    Bool := Id.run do
  -- slotSize + internalCellOverhead is the slot-0 pseudo-cell.
  let mut used := headerSize + highKeyLen + slotSize + internalCellOverhead
  for i in [begin:end_] do
    used := used + sepCellTotal seps[i]!
  return used <= pageSize

/-- Midpoint index `mid`: seps[mid] moves up; left = seps[0, mid)
under high key seps[mid].key, right = seps(mid, size) under the
old high key, with seps[mid].child as the right page's leftmost. -/
def chooseInternalSplit (seps : Array SepData) (oldHighKeyLen : Nat) :
    Option Nat := Id.run do
  let m := seps.size
  let mut best : Option Nat := none
  let mut bestDist := 0
  for mid in [0:m] do
    if !internalHalfFits seps 0 mid seps[mid]!.key.size then continue
    if !internalHalfFits seps (mid + 1) m oldHighKeyLen then continue
    let dist := if 2 * mid >= m then 2 * mid - m else m - 2 * mid
    match best with
    | none => best := some mid; bestDist := dist
    | some _ =>
      if dist < bestDist then
        best := some mid; bestDist := dist
  return best

/-- Multi-page split fallback for leaves: right-to-left feasibility
DP; reconstruction greedily takes the longest feasible group at
each step. Group [begin, end) carries high key cells[end].key (or
the old high key for the last group). Returns the group start
indices, beginning with 0 and ending with the sequence length, or
none if no partition exists. -/
def partitionLeaf (cells : Array LeafData) (oldHighKeyLen : Nat) :
    Option (Array Nat) := Id.run do
  let m := cells.size
  let mut pref : Array Nat := #[0]
  for i in [0:m] do
    pref := pref.push (pref[i]! + leafCellTotal cells[i]!)
  let groupFits : Nat → Nat → Bool := fun begin end_ =>
    let hk := if end_ < m then cells[end_]!.key.size else oldHighKeyLen
    headerSize + hk + (pref[end_]! - pref[begin]!) <= pageSize
  let mut feasible : Array Bool := Array.replicate (m + 1) false
  feasible := feasible.set! m true
  -- i runs m-1 down to 0.
  for k in [0:m] do
    let i := m - 1 - k
    let mut f := false
    for end_ in [i + 1:m + 1] do
      if !f && groupFits i end_ && feasible[end_]! then f := true
    feasible := feasible.set! i f
  if !feasible[0]! then return none
  let mut starts : Array Nat := #[0]
  let mut i := 0
  while i < m do
    let mut chosen := m
    -- Longest feasible group: end runs m down to i+1.
    let mut e := m
    let mut found := false
    while e > i && !found do
      if groupFits i e && feasible[e]! then
        chosen := e; found := true
      e := e - 1
    starts := starts.push chosen
    i := chosen
  return some starts

/-- The same partition for internal nodes, in separator space.
Returns group start indices with a final sentinel of seps.size()+1:
group g holds seps[starts[g], starts[g+1]-1), the cut separator
between groups g and g+1 is seps[starts[g+1]-1], and group g+1's
leftmost child is that separator's child. Ported exactly,
including the reconstruction's `chosen == m` sentinel convention. -/
def partitionInternal (seps : Array SepData) (oldHighKeyLen : Nat) :
    Option (Array Nat) := Id.run do
  let m := seps.size
  let mut pref : Array Nat := #[0]
  for i in [0:m] do
    pref := pref.push (pref[i]! + sepCellTotal seps[i]!)
  let groupFits : Nat → Nat → Bool := fun begin end_ =>
    -- Group holds seps[begin, end); `end` is the cut index (or m).
    let hk := if end_ < m then seps[end_]!.key.size else oldHighKeyLen
    headerSize + hk + slotSize + internalCellOverhead +
      (pref[end_]! - pref[begin]!) <= pageSize
  let mut feasible : Array Bool := Array.replicate (m + 1) false
  feasible := feasible.set! m true
  -- s runs m-1 down to 0.
  for k in [0:m] do
    let s := m - 1 - k
    let mut f := false
    for e in [s:m + 1] do
      if !f && groupFits s e && (e == m || feasible[e + 1]!) then f := true
    feasible := feasible.set! s f
  if !feasible[0]! then return none
  let mut starts : Array Nat := #[0]
  let mut s := 0
  while s < m do
    let mut chosen := m
    -- e runs m down to s.
    let mut e := m
    let mut scanning := true
    while scanning do
      if groupFits s e && (e == m || feasible[e + 1]!) then
        chosen := e; scanning := false
      else if e == s then
        scanning := false
      else
        e := e - 1
    if chosen == m then
      starts := starts.push (m + 1)  -- sentinel
      s := m
    else
      starts := starts.push (chosen + 1)
      s := chosen + 1
  if starts.back! != m + 1 then starts := starts.push (m + 1)
  return some starts

-- ------------------------------------------------------------------
-- Guard helpers.
-- ------------------------------------------------------------------

/-- Stamps the page's LSN (never lowering it) and marks the frame
dirty. Every page a mutating operation dirties goes through here. -/
def stampDirty (g : PageGuard) (stamp : Lsn) : IO Unit := do
  let img ← g.bytes
  if stamp > TreePage.pageLsn img then
    g.setBytes (TreePage.setPageLsn img stamp)
  g.markDirty

/-- Builds a leaf page image holding cells[begin, end) under the
given high key and right link; none if any cell does not fit (the
C++ rebuild loops treat that as Corrupt). -/
def buildLeafImage (highKey : ByteArray) (right : PageId)
    (cells : Array LeafData) (begin end_ : Nat) : Option PageImage :=
  Id.run do
    let mut img := TreePage.setRightLink
      (TreePage.init .leaf 0 highKey) right
    for i in [begin:end_] do
      match TreePage.insertLeafCell img (i - begin) cells[i]!.key
          cells[i]!.value with
      | none => return none
      | some im => img := im
    return some img

/-- Builds an internal page image holding seps[begin, end) (inserted
at slots 1..) with the given leftmost child, high key and right
link; none on a failed insert / leftmost write. -/
def buildInternalImage (level : UInt16) (highKey : ByteArray)
    (right : PageId) (leftmost : PageId) (seps : Array SepData)
    (begin end_ : Nat) : Option PageImage := Id.run do
  let mut img := TreePage.setRightLink
    (TreePage.init .internal level highKey) right
  match TreePage.setLeftmostChild img leftmost with
  | none => return none
  | some im => img := im
  for i in [begin:end_] do
    match TreePage.insertInternalCell img (i - begin + 1) seps[i]!.key
        seps[i]!.child with
    | none => return none
    | some im => img := im
  return some img

/-- Inserts `x` at position `i` (0..size), shifting later elements
up — the analogue of the C++ vector insert used to build merged
cell sequences. -/
def insertAtArr [Inhabited α] (a : Array α) (i : Nat) (x : α) :
    Array α := Id.run do
  let mut out : Array α := #[]
  for j in [0:a.size] do
    if j == i then out := out.push x
    out := out.push a[j]!
  if i == a.size then out := out.push x
  return out

-- ------------------------------------------------------------------
-- Descent (03 section 3): coupled throughout. `parent` is the page
-- we came from, held while the next page is being fetched and
-- released only once that fetch has latched the child (or, on a
-- fetch error, before the error is returned — the C++ parent's
-- destructor runs on the return path). Ancestors are always
-- shared; the target page, if first reached shared but wanted
-- exclusively, is released and re-fetched in write mode, looping
-- to re-check its high key.
-- ------------------------------------------------------------------

partial def locateLoop (env : Env) (key : ByteArray) (hasKey : Bool)
    (stopLevel : UInt16) (leafMode : LatchMode) (pageId : PageId)
    (parent : Option PageGuard) (mode : LatchMode) :
    IO (Result PageGuard) := do
  match ← env.pool.fetch pageId mode with
  | .error e =>
    -- The fetch failed while the parent was still held (coupling);
    -- the C++ parent guard is destroyed by the return.
    if let some p := parent then p.release
    return .error e
  | .ok page =>
    -- Child is latched: release the parent now.
    if let some p := parent then p.release
    let img ← page.bytes
    if TreePage.level img < stopLevel then
      page.release
      return .error (ErrorState.of .Corrupt)
    if hasKey then
      let high := TreePage.highKey img
      if !high.isEmpty && compareBytes key high >= 0 then
        -- Move right (B-link step): this page becomes the held
        -- parent while the sibling is fetched.
        return ← locateLoop env key hasKey stopLevel leafMode
          (TreePage.rightLink img) (some page) mode
    if TreePage.level img == stopLevel then
      if mode == leafMode then
        return .ok page
      -- Reached shared but wanted exclusively: release and
      -- re-fetch the same page in write mode, then loop to
      -- re-check the high key.
      page.release
      return ← locateLoop env key hasKey stopLevel leafMode pageId
        none leafMode
    let child := childForKey img key hasKey
    return ← locateLoop env key hasKey stopLevel leafMode child
      (some page) mode

def locate (env : Env) (key : ByteArray) (hasKey : Bool)
    (stopLevel : UInt16) (leafMode : LatchMode) :
    IO (Result PageGuard) := do
  let root ← env.rootPageId  -- root latch: copy + release
  locateLoop env key hasKey stopLevel leafMode root none .read

end Tree

end JomoDB

namespace JomoDB

namespace Tree

-- ------------------------------------------------------------------
-- Search (03 section 4)
-- ------------------------------------------------------------------

/-- The value stored for `key` (an owned copy), or NotFound. -/
def get (t : Tree) (key : ByteArray) : IO (Result ByteArray) := do
  match validateKeyArg key false with
  | .error e => return .error e
  | .ok () => pure ()
  if ← t.env.isClosed then return .error (ErrorState.of .DbClosed)
  match ← locate t.env key true 0 .read with
  | .error e => return .error e
  | .ok guard =>
    let img ← guard.bytes
    let pos := leafLowerBound img key
    let result : Result ByteArray :=
      if pos < TreePage.cellCount img &&
          compareBytes (TreePage.leafCell img pos).key key == 0 then
        .ok (TreePage.leafCell img pos).value
      else
        .error (ErrorState.of .NotFound)
    guard.release
    return result

/-- The transaction layer's before-image read: the key's current
value (none = absent) plus the high-key length of its leaf. -/
def lookup (t : Tree) (key : ByteArray) : IO (Result Lookup) := do
  match validateKeyArg key false with
  | .error e => return .error e
  | .ok () => pure ()
  if ← t.env.isClosed then return .error (ErrorState.of .DbClosed)
  match ← locate t.env key true 0 .read with
  | .error e => return .error e
  | .ok guard =>
    let img ← guard.bytes
    let pos := leafLowerBound img key
    let out : Lookup := {
      highKeyLength := TreePage.highKeyLength img
      value :=
        if pos < TreePage.cellCount img &&
            compareBytes (TreePage.leafCell img pos).key key == 0 then
          some (TreePage.leafCell img pos).value
        else
          none
    }
    guard.release
    return .ok out

-- ------------------------------------------------------------------
-- Insert / splits / separator posting (03 section 5). The split
-- functions consume their page guard: on every path the guard is
-- released at the point the C++ guard is destroyed or emptied.
-- ------------------------------------------------------------------

mutual

/-- Splits the write-latched leaf so it holds `merged`, then posts
the separator. Both split pages are published via the right link
and unlatched before the posting re-descent begins. -/
partial def splitLeaf (t : Tree) (leaf : PageGuard)
    (merged : Array LeafData) (stamp : Lsn) : IO (Result Unit) := do
  let img ← leaf.bytes
  let oldHigh := TreePage.highKey img
  let oldRight := TreePage.rightLink img
  let leafId := leaf.pageId
  match chooseLeafSplit merged oldHigh.size with
  | none =>
    match partitionLeaf merged oldHigh.size with
    | none =>
      leaf.release
      return .error (ErrorState.of .ValueTooLarge)
    | some starts =>
      return ← splitLeafChain t leaf merged starts oldHigh oldRight stamp
  | some p =>
    match ← t.env.allocatePage with
    | .error e => leaf.release; return .error e
    | .ok siblingId =>
      match ← t.env.pool.newPage siblingId .write with
      | .error e => leaf.release; return .error e
      | .ok sibling =>
        -- Right sibling: upper half, old high key and right link.
        match buildLeafImage oldHigh oldRight merged p merged.size with
        | none =>
          sibling.release; leaf.release
          return .error (ErrorState.of .Corrupt)
        | some simg =>
          sibling.setBytes simg
          stampDirty sibling stamp
          let splitKey := merged[p]!.key
          -- The leaf keeps the lower half; its high key becomes
          -- the split key.
          match buildLeafImage splitKey siblingId merged 0 p with
          | none =>
            sibling.release; leaf.release
            return .error (ErrorState.of .Corrupt)
          | some limg =>
            leaf.setBytes limg
            stampDirty leaf stamp
            sibling.release
            leaf.release
            return ← postSeparator t splitKey siblingId leafId 0 stamp

/-- The multi-page form of splitLeaf: `merged` is partitioned into
the groups delimited by `starts`, one page per group, chained by
right links, with one separator posted per new page. All sibling
ids are allocated first; siblings are built one guard at a time.
A failure mid-build leaves the leaf untouched and the built
siblings unreachable, exactly as in the C++. -/
partial def splitLeafChain (t : Tree) (leaf : PageGuard)
    (merged : Array LeafData) (starts : Array Nat)
    (oldHigh : ByteArray) (oldRight : PageId) (stamp : Lsn) :
    IO (Result Unit) := do
  let leafId := leaf.pageId
  let groups := starts.size - 1
  if groups < 2 then
    leaf.release
    return .error (ErrorState.of .Corrupt)
  let mut ids : Array PageId := #[leafId]
  let mut allocError : Option ErrorState := none
  for _ in [1:groups] do
    if allocError.isNone then
      match ← t.env.allocatePage with
      | .error e => allocError := some e
      | .ok id => ids := ids.push id
  if let some e := allocError then
    leaf.release
    return .error e
  -- Build the siblings one guard at a time.
  for g in [1:groups] do
    match ← t.env.pool.newPage ids[g]! .write with
    | .error e => leaf.release; return .error e
    | .ok guard =>
      let last := g + 1 == groups
      let high := if last then oldHigh else merged[starts[g + 1]!]!.key
      let right := if last then oldRight else ids[g + 1]!
      match buildLeafImage high right merged starts[g]! starts[g + 1]! with
      | none =>
        guard.release; leaf.release
        return .error (ErrorState.of .Corrupt)
      | some simg =>
        guard.setBytes simg
        stampDirty guard stamp
        guard.release
  -- The leaf keeps group 0.
  match buildLeafImage merged[starts[1]!]!.key ids[1]! merged 0
      starts[1]! with
  | none =>
    leaf.release
    return .error (ErrorState.of .Corrupt)
  | some limg =>
    leaf.setBytes limg
    stampDirty leaf stamp
    leaf.release
    -- Post one separator per new sibling, in key order.
    for g in [1:groups] do
      match ← postSeparator t merged[starts[g]!]!.key ids[g]! leafId 0
          stamp with
      | .error e => return .error e
      | .ok () => pure ()
    return .ok ()

/-- Splits the write-latched internal node so it holds `merged`,
then posts the separator that moves up. -/
partial def splitInternal (t : Tree) (node : PageGuard)
    (merged : Array SepData) (leftmost : PageId) (level : UInt16)
    (stamp : Lsn) : IO (Result Unit) := do
  let img ← node.bytes
  let oldHigh := TreePage.highKey img
  let oldRight := TreePage.rightLink img
  let nodeId := node.pageId
  match chooseInternalSplit merged oldHigh.size with
  | none =>
    match partitionInternal merged oldHigh.size with
    | none =>
      node.release
      return .error (ErrorState.of .Corrupt)
    | some starts =>
      return ← splitInternalChain t node merged leftmost level starts
        oldHigh oldRight stamp
  | some m =>
    let upKey := merged[m]!.key
    match ← t.env.allocatePage with
    | .error e => node.release; return .error e
    | .ok siblingId =>
      match ← t.env.pool.newPage siblingId .write with
      | .error e => node.release; return .error e
      | .ok sibling =>
        -- Right sibling: separators after the one that moves up;
        -- its leftmost child is that separator's child.
        match buildInternalImage level oldHigh oldRight merged[m]!.child
            merged (m + 1) merged.size with
        | none =>
          sibling.release; node.release
          return .error (ErrorState.of .Corrupt)
        | some simg =>
          sibling.setBytes simg
          stampDirty sibling stamp
          -- The node keeps the separators before the moved-up one.
          match buildInternalImage level upKey siblingId leftmost merged
              0 m with
          | none =>
            sibling.release; node.release
            return .error (ErrorState.of .Corrupt)
          | some nimg =>
            node.setBytes nimg
            stampDirty node stamp
            sibling.release
            node.release
            return ← postSeparator t upKey siblingId nodeId level stamp

/-- The multi-page form of splitInternal: group g holds
seps[starts[g], starts[g+1]-1); the separator at starts[g+1]-1
moves up between groups g and g+1. -/
partial def splitInternalChain (t : Tree) (node : PageGuard)
    (merged : Array SepData) (leftmost : PageId) (level : UInt16)
    (starts : Array Nat) (oldHigh : ByteArray) (oldRight : PageId)
    (stamp : Lsn) : IO (Result Unit) := do
  let nodeId := node.pageId
  let groups := starts.size - 1
  if groups < 2 then
    node.release
    return .error (ErrorState.of .Corrupt)
  let mut ids : Array PageId := #[nodeId]
  let mut allocError : Option ErrorState := none
  for _ in [1:groups] do
    if allocError.isNone then
      match ← t.env.allocatePage with
      | .error e => allocError := some e
      | .ok id => ids := ids.push id
  if let some e := allocError then
    node.release
    return .error e
  for g in [1:groups] do
    match ← t.env.pool.newPage ids[g]! .write with
    | .error e => node.release; return .error e
    | .ok guard =>
      let last := g + 1 == groups
      let high := if last then oldHigh
        else merged[starts[g + 1]! - 1]!.key
      let right := if last then oldRight else ids[g + 1]!
      match buildInternalImage level high right
          merged[starts[g]! - 1]!.child merged starts[g]!
          (starts[g + 1]! - 1) with
      | none =>
        guard.release; node.release
        return .error (ErrorState.of .Corrupt)
      | some simg =>
        guard.setBytes simg
        stampDirty guard stamp
        guard.release
  -- The node keeps group 0 under the first cut separator's key.
  match buildInternalImage level merged[starts[1]! - 1]!.key ids[1]!
      leftmost merged 0 (starts[1]! - 1) with
  | none =>
    node.release
    return .error (ErrorState.of .Corrupt)
  | some nimg =>
    node.setBytes nimg
    stampDirty node stamp
    node.release
    -- Post each cut separator, in key order.
    for g in [0:groups - 1] do
      match ← postSeparator t merged[starts[g + 1]! - 1]!.key ids[g + 1]!
          nodeId level stamp with
      | .error e => return .error e
      | .ok () => pure ()
    return .ok ()

/-- Posts the separator (splitKey → newPage) for the node
`splitPage` that split at `splitLevel`: by root installation if
that node is still the root, otherwise by a coupled re-descent to
its parent. -/
partial def postSeparator (t : Tree) (splitKey : ByteArray)
    (newPage splitPage : PageId) (splitLevel : UInt16) (stamp : Lsn) :
    IO (Result Unit) := do
  if (← t.env.rootPageId) == splitPage then
    match ← installRoot t splitKey newPage splitPage splitLevel stamp with
    | .error e => return .error e
    | .ok true => return .ok ()
    | .ok false => pure ()  -- root changed: fall through to re-descent
  let targetLevel := splitLevel + 1
  match ← locate t.env splitKey true targetLevel .write with
  | .error e => return .error e
  | .ok guard =>
    let img ← guard.bytes
    let seps := readSeparators img
    let leftmost := (TreePage.internalCell img 0).child
    let mut idx := 0
    while idx < seps.size &&
        compareBytes seps[idx]!.key splitKey <= 0 do
      idx := idx + 1
    -- Separator slots start at 1 (slot 0 is the pseudo-cell).
    match TreePage.insertInternalCell img (idx + 1) splitKey newPage with
    | some nimg =>
      guard.setBytes nimg
      stampDirty guard stamp
      guard.release
      return .ok ()
    | none =>
      let merged := insertAtArr seps idx { key := splitKey, child := newPage }
      return ← splitInternal t guard merged leftmost targetLevel stamp

/-- Prepares a new root above `splitPage` and installs it via the
root swap. ok(true) if installed, ok(false) if the root changed
meanwhile (the prepared page is then unreachable). -/
partial def installRoot (t : Tree) (splitKey : ByteArray)
    (newPage splitPage : PageId) (splitLevel : UInt16) (stamp : Lsn) :
    IO (Result Bool) := do
  match ← t.env.allocatePage with
  | .error e => return .error e
  | .ok rootId =>
    match ← t.env.pool.newPage rootId .write with
    | .error e => return .error e
    | .ok guard =>
      let built : Option PageImage := Id.run do
        let mut img := TreePage.init .internal (splitLevel + 1)
          ByteArray.empty
        match TreePage.setLeftmostChild img splitPage with
        | none => return none
        | some im => img := im
        match TreePage.insertInternalCell img 1 splitKey newPage with
        | none => return none
        | some im => return some im
      match built with
      | none =>
        guard.release
        return .error (ErrorState.of .Corrupt)
      | some nimg =>
        guard.setBytes nimg
        stampDirty guard stamp
        guard.release  -- the root latch is held only for the swap
        return ← t.env.swapRoot splitPage rootId

end

/-- Inserts or overwrites (03 section 5). Every page the operation
dirties is stamped with `stamp` as its page LSN (never lowered). -/
def put (t : Tree) (key value : ByteArray) (stamp : Lsn := 0) :
    IO (Result Unit) := do
  match validateKeyArg key false with
  | .error e => return .error e
  | .ok () => pure ()
  if value.size > absoluteMaxValueSize then
    return .error (ErrorState.of .ValueTooLarge)
  if ← t.env.isClosed then return .error (ErrorState.of .DbClosed)
  match ← locate t.env key true 0 .write with
  | .error e => return .error e
  | .ok guard =>
    let img ← guard.bytes
    -- The per-operation value limit of 02 section 5, against the
    -- high key of the leaf the key lands in (decision D5).
    let limit := pageSize - headerSize - slotSize - leafCellOverhead -
      key.size - TreePage.highKeyLength img
    if value.size > limit then
      guard.release
      return .error (ErrorState.of .ValueTooLarge)
    let pos := leafLowerBound img key
    let found := pos < TreePage.cellCount img &&
      compareBytes (TreePage.leafCell img pos).key key == 0
    if found then
      -- Overwrite: in place if the new cell fits once the old one
      -- is removed; otherwise split with the merged sequence.
      let old := TreePage.leafCell img pos
      let oldTotal := leafCellOverhead + old.key.size + old.value.size
      let newTotal := leafCellOverhead + key.size + value.size
      let usedAfter := headerSize + TreePage.highKeyLength img +
        slotSize * TreePage.cellCount img + TreePage.liveContentBytes img -
        oldTotal + newTotal
      if usedAfter <= pageSize then
        let erased := TreePage.eraseCell img pos
        match TreePage.insertLeafCell erased pos key value with
        | none =>
          guard.release
          return .error (ErrorState.of .Corrupt)
        | some nimg =>
          guard.setBytes nimg
          stampDirty guard stamp
          guard.release
          return .ok ()
      let merged := readLeafCells img
      let merged := merged.set! pos { key := key, value := value }
      return ← splitLeaf t guard merged stamp
    match TreePage.insertLeafCell img pos key value with
    | some nimg =>
      guard.setBytes nimg
      stampDirty guard stamp
      guard.release
      return .ok ()
    | none =>
      -- Does not fit even after compaction: split with the merged
      -- sequence (the new cell inserted in key order).
      let merged := insertAtArr (readLeafCells img) pos { key := key, value := value }
      return ← splitLeaf t guard merged stamp

-- ------------------------------------------------------------------
-- Delete (03 section 7): no merge, no redistribution.
-- ------------------------------------------------------------------

def erase (t : Tree) (key : ByteArray) (stamp : Lsn := 0) :
    IO (Result Unit) := do
  match validateKeyArg key false with
  | .error e => return .error e
  | .ok () => pure ()
  if ← t.env.isClosed then return .error (ErrorState.of .DbClosed)
  match ← locate t.env key true 0 .write with
  | .error e => return .error e
  | .ok guard =>
    let img ← guard.bytes
    let pos := leafLowerBound img key
    if pos >= TreePage.cellCount img ||
        compareBytes (TreePage.leafCell img pos).key key != 0 then
      guard.release
      return .error (ErrorState.of .NotFound)
    guard.setBytes (TreePage.eraseCell img pos)
    stampDirty guard stamp
    guard.release
    return .ok ()

-- ------------------------------------------------------------------
-- Range scan (03 section 8)
-- ------------------------------------------------------------------

/-- One leaf-to-leaf step of the scan loop. The current leaf's
guard is held on entry; moving right fetches the next leaf while
the current one is still held and releases the current one only
after the fetch has latched the next (coupling). Every exit path
releases the guard it holds. -/
partial def scanLoop (t : Tree) (guard : PageGuard)
    (startB endB : ByteArray) (hasStart hasEnd : Bool)
    (visit : ByteArray → ByteArray → IO Bool)
    (lastKey : Option ByteArray) : IO (Result Bool) := do
  let img ← guard.bytes
  let high := TreePage.highKey img
  -- Skip a leaf the scan has already passed (03 section 8's
  -- high-key re-check against the last returned key).
  let passed := match lastKey with
    | some lk => !high.isEmpty && compareBytes lk high >= 0
    | none => false
  let mut hitEnd := false
  let mut curLast := lastKey
  if !passed then
    for i in [0:TreePage.cellCount img] do
      if !hitEnd then
        let cell := TreePage.leafCell img i
        if hasStart && compareBytes cell.key startB < 0 then
          pure ()
        else if hasEnd && compareBytes cell.key endB >= 0 then
          hitEnd := true
        else
          -- Copy the entry out and hand it to the visitor while
          -- this leaf is still latched.
          if ← visit cell.key cell.value then
            curLast := some cell.key
          else
            guard.release
            return .ok false  -- stopped early
  if hitEnd then
    guard.release
    return .ok true
  let right := TreePage.rightLink img
  if right == noPage then
    guard.release
    return .ok true
  if hasEnd && (high.isEmpty || compareBytes high endB >= 0) then
    guard.release
    return .ok true  -- everything further is >= end
  match ← t.env.pool.fetch right .read with
  | .error e =>
    guard.release
    return .error e
  | .ok next =>
    guard.release
    return ← scanLoop t next startB endB hasStart hasEnd visit curLast

/-- The visitor form of the range scan: each entry in
[start, end) is handed to `visit` while its leaf is still
read-latched; `visit` returns false to stop early. The result is
ok(true) if the scan reached the end of the range, ok(false) if
the visitor stopped it. -/
def scanRangeVisit (t : Tree) (start end_ : ByteArray)
    (visit : ByteArray → ByteArray → IO Bool) : IO (Result Bool) := do
  match validateKeyArg start true with
  | .error e => return .error e
  | .ok () => pure ()
  match validateKeyArg end_ true with
  | .error e => return .error e
  | .ok () => pure ()
  if ← t.env.isClosed then return .error (ErrorState.of .DbClosed)
  if !start.isEmpty && !end_.isEmpty && compareBytes start end_ >= 0 then
    return .ok true
  match ← locate t.env start (!start.isEmpty) 0 .read with
  | .error e => return .error e
  | .ok guard =>
    scanLoop t guard start end_ (!start.isEmpty) (!end_.isEmpty) visit none

/-- All entries with start <= key < end, in ascending key order.
An empty `start` means "from the first key"; an empty `end` means
"to the end of the tree" (decision D6). -/
def scanRange (t : Tree) (start end_ : ByteArray) :
    IO (Result (Array Entry)) := do
  let out ← IO.mkRef (#[] : Array Entry)
  match ← scanRangeVisit t start end_ (fun k v => do
      out.modify (·.push { key := k, value := v })
      return true) with
  | .error e => return .error e
  | .ok _ => return .ok (← out.get)

end Tree

end JomoDB

/-
Port of `tests/tree_test.cpp`: B-link tree operations
(03-b-link-tree.md). Scripted cases (CRUD, splits, root
installation, multi-level growth, scans, boundary sizes), the
invariant checker, and a randomized model test against an ordered
model with a tiny buffer pool.

The C++ fixture is a real `DbInner`; here the fixture is a
test-side mini-DbInner built from DiskManager + BufferPool +
IO.Ref state, providing exactly the `Tree.Env` operations
(create / allocate / root swap / close / reopen) with the same
initial meta values as `DbInner::create` (page_count starts at 2:
meta + root; root_page_id = 1; next_tx_id = 1; created-with
version = (0 << 32) | 1). The WAL is empty for tree-only use, so
reopen needs no recovery — the production open path is M4's
Db.lean. See PORTING.md (P2).

The C++ random test uses std::mt19937_64; Lean cannot reproduce
that stream. The random test below uses a deterministic
xorshift64* PRNG with the same seeds and the same op mix /
key-value generation structure / periodic full-check cadence as
the C++ test: the op stream differs from the C++ run, while the
checked properties are the same.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.DiskManager
import JomoDB.BufferPool
import JomoDB.Tree
import Test.Harness
import Test.TreeChecker

namespace Test.TreeTest

open JomoDB

-- ------------------------------------------------------------------
-- Fixture: test-side mini-DbInner.
-- ------------------------------------------------------------------

private def scratchDir : String :=
  "/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch"

private def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def scratchPath (name : String) : IO String := do
  IO.FS.createDirAll scratchDir
  let stamp ← IO.monoMsNow
  return s!"{scratchDir}/tree-{stamp}-{name}"

private def cleanup (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")

/-- Mini-DbInner state behind the fixture: the meta page fields in
memory (the persisted copy is rewritten on every allocate / root
swap, as `DbInner::write_meta_locked` does), guarded by one mutex
(the C++ allocator mutex + root latch pair, serialized here). -/
structure MiniDb where
  path : String
  disk : DiskManager
  pool : BufferPool
  metaRef : IO.Ref MetaPage
  lock : Std.BaseMutex
  closed : IO.Ref Bool
  tree : Tree

namespace MiniDb

def rootId (fx : MiniDb) : IO PageId := return (← fx.metaRef.get).rootPageId

def pageCount (fx : MiniDb) : IO UInt64 := return (← fx.metaRef.get).pageCount

def checkerEnv (fx : MiniDb) : TreeChecker.Env :=
  { pool := fx.pool, rootPageId := fx.rootId }

private def withLock (fx : MiniDb) (k : IO α) : IO α := do
  fx.lock.lock
  try k finally fx.lock.unlock

/-- Builds the fixture (pool + Env + Tree) over an already-open
disk manager whose files hold `meta` at page 0. -/
def assemble (path : String) (disk : DiskManager) (frames : Nat)
    (metaPg : MetaPage) : IO MiniDb := do
  let pool ← BufferPool.new disk frames (fun _ => return .ok ())
  let metaRef ← IO.mkRef metaPg
  let lock ← Std.BaseMutex.new
  let closed ← IO.mkRef false
  -- The closures below reference the fixture's fields before the
  -- structure exists; build a prototype to share the refs, then
  -- override pool/tree. (The refs are the shared state; the
  -- prototype's pool/tree are never used.)
  let proto : MiniDb :=
    { path, disk, pool, metaRef := metaRef, lock, closed,
      tree := ⟨{
        pool, rootPageId := return 0,
        allocatePage := return .ok 0,
        swapRoot := fun _ _ => return .ok false,
        isClosed := return true }⟩ }
  let env : Tree.Env := {
    pool
    rootPageId := return (← metaRef.get).rootPageId
    allocatePage := proto.withLock do
      if ← closed.get then
        return .error (ErrorState.of .DbClosed)
      let m ← metaRef.get
      let id := m.pageCount
      let m' := { m with pageCount := id + 1, nextTxId := 1 }
      match ← disk.writePage 0 (encodeMetaPage m') with
      | .error e => return .error e  -- allocation did not happen
      | .ok () =>
        metaRef.set m'
        return .ok id
    swapRoot := fun expected newRoot => proto.withLock do
      let m ← metaRef.get
      if m.rootPageId != expected then return .ok false
      let m' := { m with rootPageId := newRoot, nextTxId := 1 }
      match ← disk.writePage 0 (encodeMetaPage m') with
      | .error e => return .error e  -- the swap did not happen
      | .ok () =>
        metaRef.set m'
        return .ok true
    isClosed := closed.get
  }
  return { proto with tree := ⟨env⟩ }

def create (h : Harness) (name : String) (frames : Nat) :
    IO MiniDb := do
  let path ← scratchPath name
  cleanup path
  let dbFile ← File.open path (oRdWr ||| oCreat ||| oTrunc)
  let walFile ← File.open (path ++ ".wal") (oRdWr ||| oCreat ||| oTrunc)
  match dbFile, walFile with
  | .ok dbf, .ok walf =>
    check h true "fixture: files open"
    -- DbInner::create's initial meta: root 1, page_count 2,
    -- next_tx_id 1, created-with version (0 << 32) | 1.
    let metaPg : MetaPage :=
      { rootPageId := 1, pageCount := 2, nextTxId := 1,
        createdWithVersion := 1 }
    match ← dbf.writeAt 0 (encodeMetaPage metaPg) with
    | .ok () => check h true "fixture: meta written"
    | .error _ => check h false "fixture: meta written"
    let rootImg := TreePage.sealChecksum
      (TreePage.init .leaf 0 ByteArray.empty)
    match ← dbf.writeAt pageSize.toUInt64 rootImg with
    | .ok () => check h true "fixture: root written"
    | .error _ => check h false "fixture: root written"
    match ← dbf.sync with
    | .ok () => check h true "fixture: db synced"
    | .error _ => check h false "fixture: db synced"
    match ← walf.sync with
    | .ok () => check h true "fixture: wal synced"
    | .error _ => check h false "fixture: wal synced"
    let disk ← DiskManager.new dbf walf 0
    assemble path disk frames metaPg
  | _, _ =>
    check h false "fixture: files open"
    let disk ← DiskManager.new {} {} 0
    assemble path disk frames {}

/-- The close protocol's tree-relevant half: flush all dirty
pages, sync the DB file, close both files. -/
def close (fx : MiniDb) : IO (Result Unit) := do
  let flushed ← fx.pool.flushAll
  let synced ← fx.disk.syncDb
  fx.disk.closeFiles
  fx.closed.set true
  match flushed with
  | .error e => return .error e
  | .ok () => return synced

def reopen (h : Harness) (fx : MiniDb) (frames : Nat) : IO MiniDb := do
  match ← fx.close with
  | .ok () => check h true "fixture: close for reopen"
  | .error _ => check h false "fixture: close for reopen"
  let dbFile ← File.open fx.path oRdWr
  let walFile ← File.open (fx.path ++ ".wal") oRdWr
  match dbFile, walFile with
  | .ok dbf, .ok walf =>
    check h true "fixture: reopen files"
    let mut metaPg : MetaPage := {}
    match ← dbf.readAt 0 pageSize with
    | .error _ => check h false "fixture: reopen meta read"
    | .ok img =>
      match decodeMetaPage img with
      | .error _ => check h false "fixture: reopen meta decode"
      | .ok m =>
        check h true "fixture: reopen meta decode"
        metaPg := m
    let walEnd ← match ← walf.size with
      | .ok sz => pure sz
      | .error _ => pure 0
    let disk ← DiskManager.new dbf walf walEnd
    assemble fx.path disk frames metaPg
  | _, _ =>
    check h false "fixture: reopen files"
    let disk ← DiskManager.new {} {} 0
    assemble fx.path disk frames {}

def dispose (h : Harness) (fx : MiniDb) : IO Unit := do
  match ← fx.close with
  | .ok () => check h true "fixture: close"
  | .error _ => check h false "fixture: close"
  cleanup fx.path

end MiniDb

-- ------------------------------------------------------------------
-- Model: an ordered map as a sorted array of entries.
-- ------------------------------------------------------------------

abbrev Model := Array (ByteArray × ByteArray)

def modelLookup (m : Model) (k : ByteArray) : Option ByteArray :=
  (m.find? (fun e => compareBytes e.1 k == 0)).map (·.2)

def modelPut (m : Model) (k v : ByteArray) : Model := Id.run do
  let mut out : Model := #[]
  let mut placed := false
  for e in m do
    match compareBytes e.1 k with
    | 0 =>
      out := out.push (k, v); placed := true
    | c =>
      if !placed && c > 0 then
        out := out.push (k, v); placed := true
      out := out.push e
  if !placed then out := out.push (k, v)
  return out

def modelErase (m : Model) (k : ByteArray) : Model :=
  m.filter (fun e => compareBytes e.1 k != 0)

-- ------------------------------------------------------------------
-- Shared test helpers.
-- ------------------------------------------------------------------

def patternValue (n seed : Nat) : ByteArray :=
  ⟨(Array.range n).map fun i => ((i * 31 + seed * 17) % 256).toUInt8⟩

/-- "k%03d"-style keys: a letter prefix plus a zero-padded number. -/
def fmtKey (p : String) (w i : Nat) : ByteArray :=
  let s := toString i
  bytesOf (p ++ String.ofList (List.replicate (w - s.length) '0') ++ s)

def paddedKey (first : Char) (len : Nat) : ByteArray :=
  bytesOf (String.ofList (first :: List.replicate (len - 1) 'x'))

def checkTree (h : Harness) (fx : MiniDb) (where_ : String) :
    IO Unit := do
  match ← TreeChecker.run fx.checkerEnv with
  | (true, _) => check h true s!"invariants at {where_}"
  | (false, why) => check h false s!"invariants at {where_}: {why}"

def checkGet (h : Harness) (tree : Tree) (model : Model)
    (key : ByteArray) : IO Unit := do
  let got ← tree.get key
  match got, modelLookup model key with
  | .error e, none =>
    check h true "get: absent"
    checkEq h e.error .NotFound "get: NotFound"
  | .ok v, some mv =>
    check h true "get: present"
    checkBytes h v mv "get: value"
  | .ok _, none =>
    check h false "get: absent"
    check h false "get: NotFound"
  | .error _, some _ =>
    check h false "get: present"
    check h false "get: value"

def checkScan (h : Harness) (tree : Tree) (model : Model)
    (start end_ : ByteArray) : IO Unit := do
  match ← tree.scanRange start end_ with
  | .error e => check h false s!"scan: ok ({e.error})"
  | .ok got =>
    check h true "scan: ok"
    let expected := model.filter fun e =>
      (start.isEmpty || compareBytes e.1 start >= 0) &&
      (end_.isEmpty || compareBytes e.1 end_ < 0)
    checkEq h got.size expected.size "scan: size"
    if got.size == expected.size then
      for i in [0:expected.size] do
        checkBytes h got[i]!.key expected[i]!.1 "scan: key"
        checkBytes h got[i]!.value expected[i]!.2 "scan: value"

def checkFull (h : Harness) (tree : Tree) (model : Model) : IO Unit :=
  checkScan h tree model ByteArray.empty ByteArray.empty

def checkPut (h : Harness) (tree : Tree) (k v : ByteArray) :
    IO Bool := do
  match ← tree.put k v with
  | .ok () => check h true "put: ok"; return true
  | .error e => check h false s!"put: ok ({e.error})"; return false

def fetchRootImage (fx : MiniDb) : IO (Option ByteArray) := do
  TreeChecker.fetchCopy fx.pool (← fx.rootId)

end Test.TreeTest

namespace Test.TreeTest

open JomoDB

-- ------------------------------------------------------------------
-- Scripted tests (check-for-check ports of tree_test.cpp).
-- ------------------------------------------------------------------

def singleLeafCrudAndValidation (h : Harness) : IO Unit := do
  let fx ← MiniDb.create h "crud" 16
  let tree := fx.tree
  let mut model : Model := #[]
  checkGet h tree model (bytesOf "a")
  match ← tree.erase (bytesOf "a") with
  | .ok () => check h false "crud: erase missing fails"
  | .error e => checkEq h e.error .NotFound "crud: erase missing NotFound"
  if ← checkPut h tree (bytesOf "a") (bytesOf "1") then
    model := modelPut model (bytesOf "a") (bytesOf "1")
  if ← checkPut h tree (bytesOf "b") ByteArray.empty then  -- empty value
    model := modelPut model (bytesOf "b") ByteArray.empty
  checkGet h tree model (bytesOf "a")
  checkGet h tree model (bytesOf "b")
  if ← checkPut h tree (bytesOf "a") (bytesOf "22") then  -- overwrite
    model := modelPut model (bytesOf "a") (bytesOf "22")
  checkGet h tree model (bytesOf "a")
  match ← tree.erase (bytesOf "a") with
  | .ok () => check h true "crud: erase a"
  | .error _ => check h false "crud: erase a"
  model := modelErase model (bytesOf "a")
  checkGet h tree model (bytesOf "a")
  match ← tree.erase (bytesOf "a") with
  | .ok () => check h false "crud: erase a again fails"
  | .error e => checkEq h e.error .NotFound "crud: erase a again NotFound"
  -- Validation (07): empty key, oversized key, malformed UTF-8,
  -- oversized value.
  match ← tree.put ByteArray.empty (bytesOf "v") with
  | .ok () => check h false "crud: empty key rejected"
  | .error e => checkEq h e.error .InvalidArgument "crud: empty key"
  match ← tree.get ByteArray.empty with
  | .ok _ => check h false "crud: empty get rejected"
  | .error e => checkEq h e.error .InvalidArgument "crud: empty get"
  let bigKey := filled 1025 'k'.toNat.toUInt8
  match ← tree.put bigKey (bytesOf "v") with
  | .ok () => check h false "crud: big key rejected"
  | .error e => checkEq h e.error .KeyTooLarge "crud: big key"
  let badUtf8 : ByteArray := ⟨#[0xFF, 0xFE]⟩
  match ← tree.put badUtf8 (bytesOf "v") with
  | .ok () => check h false "crud: bad utf8 rejected"
  | .error e => checkEq h e.error .InvalidArgument "crud: bad utf8"
  match ← tree.put (bytesOf "ok") (patternValue 4026 1) with
  | .ok () => check h false "crud: big value rejected"
  | .error e => checkEq h e.error .ValueTooLarge "crud: big value"
  match ← tree.scanRange ByteArray.empty badUtf8 with
  | .ok _ => check h false "crud: bad scan rejected"
  | .error e => checkEq h e.error .InvalidArgument "crud: bad scan"
  checkFull h tree model
  checkTree h fx "crud"
  fx.dispose h

def leafSplitAndRootInstall (h : Harness) : IO Unit := do
  let fx ← MiniDb.create h "split" 8
  let tree := fx.tree
  let mut model : Model := #[]
  for i in [0:200] do
    let k := fmtKey "k" 3 i
    let v := patternValue 64 i
    if ← checkPut h tree k v then model := modelPut model k v
  -- The root must have been replaced by an internal node.
  check h ((← fx.rootId) != 1) "split: root replaced"
  match ← fetchRootImage fx with
  | some img =>
    check h (TreePage.type img == .internal) "split: root internal"
    checkEq h (TreePage.level img) 1 "split: root level 1"
  | none =>
    check h false "split: root internal"
    check h false "split: root level 1"
  checkTree h fx "split"
  checkFull h tree model
  for i in [0:200] do
    if i % 7 == 0 then checkGet h tree model (fmtKey "k" 3 i)
  checkScan h tree model (bytesOf "k050") (bytesOf "k060")
  checkScan h tree model (bytesOf "k199") ByteArray.empty
  checkScan h tree model ByteArray.empty (bytesOf "k003")
  checkScan h tree model (bytesOf "k060") (bytesOf "k060")  -- empty range
  checkScan h tree model (bytesOf "k070") (bytesOf "k060")  -- start > end
  fx.dispose h

def threeLevelGrowth (h : Harness) : IO Unit := do
  let fx ← MiniDb.create h "height" 8
  let tree := fx.tree
  let mut model : Model := #[]
  for i in [0:5000] do
    let k := fmtKey "n" 5 i
    let v := patternValue 200 i
    if ← checkPut h tree k v then model := modelPut model k v
  match ← fetchRootImage fx with
  | some img => checkEq h (TreePage.level img) 2 "height: root level 2"
  | none => check h false "height: root level 2"
  checkTree h fx "height"
  checkFull h tree model
  for i in [0:5000] do
    if i % 97 == 0 then checkGet h tree model (fmtKey "n" 5 i)
  fx.dispose h
  -- Random insertion order into a fresh tree (Fisher–Yates with
  -- the test PRNG below, seeded 42 as in the C++ shuffle).
  let gx ← MiniDb.create h "height-rand" 8
  let tree2 := gx.tree
  let mut model2 : Model := #[]
  -- Inline xorshift64* (seeded 42), local to this shuffle.
  let rngState ← IO.mkRef
    (42 * 0x9E3779B97F4A7C15 + 0x165667B19E3779F9 : UInt64)
  let below : Nat → IO Nat := fun n => do
    let mut x ← rngState.get
    x := x ^^^ (x >>> 12); x := x ^^^ (x <<< 25); x := x ^^^ (x >>> 27)
    rngState.set x
    return ((x * 0x2545F4914F6CDD1D) % n.toUInt64).toNat
  let mut order : Array Nat := (Array.range 4000)
  for i in [1:4000] do
    let idx := 4000 - i
    let j ← below (idx + 1)
    let tmp := order[idx]!
    order := order.set! idx order[j]!
    order := order.set! j tmp
  for idx in order do
    let k := fmtKey "s" 5 idx
    let v := patternValue 300 idx
    if ← checkPut h tree2 k v then model2 := modelPut model2 k v
  match ← fetchRootImage gx with
  | some img => checkEq h (TreePage.level img) 2 "height-rand: level 2"
  | none => check h false "height-rand: level 2"
  checkTree h gx "height-rand"
  checkFull h tree2 model2
  gx.dispose h

def eraseEmptiesLeafNoMerge (h : Harness) : IO Unit := do
  let fx ← MiniDb.create h "erase" 8
  let tree := fx.tree
  let mut model : Model := #[]
  for i in [0:60] do
    let k := fmtKey "a" 2 i
    let v := patternValue 300 i
    if ← checkPut h tree k v then model := modelPut model k v
  -- Erase a contiguous run long enough to empty at least one
  -- whole leaf (a leaf here holds ~13 entries).
  for i in [10:50] do
    let k := fmtKey "a" 2 i
    match ← tree.erase k with
    | .ok () => check h true "erase: ok"
    | .error _ => check h false "erase: ok"
    model := modelErase model k
  checkTree h fx "erase"
  checkFull h tree model
  checkGet h tree model (bytesOf "a25")  -- inside the erased run
  checkGet h tree model (bytesOf "a05")  -- neighbours survive
  checkGet h tree model (bytesOf "a55")
  -- Walk the leaf level and confirm an empty leaf is still linked.
  let mut id ← fx.rootId
  let mut atLeaf := false
  while !atLeaf do
    match ← TreeChecker.fetchCopy fx.pool id with
    | none => check h false "erase: descend fetch"; atLeaf := true
    | some img =>
      if TreePage.type img == .leaf then
        atLeaf := true
      else
        id := (TreePage.internalCell img 0).child
  let mut emptyLeaves := 0
  let mut cur := id
  while cur != noPage do
    match ← TreeChecker.fetchCopy fx.pool cur with
    | none =>
      check h false "erase: chain fetch"
      cur := noPage
    | some img =>
      if TreePage.cellCount img == 0 then emptyLeaves := emptyLeaves + 1
      cur := TreePage.rightLink img
  check h (emptyLeaves >= 1) "erase: an empty leaf remains linked"
  fx.dispose h

def boundarySizes (h : Harness) : IO Unit := do
  let fx ← MiniDb.create h "bounds" 8
  let tree := fx.tree
  let mut model : Model := #[]
  let key1024 := filled 1024 'K'.toNat.toUInt8
  let v1978 := patternValue 1978 3
  if ← checkPut h tree key1024 v1978 then  -- guaranteed limit
    model := modelPut model key1024 v1978
  let v4025 := patternValue 4025 4
  if ← checkPut h tree (bytesOf "x") v4025 then  -- per-op, HK = 0
    model := modelPut model (bytesOf "x") v4025
  let key1024b := filled 1024 'L'.toNat.toUInt8
  let v1979 := patternValue 1979 5
  if ← checkPut h tree key1024b v1979 then  -- fits per-op here
    model := modelPut model key1024b v1979
  match ← tree.put (bytesOf "y") (patternValue 4026 6) with
  | .ok () => check h false "bounds: 4026 rejected"
  | .error e => checkEq h e.error .ValueTooLarge "bounds: 4026"
  for i in [0:300] do
    let k := fmtKey "m" 3 i
    let v := patternValue 100 i
    if ← checkPut h tree k v then model := modelPut model k v
  checkTree h fx "bounds"
  checkFull h tree model
  checkGet h tree model (bytesOf "x")
  checkGet h tree model key1024
  fx.dispose h
  -- Overwrite that only fits by splitting the (root) leaf.
  let gx ← MiniDb.create h "bounds2" 8
  let tree2 := gx.tree
  let mut model2 : Model := #[]
  for i in [0:19] do
    let k := fmtKey "o" 2 i
    let v := patternValue 200 i
    if ← checkPut h tree2 k v then model2 := modelPut model2 k v
  checkEq h (← gx.rootId) 1 "bounds2: still a single leaf"
  let big := patternValue 1978 9
  if ← checkPut h tree2 (bytesOf "o00") big then
    model2 := modelPut model2 (bytesOf "o00") big
  check h ((← gx.rootId) != 1) "bounds2: the overwrite split it"
  checkTree h gx "bounds2"
  checkFull h tree2 model2
  gx.dispose h

def internalSplitByteBoundary (h : Harness) : IO Unit := do
  let fx ← MiniDb.create h "ibound" 64
  let tree := fx.tree
  let mut model : Model := #[]
  -- Each 1,024-byte key with a 1,978-byte value fills its leaf
  -- exactly, so every insert after the first splits a leaf and
  -- posts one separator to the root. Separator key lengths in the
  -- merged sequence that splits the root: [1024, 1024, 1024, 914,
  -- 88, 88] plus the trigger's 1024 — see tree_test.cpp for the
  -- byte-boundary arithmetic this regresses.
  let setup : List (ByteArray × Nat) := [
    (paddedKey 'a' 1024, 1), (paddedKey 'b' 1024, 2),
    (paddedKey 'c' 1024, 3), (paddedKey 'e' 914, 4),
    (paddedKey 'f' 88, 5), (paddedKey 'g' 88, 6) ]
  for (k, seed) in setup do
    let v := patternValue 1978 seed
    if ← checkPut h tree k v then model := modelPut model k v
  checkTree h fx "ibound setup"
  -- The trigger: posts a sixth separator (1,024) between the
  -- 1024s and the 914, which splits the root itself.
  let dk := paddedKey 'd' 1024
  let dv := patternValue 1978 7
  if ← checkPut h tree dk dv then model := modelPut model dk dv
  match ← fetchRootImage fx with
  | some img =>
    check h (TreePage.type img == .internal) "ibound: root internal"
    checkEq h (TreePage.level img) 2 "ibound: root level 2"
  | none =>
    check h false "ibound: root internal"
    check h false "ibound: root level 2"
  checkTree h fx "ibound"
  checkFull h tree model
  fx.dispose h

def leafSplitChainFallback (h : Harness) : IO Unit := do
  let fx ← MiniDb.create h "chain" 16
  let tree := fx.tree
  let mut model : Model := #[]
  if ← checkPut h tree (bytesOf "a") ByteArray.empty then
    model := modelPut model (bytesOf "a") ByteArray.empty
  let ka := paddedKey 'b' 1024
  let va := patternValue 1978 11
  if ← checkPut h tree ka va then model := modelPut model ka va
  checkEq h (← fx.pageCount) 2 "chain: both cells in the root leaf"
  let kb := paddedKey 'c' 1024
  let vb := patternValue 1978 12
  if ← checkPut h tree kb vb then model := modelPut model kb vb
  checkEq h (← fx.pageCount) 5 "chain: the chain made 3 leaves"
  checkTree h fx "chain"
  checkFull h tree model
  fx.dispose h

def splitValueTooLarge (h : Harness) : IO Unit := do
  let fx ← MiniDb.create h "toolarge" 16
  let tree := fx.tree
  let mut model : Model := #[]
  for i in [0:30] do
    let k := bytesOf ("a" ++ toString (1000 + i) ++
      String.ofList (List.replicate 27 'x'))
    let v := patternValue 30 i
    if ← checkPut h tree k v then model := modelPut model k v
  if ← checkPut h tree (bytesOf "n") ByteArray.empty then
    model := modelPut model (bytesOf "n") ByteArray.empty
  -- "m" with V=4025 passes the per-operation limit but no split
  -- or partition can place it: ValueTooLarge, tree unchanged
  -- (see tree_test.cpp for the arithmetic).
  match ← tree.put (bytesOf "m") (patternValue 4025 7) with
  | .ok () => check h false "toolarge: put rejected"
  | .error e => checkEq h e.error .ValueTooLarge "toolarge: ValueTooLarge"
  checkTree h fx "toolarge"
  checkFull h tree model  -- tree and model unchanged
  fx.dispose h

-- ------------------------------------------------------------------
-- Randomized model test. xorshift64* PRNG (the C++ test's
-- std::mt19937_64 stream cannot be reproduced in Lean; same
-- seeds, same op mix and generation structure — see file header).
-- ------------------------------------------------------------------

structure Rng where
  state : IO.Ref UInt64

def Rng.new (seed : UInt64) : IO Rng := do
  let st ← IO.mkRef (seed * 0x9E3779B97F4A7C15 + 0x165667B19E3779F9)
  return { state := st }

def Rng.next (r : Rng) : IO UInt64 := do
  let mut x ← r.state.get
  x := x ^^^ (x >>> 12)
  x := x ^^^ (x <<< 25)
  x := x ^^^ (x >>> 27)
  r.state.set x
  return x * 0x2545F4914F6CDD1D

def Rng.below (r : Rng) (n : Nat) : IO Nat :=
  return ((← r.next) % n.toUInt64).toNat

def randomKey (rng : Rng) : IO ByteArray := do
  let fragments : List String := ["a", "b", "c", "d", "e", "k",
    "x", "0", "1", "aa", "ab", "zz", "key", "-", "_", "é", "あ", "𝄞"]
  if (← rng.below 100) < 3 then
    -- Long key near the 1,024-byte cap.
    return filled (900 + (← rng.below 125)) 'q'.toNat.toUInt8
  let parts := 1 + (← rng.below 5)
  let mut key := ""
  for _ in [0:parts] do
    key := key ++ fragments[(← rng.below 18)]!
  return bytesOf key

def randomValue (rng : Rng) : IO ByteArray := do
  let roll ← rng.below 100
  let mut n := maxValueSize  -- the roll >= 97 case: the guaranteed limit
  if roll < 70 then
    n ← rng.below 65
  else if roll < 90 then
    n := 65 + (← rng.below 536)
  else if roll < 97 then
    n := 601 + (← rng.below 1378)
  return patternValue n (← rng.below 251)

def randomModelTest (h : Harness) (seed : UInt64) : IO Unit := do
  let mut fx ← MiniDb.create h "random" 4  -- tiny pool: evictions
  let mut model : Model := #[]
  let rng ← Rng.new seed
  for op in [0:4000] do
    let roll ← rng.below 100
    if roll < 45 then
      let key ← randomKey rng
      let value ← randomValue rng
      match ← fx.tree.put key value with
      | .ok () =>
        check h true "random: put ok"
        model := modelPut model key value
      | .error e => check h false s!"random: put ok ({e.error})"
    else if roll < 65 then
      checkGet h fx.tree model (← randomKey rng)
    else if roll < 80 then
      let key ← randomKey rng
      let existed := (modelLookup model key).isSome
      let r ← fx.tree.erase key
      model := modelErase model key
      check h (r.isOk == existed) "random: erase result matches model"
      match r with
      | .error e => checkEq h e.error .NotFound "random: erase NotFound"
      | .ok () => pure ()
    else
      let start ← if (← rng.below 4) == 0 then pure ByteArray.empty
        else randomKey rng
      let end_ ← if (← rng.below 4) == 0 then pure ByteArray.empty
        else randomKey rng
      checkScan h fx.tree model start end_
    if op % 200 == 199 then
      checkFull h fx.tree model
      checkTree h fx "random batch"
  checkFull h fx.tree model
  checkTree h fx "random final"
  -- Close, reopen with the same tiny pool, and compare again.
  fx ← fx.reopen h 4
  checkFull h fx.tree model
  checkTree h fx "random reopened"
  fx.dispose h

def run (h : Harness) : IO Unit := do
  singleLeafCrudAndValidation h
  leafSplitAndRootInstall h
  threeLevelGrowth h
  eraseEmptiesLeafNoMerge h
  boundarySizes h
  internalSplitByteBoundary h
  leafSplitChainFallback h
  splitValueTooLarge h
  for seed in [1, 7, 12345] do
    randomModelTest h seed

end Test.TreeTest

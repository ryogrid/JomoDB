/-
Tree invariant checker — port of `tests/tree_checker.hpp`
(09 Phase 2): I1–I4, uniform leaf depth, and the right-link chain
of each level visiting exactly the nodes the DFS found, in order,
with high keys matching successor low bounds. The checker fetches
pages through the buffer pool directly (releasing each guard as
soon as its copy is taken), so it may only run when no operation
is in flight.

Parameterized over the same fixture environment as the tests:
the buffer pool plus a root-page-id action.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.BufferPool
import JomoDB.Tree
import Test.Harness

namespace Test.TreeChecker

open JomoDB

/-- What the checker needs from its environment. -/
structure Env where
  pool : BufferPool
  rootPageId : IO PageId

/-- Fetches a copy of a page's image through the pool (the C++
`fetch_copy`); the guard is released before returning. -/
def fetchCopy (pool : BufferPool) (id : PageId) :
    IO (Option ByteArray) := do
  match ← pool.fetch id .read with
  | .error _ => return none
  | .ok g =>
    let img ← g.bytes
    g.release
    return some img

/-- Mutable checker state (the C++ struct's fields). -/
structure State where
  levelPages : IO.Ref (Std.HashMap UInt16 (Array PageId))
  lowOf : IO.Ref (Std.HashMap PageId (Option ByteArray))
  leafDepth : IO.Ref (Option Nat)
  failure : IO.Ref (Option String)

def State.new : IO State :=
  return { levelPages := ← IO.mkRef ∅, lowOf := ← IO.mkRef ∅,
           leafDepth := ← IO.mkRef none, failure := ← IO.mkRef none }

def State.fail (st : State) (msg : String) : IO Unit := do
  if (← st.failure.get).isNone then st.failure.set (some msg)

def State.failed (st : State) : IO Bool :=
  return (← st.failure.get).isSome

private def inRange (k : ByteArray) (low high : Option ByteArray) :
    Bool :=
  (match low with
   | some l => compareBytes k l >= 0
   | none => true) &&
  (match high with
   | some h => compareBytes k h < 0
   | none => true)

partial def dfs (env : Env) (st : State) (id : PageId)
    (low high : Option ByteArray) (expectLevel : UInt16)
    (depth : Nat) : IO Unit := do
  if ← st.failed then return
  match ← fetchCopy env.pool id with
  | none => st.fail "fetch failed during check"
  | some img =>
    if TreePage.level img != expectLevel then
      st.fail "level mismatch"
      return
    let hk := TreePage.highKey img
    match high with
    | some h =>
      if hk != h then
        st.fail "page high key != routed high bound"
        return
    | none =>
      if !hk.isEmpty then
        st.fail "rightmost page carries a high key"
        return
    st.levelPages.modify fun m =>
      m.insert expectLevel ((m.get? expectLevel).getD #[] |>.push id)
    st.lowOf.modify (·.insert id low)
    if TreePage.type img == .leaf then
      match ← st.leafDepth.get with
      | none => st.leafDepth.set (some depth)
      | some d =>
        if d != depth then
          st.fail "non-uniform leaf depth"
          return
      let mut prev : Option ByteArray := none
      for i in [0:TreePage.cellCount img] do
        if !(← st.failed) then
          let k := (TreePage.leafCell img i).key
          match prev with
          | some p =>
            if !(compareBytes p k < 0) then
              st.fail "leaf keys not strictly increasing"
          | none => pure ()
          if !(← st.failed) && !inRange k low high then
            st.fail "leaf key outside [low, high)"
          prev := some k
      return
    if expectLevel == 0 || TreePage.cellCount img == 0 then
      st.fail "internal page with level 0 or no cells"
      return
    let mut prevSep : Option ByteArray := none
    for i in [1:TreePage.cellCount img] do
      if !(← st.failed) then
        let k := (TreePage.internalCell img i).key
        match prevSep with
        | some p =>
          if !(compareBytes p k < 0) then
            st.fail "separators not strictly increasing"
        | none => pure ()
        prevSep := some k
    if ← st.failed then return
    for i in [0:TreePage.cellCount img] do
      if !(← st.failed) then
        let cell := TreePage.internalCell img i
        let clow : Option ByteArray :=
          if i == 0 then low
          else some (TreePage.internalCell img i).key
        let chigh : Option ByteArray :=
          if i + 1 < TreePage.cellCount img then
            some (TreePage.internalCell img (i + 1)).key
          else high
        dfs env st cell.child clow chigh (expectLevel - 1) (depth + 1)

/-- Runs the full check; returns `ok true`, or `ok false` with the
first failure's reason (the C++ `run()` / `why`). -/
def run (env : Env) : IO (Bool × String) := do
  let st ← State.new
  let root ← env.rootPageId
  match ← fetchCopy env.pool root with
  | none => return (false, "cannot fetch root")
  | some rootImg =>
    dfs env st root none none (TreePage.level rootImg) 0
    if ← st.failed then
      return (false, (← st.failure.get).getD "")
    let levels := ((← st.levelPages.get).toList.map (·.1)).toArray
    let levels := (levels.qsort (fun a b => a.toNat < b.toNat)).toList
    for level in levels do
      let pages := ((← st.levelPages.get).get? level).getD #[]
      -- Walk the right-link chain from the level's first DFS page.
      let mut chain : Array PageId := #[]
      let mut cur : PageId := pages[0]!
      let mut chainFailed := false
      while cur != noPage && !chainFailed do
        chain := chain.push cur
        match ← fetchCopy env.pool cur with
        | none =>
          st.fail "chain fetch failed"; chainFailed := true
        | some cimg =>
          if TreePage.level cimg != level then
            st.fail "right-link chain crosses levels"
            chainFailed := true
          cur := TreePage.rightLink cimg
          if chain.size > pages.size then
            st.fail "right-link cycle"
            chainFailed := true
      if ← st.failed then
        return (false, (← st.failure.get).getD "")
      if chain != pages then
        return (false, "right-link chain != DFS order")
      for i in [0:chain.size - 1] do
        match ← fetchCopy env.pool chain[i]! with
        | none => return (false, "chain fetch failed")
        | some cimg =>
          let succLow := ((← st.lowOf.get).get? chain[i + 1]!).join
          match succLow with
          | none => return (false, "high key != successor low bound")
          | some l =>
            if TreePage.highKey cimg != l then
              return (false, "high key != successor low bound")
    return (true, "")

end Test.TreeChecker

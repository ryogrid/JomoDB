/-
Open paths — port of the create / open-existing / rebuild parts
of `src/db_inner.cpp` and the dispatch in `src/jomodb.cpp`:
`DbInner.create`, `DbInner.openExisting` (with the D8(b)
torn-page fallback of 05 section 7), and `Db.open` /
`Db.openWithOptions`.

File-handle cleanup: the C++ relies on `File`'s RAII destructor
to close the two handles on every failure return. Lean has no
destructor, so each failure path below closes the handles it
still owns, best-effort, before returning the error — except
once the handles have moved into a constructed DiskManager
(the recovery-failure path), where the inner's own
`disk.closeFiles` is called instead. No observable semantics
depend on this; it only keeps descriptors from leaking inside a
long-lived process.
-/
import Std.Data.HashMap
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.DiskManager
import JomoDB.Tree
import JomoDB.TxState
import JomoDB.Db
import JomoDB.Tx
import JomoDB.Recovery

namespace JomoDB

namespace DbInner

/-- created-with version encodes the library version as
(major << 32) | minor in the meta page's 8-byte field
(db_inner.cpp). -/
def createdWithVersion : UInt64 :=
  (versionMajor.toUInt64 <<< 32) ||| versionMinor.toUInt64

private def initialRootPageId : PageId := 1

private def checkOptions (options : Options) : Result Unit :=
  if options.frameCount == 0 then
    .error (ErrorState.of .InvalidArgument)
  else
    .ok ()

private def freshMeta (nextTxId : UInt64) : MetaPage :=
  { rootPageId := initialRootPageId
    pageCount := initialRootPageId + 1  -- meta page + root leaf
    nextTxId := nextTxId
    createdWithVersion := createdWithVersion }

/-- Writes the initial meta page and the sealed empty root leaf
into a fresh DB file and syncs it (shared by the create path
and the D8(b) rebuild): a database whose initialization
reported success is durable as initialized. First error aborts
the sequence, as in the C++. -/
private def writeFreshFile (dbFile : File) (metaPg : MetaPage) :
    IO (Result Unit) := do
  match ← dbFile.writeAt 0 (encodeMetaPage metaPg) with
  | .error e => return .error e
  | .ok () => pure ()
  let rootImage := TreePage.sealChecksum
    (TreePage.init .leaf 0 ByteArray.empty)
  match ← dbFile.writeAt (initialRootPageId * pageSize.toUInt64)
      rootImage with
  | .error e => return .error e
  | .ok () => pure ()
  dbFile.sync

/-- Create path: both files are new. -/
def create (path : String) (options : Options) :
    IO (Result DbInner) := do
  match checkOptions options with
  | .error e => return .error e
  | .ok () => pure ()
  let dbFile ← match ← File.open path (oRdWr ||| oCreat) with
    | .error e => return .error e
    | .ok f => pure f
  let walFile ← match ← File.open (path ++ ".wal")
      (oRdWr ||| oCreat) with
    | .error e =>
      dbFile.close
      return .error e
    | .ok f => pure f
  let metaPg := freshMeta 1
  match ← writeFreshFile dbFile metaPg with
  | .error e =>
    dbFile.close
    walFile.close
    return .error e
  | .ok () => pure ()
  match ← walFile.sync with
  | .error e =>
    dbFile.close
    walFile.close
    return .error e
  | .ok () => pure ()
  let disk ← DiskManager.new dbFile walFile 0
  let inner ← DbInner.new disk options.frameCount metaPg path 0 1
  return .ok inner

/-- What one open attempt learned before it failed (or
succeeded). The D8(b) rebuild decision (05 section 7) is made
from this: whether the failure was a torn/corrupt DB page — the
rebuild trigger — and, once analysis has run, the WAL facts a
rebuild would replay from. -/
structure OpenDiagnostics where
  tornPage : Bool := false
  haveAnalysis : Bool := false
  analysis : WalAnalysis := {}
  deriving Inhabited

/-- One open attempt against the files as they stand; fills the
returned diagnostics with the rebuild decision's inputs.
`openExisting` wraps this with the D8(b) fallback. -/
def openExistingOnce (path : String) (options : Options) :
    IO (Result DbInner × OpenDiagnostics) := do
  let diag ← IO.mkRef ({} : OpenDiagnostics)
  let fail : ErrorState → IO (Result DbInner × OpenDiagnostics) :=
    fun e => do return (.error e, ← diag.get)
  match checkOptions options with
  | .error e => return ← fail e
  | .ok () => pure ()
  let dbFile ← match ← File.open path oRdWr with
    | .error e => return ← fail e
    | .ok f => pure f
  let walFile ← match ← File.open (path ++ ".wal") oRdWr with
    | .error e =>
      dbFile.close
      return ← fail e
    | .ok f => pure f
  -- From here both handles are open; every failure path closes
  -- them best-effort (the C++ RAII equivalent — see the header).
  let fail2 : ErrorState → IO (Result DbInner × OpenDiagnostics) :=
    fun e => do
      dbFile.close
      walFile.close
      return (.error e, ← diag.get)
  let dbSize ← match ← dbFile.size with
    | .error e => return ← fail2 e
    | .ok sz => pure sz
  if dbSize < pageSize.toUInt64 || dbSize % pageSize.toUInt64 != 0 then
    -- File geometry, not a torn page: the rebuild trigger of
    -- 05 section 7 does not cover it (a page-multiple size is
    -- a precondition of the page layer itself).
    return ← fail2 (ErrorState.of .Corrupt)
  let walSize ← match ← walFile.size with
    | .error e => return ← fail2 e
    | .ok sz => pure sz
  -- Recovery phase 1 — analysis (05 section 5) runs before the
  -- meta page is trusted, so the diagnostics carry the WAL
  -- facts even when the meta page turns out to be torn (the
  -- D8(b) rebuild decision needs them, and analysis is a pure
  -- read scan): scan the WAL, verify CRCs, find the committed
  -- set, the losers, and the end of the valid prefix (the torn
  -- tail after it is ignored and will be overwritten by the
  -- next append).
  let analysis ← match ← analyzeWal walFile walSize with
    | .error e => return ← fail2 e
    | .ok a => pure a
  diag.modify fun d => { d with haveAnalysis := true, analysis := analysis }
  let metaImage ← match ← dbFile.readAt 0 pageSize with
    | .error e => return ← fail2 e
    | .ok img => pure img
  let metaPg ← match decodeMetaPage metaImage with
    | .error e =>
      -- A torn meta page (checksum/magic/version failure) —
      -- a D8(b) rebuild trigger (05 section 7).
      diag.modify fun d => { d with tornPage := true }
      return ← fail2 e
    | .ok m => pure m
  -- A crash may have lost the last meta write: the effective
  -- page count is the larger of the two (02 section 2).
  let filePages := dbSize / pageSize.toUInt64
  let metaPg := if filePages > metaPg.pageCount then
    { metaPg with pageCount := filePages } else metaPg
  if metaPg.rootPageId == metaPageId || metaPg.rootPageId >= metaPg.pageCount then
    -- Structural inconsistency in a checksum-valid meta page:
    -- not a torn page, no rebuild (05 section 7).
    return ← fail2 (ErrorState.of .Corrupt)
  -- Verify the root page's checksum before trusting it; a
  -- failure here is a torn data page — a D8(b) rebuild trigger.
  let rootImage ← match ← dbFile.readAt
      (metaPg.rootPageId * pageSize.toUInt64) pageSize with
    | .error e => return ← fail2 e
    | .ok img => pure img
  if !TreePage.verifyChecksum rootImage then
    diag.modify fun d => { d with tornPage := true }
    return ← fail2 (ErrorState.of .Corrupt)
  -- The valid prefix is about to become the log manager's
  -- starting watermark (written and flushed): sync the file
  -- once so that claim is durable before recovery trusts it.
  match ← walFile.sync with
  | .error e => return ← fail2 e
  | .ok () => pure ()
  -- Transaction IDs must never repeat while their records are
  -- in the never-truncated WAL: seed past both the meta counter
  -- and the largest ID the log mentions.
  let txIdSeed := max metaPg.nextTxId (analysis.maxTxId + 1)
  let disk ← DiskManager.new dbFile walFile analysis.validLogEnd
  let inner ← DbInner.new disk options.frameCount metaPg path
    analysis.validLogEnd txIdSeed
  -- Recovery phases 2–3 — redo committed after-images, undo
  -- losers (05 section 5). A checksum failure during replay is
  -- a torn DB page: Corrupt, and a D8(b) rebuild trigger
  -- (05 section 7).
  match ← runRecovery inner analysis with
  | .error e =>
    if e.error == .Corrupt then
      diag.modify fun d => { d with tornPage := true }
    -- The handles now belong to the inner's DiskManager; close
    -- them through it (best-effort) instead of via fail2.
    inner.disk.closeFiles
    return (.error e, ← diag.get)
  | .ok () => return (.ok inner, ← diag.get)

/-- The D8(b) rebuild (05 section 7): build a fresh DB file at
path + ".rebuild" holding exactly the committed state of
`analysis`' valid prefix, sync it, and atomically rename it
over the original (plus a directory sync). The original file is
never modified in place; on any failure it stands untouched and
the partial .rebuild file is simply left for the next attempt
to discard. -/
def rebuildFromLog (path : String) (options : Options)
    (analysis : WalAnalysis) : IO (Result Unit) := do
  let rebuildPath := path ++ ".rebuild"
  -- A leftover .rebuild file from an interrupted earlier
  -- attempt is garbage by definition (it was never renamed over
  -- the original): discard it before starting. (The C++ uses
  -- std::filesystem::remove; IO.FS.removeFile is the same
  -- unlink, with "not there" as success here.)
  try IO.FS.removeFile rebuildPath catch _ => pure ()
  let rebuildFile ← match ← File.open rebuildPath
      (oRdWr ||| oCreat ||| oTrunc) with
    | .error e => return .error e
    | .ok f => pure f
  let walFile ← match ← File.open (path ++ ".wal") oRdWr with
    | .error e =>
      rebuildFile.close
      return .error e
    | .ok f => pure f
  -- Initialize the fresh file exactly as the create path does
  -- (meta page + empty root leaf). The meta's next_tx_id is
  -- seeded past the WAL's maximum: the rebuilt database's
  -- history is the WAL's, so its IDs continue from there (the
  -- open that follows re-derives the same seed from the scan).
  let metaPg := freshMeta (analysis.maxTxId + 1)
  match ← writeFreshFile rebuildFile metaPg with
  | .error e =>
    rebuildFile.close
    walFile.close
    return .error e
  | .ok () => pure ()
  -- Replay over a temporary DbInner whose DB file is the fresh
  -- file and whose log manager starts at validLogEnd against
  -- the SAME WAL. Page LSN rule (05 section 7): replay stamps
  -- pages with the applied records' end offsets (≤
  -- validLogEnd), exactly as recovery's redo does, so every
  -- rebuilt page's LSN is already covered by the durable
  -- prefix — the WAL rule accepts the pages for write-back with
  -- no flush, and appends continue at validLogEnd into the
  -- same, never-truncated WAL.
  let disk ← DiskManager.new rebuildFile walFile
    analysis.validLogEnd
  let temp ← DbInner.new disk options.frameCount metaPg path
    analysis.validLogEnd (analysis.maxTxId + 1)
  match ← replayCommitted temp analysis with
  | .error e =>
    let _ ← temp.close  -- benign close of the temp file
    return .error e
  | .ok () => pure ()
  match ← temp.pool.flushAll with
  | .error e =>
    let _ ← temp.close
    return .error e
  | .ok () => pure ()
  match ← temp.disk.syncDb with
  | .error e =>
    let _ ← temp.close
    return .error e
  | .ok () => pure ()
  -- Release both files before the rename. Closing the temp inner
  -- runs the close protocol over the rebuild file — a flush of
  -- an already-clean pool and a WAL flush up to validLogEnd,
  -- both no-ops in effect. (The C++ does this by destroying the
  -- temp inner; the result is ignored there too.)
  let _ ← temp.close
  -- The atomic swap, then a directory sync so the swap itself
  -- is durable. A crash before the rename leaves the original
  -- file untouched and the next open retries the rebuild.
  match ← renameFile rebuildPath path with
  | .error e => return .error e
  | .ok () => pure ()
  syncParentDir path

/-- Open path: both files exist; reads back the meta page,
analyzes the WAL, and runs recovery (05 section 5) before
returning. If the attempt trips over a torn DB page,
openExisting falls back to the D8(b) rebuild (05 section 7): a
fresh DB file replayed from the WAL, atomically swapped in,
then opened normally. -/
def openExisting (path : String) (options : Options) :
    IO (Result DbInner) := do
  let (result, diag) ← openExistingOnce path options
  match result with
  | .ok inner => return .ok inner
  | .error e =>
    if e.error != .Corrupt || !diag.tornPage then
      return .error e
    -- D8(b) torn-page fallback (05 section 7). The gate: the
    -- WAL must certify a non-empty valid prefix. With
    -- validLogEnd == 0 the log attests no committed state at
    -- all, and a rebuild could only fabricate an empty database
    -- over a file whose corruption says it may have held data —
    -- refuse, and the original Corrupt stands.
    if !diag.haveAnalysis || diag.analysis.validLogEnd == 0 then
      return .error e
    match ← rebuildFromLog path options diag.analysis with
    | .error rebuildError =>
      -- The original file stands untouched; the rebuild's own
      -- error is the more specific failure.
      return .error rebuildError
    | .ok () =>
      -- Open the rebuilt file normally — full recovery runs
      -- over it (idempotent redo; the per-key undo is a no-op
      -- in effect on a file losers never wrote). A failure here
      -- is final: no second rebuild.
      let (result2, _) ← openExistingOnce path options
      return result2

end DbInner

/-- Opens the database at `filepath` with explicit options,
creating it when neither file exists (jomodb.cpp). Exactly one
of the two files existing is an inconsistent state
(02 section 1): Corrupt. -/
def Db.openWithOptions (path : String) (options : Options) :
    IO (Result Db) := do
  let dbExists ← (System.FilePath.mk path).pathExists
  let walExists ← (System.FilePath.mk (path ++ ".wal")).pathExists
  if dbExists != walExists then
    return .error (ErrorState.of .Corrupt)
  -- NOTE: when neither file exists this call creates the
  -- database. Two processes racing to create the same database
  -- are outside the design's scope — JomoDB is a single-process
  -- embedded library — so no cross-process creation lock is
  -- taken here.
  let inner ← if dbExists then
    DbInner.openExisting path options
  else
    DbInner.create path options
  match inner with
  | .error e => return .error e
  | .ok i => return .ok { inner := i }

/-- Opens the database at `filepath` with default options. -/
def Db.open (path : String) : IO (Result Db) :=
  Db.openWithOptions path {}

end JomoDB

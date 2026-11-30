/-
Port of `tests/wal_fuzz_test.cpp`: WAL scanner fuzzing
(09 Phase 6), hand-rolled — random truncation/corruption in a
test loop, no fuzzing framework.

  Part A fuzzes analyzeWal (the recovery scanner) directly over
  synthetic WAL byte streams: random transaction scripts encoded
  with the real codec, then damaged by truncation, byte flips,
  zeroed spans, and garbage tails. The scanner must stop cleanly
  at the first invalid record: its validLogEnd, committed/loser
  sets, and max tx id must match an independent walk over the
  damaged bytes.

  Part C fuzzes decodeLogRecord over mutated records: any record
  it accepts must re-encode byte-identically (canonical form).

  Part B fuzzes recovery end to end through Db.open: a real
  baseline database is closed, extra transactions are appended
  to its WAL by hand, and the appended region is truncated or
  corrupted. The reopened database must contain exactly the
  state the valid prefix implies (redo of committed
  after-images, per-key undo for loser-only keys), and must keep
  working. Damage is confined to the appended region, as in the
  C++ test.

The C++ test uses std::mt19937_64; Lean cannot reproduce that
stream. As elsewhere in this port (see TreeTest), this module
uses a deterministic xorshift64* PRNG with the same seeds and
the same scenario structure: the byte streams differ from the
C++ run, while the checked properties are identical.

Iteration counts, reduced from the C++ defaults to keep the
whole suite in the tens-of-seconds range: scanner fuzz 150
seeds (C++ 400), decode fuzz 1000 iterations (C++ 3000),
recovery fuzz 60 random rounds (C++ 150). All structured
Part B cases are ported at full size.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.LogRecord
import JomoDB.Recovery
import JomoDB.Db
import JomoDB.Tx
import JomoDB.Open
import Test.Harness
import Test.TxTest

namespace Test.WalFuzzTest

open JomoDB
open Test.TxTest (checkOk commitKv)

private def scratchDir : String :=
  "/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch"

private def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def scratchPath (name : String) : IO String := do
  IO.FS.createDirAll scratchDir
  return s!"{scratchDir}/fuzz-{name}"

private def cleanup (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")
  removeQuiet (base ++ ".rebuild")

-- ------------------------------------------------------------------
-- Deterministic xorshift64* PRNG (the TreeTest convention).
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

-- ------------------------------------------------------------------
-- Association-list helpers for string models.
-- ------------------------------------------------------------------

/-- Sets `key` to `value` (some) or removes it (none). -/
def assocSet (m : List (String × String)) (key : String)
    (value : Option String) : List (String × String) :=
  let m := m.filter (fun kv => kv.1 != key)
  match value with
  | some v => m ++ [(key, v)]
  | none => m

def assocLookup (m : List (String × String)) (key : String) :
    Option String :=
  (m.find? (fun kv => kv.1 == key)).map Prod.snd

/-- Sets `key` to a byte-image value (some) or removes it (none),
in a string model. -/
def assocSetImg (m : List (String × String)) (key : String)
    (img : Option ByteArray) : List (String × String) :=
  assocSet m key (img.map stringOf)

def modelEq (a b : List (String × String)) : Bool :=
  a.length == b.length &&
    a.all (fun kv => assocLookup b kv.1 == some kv.2)

-- ------------------------------------------------------------------
-- Script builder: a random sequence of transactions, encoded
-- with the real codec, with Checkpoint records interleaved
-- between transactions (as Db.shutdown writes them).
-- Before-images are what a sequential runtime execution would
-- have logged: the committed state plus the transaction's own
-- earlier writes.
-- ------------------------------------------------------------------

structure Script where
  records : Array LogRecord := #[]
  ends : Array Nat := #[]
  bytes : ByteArray := ByteArray.empty
  committedModel : List (String × String) := []

structure ScriptBuilder where
  bytes : ByteArray := ByteArray.empty
  ends : Array Nat := #[]
  records : Array LogRecord := #[]

/-- Appends `rec` stamped with `tx` and chain head `prev`;
returns the builder and the new chain head (the record's end
offset, local to the stream being built — as in the C++). -/
def sbAppend (sb : ScriptBuilder) (lrec : LogRecord) (tx : TxId)
    (prev : Lsn) : ScriptBuilder × Lsn :=
  let stamped := { lrec with txId := tx, prevLsn := prev }
  let enc := encodeLogRecord stamped
  let off := sb.bytes.size
  ({ bytes := sb.bytes ++ enc,
     ends := sb.ends.push (off + enc.size),
     records := sb.records.push stamped },
   (off + enc.size).toUInt64)

/-- Appends a Checkpoint record manually (no transaction, no
chain; payload its own LSN within this stream). -/
def sbCheckpoint (sb : ScriptBuilder) : ScriptBuilder :=
  let ckptRec : LogRecord :=
    { type := .Checkpoint, checkpointLsn := sb.bytes.size.toUInt64 }
  let enc := encodeLogRecord ckptRec
  { bytes := sb.bytes ++ enc,
    ends := sb.ends.push (sb.bytes.size + enc.size),
    records := sb.records.push ckptRec }

def buildScript (rng : Rng) (txCount : Nat)
    (keyPool : List String)
    (committed : List (String × String)) (firstTxId : TxId)
    (valueCounterBase : Nat) (insertCheckpoints : Bool := true) :
    IO Script := do
  let mut sb : ScriptBuilder := {}
  let mut committedModel := committed
  let mut nextTx := firstTxId
  let mut valueCounter := valueCounterBase
  for _ in [0:txCount] do
    let tx := nextTx
    nextTx := nextTx + 1 + (← rng.below 3).toUInt64
    -- The transaction's visible state: committed + own writes,
    -- as key → Option value (none = deleted / absent).
    let mut visible : List (String × Option String) :=
      committedModel.map (fun kv => (kv.1, some kv.2))
    let mut overlay : List (String × Option String) := []
    let mut prev : Lsn := 0
    let updates ← rng.below 4  -- 0..3
    for _ in [0:updates] do
      let key := keyPool[← rng.below keyPool.length]!
      let mut lrec : LogRecord := { type := .Update, key := bytesOf key }
      match visible.find? (fun kv => kv.1 == key) with
      | some (_, some v) => lrec := { lrec with before := some (bytesOf v) }
      | _ => pure ()
      if (← rng.below 4) == 0 then
        lrec := { lrec with after := none }  -- delete
        visible := visible.filter (·.1 != key) ++ [(key, none)]
        overlay := overlay.filter (·.1 != key) ++ [(key, none)]
      else
        let xlen ← rng.below 24
        let mut value := s!"v{valueCounter}" ++
          String.ofList (List.replicate xlen 'x')
        valueCounter := valueCounter + 1
        if (← rng.below 16) == 0 then value := ""  -- empty value
        lrec := { lrec with after := some (bytesOf value) }
        visible := visible.filter (·.1 != key) ++ [(key, some value)]
        overlay := overlay.filter (·.1 != key) ++ [(key, some value)]
      let (sb', prev') := sbAppend sb lrec tx prev
      sb := sb'
      prev := prev'
    let ending ← rng.below 100
    if ending < 55 then
      let (sb', _) := sbAppend sb { type := .Commit } tx prev
      sb := sb'
      for (k, v) in overlay do
        committedModel := assocSet committedModel k v
    else if ending < 70 then
      let (sb', _) := sbAppend sb { type := .Abort } tx prev
      sb := sb'
    -- Otherwise the transaction is a silent loser.
    -- With probability 1/3, a Checkpoint record between
    -- transactions. Suppressed for the recovery rounds
    -- (insertCheckpoints == false): a Checkpoint record
    -- certifies that the DB file was synced through its LSN
    -- (05 section 2), and recovery now starts its replay at
    -- the last one (D18) — but a round's DB file is the frozen
    -- baseline, which no mid-script shutdown ever synced, so a
    -- script checkpoint there would be a false certificate no
    -- real execution can produce. The rounds still exercise
    -- checkpoint-start replay at the one checkpoint a real WAL
    -- can hold against that file: the baseline's own, written
    -- by makeBaseline's shutdown.
    if insertCheckpoints && (← rng.below 3) == 0 then
      sb := sbCheckpoint sb
  return { records := sb.records, ends := sb.ends, bytes := sb.bytes,
           committedModel }

-- ------------------------------------------------------------------
-- The independent walk: the scanner's stepping rules of 05
-- section 5 re-implemented over a byte array. Everything the
-- fuzz expects is derived from the walked records.
-- ------------------------------------------------------------------

def walkWal (bytes : ByteArray) : Array DecodedRecord × Nat := Id.run do
  let mut records : Array DecodedRecord := #[]
  let mut offset : Nat := 0
  let mut go := true
  while go do
    if offset + logRecordMinSize > bytes.size then
      go := false
    else
      let total := (loadU32 bytes offset).toNat
      if total < logRecordMinSize || offset + total > bytes.size then
        go := false
      else
        match decodeLogRecord (bytes.extract offset (offset + total)) with
        | .error _ => go := false
        | .ok d =>
          records := records.push d
          offset := offset + d.totalLength
  return (records, offset)

/-- Flips 1..6 bytes of `bytes` inside `[regionLo, size)`. -/
def flipDamage (rng : Rng) (bytes : ByteArray) (regionLo : Nat) :
    IO (ByteArray × Option Nat) := do
  let size := bytes.size
  let mut out := bytes
  let flips := 1 + (← rng.below 6)
  for _ in [0:flips] do
    if size > regionLo then
      let pos := regionLo + (← rng.below (size - regionLo))
      let xor := (1 + (← rng.below 255)).toUInt8
      out := out.set! pos (out[pos]! ^^^ xor)
  return (out, none)

-- ------------------------------------------------------------------
-- Damage. `regionLo` confines flips/zeroing to a byte region
-- (Part B's appended tail); truncation and garbage apply to the
-- whole stream. Returns the truncation length when one was
-- applied (before any garbage append).
-- ------------------------------------------------------------------

def applyDamage (rng : Rng) (bytes : ByteArray) (mode : Nat)
    (regionLo : Nat) : IO (ByteArray × Option Nat) := do
  let size := bytes.size
  match mode with
  | 0 =>  -- truncate at a random offset
    if size > regionLo then
      let cut := regionLo + (← rng.below (size - regionLo + 1))
      return (bytes.extract 0 cut, some cut)
    return (bytes, none)
  | 1 =>  -- flip 1..6 bytes inside the region
    flipDamage rng bytes regionLo
  | 2 =>  -- zero a random span inside the region
    let mut out := bytes
    if size > regionLo then
      let pos := regionLo + (← rng.below (size - regionLo))
      let len := min (1 + (← rng.below 32)) (size - pos)
      for i in [0:len] do
        out := out.set! (pos + i) 0
    return (out, none)
  | 3 =>  -- append a garbage tail
    let n := 1 + (← rng.below 64)
    let mut out := bytes
    for _ in [0:n] do
      out := out.push (← rng.below 256).toUInt8
    return (out, none)
  | 4 =>  -- truncate, then garbage over the torn end
    let mut cut : Option Nat := none
    let mut out := bytes
    if size > regionLo then
      let c := regionLo + (← rng.below (size - regionLo + 1))
      out := out.extract 0 c
      cut := some c
    let n := 1 + (← rng.below 32)
    for _ in [0:n] do
      out := out.push (← rng.below 256).toUInt8
    return (out, cut)
  | _ =>  -- flip bytes anywhere, header fields included
    flipDamage rng bytes 0

-- ------------------------------------------------------------------
-- Whole-file helpers.
-- ------------------------------------------------------------------

def writeWholeFile (h : Harness) (path : String)
    (bytes : ByteArray) : IO Unit := do
  match ← File.open path (oRdWr ||| oCreat ||| oTrunc) with
  | .error _ => check h false "fuzz write whole: open"
  | .ok f =>
    check h true "fuzz write whole: open"
    if !bytes.isEmpty then
      match ← f.writeAt 0 bytes with
      | .error _ => check h false "fuzz write whole: write"
      | .ok () => check h true "fuzz write whole: write"
    f.close

def readWholeFile (h : Harness) (path : String) : IO ByteArray := do
  match ← File.open path oRdOnly with
  | .error _ =>
    check h false "fuzz read whole: open"
    return ByteArray.empty
  | .ok f =>
    check h true "fuzz read whole: open"
    match ← f.size with
    | .error _ =>
      check h false "fuzz read whole: size"
      f.close
      return ByteArray.empty
    | .ok sz =>
      check h true "fuzz read whole: size"
      if sz == 0 then
        f.close
        return ByteArray.empty
      match ← f.readAt 0 sz.toNat with
      | .error _ =>
        check h false "fuzz read whole: read"
        f.close
        return ByteArray.empty
      | .ok bytes =>
        f.close
        return bytes

/-- Membership form of a set equality check against a HashMap:
same cardinality and every expected element present. -/
def setEq (m : Std.HashMap TxId Unit) (expected : List TxId) : Bool :=
  m.size == expected.length &&
    expected.all (fun tx => m.contains tx)

def dedup (xs : List TxId) : List TxId :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

-- ------------------------------------------------------------------
-- Part A: analyzeWal over synthetic streams.
-- ------------------------------------------------------------------

def checkAnalysis (h : Harness) (walPath : String)
    (damaged : ByteArray) (script : Script)
    (truncatedTo : Option Nat) : IO Unit := do
  writeWholeFile h walPath damaged
  match ← File.open walPath oRdOnly with
  | .error _ => check h false "fuzz analysis: open wal"
  | .ok f =>
    match ← f.size with
    | .error _ => check h false "fuzz analysis: wal size"
    | .ok sz =>
      match ← analyzeWal f sz with
      | .error e =>
        check h false s!"fuzz analysis: analyze ({e.error})"
      | .ok analysis =>
        check h true "fuzz analysis: analyze"
        let (walkRecords, validEnd) := walkWal damaged
        checkEq h analysis.validLogEnd validEnd.toUInt64
          "fuzz analysis: valid_log_end == walk"
        -- The valid end is a record boundary of the original
        -- stream (or the point where appended garbage began).
        let onBoundary := validEnd == 0 ||
          script.ends.any (fun e => e == validEnd)
        check h onBoundary "fuzz analysis: valid end on boundary"
        let mut committed : List TxId := []
        let mut hasUpdate : List TxId := []
        let mut maxTx : TxId := 0
        for decoded in walkRecords do
          let lrec := decoded.record
          maxTx := max maxTx lrec.txId
          if lrec.type == .Commit then
            committed := committed ++ [lrec.txId]
          else if lrec.type == .Update then
            hasUpdate := hasUpdate ++ [lrec.txId]
        let committedD := dedup committed
        let losersD := dedup
          (hasUpdate.filter (fun tx => !committedD.contains tx))
        check h (setEq analysis.committed committedD)
          "fuzz analysis: committed set == walk"
        check h (setEq analysis.losers losersD)
          "fuzz analysis: loser set == walk"
        checkEq h analysis.maxTxId maxTx
          "fuzz analysis: max tx id == walk"
        -- Construction cross-check for truncation: the walked
        -- prefix is exactly the records that survive whole.
        match truncatedTo with
        | some cut =>
          let whole := script.ends.filter (fun e => e <= cut) |>.size
          checkEq h walkRecords.size whole
            "fuzz analysis: truncation keeps whole records only"
        | none => pure ()
        -- Deterministic: a second scan of the same file agrees.
        match ← analyzeWal f sz with
        | .error e =>
          check h false s!"fuzz analysis: analyze 2 ({e.error})"
        | .ok again =>
          check h true "fuzz analysis: analyze 2"
          checkEq h again.validLogEnd analysis.validLogEnd
            "fuzz analysis: second scan end agrees"
          check h (setEq again.committed committedD)
            "fuzz analysis: second scan committed agrees"
          check h (setEq again.losers losersD)
            "fuzz analysis: second scan losers agree"
    f.close

def scannerFuzz (h : Harness) : IO Unit := do
  let walPath := (← scratchPath "scan") ++ ".wal"
  IO.FS.createDirAll scratchDir
  let keys := ["aa", "ab", "b", "c", "dd", "e", "fg", "h"]
  for seed in [1:151] do
    let rng ← Rng.new seed.toUInt64
    let txCount := 1 + (← rng.below 8)
    let script ← buildScript rng txCount keys [] 1 0
    let mode := seed % 6
    let mut regionLo := 0
    if !script.ends.isEmpty && seed % 2 == 0 then
      regionLo := script.ends[← rng.below script.ends.size]!
    let (damaged, cut) ← applyDamage rng script.bytes mode regionLo
    checkAnalysis h walPath damaged script cut
    if (← h.failures.get) > 20 then
      return  -- fail fast, keep output sane
  removeQuiet walPath

-- ------------------------------------------------------------------
-- Part C: decodeLogRecord over mutated records — never crashes,
-- and any record it accepts re-encodes to exactly the bytes it
-- consumed (canonical form).
-- ------------------------------------------------------------------

def decodeFuzz (h : Harness) : IO Unit := do
  let rng ← Rng.new 0xDEC0DE
  let keys := ["a", "key", "zz"]
  for iter in [0:1000] do
    let script ← buildScript rng 1 keys [] 7 iter
    if script.bytes.isEmpty then continue
    let mut bytes := script.bytes
    let mutations ← rng.below 5  -- 0..4
    for _ in [0:mutations] do
      let pos ← rng.below bytes.size
      let xor := (1 + (← rng.below 255)).toUInt8
      bytes := bytes.set! pos (bytes[pos]! ^^^ xor)
    match decodeLogRecord bytes with
    | .error _ => pure ()
    | .ok decoded =>
      let reencoded := encodeLogRecord decoded.record
      checkEq h reencoded.size decoded.totalLength
        "decode fuzz: re-encode size == consumed length"
      check h (reencoded == bytes.extract 0 reencoded.size)
        "decode fuzz: re-encode is byte-identical"

-- ------------------------------------------------------------------
-- Part B: recovery through Db.open over a fuzzed tail.
-- ------------------------------------------------------------------

/-- All entries as an ascending (key, value) string list. -/
def scanAll (h : Harness) (db : Db) :
    IO (List (String × String)) := do
  match ← db.begin with
  | .error e =>
    check h false s!"fuzz scan_all: begin ({e.error})"
    return []
  | .ok tx =>
    let mut out : List (String × String) := []
    match ← tx.scanRange ByteArray.empty ByteArray.empty with
    | .error e => check h false s!"fuzz scan_all: scan ({e.error})"
    | .ok entries =>
      check h true "fuzz scan_all: scan"
      out := entries.toList.map
        fun e => (stringOf e.key, stringOf e.value)
    checkOk h (← tx.commit) "fuzz scan_all: commit"
    return out

def checkModel (h : Harness) (db : Db)
    (model : List (String × String)) (msg : String) : IO Unit := do
  let visible ← scanAll h db
  check h (modelEq visible model) msg

/-- The state the valid prefix of `damaged` implies, by the
recovery semantics of 05 section 5: redo committed after-images
in log order, then per-key undo for keys no committed
transaction wrote. -/
def expectedState (damaged : ByteArray) :
    List (String × String) := Id.run do
  let (records, _) := walkWal damaged
  let mut committed : List TxId := []
  for decoded in records do
    if decoded.record.type == .Commit then
      committed := committed ++ [decoded.record.txId]
  let mut state : List (String × String) := []
  let mut committedKeys : List String := []
  let mut loserFirstBefore : List (String × Option ByteArray) := []
  for decoded in records do
    let lrec := decoded.record
    if lrec.type == .Update then
      let key := stringOf lrec.key
      if committed.contains lrec.txId then
        committedKeys := committedKeys ++ [key]
        state := assocSetImg state key lrec.after
      else if !loserFirstBefore.any (fun kv => kv.1 == key) then
        loserFirstBefore := loserFirstBefore ++ [(key, lrec.before)]
  for (key, before) in loserFirstBefore do
    if !committedKeys.contains key then
      state := assocSetImg state key before
  return state

structure Baseline where
  base : String
  model : List (String × String)
  dbBytes : ByteArray
  walBytes : ByteArray

def makeBaseline (h : Harness) (name : String)
    (keys : List String) : IO Baseline := do
  let base ← scratchPath name
  cleanup base
  let mut model : List (String × String) := []
  match ← Db.open base with
  | .error e => check h false s!"fuzz baseline: open ({e.error})"
  | .ok db =>
    check h true "fuzz baseline: open"
    -- Three committed transactions over the key pool.
    for t in [0:3] do
      match ← db.begin with
      | .error e => check h false s!"fuzz baseline: begin ({e.error})"
      | .ok tx =>
        for i in [0:keys.length] do
          if i % 3 == t then
            let key := keys[i]!
            let value := s!"base-{key}-{t}"
            match ← tx.put (bytesOf key) (bytesOf value) with
            | .ok () =>
              check h true "fuzz baseline: put"
              model := model ++ [(key, value)]
            | .error e =>
              check h false s!"fuzz baseline: put ({e.error})"
        checkOk h (← tx.commit) "fuzz baseline: commit"
    checkOk h (← db.shutdown) "fuzz baseline: shutdown"
  let dbBytes ← readWholeFile h base
  let walBytes ← readWholeFile h (base ++ ".wal")
  return { base, model, dbBytes, walBytes }

/-- Resets both files to the pristine baseline and installs
`damagedWal` as the WAL. -/
def resetFiles (h : Harness) (baseline : Baseline)
    (damagedWal : ByteArray) : IO Unit := do
  writeWholeFile h baseline.base baseline.dbBytes
  writeWholeFile h (baseline.base ++ ".wal") damagedWal

/-- One damaged-recovery round: append `script` to the baseline
WAL, damage the appended region per `mode`, reopen, and check
the recovered state plus continued operation. -/
def recoveryRound (h : Harness) (baseline : Baseline)
    (script : Script) (rng : Rng) (mode : Nat) (tag : String) :
    IO Unit := do
  let mut damaged := baseline.walBytes ++ script.bytes
  let regionLo := baseline.walBytes.size
  let (dmg, _) ← applyDamage rng damaged mode regionLo
  damaged := dmg
  resetFiles h baseline damaged
  let expected := expectedState damaged
  match ← Db.open baseline.base with
  | .error e =>
    check h false s!"fuzz round {tag}: open ({e.error})"
  | .ok db =>
    check h true s!"fuzz round {tag}: open"
    checkModel h db expected s!"fuzz round {tag}: recovered state"
    let postKey := s!"post-{tag}"
    commitKv h db postKey "after"
    let withPost := assocSet expected postKey (some "after")
    checkOk h (← db.shutdown) s!"fuzz round {tag}: shutdown"
    match ← Db.open baseline.base with
    | .error e =>
      check h false s!"fuzz round {tag}: reopen ({e.error})"
    | .ok db2 =>
      check h true s!"fuzz round {tag}: reopen"
      checkModel h db2 withPost
        s!"fuzz round {tag}: state after post commit"
      checkOk h (← db2.shutdown) s!"fuzz round {tag}: shutdown 2"

def recoveryFuzz (h : Harness) : IO Unit := do
  let keys := ["aa", "ab", "b", "c", "dd", "e"]
  let baseline ← makeBaseline h "rec" keys
  check h (!baseline.walBytes.isEmpty) "fuzz rec: baseline wal non-empty"
-- Structured cases over a fixed appended script: tx A commits
-- two writes, tx B is a loser on a baseline key.
  let mut sb : ScriptBuilder := {}
  let mut prevA : Lsn := 0
  let mut prevB : Lsn := 0
  let a1 : LogRecord :=
    { type := .Update, key := bytesOf "aa",
      before := some (bytesOf (assocLookup baseline.model "aa").get!),
      after := some (bytesOf "A1") }
  let (sb1, pa) := sbAppend sb a1 500 prevA
  sb := sb1; prevA := pa
  let a2 : LogRecord :=
    { type := .Update, key := bytesOf "newkey",
      after := some (bytesOf "A2") }
  let (sb2, pa) := sbAppend sb a2 500 prevA
  sb := sb2; prevA := pa
  let (sb3, pa) := sbAppend sb { type := .Commit } 500 prevA
  sb := sb3; prevA := pa
  let b1 : LogRecord :=
    { type := .Update, key := bytesOf "b",
      before := some (bytesOf (assocLookup baseline.model "b").get!),
      after := some (bytesOf "B1") }
  let (sb4, pb) := sbAppend sb b1 501 prevB
  sb := sb4; prevB := pb
  -- No commit for tx 501.
  let script : Script :=
    { records := sb.records, ends := sb.ends, bytes := sb.bytes,
      committedModel := baseline.model }
  let baseLen := baseline.walBytes.size
  let runCase := fun (damaged : ByteArray)
      (want : List (String × String)) (tag : String) => do
    resetFiles h baseline damaged
    match ← Db.open baseline.base with
    | .error e =>
      check h false s!"fuzz structured {tag}: open ({e.error})"
    | .ok db =>
      check h true s!"fuzz structured {tag}: open"
      checkModel h db want s!"fuzz structured {tag}: state"
      checkOk h (← db.shutdown) s!"fuzz structured {tag}: shutdown"
  let full := baseline.walBytes ++ script.bytes
  -- Case 0: whole appended region torn away.
  runCase baseline.walBytes baseline.model "s0"
  -- Case 1: intact tail — A's writes land, B is a loser whose
  -- key has no committed writer, so its before-image (the
  -- baseline value) is what the model keeps.
  let want1 := assocSet (assocSet baseline.model "aa" (some "A1"))
    "newkey" (some "A2")
  runCase full want1 "s1"
  -- Case 2: one flipped byte in the first appended record
  -- stops the scan there — nothing appended survives.
  let damaged2 := full.set! (baseLen + 10)
    (full[baseLen + 10]! ^^^ 0x40)
  runCase damaged2 baseline.model "s2"
  -- Case 3: truncation exactly at A's Commit end.
  let cut3 := baseLen + script.ends[2]!
  runCase (full.extract 0 cut3) want1 "s3"
  -- Case 4: a flipped byte inside B's record — A still
  -- commits; the scan stops at B, which changes nothing.
  let at4 := baseLen + script.ends[2]! + 8
  let damaged4 := full.set! at4 (full[at4]! ^^^ 0x01)
  runCase damaged4 want1 "s4"
-- Case 5: the committed-writer rule of per-key undo, pinned
-- deterministically. Loser tx 600 writes key "c" and ends by
-- runtime abort; committed tx 601 then writes the same key
-- and commits. Per-key undo must skip "c" because it has a
-- committed writer.
  let mut sb5 : ScriptBuilder := {}
  let mut prevL : Lsn := 0
  let mut prevW : Lsn := 0
  let baseC := (assocLookup baseline.model "c").get!
  let l1 : LogRecord :=
    { type := .Update, key := bytesOf "c",
      before := some (bytesOf baseC),
      after := some (bytesOf "L1") }
  let (sb1, pl) := sbAppend sb5 l1 600 prevL
  sb5 := sb1; prevL := pl
  let (sb2, pl) := sbAppend sb5 { type := .Abort } 600 prevL
  sb5 := sb2; prevL := pl
  let w1 : LogRecord :=
    { type := .Update, key := bytesOf "c",
      before := some (bytesOf baseC),
      after := some (bytesOf "W1") }
  let (sb3, pw) := sbAppend sb5 w1 601 prevW
  sb5 := sb3; prevW := pw
  let (sb4, pw) := sbAppend sb5 { type := .Commit } 601 prevW
  sb5 := sb4; prevW := pw
  let full := baseline.walBytes ++ sb5.bytes
  resetFiles h baseline full
  match ← Db.open baseline.base with
  | .error e => check h false s!"fuzz case5: open ({e.error})"
  | .ok db =>
    check h true "fuzz case5: open"
    let want := assocSet baseline.model "c" (some "W1")
    let visible ← scanAll h db
    check h (modelEq visible want) "fuzz case5: state == model"
    check h (assocLookup visible "c" == some "W1")
      "fuzz case5: c holds the committed value W1"
    checkOk h (← db.shutdown) "fuzz case5: shutdown"
  -- Random rounds.
  for seed in [1:61] do
    let rng ← Rng.new seed.toUInt64
    let txCount := 1 + (← rng.below 4)
    let script ← buildScript rng txCount keys baseline.model 10000
      (seed * 100) false
    let mode ← rng.below 5
    recoveryRound h baseline script rng mode s!"r{seed}"
    if (← h.failures.get) > 20 then
      break
  cleanup baseline.base

def run (h : Harness) : IO Unit := do
  scannerFuzz h
  decodeFuzz h
  recoveryFuzz h

end Test.WalFuzzTest

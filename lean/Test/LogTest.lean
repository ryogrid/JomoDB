/-
Port of `tests/log_test.cpp`: the WAL record codec (05 section 2)
and the log manager's watermark discipline (05 section 4).
Check-for-check correspondence with the C++ file.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.File
import JomoDB.DiskManager
import JomoDB.LogRecord
import JomoDB.LogManager
import Test.Harness

namespace Test.LogTest

open JomoDB

private def scratchDir : String :=
  "/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch"

private def removeQuiet (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

private def scratchPath (name : String) : IO String := do
  IO.FS.createDirAll scratchDir
  let stamp ← IO.monoMsNow
  return s!"{scratchDir}/log-{stamp}-{name}"

private def cleanup (base : String) : IO Unit := do
  removeQuiet base
  removeQuiet (base ++ ".wal")

private def updateRecord (tx : TxId) (prev : Lsn) (key : String)
    (before after : Option String) : LogRecord :=
  { type := .Update
    txId := tx
    prevLsn := prev
    key := bytesOf key
    before := before.map bytesOf
    after := after.map bytesOf }

private def checkRoundTrip (h : Harness) (record : LogRecord)
    (msg : String) : IO Unit := do
  let encoded := encodeLogRecord record
  match decodeLogRecord encoded with
  | .error _ => check h false s!"{msg}: decode ok"
  | .ok dec =>
    check h true s!"{msg}: decode ok"
    checkEq h dec.totalLength encoded.size s!"{msg}: total length"
    check h (dec.record.type == record.type) s!"{msg}: type"
    checkEq h dec.record.txId record.txId s!"{msg}: tx id"
    checkEq h dec.record.prevLsn record.prevLsn s!"{msg}: prev lsn"
    checkBytes h dec.record.key record.key s!"{msg}: key"
    check h (dec.record.before == record.before) s!"{msg}: before"
    check h (dec.record.after == record.after) s!"{msg}: after"
    checkEq h dec.record.checkpointLsn record.checkpointLsn
      s!"{msg}: checkpoint lsn"
    -- Canonical encoding: re-encoding the decoded record
    -- reproduces the bytes exactly.
    checkBytes h (encodeLogRecord dec.record) encoded
      s!"{msg}: canonical re-encode"
    -- Decoding must also succeed when the span runs past the
    -- record (the scanner steps by total_length).
    let longer := encoded ++ ⟨#[0xAB]⟩
    match decodeLogRecord longer with
    | .error _ => check h false s!"{msg}: decode longer span"
    | .ok dec2 =>
      check h true s!"{msg}: decode longer span"
      checkEq h dec2.totalLength encoded.size
        s!"{msg}: longer span total length"

private def recordCodec (h : Harness) : IO Unit := do
  -- Commit / Abort: header + CRC only.
  let commit : LogRecord :=
    { type := .Commit, txId := 7, prevLsn := 12345 }
  checkRoundTrip h commit "codec: commit"
  checkEq h (encodeLogRecord commit).size logRecordMinSize
    "codec: commit size is min"
  let abort : LogRecord := { type := .Abort, txId := 8 }
  checkRoundTrip h abort "codec: abort"
  -- Checkpoint: fixed part plus the 8-byte body.
  let checkpoint : LogRecord :=
    { type := .Checkpoint, checkpointLsn := 987654321 }
  checkRoundTrip h checkpoint "codec: checkpoint"
  checkEq h (encodeLogRecord checkpoint).size checkpointRecordSize
    "codec: checkpoint size"
  -- All four before/after combinations.
  checkRoundTrip h (updateRecord 3 0 "k" none (some "v"))
    "codec: insert"
  checkRoundTrip h (updateRecord 3 25 "k" (some "old") (some "v"))
    "codec: update"
  checkRoundTrip h (updateRecord 3 50 "k" (some "old") none)
    "codec: delete"
  checkRoundTrip h (updateRecord 3 75 "k" none none)
    "codec: neither image"
  checkRoundTrip h (updateRecord 3 100 "k" (some "old") (some ""))
    "codec: empty after"
  checkRoundTrip h (updateRecord 3 125 "k" (some "") (some "v"))
    "codec: empty before"
  -- Maximum sizes: 1024-byte key, 4025-byte images.
  let bigKey := String.ofList (List.replicate maxKeySize 'K')
  let bigVal :=
    String.ofList (List.replicate absoluteMaxValueSize 'V')
  let big := updateRecord 9 0 bigKey (some bigVal) (some bigVal)
  checkRoundTrip h big "codec: max sizes"
  checkEq h (encodeLogRecord big).size
    (21 + 2 + 1024 + 1 + 2 + 4025 + 1 + 2 + 4025 + 4)
    "codec: max sizes encoded length"

/-- Recomputes the trailing CRC after a crafted mutation, so
only the structural check under test can reject the record. -/
private def repairCrc (bytes : ByteArray) : ByteArray :=
  let crc := crc32c (bytes.extract 0 (bytes.size - 4))
  storeU32 bytes (bytes.size - 4) crc

private def checkCorrupt (h : Harness) (bytes : ByteArray)
    (msg : String) : IO Unit := do
  match decodeLogRecord bytes with
  | .ok _ => check h false msg
  | .error e => checkEq h e.error Error.Corrupt msg

private def recordDecodeRejects (h : Harness) : IO Unit := do
  let encoded :=
    encodeLogRecord (updateRecord 3 0 "key" (some "old") (some "new"))
  -- Truncated span.
  checkCorrupt h (encoded.extract 0 (encoded.size - 1))
    "rejects: truncated span"
  -- Span shorter than a minimum record.
  checkCorrupt h (encoded.extract 0 10) "rejects: tiny span"
  -- Corrupted payload byte -> CRC mismatch.
  let flipped := encoded.set! 10 (encoded[10]! ^^^ 0xFF)
  checkCorrupt h flipped "rejects: CRC mismatch"
  -- Length field smaller than the minimum record.
  let shortLen := storeU32 encoded 0 20
  checkCorrupt h shortLen "rejects: length below minimum"
  -- Length field larger than the span.
  let longLen := storeU32 encoded 0 (encoded.size + 16).toUInt32
  checkCorrupt h longLen "rejects: length past span"
  -- Unknown type byte, with a repaired CRC so only the type
  -- check can reject it.
  let badType := repairCrc (encoded.set! 4 9)
  checkCorrupt h badType "rejects: unknown type"
  -- Trailing bytes after the body (the reader.done() check):
  -- a Commit record with one extra body byte, length and CRC
  -- repaired.
  let commit :=
    encodeLogRecord { type := .Commit, txId := 7, prevLsn := 1 }
  let trailed :=
    (commit.extract 0 (commit.size - 4)) ++ ⟨#[0]⟩ ++
      ⟨#[0, 0, 0, 0]⟩
  let trailed := storeU32 trailed 0 trailed.size.toUInt32
  checkCorrupt h (repairCrc trailed) "rejects: trailing body bytes"
  -- Update key length 0.
  let zeroKey := repairCrc (storeU16 encoded 21 0)
  checkCorrupt h zeroKey "rejects: zero key length"
  -- Update key length past the record end (body overrun).
  let overKey := repairCrc (storeU16 encoded 21 500)
  checkCorrupt h overKey "rejects: key overruns record"
  -- Image kind byte other than 0/1 (offset 21+2+3 = 26 is the
  -- before-image kind of the "key"/"old"/"new" record).
  let badKind := repairCrc (encoded.set! 26 2)
  checkCorrupt h badKind "rejects: bad image kind"

/-- A DiskManager over two fresh scratch files. -/
private def makeDisk (h : Harness) (name : String) :
    IO (String × DiskManager) := do
  let base ← scratchPath name
  cleanup base
  let dbFile ← File.open base (oRdWr ||| oCreat ||| oTrunc)
  let walFile ←
    File.open (base ++ ".wal") (oRdWr ||| oCreat ||| oTrunc)
  match dbFile, walFile with
  | .ok dbf, .ok walf =>
    check h true s!"disk {name}: files open"
    let disk ← DiskManager.new dbf walf 0
    return (base, disk)
  | _, _ =>
    check h false s!"disk {name}: files open"
    let disk ← DiskManager.new {} {} 0
    return (base, disk)

private def readWalBytes (h : Harness) (base : String)
    (size : UInt64) : IO ByteArray := do
  match ← File.open (base ++ ".wal") oRdOnly with
  | .error _ =>
    check h false "wal read: open"
    return ByteArray.empty
  | .ok wf =>
    check h true "wal read: open"
    if size == 0 then
      wf.close
      return ByteArray.empty
    match ← wf.readAt 0 size.toNat with
    | .ok bytes =>
      check h true "wal read: read_at"
      wf.close
      return bytes
    | .error _ =>
      check h false "wal read: read_at"
      wf.close
      return ByteArray.empty

private def walFileSize (h : Harness) (base : String) :
    IO UInt64 := do
  match ← File.open (base ++ ".wal") oRdOnly with
  | .error _ =>
    check h false "wal size: open"
    return 0
  | .ok wf =>
    check h true "wal size: open"
    match ← wf.size with
    | .ok sz =>
      check h true "wal size: size"
      wf.close
      return sz
    | .error _ =>
      check h false "wal size: size"
      wf.close
      return 0

private def checkAppend (h : Harness) (log : LogManager)
    (record : ByteArray) (expected : Lsn) (msg : String) :
    IO Unit := do
  match ← log.append record with
  | .ok lsn => checkEq h lsn expected msg
  | .error _ => check h false msg

private def checkFlush (h : Harness) (log : LogManager)
    (target : Lsn) (msg : String) : IO Unit := do
  match ← log.flushUpTo target with
  | .ok () => check h true msg
  | .error _ => check h false msg

private def watermarkBasics (h : Harness) : IO Unit := do
  let (base, disk) ← makeDisk h "basic"
  let log ← LogManager.new disk 0
  let r1 := encodeLogRecord
    (updateRecord 1 0 "a" none (some "1"))
  let r2 := encodeLogRecord
    (updateRecord 1 0 "b" none (some "2"))
  let r3 := encodeLogRecord
    (updateRecord 1 0 "c" none (some "3"))
  checkAppend h log r1 0 "basics: append 1 lsn"
  checkAppend h log r2 r1.size.toUInt64 "basics: append 2 lsn"
  -- Appends alone never write or sync: everything is buffered.
  checkEq h (← log.nextLsn) (r1.size + r2.size).toUInt64
    "basics: next"
  checkEq h (← log.writtenLsn) 0 "basics: written 0"
  checkEq h (← log.flushedLsn) 0 "basics: flushed 0"
  checkEq h (← walFileSize h base) 0 "basics: wal file empty"
  -- Flush to the end of r1 only.
  checkFlush h log r1.size.toUInt64 "basics: flush to r1"
  checkEq h (← log.flushedLsn) r1.size.toUInt64
    "basics: flushed = r1"
  checkEq h (← log.writtenLsn) r1.size.toUInt64
    "basics: written = r1"
  checkBytes h (← readWalBytes h base r1.size.toUInt64) r1
    "basics: wal content r1"
  checkEq h (← walFileSize h base) r1.size.toUInt64
    "basics: wal size = r1"
  -- A flush target past the end of the log is capped at
  -- next_lsn: it makes durable what exists, nothing more.
  checkFlush h log 1000000 "basics: flush past end"
  checkEq h (← log.flushedLsn) (r1.size + r2.size).toUInt64
    "basics: flushed capped"
  checkEq h (← log.writtenLsn) (r1.size + r2.size).toUInt64
    "basics: written capped"
  -- Appending after a flush dropped the flushed prefix: the LSN
  -- sequence continues seamlessly.
  checkAppend h log r3 (r1.size + r2.size).toUInt64
    "basics: append 3 lsn"
  checkFlush h log (← log.nextLsn) "basics: flush all"
  let all := r1 ++ r2 ++ r3
  checkBytes h (← readWalBytes h base all.size.toUInt64) all
    "basics: wal content all"
  disk.closeFiles
  cleanup base

private def xorshift (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

private def watermarkInvariantUnderSpills (h : Harness) :
    IO Unit := do
  let (base, disk) ← makeDisk h "spills"
  let log ← LogManager.new disk 0 160
  let mut stream : ByteArray := ByteArray.empty
  let mut recordEnds : Array Nat := #[]
  let mut rng : UInt64 := 0x123456789abcdef0
  for i in [0:200] do
    let key := s!"key{i % 17}"
    rng := xorshift rng
    let val := String.ofList (List.replicate (rng % 40).toNat 'x')
    let record := encodeLogRecord
      (updateRecord 1 0 key none (some val))
    match ← log.append record with
    | .error _ => check h false s!"spills[{i}]: append ok"
    | .ok lsn =>
      check h true s!"spills[{i}]: append ok"
      checkEq h lsn stream.size.toUInt64
        s!"spills[{i}]: lsn = stream offset"
      stream := stream ++ record
      recordEnds := recordEnds.push stream.size
    if i % 3 == 0 then
      rng := xorshift rng
      let target :=
        recordEnds[(rng % recordEnds.size.toUInt64).toNat]!
      checkFlush h log target.toUInt64 s!"spills[{i}]: flush"
    let flushed ← log.flushedLsn
    let written ← log.writtenLsn
    let next ← log.nextLsn
    check h (flushed <= written) s!"spills[{i}]: flushed <= written"
    check h (written <= next) s!"spills[{i}]: written <= next"
    checkEq h next stream.size.toUInt64 s!"spills[{i}]: next = stream"
    -- The file content is exactly the written prefix.
    checkEq h (← walFileSize h base) written
      s!"spills[{i}]: file size = written"
    let onDisk ← readWalBytes h base written
    checkEq h onDisk.size written.toNat
      s!"spills[{i}]: on-disk size = written"
    checkBytes h onDisk (stream.extract 0 written.toNat)
      s!"spills[{i}]: on-disk = written prefix"
    -- And the durable prefix decodes as whole records.
    let mut offset : Nat := 0
    let mut decodeFailed := false
    while offset < flushed.toNat && !decodeFailed do
      match decodeLogRecord (stream.extract offset stream.size) with
      | .ok dec =>
        check h true s!"spills[{i}]: durable record decodes"
        offset := offset + dec.totalLength
      | .error _ =>
        check h false s!"spills[{i}]: durable record decodes"
        decodeFailed := true
    checkEq h offset flushed.toNat
      s!"spills[{i}]: durable prefix is whole records"
  checkFlush h log (← log.nextLsn) "spills: final flush"
  checkEq h (← log.flushedLsn) stream.size.toUInt64
    "spills: flushed = stream"
  disk.closeFiles
  cleanup base

private def oversizedDirectWrite (h : Harness) : IO Unit := do
  let (base, disk) ← makeDisk h "direct"
  let log ← LogManager.new disk 0 64
  let small := encodeLogRecord
    (updateRecord 1 0 "a" none (some "1"))
  check h (small.size <= 64) "direct: small fits buffer"
  let big := encodeLogRecord (updateRecord 1 0 "big" none
    (some (String.ofList (List.replicate 200 'B'))))
  check h (big.size > 64) "direct: big exceeds buffer"
  checkAppend h log small 0 "direct: append small"
  checkEq h (← log.writtenLsn) 0 "direct: written 0"
  -- The oversized append claims the buffered record, then writes
  -- directly at its reserved offset.
  checkAppend h log big small.size.toUInt64 "direct: append big"
  checkEq h (← log.writtenLsn) (small.size + big.size).toUInt64
    "direct: written = small + big"
  checkEq h (← log.nextLsn) (small.size + big.size).toUInt64
    "direct: next = small + big"
  let mut expected := small ++ big
  checkBytes h (← readWalBytes h base expected.size.toUInt64)
    expected "direct: wal content"
  -- A following small record buffers after the direct write, and
  -- a flush makes the whole stream durable.
  checkAppend h log small expected.size.toUInt64
    "direct: append small 2"
  checkFlush h log (← log.nextLsn) "direct: flush all"
  checkEq h (← log.flushedLsn) (← log.nextLsn)
    "direct: flushed = next"
  expected := expected ++ small
  checkBytes h (← readWalBytes h base expected.size.toUInt64)
    expected "direct: wal content all"
  disk.closeFiles
  cleanup base

/-- The failure injection is exactly the C++ Linux branch: the
WAL file is /dev/full, which refuses every write with ENOSPC
(28). No substitution was needed — the Lean File layer opens it
with oRdWr like any other file. -/
private def stickyErrorOnWriteFailure (h : Harness) : IO Unit := do
  let base ← scratchPath "full"
  cleanup base
  let dbFile ← File.open base (oRdWr ||| oCreat ||| oTrunc)
  let walFile ← File.open "/dev/full" oRdWr
  match dbFile, walFile with
  | .ok dbf, .ok walf =>
    check h true "sticky: files open"
    let disk ← DiskManager.new dbf walf 0
    let log ← LogManager.new disk 0 128
    let record := encodeLogRecord
      (updateRecord 1 0 "a" none (some "1"))
    -- Buffered appends succeed: no write has happened yet.
    match ← log.append record with
    | .ok _ => check h true "sticky: buffered append ok"
    | .error _ => check h false "sticky: buffered append ok"
    -- The flush must write -> fails -> sticky.
    match ← log.flushUpTo (← log.nextLsn) with
    | .ok () => check h false "sticky: flush fails with Io"
    | .error e =>
      checkEq h e.error Error.Io "sticky: flush fails with Io"
      checkEq h e.osError 28 "sticky: flush errno ENOSPC"
    -- From now on everything fails fast with the same error.
    match ← log.append record with
    | .ok _ => check h false "sticky: append fails fast"
    | .error e =>
      checkEq h e.error Error.Io "sticky: append fails fast"
    match ← log.flushUpTo 0 with
    | .ok () => check h false "sticky: flush fails fast"
    | .error e =>
      checkEq h e.error Error.Io "sticky: flush fails fast"
    checkEq h (← log.flushedLsn) 0 "sticky: flushed stays 0"
    disk.closeFiles
  | _, _ => check h false "sticky: files open"
  cleanup base

/-- One round of the claim/flush overlap race (see the C++
comment in log_test.cpp): appenders spill-claim while flushers
copy-write the same ranges; the watermark invariant
flushed <= written <= next is asserted from consistent
`watermarks` snapshots throughout. -/
private def overlapRound (h : Harness) (round : Nat) :
    IO Bool := do
  let (base, disk) ← makeDisk h s!"overlap{round}"
  let log ← LogManager.new disk 0 512
  let done ← IO.mkRef false
  let ok ← IO.mkRef true
  let monitor ← IO.asTask (prio := Task.Priority.dedicated) do
    let mut running := true
    while running do
      if ← done.get then
        running := false
      else
        let wm ← log.watermarks
        if !(wm.flushed <= wm.written && wm.written <= wm.next) then
          ok.set false
          running := false
        else
          IO.sleep 1
  let mkFlusher : IO (Task (Except IO.Error Unit)) :=
    IO.asTask (prio := Task.Priority.dedicated) do
      let mut running := true
      while running do
        if ← done.get then
          running := false
        else
          match ← log.flushUpTo (← log.nextLsn) with
          | .error _ =>
            ok.set false
            running := false
          | .ok () => IO.sleep 1
  let flushers ← (List.range 2).mapM (fun _ => mkFlusher)
  let mkAppender : Nat → IO (Task (Except IO.Error Unit)) :=
    fun t => IO.asTask (prio := Task.Priority.dedicated) do
      for seq in [0:800] do
        let size := if t == 0 && seq % 50 == 49 then 1500 else 64
        let recordBytes := filled size 0x5A
        match ← log.append recordBytes with
        | .error _ => ok.set false
        | .ok _ => pure ()
  let appenders ← (List.range 4).mapM mkAppender
  for t in appenders do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error e =>
      check h false s!"overlap[{round}]: appender finished ({e})"
  done.set true
  for t in flushers do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error e =>
      check h false s!"overlap[{round}]: flusher finished ({e})"
  match ← IO.wait monitor with
  | .ok () => pure ()
  | .error e =>
    check h false s!"overlap[{round}]: monitor finished ({e})"
  let okVal ← ok.get
  check h okVal s!"overlap[{round}]: invariant held"
  check h (← log.stickyError).isNone
    s!"overlap[{round}]: no sticky error"
  let total ← log.nextLsn
  checkFlush h log total s!"overlap[{round}]: final flush"
  let wm ← log.watermarks
  check h (wm.flushed == total && wm.written == total &&
    wm.next == total) s!"overlap[{round}]: final watermarks"
  disk.closeFiles
  cleanup base
  return okVal

private def watermarkClaimFlushOverlap (h : Harness) :
    IO Unit := do
  let mut allOk := true
  for round in [0:100] do
    if allOk then
      allOk ← overlapRound h round

def run (h : Harness) : IO Unit := do
  recordCodec h
  recordDecodeRejects h
  watermarkBasics h
  watermarkInvariantUnderSpills h
  oversizedDirectWrite h
  stickyErrorOnWriteFailure h
  watermarkClaimFlushOverlap h

end Test.LogTest

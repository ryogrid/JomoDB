/-
WAL record codec — port of `src/log_record.hpp` / `.cpp`
(05-wal-and-recovery.md section 2). Byte-identical encoding:
u32 total length, u8 type, u64 txId, u64 prevLsn, type-specific
body, trailing CRC-32C over all preceding bytes (little-endian).
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.Crc32c

namespace JomoDB

inductive LogRecordType where
  | Update
  | Commit
  | Abort
  | Checkpoint
  deriving DecidableEq, Repr, Inhabited

namespace LogRecordType

def toByte : LogRecordType → UInt8
  | .Update => 1
  | .Commit => 2
  | .Abort => 3
  | .Checkpoint => 4

def ofByte (b : UInt8) : Option LogRecordType :=
  match b with
  | 1 => some .Update
  | 2 => some .Commit
  | 3 => some .Abort
  | 4 => some .Checkpoint
  | _ => none

end LogRecordType

structure LogRecord where
  type : LogRecordType := .Update
  txId : TxId := 0
  prevLsn : Lsn := 0
  key : ByteArray := ByteArray.empty
  before : Option ByteArray := none
  after : Option ByteArray := none
  checkpointLsn : Lsn := 0
  deriving Inhabited

def logRecordHeaderSize : Nat := 21
def logRecordMinSize : Nat := 25
def checkpointRecordSize : Nat := 33

private def pushU16 (a : Array UInt8) (v : UInt16) : Array UInt8 :=
  a.push (v &&& 0xFF).toUInt8 |>.push ((v >>> 8) &&& 0xFF).toUInt8

private def pushU32 (a : Array UInt8) (v : UInt32) : Array UInt8 :=
  pushU16 (pushU16 a (v &&& 0xFFFF).toUInt16) ((v >>> 16) &&& 0xFFFF).toUInt16

private def pushU64 (a : Array UInt8) (v : UInt64) : Array UInt8 :=
  pushU32 (pushU32 a (v &&& 0xFFFFFFFF).toUInt32) ((v >>> 32) &&& 0xFFFFFFFF).toUInt32

private def pushBytes (a : Array UInt8) (data : ByteArray) : Array UInt8 := Id.run do
  let mut a := a
  for i in [0:data.size] do
    a := a.push data[i]!
  return a

private def pushImage (a : Array UInt8) (img : Option ByteArray) : Array UInt8 :=
  match img with
  | none => a.push 0
  | some v => pushBytes (pushU16 (a.push 1) v.size.toUInt16) v

def encodeLogRecord (r : LogRecord) : ByteArray := Id.run do
  let mut a : Array UInt8 := #[]
  a := pushU32 a 0
  a := a.push r.type.toByte
  a := pushU64 a r.txId
  a := pushU64 a r.prevLsn
  if r.type == .Checkpoint then
    a := pushU64 a r.checkpointLsn
  if r.type == .Update then
    a := pushU16 a r.key.size.toUInt16
    a := pushBytes a r.key
    a := pushImage a r.before
    a := pushImage a r.after
  let total := (a.size + 4).toUInt32
  let mut body : ByteArray := ⟨a⟩
  body := storeU32 body 0 total
  let crc := crc32c body
  let crcBytes := storeU32 ⟨Array.replicate 4 0⟩ 0 crc
  return body ++ crcBytes

structure DecodedRecord where
  record : LogRecord
  totalLength : Nat
  deriving Inhabited

-- Bounds-checked reader helpers over the body span.
private def readU8 (body : ByteArray) (pos : Nat) : Option (UInt8 × Nat) :=
  if pos + 1 > body.size then none else some (body[pos]!, pos + 1)

private def readU16 (body : ByteArray) (pos : Nat) : Option (UInt16 × Nat) :=
  if pos + 2 > body.size then none else some (loadU16 body pos, pos + 2)

private def readU64 (body : ByteArray) (pos : Nat) : Option (UInt64 × Nat) :=
  if pos + 8 > body.size then none else some (loadU64 body pos, pos + 8)

private def readTake (body : ByteArray) (pos n : Nat) : Option (ByteArray × Nat) :=
  if pos + n > body.size then none
  else some (body.extract pos (pos + n), pos + n)

private def readImage (body : ByteArray) (pos : Nat) :
    Option (Option ByteArray × Nat) := do
  let (kind, p1) ← readU8 body pos
  if kind == 0 then
    return (none, p1)
  else if kind != 1 then
    none
  else
    let (len, p2) ← readU16 body p1
    let (val, p3) ← readTake body p2 len.toNat
    return (some val, p3)

def decodeLogRecord (bytes : ByteArray) : Result DecodedRecord :=
  if bytes.size < logRecordMinSize then
    .error (ErrorState.of .Corrupt)
  else
    let total := (loadU32 bytes 0).toNat
    if total < logRecordMinSize || total > bytes.size then
      .error (ErrorState.of .Corrupt)
    else
      let whole := bytes.extract 0 total
      let storedCrc := loadU32 whole (total - 4)
      if crc32c (whole.extract 0 (total - 4)) != storedCrc then
        .error (ErrorState.of .Corrupt)
      else
        match LogRecordType.ofByte whole[4]! with
        | none => .error (ErrorState.of .Corrupt)
        | some ty =>
          let txId := loadU64 whole 5
          let prevLsn := loadU64 whole 13
          let body := whole.extract logRecordHeaderSize (total - 4)
          let base : LogRecord :=
            { type := ty, txId, prevLsn }
          match ty with
          | .Checkpoint =>
            match readU64 body 0 with
            | some (v, pos) =>
              if pos == body.size then
                .ok { record := { base with checkpointLsn := v },
                      totalLength := total }
              else .error (ErrorState.of .Corrupt)
            | none => .error (ErrorState.of .Corrupt)
          | .Update =>
            let parsed : Option (LogRecord × Nat) := do
              let (klen, p1) ← readU16 body 0
              if klen == 0 || klen.toNat > maxKeySize then none
              else
                let (key, p2) ← readTake body p1 klen.toNat
                let (bef, p3) ← readImage body p2
                let (aft, p4) ← readImage body p3
                return ({ base with key, before := bef, after := aft }, p4)
            match parsed with
            | some (rec, pos) =>
              if pos == body.size then
                .ok { record := rec, totalLength := total }
              else .error (ErrorState.of .Corrupt)
            | none => .error (ErrorState.of .Corrupt)
          | .Commit | .Abort =>
            if body.size == 0 then
              .ok { record := base, totalLength := total }
            else .error (ErrorState.of .Corrupt)

end JomoDB

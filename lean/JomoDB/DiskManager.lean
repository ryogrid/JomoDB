/-
Disk manager — port of `src/disk_manager.hpp` / `.cpp`
(01-architecture.md section 1): owns the two files, contains no
caching and no policy. DB file access is whole pages at
PageId * 4096; WAL access is the raw append + flush primitive —
record encode/decode, buffering and LSN assignment are the log
manager's job (05-wal-and-recovery.md section 4).
-/
import Std.Sync
import JomoDB.Api
import JomoDB.Page
import JomoDB.File

namespace JomoDB

/-- The two files plus the tracked WAL end. The C++ tracks the end
in a `std::atomic` advanced by a compare-exchange max loop in
`wal_write_at`; here a `Std.Mutex` guards it with the same
observable semantics (concurrent positioned writes never lose each
other's extension). -/
structure DiskManager where
  dbFile : File
  walFile : File
  walEnd : Std.Mutex UInt64

namespace DiskManager

/-- Takes ownership of both files. `walEnd` is the current WAL size
(0 for a fresh database, the file size when reopening). -/
def new (dbFile walFile : File) (walEnd : UInt64) :
    IO DiskManager := do
  return { dbFile, walFile, walEnd := ← Std.Mutex.new walEnd }

def readPage (dm : DiskManager) (id : PageId) :
    IO (Result PageImage) :=
  dm.dbFile.readAt (id * pageSize.toUInt64) pageSize

def writePage (dm : DiskManager) (id : PageId) (data : PageImage) :
    IO (Result Unit) :=
  dm.dbFile.writeAt (id * pageSize.toUInt64) data

def syncDb (dm : DiskManager) : IO (Result Unit) := dm.dbFile.sync

/-- Appends at the current end of the WAL and returns the offset
the bytes occupy — the LSN a record written here carries (LSN =
byte offset, 02 section 1). Callers are serialized, as in the C++. -/
def walAppend (dm : DiskManager) (data : ByteArray) :
    IO (Result UInt64) := do
  let offset ← dm.walEnd.atomically get
  match ← dm.walFile.writeAt offset data with
  | .error e => return .error e
  | .ok () =>
    dm.walEnd.atomically (set (offset + data.size.toUInt64))
    return .ok offset

/-- Positioned WAL write at an explicit offset (the log manager's
claim / flush / direct writes, 05 section 4). Advances the tracked
end if the write extends the file. -/
def walWriteAt (dm : DiskManager) (offset : UInt64) (data : ByteArray) :
    IO (Result Unit) := do
  match ← dm.walFile.writeAt offset data with
  | .error e => return .error e
  | .ok () =>
    dm.walEnd.atomically do
      let cur ← get
      if cur < offset + data.size.toUInt64 then
        set (offset + data.size.toUInt64)
    return .ok ()

/-- Positioned WAL read (the recovery scanner, 05 section 5). A
read that runs past the end of the file is `Error.Io`, like
`File.readAt`'s short read. -/
def walReadAt (dm : DiskManager) (offset : UInt64) (count : Nat) :
    IO (Result ByteArray) :=
  dm.walFile.readAt offset count

/-- ::fsync of the WAL file. -/
def walFlush (dm : DiskManager) : IO (Result Unit) := dm.walFile.sync

def walSize (dm : DiskManager) : IO UInt64 := dm.walEnd.atomically get

def closeFiles (dm : DiskManager) : IO Unit := do
  dm.dbFile.close
  dm.walFile.close

end DiskManager

end JomoDB

/-
JomoDB public API types — port of `include/jomodb/jomodb.hpp` and
`src/jomodb.cpp` (the parts that do not need the internal state:
the error taxonomy, `ErrorState`, `Options`, `Entry`, and the
API-contract constants).

The `Db` / `Tx` handle operations themselves live in `JomoDB.Db`
and `JomoDB.Tx`, because Lean needs the internal state type
(`DbInner`) defined before the handles that wrap it; the C++
header can forward-declare it instead. See PORTING.md.

Errors travel through `Except ErrorState α`, the Lean analogue of
the C++ `std::expected<T, ErrorState>` channel (decision D11).
-/

namespace JomoDB

/-- Library version (jomodb.hpp `kVersionMajor` / `kVersionMinor`). -/
def versionMajor : Nat := 0
def versionMinor : Nat := 1

/-- API-contract size limits (02-files-and-pages.md section 5). -/
def maxKeySize : Nat := 1024
def maxValueSize : Nat := 1978

/-- Default buffer pool size in frames (04-buffer-pool.md section 1). -/
def defaultFrameCount : Nat := 1024

/-- The single public error taxonomy (07-public-api.md section 3).
Each constructor corresponds to exactly one C++ enumerator. -/
inductive Error where
  /-- Get/Delete of a non-existent key; transaction continues -/
  | NotFound
  /-- No-wait lock conflict: the transaction was rolled back -/
  | TxAborted
  /-- The Tx already finished (committed / rolled back / aborted) -/
  | TxNotActive
  /-- The Db is closed -/
  | DbClosed
  /-- Empty key, malformed UTF-8, start/end misuse -/
  | InvalidArgument
  /-- Key longer than 1,024 bytes -/
  | KeyTooLarge
  /-- Value longer than the applicable limit -/
  | ValueTooLarge
  /-- No evictable buffer pool frame; the transaction was rolled back -/
  | BufferFull
  /-- A file operation failed -/
  | Io
  /-- Checksum failure / inconsistent files -/
  | Corrupt
  deriving DecidableEq, Repr, Inhabited

/-- The enumerator's name without the qualifier ("TxAborted"), for
logging and for the REPL's bracketed error display
(jomodb.cpp `to_string`). -/
def Error.toString : Error → String
  | .NotFound => "NotFound"
  | .TxAborted => "TxAborted"
  | .TxNotActive => "TxNotActive"
  | .DbClosed => "DbClosed"
  | .InvalidArgument => "InvalidArgument"
  | .KeyTooLarge => "KeyTooLarge"
  | .ValueTooLarge => "ValueTooLarge"
  | .BufferFull => "BufferFull"
  | .Io => "Io"
  | .Corrupt => "Corrupt"

instance : ToString Error := ⟨Error.toString⟩

/-- The error payload carried by every fallible return: the taxonomy
code plus the OS error behind `Error.Io` (0 / "empty" for other
codes). The C++ payload is a `std::error_code`; on the POSIX targets
its value is the `errno`, preserved here as `osError`. -/
structure ErrorState where
  error : Error
  osError : Int := 0
  deriving DecidableEq, Repr, Inhabited

/-- An `ErrorState` carrying only the taxonomy code. -/
def ErrorState.of (e : Error) : ErrorState := { error := e }

/-- An `ErrorState` for an I/O failure with its preserved `errno`. -/
def ErrorState.io (errno : Int) : ErrorState :=
  { error := .Io, osError := errno }

instance : Inhabited ErrorState := ⟨ErrorState.of .Corrupt⟩

/-- The fallible return type of the whole API: the Lean analogue of
`std::expected<T, ErrorState>`. -/
abbrev Result (α : Type) := Except ErrorState α

/-- Open-time options (decision D4, option (b) shape). -/
structure Options where
  frameCount : Nat := defaultFrameCount
  deriving Repr, Inhabited

/-- One entry of a `Tx.scanRange` result: an owned key/value copy.
Keys are the UTF-8 byte strings of the C++ `std::string` keys
(validated at the API boundary); see PORTING.md. -/
structure Entry where
  key : ByteArray
  value : ByteArray
  deriving Inhabited

end JomoDB

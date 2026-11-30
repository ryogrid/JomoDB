/-
Counted-check test harness for the `jomodb-test` executable.

The C++ test programs use a `CHECK(cond)` macro that counts checks
and failures and prints one FAIL line per failure; this harness is
the same discipline: suites call `check`, and `Test.Main` prints the
final "N checks, M failures" line and exits nonzero on any failure.
-/
import JomoDB.Api

namespace Test

/-- Shared counters for one test run. -/
structure Harness where
  checks : IO.Ref Nat
  failures : IO.Ref Nat

def Harness.new : IO Harness :=
  return { checks := ← IO.mkRef 0, failures := ← IO.mkRef 0 }

/-- Record one check; on failure print a FAIL line (counted). -/
def check (h : Harness) (cond : Bool) (msg : String) : IO Unit := do
  h.checks.modify (· + 1)
  if !cond then
    h.failures.modify (· + 1)
    IO.eprintln s!"FAIL: {msg}"

/-- Record one equality check with the values shown on failure. -/
def checkEq [BEq α] [ToString α] (h : Harness) (actual expected : α)
    (msg : String) : IO Unit := do
  h.checks.modify (· + 1)
  if !(actual == expected) then
    h.failures.modify (· + 1)
    IO.eprintln s!"FAIL: {msg}: got {actual}, want {expected}"

/-- Assert that a fallible operation failed with a specific error. -/
def checkErr [Repr α] (h : Harness)
    (r : Except JomoDB.ErrorState α) (e : JomoDB.Error) (msg : String) :
    IO Unit := do
  h.checks.modify (· + 1)
  match r with
  | .error es =>
    if es.error != e then
      h.failures.modify (· + 1)
      IO.eprintln s!"FAIL: {msg}: got error {es.error}, want {e}"
  | .ok v =>
    h.failures.modify (· + 1)
    IO.eprintln s!"FAIL: {msg}: got ok {repr v}, want error {e}"

/-- Byte-array equality check (keys/values in failure messages are
shown by size to keep output readable). -/
def checkBytes (h : Harness) (actual expected : ByteArray)
    (msg : String) : IO Unit := do
  h.checks.modify (· + 1)
  if actual != expected then
    h.failures.modify (· + 1)
    IO.eprintln
      s!"FAIL: {msg}: byte arrays differ (sizes {actual.size} vs {expected.size})"

/-- UTF-8 bytes of a string literal, as the C++ tests' `bytes_of`. -/
def bytesOf (s : String) : ByteArray := s.toByteArray

/-- A byte array of `n` copies of byte `b`. -/
def filled (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

/-- The string view of a byte array (test diagnostics / ASCII keys). -/
def stringOf (b : ByteArray) : String := String.fromUTF8! b

end Test

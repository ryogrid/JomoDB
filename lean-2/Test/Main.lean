/-
`jomodb-test`: the behavioral test suite for the Lean port.

Suites port the C++ test programs in `../tests/` scenario by
scenario as counted checks. Prints "N checks, M failures" and
exits nonzero when any check failed.
-/
import Test.Harness
import Test.PageTest
import Test.DiskTest
import Test.BufferPoolTest
import Test.TreeTest
import Test.LogTest
import Test.LockTest
import Test.TxTest
import Test.DbTest
import Test.ShutdownTest
import Test.RecoveryTest
import Test.CrashTest
import Test.RebuildTest
import Test.BoundaryTest
import Test.WalFuzzTest
import Test.ReplTest
import Test.ConcurrencyTest

open Test

def main : IO UInt32 := do
  let h ← Harness.new
  PageTest.run h
  DiskTest.run h
  BufferPoolTest.run h
  TreeTest.run h
  LogTest.run h
  LockTest.run h
  TxTest.run h
  DbTest.run h
  ShutdownTest.run h
  RecoveryTest.run h
  CrashTest.run h
  RebuildTest.run h
  BoundaryTest.run h
  WalFuzzTest.run h
  ReplTest.run h
  ConcurrencyTest.run h
  let checks ← h.checks.get
  let failures ← h.failures.get
  IO.println s!"{checks} checks, {failures} failures"
  return if failures == 0 then 0 else 1

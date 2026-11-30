/-
Port of `tests/lock_test.cpp`: the striped lock manager's grant
rule (06 section 2.3), upgrades, and release-all.
Check-for-check correspondence with the C++ file.
-/
import JomoDB.Api
import JomoDB.Page
import JomoDB.LockManager
import Test.Harness

namespace Test.LockTest

open JomoDB

private def acq (h : Harness) (lm : LockManager) (tx : TxId)
    (key : String) (mode : LockMode) (expected : Bool)
    (msg : String) : IO Unit := do
  let got ← lm.tryAcquire tx (bytesOf key) mode
  checkEq h got expected msg

private def rel (lm : LockManager) (tx : TxId)
    (keys : Array String) : IO Unit :=
  lm.releaseAll tx (keys.map bytesOf)

private def grantMatrix (h : Harness) : IO Unit := do
  let lm ← LockManager.new
  -- S/S coexist.
  acq h lm 1 "a" .Shared true "matrix: tx1 S a"
  acq h lm 2 "a" .Shared true "matrix: tx2 S a"
  -- A third party's X conflicts with both S holders.
  acq h lm 3 "a" .Exclusive false "matrix: tx3 X a denied"
  -- An S holder's own X upgrade is denied while another S
  -- holder exists (not the only holder).
  acq h lm 1 "a" .Exclusive false "matrix: tx1 upgrade denied"
  rel lm 2 #["a"]
  -- Now tx 1 is the only holder: the upgrade succeeds.
  acq h lm 1 "a" .Exclusive true "matrix: tx1 upgrade ok"
  -- X blocks S and X of others.
  acq h lm 2 "a" .Shared false "matrix: tx2 S blocked by X"
  acq h lm 2 "a" .Exclusive false "matrix: tx2 X blocked by X"
  -- Re-requesting what you hold succeeds trivially, either mode.
  acq h lm 1 "a" .Shared true "matrix: tx1 re-S ok"
  acq h lm 1 "a" .Exclusive true "matrix: tx1 re-X ok"
  rel lm 1 #["a"]
  -- After release, the key is free again.
  acq h lm 2 "a" .Exclusive true "matrix: tx2 X after release"
  rel lm 2 #["a"]

private def disjointKeysDoNotInterfere (h : Harness) : IO Unit := do
  let lm ← LockManager.new
  acq h lm 1 "alpha" .Exclusive true "disjoint: tx1 X alpha"
  acq h lm 2 "beta" .Exclusive true "disjoint: tx2 X beta"
  acq h lm 3 "gamma" .Shared true "disjoint: tx3 S gamma"
  -- The same key in another case is a different key (byte-exact).
  acq h lm 2 "Alpha" .Exclusive true "disjoint: tx2 X Alpha"
  rel lm 1 #["alpha"]
  rel lm 2 #["beta", "Alpha"]
  rel lm 3 #["gamma"]

private def releaseOnlyOwnLocks (h : Harness) : IO Unit := do
  let lm ← LockManager.new
  acq h lm 1 "k" .Shared true "release: tx1 S k"
  acq h lm 2 "k" .Shared true "release: tx2 S k"
  -- Releasing tx 1's hold leaves tx 2's intact: an X request is
  -- still denied, and tx 2 can still upgrade once tx 1 is gone.
  rel lm 1 #["k"]
  acq h lm 3 "k" .Exclusive false "release: tx3 X still denied"
  acq h lm 2 "k" .Exclusive true "release: tx2 upgrade ok"
  rel lm 2 #["k"]
  -- Releasing a lock the transaction does not hold is a no-op.
  rel lm 9 #["k", "never-held"]
  acq h lm 9 "k" .Exclusive true "release: tx9 X k"
  rel lm 9 #["k"]

private def manyKeysReleaseAll (h : Harness) : IO Unit := do
  let lm ← LockManager.new
  let keys : Array String :=
    (Array.range 200).map (fun i => s!"key-{i}")
  for key in keys do
    acq h lm 5 key .Exclusive true s!"many: tx5 X {key}"
  -- All of them block another transaction.
  for key in keys do
    acq h lm 6 key .Shared false s!"many: tx6 S {key} blocked"
  rel lm 5 keys
  for key in keys do
    acq h lm 6 key .Exclusive true s!"many: tx6 X {key}"
    rel lm 6 #[key]

def run (h : Harness) : IO Unit := do
  grantMatrix h
  disjointKeysDoNotInterfere h
  releaseOnlyOwnLocks h
  manyKeysReleaseAll h

end Test.LockTest

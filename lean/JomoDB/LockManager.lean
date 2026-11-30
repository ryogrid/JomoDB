/-
Lock manager — port of `src/lock_manager.hpp` / `.cpp`
(06-transactions-and-locking.md section 2): strict 2PL, no-wait,
striped by FNV-1a hash of the key bytes.
-/
import Std.Sync
import Std.Data.HashMap
import JomoDB.Api
import JomoDB.Page

namespace JomoDB

inductive LockMode where
  | Shared
  | Exclusive
  deriving DecidableEq, Repr, Inhabited

def lockStripes : Nat := 64

structure LockStripe where
  mutex : Std.BaseMutex
  entries : IO.Ref (Std.HashMap ByteArray (Array (TxId × LockMode)))

structure LockManager where
  stripes : Array LockStripe

namespace LockManager

def stripeIndex (key : ByteArray) : Nat := Id.run do
  let mut hash : UInt64 := 14695981039346656037
  for i in [0:key.size] do
    hash := (hash ^^^ key[i]!.toUInt64) * 1099511628211
  return (hash % 64).toNat

def new : IO LockManager := do
  let mut stripes : Array LockStripe := #[]
  for _ in [0:lockStripes] do
    stripes := stripes.push
      { mutex := ← Std.BaseMutex.new, entries := ← IO.mkRef ∅ }
  return { stripes }

/-- The stripe at `idx` (indices come from `stripeIndex`, so
they are always in range; a stripe cannot have an `Inhabited`
default — a mutex and a reference are created in `IO` — so this
goes through `[]?` like `BufferPool.frameAt`). -/
private def stripeAt (lm : LockManager) (idx : Nat) :
    IO LockStripe := do
  match lm.stripes[idx]? with
  | some s => return s
  | none => throw (IO.userError "lock stripe index out of range")

def tryAcquire (lm : LockManager) (tx : TxId) (key : ByteArray)
    (mode : LockMode) : IO Bool := do
  let idx := stripeIndex key
  let stripe ← lm.stripeAt idx
  stripe.mutex.lock
  -- The locked body is a separate action so its `return`s are
  -- internal to it; the unlock below runs exactly once.
  let result ← try
    (do
      let map ← stripe.entries.get
      match map.get? key with
      | none =>
        stripe.entries.set (map.insert key #[(tx, mode)])
        return true
      | some holders =>
        -- Conflict check against OTHER holders.
        for (holder, holderMode) in holders do
          if holder != tx then
            if mode == .Exclusive || holderMode == .Exclusive then
              return false
        let heldBySelf := holders.any (fun p => p.1 == tx)
        if heldBySelf then
          if mode == .Exclusive then
            let updated := holders.map fun p =>
              if p.1 == tx then (p.1, LockMode.Exclusive) else p
            stripe.entries.set (map.insert key updated)
          return true
        else
          stripe.entries.set (map.insert key (holders.push (tx, mode)))
          return true)
    finally stripe.mutex.unlock
  return result

def releaseAll (lm : LockManager) (tx : TxId)
    (keys : Array ByteArray) : IO Unit := do
  for key in keys do
    let idx := stripeIndex key
    let stripe ← lm.stripeAt idx
    stripe.mutex.lock
    try
      let map ← stripe.entries.get
      match map.get? key with
      | none => pure ()
      | some holders =>
        let remaining := holders.filter (fun p => p.1 != tx)
        if remaining.size == 0 then
          stripe.entries.set (map.erase key)
        else
          stripe.entries.set (map.insert key remaining)
    finally
      stripe.mutex.unlock

end LockManager

end JomoDB

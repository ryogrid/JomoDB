import JomoDB

namespace JomoDB.Proofs

/-!
Stage 3, items 1–3 — Lock-manager foundations (TODO-PROOF.md, Stage 3).

WHAT IS PROVED HERE, AND AT WHAT LEVEL. The lock-manager enforcement in
the code is procedural `IO`: `LockManager.tryAcquire` / `releaseAll`
(`JomoDB/LockManager.lean`) run under per-stripe `BaseMutex` locks over
`IO.Ref (Std.HashMap ...)` entry maps, and Lean core gives no way to
reason about the execution of that `IO` code directly. What is proved
here is the pure state-machine content of those paths, extracted at
exactly the level the code supports: an in-file abstraction
(`LockState`: the 64 stripe entry-maps; `tryAcquire` / `releaseKey` /
`releaseKeys`: the pure grant/deny/release transformations; `LStep` /
`LReach`: acquire and tx-end steps) with a line-by-line correspondence
argument in the CODE MAP below. The transfer to real executions — that
every `IO` interleaving realizes an `LReach` trace — is the Stage 5/6
refinement obligation (same status as `Proofs/Model.lean`'s
`PlatformMutexAtomicity` antecedent and the `Proofs/LsnWal.lean`
Sections 4–5 abstractions); nothing here discharges it.

* Item 1 (stripe state machine / conflict exclusion): the grant step
  preserves the `Compatible` invariant over holder sets (pairwise
  shared-or-single-holder per key), starting from the empty table
  (`tableInv_init`, `tableInv_step`, `tableInv_reach`), whose headline
  corollary is `exclusion_reachable`: in any reachable state, two
  holders of conflicting modes (shared vs exclusive, exclusive vs
  exclusive) on one key — held by different transactions — are
  impossible. The stripe mapping is derived from the actual FNV-1a
  function: `stripeOf` IS `LockManager.stripeIndex` (used directly, not
  copied), `stripeIndex_split` ties it by `rfl` to the verbatim FNV-1a
  loop body (`fnvHash`), and `stripeOf_bound` proves every key maps
  into the 64-stripe table (`lockStripes`).
* Item 2 (NoWait semantics): a conflicting request returns denial
  without blocking and without touching the table —
  `tryAcquire_conflict_denied` / `tryAcquire_noconflict_granted`
  (the decision), `tryAcquire_denied_same` (denial leaves the state
  unchanged), `tryAcquire_total` (every call resolves to a Boolean
  outcome; the code has no wait loop, blocked state, or retry — the
  `return false` exits the locked body before any `set`).
* Item 3 (release only at transaction end): `acquire_preserves_presence`
  (no acquire step removes any holder — upgrades keep the holder
  present under the new mode), `mem_holdersAt_releaseKeys` (release
  affects only the ending transaction's own entries), combined in
  `step_removal_txend`: every step that removes a holder is labelled
  `.TxEnd`.

CODE MAP for the correspondence arguments (`JomoDB/LockManager.lean`,
`JomoDB/Tx.lean`).

* `stripeIndex` (LockManager.lean lines 29–33): FNV-1a over the key
  bytes (`hash := 14695981039346656037`, per byte
  `hash := (hash ^^^ byte) * 1099511628211`), result `(hash % 64).toNat`.
  `stripeOf` below is that exact definition (referenced, not copied);
  `fnvHash` repeats the loop body verbatim and `stripeIndex_split`
  checks the split by `rfl`, so any drift between the two loops breaks
  the proof. `lockStripes` (line 18) is `64`; `stripeOf_bound` is the
  machine-checked form of "indices from `stripeIndex` are always in
  range", which is what makes `stripeAt` (lines 46–50) succeed.
* `tryAcquire` (lines 52–83): lock the key's stripe; on cache miss
  insert `#`-singleton and grant (`mapUpsert` empty case); on hit,
  deny (`return false`, no `set`) iff some OTHER holder conflicts
  (`holder != tx` and (`mode == .Exclusive` or `holderMode ==
  .Exclusive`)) — that is `hasConflict`; otherwise grant: upgrade the
  requester's entries to `Exclusive` if re-requesting in `Exclusive`
  mode (`upgradeTx` + `grantHolders` held-by-self branch), else push
  `(tx, mode)`. The model performs exactly this decision on the key's
  holder list and updates only that stripe's map (`sUpdate`).
* `releaseAll` (lines 86–102): for each key, lock its stripe and drop
  that transaction's entries (`filter (p.1 != tx)`), erasing the key
  entry when nothing remains. `mapEraseTx` is that per-key body;
  `releaseKeys` folds it over a key list, mirroring the `for key in
  keys` loop. One representation simplification (gap (c) below): the
  model keeps an empty holder list instead of erasing the key entry;
  the two are lookup-equivalent and grant/deny-equivalent (see header
  note), so all observable statements coincide.
* Callers (`JomoDB/Tx.lean`): `tryAcquire` is reached only via
  `acquireLock` (lines 87–95), itself called from `put` (line 228),
  `get` (line 279), `delete_` (line 304), and `scanRange`'s copy-out
  callback (line 362) — denial aborts the transaction in each path.
  `releaseAll` is reached only via `releaseLocks` (lines 97–102),
  itself called only from `abortTransaction` (line 201) and `commit`
  (lines 395, 401, 407). Hence the model's two step kinds (acquire /
  tx-end release) exhaust the code's mutating paths, and there is no
  mid-transaction release transition to model — item 3's
  `step_removal_txend` is proved over exactly these constructors.

CORRESPONDENCE AND KNOWN GAPS (all in the abstraction, none hidden).

* (a) Mutexes and `IO`: the model has no mutexes, no `IO.Ref`, and no
  scheduler. Per-stripe mutual exclusion (each `tryAcquire` /
  `releaseAll` body runs atomically per stripe) is the Stage 0 platform
  assumption (`PlatformMutexAtomicity` in `Proofs/Model.lean`), not
  proved here. Same-stripe serialization across different keys is
  therefore not represented; per-key exclusion does not need it.
* (b) `Std.HashMap` vs assoc list: each stripe map is modelled as
  `StripeMap := List (ByteArray × Holders)` with first-match lookup.
  `HashMap.get?` / `insert` / `erase` correspond to `mapLookup` /
  `mapUpsert` / `mapEraseTx` (insert replaces, erase drops — the lookup
  lemmas `mapLookup_upsert_same` / `_other` and `mapLookup_erase_self` /
  `_other` pin the modelled behaviour). Duplicate-key entries cannot
  arise from the code paths (insert replaces); the table-invariant
  proofs do not assume their absence.
* (c) `Array` holders vs `List` holders, and erase-vs-empty: the code
  stores `Array (TxId × LockMode)` per key and erases emptied keys.
  The model stores `List`s and retains emptied entries. Both choices
  are lookup-equivalent (`mapLookup` returns `[]` on a miss, and the
  retained `[]` reads back as `[]`), and grant/deny-equivalent: on
  `some []` the code's conflict loop finds no conflict, `heldBySelf`
  is false, and it pushes — exactly the model's empty-list grant.
  Erasure then proceeds identically on release. No theorem observes
  the map size or iteration order.
* (d) The 64 tables as `Nat → StripeMap` vs `Array LockStripe`: the
  model indexes stripes by `Nat` and updates one index (`sUpdate`);
  the code indexes an `Array` of length 64. The index is always
  `stripeOf key`, proved `< lockStripes` (`stripeOf_bound`), so the
  code's `stripeAt` cannot fail and both sides touch exactly the key's
  stripe. The per-stripe mutex lives in gap (a).
* (e) Boolean equality tests: the code compares with `==`/`!=` on
  `UInt64`/`LockMode`/`ByteArray`. The model uses `decide` of the same
  propositions. For `UInt64`, `LockMode`, and `Nat` the two coincide
  definitionally (`u64_beq_eq_decide`, `mode_beq_eq_decide`,
  `nat_beq_eq_decide`, all by `rfl`); for `ByteArray` keys the model
  uses `decide (k = key)`, which decides the same equality the
  `HashMap` lookup tests.
* (f) `releaseKeys` takes a `List ByteArray` while the code passes
  `st.lockKeys : Array ByteArray` (and `TxEnd` quantifies over an
  arbitrary list): the list is an over-approximation of the
  transaction's recorded keys, so every code release is a model
  `txEnd` step with `keys = st.lockKeys.toList`. That `lockKeys`
  contains each locked key at most once (`acquireLock` pushes only
  when absent) is not needed — the release theorems hold for any
  list, duplicates included.
* (g) `LLabel.Acquire` records only the granted/denied Boolean, and
  `.TxEnd` covers both commit and abort (both funnel through
  `releaseLocks`); commit's COMMIT-record append/flush ordering and
  abort's undo discipline are Stage 4 (Tx audit) work, not modelled.

FALSIFICATION NOTE (per TODO-PROOF.md protocol). The naive
unconditional form "every grant preserves compatibility" is FALSE:
granting `Exclusive` to a second transaction over a shared-held key
would create a conflict — but that is exactly the grant the code
refuses to perform. `grant_conflict_counterexample` is the executable
counterexample, and `noConflict_grant_compatible` is the strongest
true form: the grant preserves compatibility WHEN taken without
conflict, which is precisely what `tryAcquire` guarantees by denying
on `hasConflict`. No headline claim (items 1–3) was falsified.

ITEM 4 (fairness/liveness) is out of scope by decision
(TODO-PROOF.md): starvation-freedom is not claimed, and no theorem
here asserts it. The abstraction faithfully reflects why: a denied
request simply returns `false` (NoWait), so a lock can be denied
indefinitely under contention.

TOOLING NOTE: this file uses only `omega` and `decide` beyond core
tactics (`rw`, `simp only`, `by_cases`, `induction`, `exact`), per the
environment notes — no `norm_num`, no `nth_rewrite`, no `conv_lhs`.
-/

-- ------------------------------------------------------------------
-- Section 0: the stripe mapping, derived from the actual FNV-1a
-- function. `stripeOf` IS `LockManager.stripeIndex` (referenced, not
-- copied). `fnvHash` repeats the loop body verbatim so that
-- `stripeIndex_split` (by `rfl`) machine-checks the decomposition
-- into "hash, then mod 64".
-- ------------------------------------------------------------------

/-- The stripe of a key: exactly `LockManager.stripeIndex`. -/
def stripeOf (key : ByteArray) : Nat := LockManager.stripeIndex key

/-- The FNV-1a accumulator of `LockManager.stripeIndex`, loop body
copied verbatim (`14695981039346656037`, `^^^` byte, `* 1099511628211`).
Any drift between this loop and the implementation breaks
`stripeIndex_split` below. -/
def fnvHash (key : ByteArray) : UInt64 := Id.run do
  let mut hash : UInt64 := 14695981039346656037
  for i in [0:key.size] do
    hash := (hash ^^^ key[i]!.toUInt64) * 1099511628211
  return hash

theorem stripeIndex_split (key : ByteArray) :
    LockManager.stripeIndex key = ((fnvHash key) % 64).toNat := rfl

theorem u64_mod64_bound (h : UInt64) : (h % 64).toNat < 64 := by
  have e : ((h % 64).toNat) = h.toNat % 64 := rfl
  rw [e]
  exact Nat.mod_lt _ (by decide)

theorem stripeOf_bound (key : ByteArray) : stripeOf key < lockStripes := by
  have h64 : lockStripes = 64 := rfl
  rw [h64]
  show LockManager.stripeIndex key < 64
  rw [stripeIndex_split]
  exact u64_mod64_bound _

-- Boolean-test bridges (gap (e)): the code's `==` decides the same
-- equality the model reasons about, definitionally.
theorem u64_beq_eq_decide (a b : UInt64) :
    (a == b) = decide (a = b) := rfl

theorem mode_beq_eq_decide (m : LockMode) :
    (m == .Exclusive) = decide (m = .Exclusive) := rfl

theorem nat_beq_eq_decide (n m : Nat) :
    (n == m) = decide (n = m) := rfl

-- ------------------------------------------------------------------
-- Section 1: the pure stripe-table abstraction.
--
-- `LockState` models the 64 per-stripe entry maps (gap (d): a total
-- function `Nat → StripeMap` instead of `Array LockStripe`; every
-- access is at `stripeOf key`, proved in range). Each stripe map is
-- an assoc list (gap (b)) of key → holder-list entries (gap (c):
-- `List` instead of `Array`).
-- ------------------------------------------------------------------

/-- One holder: the transaction and the mode it holds. -/
abbrev Holder := TxId × LockMode

/-- All holders of one key. -/
abbrev Holders := List Holder

/-- One stripe's entry map: key → holder list. -/
abbrev StripeMap := List (ByteArray × Holders)

/-- The lock table: all stripe maps. -/
abbrev LockState := Nat → StripeMap

/-- Holders of `key`: lookup in the key's own stripe map. -/
def mapLookup (m : StripeMap) (key : ByteArray) : Holders :=
  match m with
  | [] => []
  | (k, hs) :: rest => if k = key then hs else mapLookup rest key

def holdersAt (s : LockState) (key : ByteArray) : Holders :=
  mapLookup (s (stripeOf key)) key

/-- Assoc-list insert-or-replace (models `HashMap.insert`). -/
def mapUpsert (m : StripeMap) (key : ByteArray) (hs : Holders) : StripeMap :=
  match m with
  | [] => [(key, hs)]
  | (k, h) :: rest =>
    if k = key then (key, hs) :: rest
    else (k, h) :: mapUpsert rest key hs

/-- Drop `tx`'s entries for `key` (models `releaseAll`'s per-key body:
`filter (p.1 != tx)`; gap (c): the emptied entry is retained with `[]`
instead of erased — lookup-equivalent, see the header). -/
def eraseTxHolders (hs : Holders) (tx : TxId) : Holders :=
  hs.filter fun p => decide (p.1 ≠ tx)

def mapEraseTx (m : StripeMap) (key : ByteArray) (tx : TxId) : StripeMap :=
  match m with
  | [] => []
  | (k, h) :: rest =>
    if k = key then (key, eraseTxHolders h tx) :: rest
    else (k, h) :: mapEraseTx rest key tx

/-- Point update of one stripe's map. -/
def sUpdate (s : LockState) (st : Nat) (m : StripeMap) : LockState :=
  fun n => if n = st then m else s n

theorem sUpdate_apply (s : LockState) (st : Nat) (m : StripeMap) (n : Nat) :
    sUpdate s st m n = (if n = st then m else s n) := rfl

theorem sUpdate_same (s : LockState) (st : Nat) (m : StripeMap) :
    sUpdate s st m st = m := by
  show (if st = st then m else s st) = m
  exact ite_eq_left rfl

theorem sUpdate_other (s : LockState) (st : Nat) (m : StripeMap) (n : Nat)
    (h : n ≠ st) : sUpdate s st m n = s n := by
  show (if n = st then m else s n) = s n
  exact ite_eq_right h

-- Lookup after upsert: same key reads back the installed holders,
-- other keys are untouched.
theorem mapLookup_upsert_same (m : StripeMap) (key : ByteArray) (hs : Holders) :
    mapLookup (mapUpsert m key hs) key = hs := by
  induction m with
  | nil =>
    simp only [mapUpsert, mapLookup]
    simp
  | cons hd tl ih =>
    obtain ⟨k, h⟩ := hd
    simp only [mapUpsert]
    by_cases hkk : k = key
    · rw [ite_eq_left hkk]
      simp only [mapLookup]
      simp
    · rw [ite_eq_right hkk]
      simp only [mapLookup]
      simp only [ite_eq_right hkk]
      exact ih

theorem mapLookup_upsert_other (m : StripeMap) (uKey : ByteArray) (hs : Holders)
    (lKey : ByteArray) (h : lKey ≠ uKey) :
    mapLookup (mapUpsert m uKey hs) lKey = mapLookup m lKey := by
  induction m with
  | nil =>
    simp only [mapUpsert, mapLookup]
    have h' : uKey ≠ lKey := fun e => h e.symm
    simp only [ite_eq_right h']
  | cons hd tl ih =>
    obtain ⟨k, hh⟩ := hd
    simp only [mapUpsert]
    by_cases hkk : k = uKey
    · rw [ite_eq_left hkk]
      simp only [mapLookup]
      have hkk2 : k ≠ lKey := fun e => h (e.symm.trans hkk)
      have hu : uKey ≠ lKey := fun e => h e.symm
      simp only [ite_eq_right hkk2, ite_eq_right hu]
    · rw [ite_eq_right hkk]
      simp only [mapLookup]
      by_cases hkl : k = lKey
      · simp only [ite_eq_left hkl]
      · simp only [ite_eq_right hkl]
        exact ih

-- Lookup after tx-erase: the erased key reads back the filtered
-- holders, other keys are untouched.
theorem mapLookup_erase_self (m : StripeMap) (key : ByteArray) (tx : TxId) :
    mapLookup (mapEraseTx m key tx) key =
      eraseTxHolders (mapLookup m key) tx := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, h⟩ := hd
    simp only [mapEraseTx, mapLookup]
    by_cases hkk : k = key
    · simp only [ite_eq_left hkk]
      simp only [mapLookup]
      simp
    · simp only [ite_eq_right hkk]
      simp only [mapLookup]
      simp only [ite_eq_right hkk]
      exact ih

theorem mapLookup_erase_other (m : StripeMap) (eKey : ByteArray) (tx : TxId)
    (lKey : ByteArray) (h : lKey ≠ eKey) :
    mapLookup (mapEraseTx m eKey tx) lKey = mapLookup m lKey := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, hh⟩ := hd
    simp only [mapEraseTx]
    by_cases hkk : k = eKey
    · rw [ite_eq_left hkk]
      simp only [mapLookup]
      have hkk2 : k ≠ lKey := fun e => h (e.symm.trans hkk)
      have hu : eKey ≠ lKey := fun e => h e.symm
      simp only [ite_eq_right hkk2, ite_eq_right hu]
    · rw [ite_eq_right hkk]
      simp only [mapLookup]
      by_cases hkl : k = lKey
      · simp only [ite_eq_left hkl]
      · simp only [ite_eq_right hkl]
        exact ih

-- ------------------------------------------------------------------
-- Section 2: the pure grant/deny/release transformations, mirroring
-- `tryAcquire`'s locked body (lines 60–82) and `releaseAll`'s per-key
-- body (lines 91–100).
-- ------------------------------------------------------------------

/-- Conflict check against OTHER holders (lines 68–71): some holder
owned by another transaction conflicts when the requested mode or the
held mode is `Exclusive`. -/
def hasConflict (tx : TxId) (mode : LockMode) (hs : Holders) : Bool :=
  hs.any fun p => decide (p.1 ≠ tx) && (decide (mode = .Exclusive) || decide (p.2 = .Exclusive))

/-- The requester already holds (line 72: `heldBySelf`). -/
def heldBySelf (tx : TxId) (hs : Holders) : Bool :=
  hs.any fun p => decide (p.1 = tx)

theorem heldBySelf_of_mem {tx : TxId} {m : LockMode} {hs : Holders}
    (h : (tx, m) ∈ hs) : heldBySelf tx hs = true := by
  unfold heldBySelf
  rw [List.any_eq_true]
  exact ⟨(tx, m), h, decide_eq_true rfl⟩

theorem mem_of_heldBySelf {tx : TxId} {hs : Holders}
    (h : heldBySelf tx hs = true) : ∃ m, (tx, m) ∈ hs := by
  unfold heldBySelf at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hm, hd⟩ := h
  have heq : p.1 = tx := of_decide_eq_true hd
  obtain ⟨a, b⟩ := p
  simp only at heq hm
  subst heq
  exact ⟨b, hm⟩

/-- Upgrade one holder entry to `Exclusive` (lines 74–77: the
re-request map). -/
def upgradeTx (tx : TxId) (p : Holder) : Holder :=
  if p.1 = tx then (p.1, .Exclusive) else p

theorem upgradeTx_fst (tx : TxId) (p : Holder) :
    (upgradeTx tx p).1 = p.1 := by
  unfold upgradeTx
  by_cases h : p.1 = tx
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]

theorem upgradeTx_self (tx : TxId) (m : LockMode) :
    upgradeTx tx (tx, m) = (tx, .Exclusive) := by
  simp only [upgradeTx]
  simp

theorem upgradeTx_other (tx : TxId) (p : Holder) (h : p.1 ≠ tx) :
    upgradeTx tx p = p := by
  simp only [upgradeTx, ite_eq_right h]

/-- The granted-state transformation (lines 72–81): re-request keeps
(and upgrades) the requester's entries; a fresh requester is pushed.
Only meaningful when there is no conflict — the caller denies first. -/
def grantHolders (tx : TxId) (mode : LockMode) (hs : Holders) : Holders :=
  if heldBySelf tx hs then
    if mode = .Exclusive then hs.map (upgradeTx tx)
    else hs
  else hs ++ [(tx, mode)]

/-- The pure `tryAcquire`: deny without change on conflict, else
install the granted holders in the key's stripe map. -/
def tryAcquire (s : LockState) (tx : TxId) (key : ByteArray)
    (mode : LockMode) : LockState × Bool :=
  if hasConflict tx mode (mapLookup (s (stripeOf key)) key) then (s, false)
  else (sUpdate s (stripeOf key)
    (mapUpsert (s (stripeOf key)) key
      (grantHolders tx mode (mapLookup (s (stripeOf key)) key))), true)

/-- The pure per-key release (models `releaseAll`'s loop body). -/
def releaseKey (s : LockState) (tx : TxId) (key : ByteArray) : LockState :=
  sUpdate s (stripeOf key) (mapEraseTx (s (stripeOf key)) key tx)

/-- The pure `releaseAll`: fold the per-key release over the key list
(gap (f): a `List`; the code passes `st.lockKeys.toList`). -/
def releaseKeys (s : LockState) (tx : TxId) : List ByteArray → LockState
  | [] => s
  | k :: ks => releaseKeys (releaseKey s tx k) tx ks

-- Decision correctness: the Boolean outcome matches the conflict test.
theorem tryAcquire_denied (s : LockState) (tx : TxId) (key : ByteArray)
    (mode : LockMode)
    (h : hasConflict tx mode (mapLookup (s (stripeOf key)) key) = true) :
    tryAcquire s tx key mode = (s, false) := by
  unfold tryAcquire
  simp [h]

theorem tryAcquire_granted (s : LockState) (tx : TxId) (key : ByteArray)
    (mode : LockMode)
    (h : hasConflict tx mode (mapLookup (s (stripeOf key)) key) = false) :
    tryAcquire s tx key mode =
      (sUpdate s (stripeOf key)
        (mapUpsert (s (stripeOf key)) key
          (grantHolders tx mode (mapLookup (s (stripeOf key)) key))), true) := by
  unfold tryAcquire
  simp [h]

theorem bool_eq_false_of_ne_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b with
  | true => exact (h rfl).elim
  | false => rfl

-- What denial/conflict-freeness look like at each holder.
theorem hasConflict_eq_false_iff {tx : TxId} {mode : LockMode} {hs : Holders} :
    hasConflict tx mode hs = false ↔
      ∀ p ∈ hs, p.1 = tx ∨ (mode ≠ .Exclusive ∧ p.2 ≠ .Exclusive) := by
  constructor
  · intro h p hm
    have hne := (List.any_eq_false.mp h) p hm
    by_cases heq : p.1 = tx
    · exact Or.inl heq
    · right
      have d1 : decide (p.1 ≠ tx) = true := decide_eq_true heq
      rw [d1, Bool.true_and] at hne
      constructor
      · intro hcon
        have d2 : decide (mode = .Exclusive) = true := decide_eq_true hcon
        rw [d2, Bool.true_or] at hne
        exact hne rfl
      · intro hcon
        have d2 : decide (p.2 = .Exclusive) = true := decide_eq_true hcon
        rw [d2, Bool.or_true] at hne
        exact hne rfl
  · intro h
    unfold hasConflict
    rw [List.any_eq_false]
    intro x hx
    rcases h x hx with heq | ⟨hmode, hpmode⟩
    · have d : decide (x.1 ≠ tx) = false :=
        decide_eq_false (fun hne => hne heq)
      simp only [d, Bool.false_and]
      exact Bool.false_ne_true
    · have d1 : decide (mode = .Exclusive) = false :=
        decide_eq_false (fun hc => hmode hc)
      have d2 : decide (x.2 = .Exclusive) = false :=
        decide_eq_false (fun hc => hpmode hc)
      simp [d1, d2]

-- Every holder present before a grant is still present after (possibly
-- upgraded): the grant never drops anyone.
theorem mem_grantHolders {tx : TxId} {mode : LockMode} {hs : Holders}
    {t : TxId} {m : LockMode} (h : (t, m) ∈ hs) :
    ∃ m', (t, m') ∈ grantHolders tx mode hs := by
  unfold grantHolders
  by_cases hsSelf : heldBySelf tx hs = true
  · rw [ite_eq_left hsSelf]
    by_cases hmX : mode = .Exclusive
    · rw [ite_eq_left hmX]
      by_cases htx : t = tx
      · refine ⟨.Exclusive, List.mem_map.mpr ⟨(t, m), h, ?_⟩⟩
        rw [htx]
        exact upgradeTx_self tx m
      · exact ⟨m, List.mem_map.mpr ⟨(t, m), h, upgradeTx_other tx (t, m) htx⟩⟩
    · rw [ite_eq_right hmX]
      exact ⟨m, h⟩
  · rw [ite_eq_right hsSelf]
    exact ⟨m, List.mem_append.mpr (Or.inl h)⟩

-- Release keeps every other transaction's entries, key by key.
theorem mem_eraseTxHolders {hs : Holders} {tx t : TxId} {m : LockMode}
    (hne : t ≠ tx) :
    (t, m) ∈ eraseTxHolders hs tx ↔ (t, m) ∈ hs := by
  unfold eraseTxHolders
  rw [List.mem_filter]
  constructor
  · exact And.left
  · intro h
    exact ⟨h, decide_eq_true hne⟩

theorem mem_mapEraseTx_other {m : StripeMap} {k : ByteArray} {tx : TxId}
    {key : ByteArray} {t : TxId} {q : LockMode}
    (hne : t ≠ tx) :
    (t, q) ∈ mapLookup (mapEraseTx m k tx) key ↔
      (t, q) ∈ mapLookup m key := by
  by_cases heq : key = k
  · subst heq
    rw [mapLookup_erase_self]
    exact mem_eraseTxHolders hne
  · rw [mapLookup_erase_other _ _ _ _ heq]

theorem mem_holdersAt_releaseKey {s : LockState} {tx : TxId} {k : ByteArray}
    {key : ByteArray} {t : TxId} {m : LockMode} (hne : t ≠ tx) :
    (t, m) ∈ holdersAt (releaseKey s tx k) key ↔
      (t, m) ∈ holdersAt s key := by
  unfold releaseKey holdersAt
  by_cases hst : stripeOf k = stripeOf key
  · rw [sUpdate_apply, ite_eq_left hst.symm, hst]
    exact mem_mapEraseTx_other hne
  · rw [sUpdate_apply, ite_eq_right (fun e => hst e.symm)]

theorem mem_holdersAt_releaseKeys {s : LockState} {tx : TxId}
    {keys : List ByteArray} {key : ByteArray} {t : TxId} {m : LockMode}
    (hne : t ≠ tx) :
    (t, m) ∈ holdersAt (releaseKeys s tx keys) key ↔
      (t, m) ∈ holdersAt s key := by
  induction keys generalizing s with
  | nil => rfl
  | cons k ks ih =>
    exact Iff.trans (ih (s := releaseKey s tx k)) (mem_holdersAt_releaseKey hne)

-- ------------------------------------------------------------------
-- Section 3: compatibility and the table invariant (item 1).
-- ------------------------------------------------------------------

/-- Two modes conflict iff at least one is `Exclusive` (the code's
`mode == .Exclusive || holderMode == .Exclusive`). -/
def Conflicts (m₁ m₂ : LockMode) : Prop :=
  m₁ = .Exclusive ∨ m₂ = .Exclusive

/-- Per-key compatibility: holders owned by different transactions are
all `Shared`. -/
def Compatible (hs : Holders) : Prop :=
  ∀ p ∈ hs, ∀ q ∈ hs, p.1 ≠ q.1 → p.2 = .Shared ∧ q.2 = .Shared

/-- The table invariant: every key's holders are compatible. -/
def TableInv (s : LockState) : Prop :=
  ∀ key, Compatible (holdersAt s key)

theorem compatible_nil : Compatible [] := by
  intro p hp
  simp at hp

def initState : LockState := fun _ => []

theorem tableInv_init : TableInv initState := by
  intro key
  show Compatible []
  exact compatible_nil

/-- The workhorse: a conflict-free grant preserves compatibility. The
no-conflict hypothesis is load-bearing (see `grant_conflict_counterexample`
below): without it the claim is false. -/
theorem noConflict_grant_compatible {tx : TxId} {mode : LockMode} {hs : Holders}
    (hnc : hasConflict tx mode hs = false) (hc : Compatible hs) :
    Compatible (grantHolders tx mode hs) := by
  rw [hasConflict_eq_false_iff] at hnc
  unfold grantHolders
  by_cases hsSelf : heldBySelf tx hs = true
  · rw [ite_eq_left hsSelf]
    by_cases hmX : mode = .Exclusive
    · rw [ite_eq_left hmX]
      -- With no conflict, an Exclusive re-request means every
      -- current holder is the requester itself.
      have hall : ∀ x ∈ hs, x.1 = tx := by
        intro x hx
        by_cases hne : x.1 = tx
        · exact hne
        · rcases hnc x hx with hcon | ⟨hm, _⟩
          · exact absurd hcon hne
          · exact (hm hmX).elim
      intro p hp q hq hne
      rw [List.mem_map] at hp hq
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨b, hb, rfl⟩ := hq
      have ga : (upgradeTx tx a).1 = tx := by
        rw [upgradeTx_fst]
        exact hall a ha
      have gb : (upgradeTx tx b).1 = tx := by
        rw [upgradeTx_fst]
        exact hall b hb
      rw [ga, gb] at hne
      exact (hne rfl).elim
    · rw [ite_eq_right hmX]
      exact hc
  · rw [ite_eq_right hsSelf]
    intro p hp q hq hne
    rw [List.mem_append] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact hc p hp q hq hne
    · rw [List.mem_singleton] at hq
      subst hq
      rcases hnc p hp with hptx | ⟨hmode, hpmode⟩
      · exact (hne (by rw [hptx])).elim
      · have hmodeS : mode = .Shared := by
          cases mode with
          | Shared => rfl
          | Exclusive => exact (hmode rfl).elim
        have hpmodeS : p.2 = .Shared := by
          cases h : p.2 with
          | Shared => rfl
          | Exclusive => exact (hpmode h).elim
        show p.2 = .Shared ∧ mode = .Shared
        exact ⟨hpmodeS, hmodeS⟩
    · rw [List.mem_singleton] at hp
      subst hp
      rcases hnc q hq with hqtx | ⟨hmode, hqmode⟩
      · exact (hne (by rw [hqtx])).elim
      · have hmodeS : mode = .Shared := by
          cases mode with
          | Shared => rfl
          | Exclusive => exact (hmode rfl).elim
        have hqmodeS : q.2 = .Shared := by
          cases h : q.2 with
          | Shared => rfl
          | Exclusive => exact (hqmode h).elim
        show mode = .Shared ∧ q.2 = .Shared
        exact ⟨hmodeS, hqmodeS⟩
    · rw [List.mem_singleton] at hp hq
      subst hp
      subst hq
      exact (hne rfl).elim

/-- FALSIFICATION COUNTEREXAMPLE (see the header note): the
unconditional "every grant preserves compatibility" is FALSE. Granting
`Exclusive` to transaction 2 over transaction 1's `Shared` holder —
the grant the code refuses — yields conflicting holders. -/
theorem grant_conflict_counterexample :
    ∃ (hs : Holders) (tx : TxId) (mode : LockMode),
      Compatible hs ∧ ¬ Compatible (grantHolders tx mode hs) := by
  refine ⟨[(1, .Shared)], 2, .Exclusive, ?_, ?_⟩
  · intro p hp q hq hne
    rw [List.mem_singleton] at hp hq
    subst hp
    subst hq
    exact ⟨rfl, rfl⟩
  · intro hc
    have e : grantHolders 2 .Exclusive [(1, .Shared)] =
        [(1, .Shared), (2, .Exclusive)] := by decide
    rw [e] at hc
    have h2 := hc (1, .Shared) (by decide) (2, .Exclusive) (by decide) (by decide)
    exact absurd h2.2 (by decide)

-- The invariant over acquire steps.
theorem holdersAt_tryAcquire_denied (s : LockState) (tx : TxId) (key : ByteArray)
    (mode : LockMode)
    (h : hasConflict tx mode (mapLookup (s (stripeOf key)) key) = true)
    (key' : ByteArray) :
    holdersAt (tryAcquire s tx key mode).1 key' = holdersAt s key' := by
  rw [tryAcquire_denied s tx key mode h]

theorem holdersAt_tryAcquire_granted_same (s : LockState) (tx : TxId)
    (key : ByteArray) (mode : LockMode)
    (h : hasConflict tx mode (mapLookup (s (stripeOf key)) key) = false) :
    holdersAt (tryAcquire s tx key mode).1 key =
      grantHolders tx mode (holdersAt s key) := by
  rw [tryAcquire_granted s tx key mode h]
  show holdersAt (sUpdate s (stripeOf key) _) key =
    grantHolders tx mode (holdersAt s key)
  unfold holdersAt
  rw [sUpdate_same]
  exact mapLookup_upsert_same _ _ _

theorem holdersAt_tryAcquire_granted_other (s : LockState) (tx : TxId)
    (key : ByteArray) (mode : LockMode) (key' : ByteArray)
    (h : hasConflict tx mode (mapLookup (s (stripeOf key)) key) = false)
    (hne : key' ≠ key) :
    holdersAt (tryAcquire s tx key mode).1 key' = holdersAt s key' := by
  rw [tryAcquire_granted s tx key mode h]
  show holdersAt (sUpdate s (stripeOf key) _) key' = holdersAt s key'
  unfold holdersAt
  rw [sUpdate_apply]
  by_cases hst : stripeOf key = stripeOf key'
  · rw [ite_eq_left hst.symm, mapLookup_upsert_other _ _ _ _ hne, hst]
  · rw [ite_eq_right (fun e => hst e.symm)]

theorem tableInv_acquire (s : LockState) (h : TableInv s) (tx : TxId)
    (key : ByteArray) (mode : LockMode) :
    TableInv (tryAcquire s tx key mode).1 := by
  intro key'
  by_cases hc : hasConflict tx mode (mapLookup (s (stripeOf key)) key) = true
  · rw [tryAcquire_denied s tx key mode hc]
    exact h key'
  · have hc' := bool_eq_false_of_ne_true hc
    by_cases heq : key' = key
    · subst heq
      rw [holdersAt_tryAcquire_granted_same s tx key' mode hc']
      exact noConflict_grant_compatible hc' (h key')
    · rw [holdersAt_tryAcquire_granted_other s tx key mode key' hc' heq]
      exact h key'

-- The invariant over release steps (removal preserves compatibility).
theorem compatible_filter (hs : Holders) (p : Holder → Bool)
    (hc : Compatible hs) : Compatible (hs.filter p) := by
  intro a ha b hb hne
  rw [List.mem_filter] at ha hb
  exact hc a ha.1 b hb.1 hne

theorem tableInv_releaseKey (s : LockState) (h : TableInv s) (tx : TxId)
    (key : ByteArray) : TableInv (releaseKey s tx key) := by
  intro key'
  unfold releaseKey holdersAt
  by_cases hst : stripeOf key = stripeOf key'
  · rw [sUpdate_apply, ite_eq_left hst.symm]
    by_cases heq : key = key'
    · subst heq
      rw [mapLookup_erase_self]
      exact compatible_filter _ _ (h key)
    · have heq' : key' ≠ key := fun e => heq e.symm
      rw [mapLookup_erase_other _ _ _ _ heq', hst]
      exact h key'
  · rw [sUpdate_apply, ite_eq_right (fun e => hst e.symm)]
    exact h key'

theorem tableInv_releaseKeys (s : LockState) (h : TableInv s) (tx : TxId)
    (keys : List ByteArray) : TableInv (releaseKeys s tx keys) := by
  induction keys generalizing s with
  | nil => exact h
  | cons k ks ih => exact ih _ (tableInv_releaseKey s h tx k)

-- ------------------------------------------------------------------
-- Section 4: steps, reachability, and the three items' headlines.
-- `LStep` has exactly the code's two mutating kinds (CODE MAP):
-- `acquire` (`tryAcquire`, granted or denied) and `txEnd`
-- (`releaseAll` at commit/abort via `releaseLocks`).
-- ------------------------------------------------------------------

inductive LLabel where
  | Acquire (granted : Bool)
  | TxEnd

inductive LStep : LockState → LockState → LLabel → Prop where
  | acquire (s : LockState) (tx : TxId) (key : ByteArray) (mode : LockMode) :
      LStep s (tryAcquire s tx key mode).1
        (.Acquire (tryAcquire s tx key mode).2)
  | txEnd (s : LockState) (tx : TxId) (keys : List ByteArray) :
      LStep s (releaseKeys s tx keys) .TxEnd

inductive LReach : LockState → LockState → Prop where
  | refl (s : LockState) : LReach s s
  | step {a b c : LockState} {l : LLabel} :
      LStep a b l → LReach b c → LReach a c

theorem tableInv_step {s s' : LockState} {l : LLabel} (h : LStep s s' l)
    (hinv : TableInv s) : TableInv s' := by
  cases h with
  | acquire tx key mode => exact tableInv_acquire s hinv tx key mode
  | txEnd tx keys => exact tableInv_releaseKeys s hinv tx keys

theorem tableInv_reach_aux {s₀ s : LockState} (r : LReach s₀ s) :
    TableInv s₀ → TableInv s := by
  induction r with
  | refl a => intro h; exact h
  | step hstep _ ih => intro h; exact ih (tableInv_step hstep h)

theorem tableInv_reach {s : LockState} (r : LReach initState s) :
    TableInv s :=
  tableInv_reach_aux r tableInv_init

/-- ITEM 1 HEADLINE — per-key conflict exclusion: in any reachable
state, two holders of one key owned by different transactions are
both `Shared` (shared/exclusive and exclusive/exclusive pairs are
impossible). -/
theorem exclusion_reachable {s : LockState} (r : LReach initState s)
    (key : ByteArray) (p q : Holder)
    (hp : p ∈ holdersAt s key) (hq : q ∈ holdersAt s key)
    (hne : p.1 ≠ q.1) : p.2 = .Shared ∧ q.2 = .Shared :=
  tableInv_reach r key p hp q hq hne

-- ------------------------------------------------------------------
-- Section 5: NoWait semantics (item 2).
-- ------------------------------------------------------------------

/-- ITEM 2a — the decision: conflict denies, absence of conflict
grants. -/
theorem tryAcquire_conflict_denied (s : LockState) (tx : TxId) (key : ByteArray)
    (mode : LockMode)
    (h : hasConflict tx mode (mapLookup (s (stripeOf key)) key) = true) :
    (tryAcquire s tx key mode).2 = false := by
  rw [tryAcquire_denied s tx key mode h]

theorem tryAcquire_noconflict_granted (s : LockState) (tx : TxId)
    (key : ByteArray) (mode : LockMode)
    (h : hasConflict tx mode (mapLookup (s (stripeOf key)) key) = false) :
    (tryAcquire s tx key mode).2 = true := by
  rw [tryAcquire_granted s tx key mode h]

/-- ITEM 2b HEADLINE — denial is side-effect free: a denied request
leaves the table state unchanged (the code's `return false` runs
before any `set`). -/
theorem tryAcquire_denied_same (s : LockState) (tx : TxId) (key : ByteArray)
    (mode : LockMode) (h : (tryAcquire s tx key mode).2 = false) :
    (tryAcquire s tx key mode).1 = s := by
  by_cases hc : hasConflict tx mode (mapLookup (s (stripeOf key)) key) = true
  · rw [tryAcquire_denied s tx key mode hc]
  · have hc' := bool_eq_false_of_ne_true hc
    rw [tryAcquire_granted s tx key mode hc'] at h
    simp at h

/-- ITEM 2c — every call resolves immediately to a Boolean outcome:
there is no blocking, waiting, or retry state (the code has no wait
loop; denial returns `false` to the caller, which aborts). -/
theorem tryAcquire_total (s : LockState) (tx : TxId) (key : ByteArray)
    (mode : LockMode) :
    ∃ s' b, tryAcquire s tx key mode = (s', b) :=
  ⟨_, _, rfl⟩

/-- Acquire touches only the requested key's stripe: other stripes'
holders are unchanged (the stripe isolation the table is striped
for). -/
theorem acquire_other_stripe_unchanged (s : LockState) (tx : TxId)
    (key : ByteArray) (mode : LockMode) (key' : ByteArray)
    (hst : stripeOf key' ≠ stripeOf key) :
    holdersAt (tryAcquire s tx key mode).1 key' = holdersAt s key' := by
  by_cases hc : hasConflict tx mode (mapLookup (s (stripeOf key)) key) = true
  · rw [tryAcquire_denied s tx key mode hc]
  · have hc' := bool_eq_false_of_ne_true hc
    rw [tryAcquire_granted s tx key mode hc']
    show holdersAt (sUpdate s (stripeOf key) _) key' = holdersAt s key'
    unfold holdersAt
    rw [sUpdate_apply, ite_eq_right hst]

-- ------------------------------------------------------------------
-- Section 6: release only at transaction end (item 3).
-- ------------------------------------------------------------------

/-- ITEM 3a — no acquire step removes any holder: everyone present
before is still present after (possibly under an upgraded mode).
In particular there is no mid-transaction release transition. -/
theorem acquire_preserves_presence (s : LockState) (tx : TxId) (key' : ByteArray)
    (mode : LockMode) (key : ByteArray) (t : TxId) (m : LockMode)
    (h : (t, m) ∈ holdersAt s key) :
    ∃ m', (t, m') ∈ holdersAt (tryAcquire s tx key' mode).1 key := by
  by_cases hc : hasConflict tx mode (mapLookup (s (stripeOf key')) key') = true
  · rw [holdersAt_tryAcquire_denied s tx key' mode hc key]
    exact ⟨m, h⟩
  · have hc' := bool_eq_false_of_ne_true hc
    by_cases heq : key = key'
    · subst heq
      rw [holdersAt_tryAcquire_granted_same s tx key mode hc']
      exact mem_grantHolders h
    · rw [holdersAt_tryAcquire_granted_other s tx key' mode key hc' heq]
      exact ⟨m, h⟩

/-- ITEM 3b — release drops only the ending transaction's own entries:
every other transaction's holders survive any release list. -/
theorem releaseKeys_preserves_other {s : LockState} {tx : TxId}
    {keys : List ByteArray} {key : ByteArray} {t : TxId} {m : LockMode}
    (hne : t ≠ tx) :
    (t, m) ∈ holdersAt (releaseKeys s tx keys) key ↔
      (t, m) ∈ holdersAt s key :=
  mem_holdersAt_releaseKeys hne

/-- ITEM 3 HEADLINE — every step that removes a holder is a tx-end
step: if `t` holds `key` before and holds nothing of `key` after, the
step label is `.TxEnd` (commit/abort release). Acquire steps cannot
do this, by `acquire_preserves_presence`. -/
theorem step_removal_txend {s s' : LockState} {l : LLabel}
    (h : LStep s s' l) (key : ByteArray) (t : TxId)
    (hbefore : ∃ m, (t, m) ∈ holdersAt s key)
    (hafter : ∀ m, (t, m) ∉ holdersAt s' key) : l = .TxEnd := by
  cases h with
  | acquire tx key' mode =>
    exfalso
    obtain ⟨m, hm⟩ := hbefore
    obtain ⟨m', hm'⟩ :=
      acquire_preserves_presence s tx key' mode key t m hm
    exact hafter m' hm'
  | txEnd tx keys => rfl

end JomoDB.Proofs

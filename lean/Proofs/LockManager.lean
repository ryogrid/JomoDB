/-
Stage 3 — lock-manager foundations (TODO-PROOF.md, Stage 3).

PURPOSE. Stage 0's model (Proofs/Model.lean) stated the lock
table's conflict discipline as the functions `canAcquire`,
`lockAcquire` and `lockReleaseAll`, and Round 2's review checked
informally that they match `LockManager.tryAcquire` /
`LockManager.releaseAll` in `JomoDB/LockManager.lean`. This
module makes that correspondence a PROVED fact, branch for
branch, and builds the lock state-machine theory Stage 6
consumes: conflict exclusion in every reachable state, and
hold-to-end (a transaction's holdings are removed only by its
own release).

BRANCH-FOR-BRANCH CORRESPONDENCE (tryAcquire ↔ acquireCore /
acquireTable / lockAcquire). `tryAcquire` (LockManager.lean
lines 63–97) runs under the stripe mutex for `stripeIndex key`
and acts on the holder array stored for `key`:

  * Key absent from the stripe map: it inserts `#[(tx, mode)]`
    and returns `true`. In the list model the absent key is the
    empty holder list, and `acquireCore`'s append branch yields
    `[] ++ [(tx, mode)]` — the same entry list. (The code's
    holders are an `Array`, the model's a `List`; the
    correspondence is element-wise, in order: `Array.push` is
    list append, `Array.map`/`Array.filter` are the list
    operations below.)
  * Conflict scan: the code loops over the holders and returns
    `false` — changing NOTHING — as soon as it finds a holder
    `holder ≠ tx` with `mode == .Exclusive` (the request) or
    `holderMode == .Exclusive`. `acquireCore`'s first branch is
    exactly this test, as a whole-list `any` over
    `conflictEntry`; `acquireTable_denied` proves the state is
    unchanged, and `acquireTable_granted_iff` proves the scan
    passes iff the model's `canAcquire` check passes — the
    pointwise duality `conflictEntry = !compatEntry` plus the
    `any`/`all` duality. NoWait semantics: grant and denial are
    the only two outcomes; there is no waiting and no third
    outcome.
  * Already a holder (`heldBySelf`): the code returns `true`;
    on an Exclusive request it first rewrites the holder array
    in place, mapping every self entry's mode to `.Exclusive`
    (other entries untouched), and on a Shared request it
    stores nothing. `acquireCore`'s second branch is this
    exactly (the Shared case stores the list unchanged, which
    is the code's no-write); `updEntry` is the model's update
    function from `lockAcquire`, and `acquireCore_of_no_conflict`
    proves the two agree: in-place S→X upgrade, never a
    duplicate self entry, never a downgrade (a Shared request
    by an Exclusive holder leaves the Exclusive entry in place,
    in both code and model).
  * Otherwise (no conflict, not a holder): the code pushes
    `(tx, mode)` onto the holder array and returns `true`;
    `acquireCore`'s third branch appends.

  `acquireTable` is the point-update lift of `acquireCore` to
  the model's `LockTable`: only key `k`'s holder list changes
  (`acquireTable_point_update`). The code routes key `k`
  through the single stripe `stripeIndex k` — whose index is
  always `< 64 = lockStripes` (`stripeIndex_lt`; the FNV-1a
  hash VALUE is irrelevant to correctness, only the bound
  matters) — and that stripe's `Std.BaseMutex` serialises all
  operations on the key. That serialisation is exactly what
  the platform assumption (`PlatformMutexAtomicity` in
  Model.lean) covers: under it, each `tryAcquire` is one atomic
  step, which is the step `acquireTable`/`lockAcquire` model.

RELEASE CORRESPONDENCE (releaseAll ↔ lockReleaseAll). The
code's `releaseAll` (LockManager.lean lines 99–115) takes an
EXPLICIT key list: for each listed key it filters the releasing
transaction's entries out of that key's holder array (erasing
the key if the array empties — the model's empty list). The
model's `lockReleaseAll` filters the transaction out of EVERY
key. These coincide at the call sites: the only caller is
`Tx.releaseLocks` (Tx.lean ~line 100), which passes
`st.lockKeys`, and `Tx.acquireLock` (Tx.lean ~line 90) pushes a
key onto `lockKeys` on every successful FIRST acquisition (and
only then — a re-acquisition of an already-listed key does not
duplicate it, and a key can enter the holder lists only through
a successful acquisition). So at every call site the explicit
list is exactly the set of keys whose holder list contains the
transaction, and filtering those keys (code) is filtering all
keys (model): keys not held are untouched by both. This is the
correspondence `lockReleaseAll_self` (nothing of the releaser
remains) and `lockReleaseAll_other` (nobody else's entries
change) are stated against.

SCOPE NOTE (Stage 3 item 4, verbatim in substance).
Fairness/liveness is OUT OF SCOPE for Theorems A and B:
starvation-freedom is NOT claimed. The no-wait discipline has
no fairness guarantee — a transaction whose request conflicts
is aborted, not queued, so no request ever waits and none can
starve in a queue; but nothing here (or in Theorems A/B)
asserts that a retried transaction eventually succeeds, and no
such liveness property is needed for the safety statements of
Stages 5–6. This module proves safety only: what states are
reachable, and what holdings persist.
-/
import Proofs.Model
import JomoDB.LockManager

namespace JomoDB.Proofs

open JomoDB
open JomoDB.Proofs.Model

-- ------------------------------------------------------------------
-- Per-entry predicates: the code's conflict test and the model's
-- compatibility test, and their pointwise duality.
-- ------------------------------------------------------------------

/-- The conflict test of `tryAcquire`'s scan, per holder entry:
another transaction holds the key and either the request or
the held mode is Exclusive. (The code writes `holder != tx`;
`bne` is `!(holder == tx)` by definition.) -/
def conflictEntry (tx : TxId) (mode : LockMode) (p : TxId × LockMode) :
    Bool :=
  p.1 != tx && (mode == .Exclusive || p.2 == .Exclusive)

/-- The compatibility test of the model's `canAcquire`, per
holder entry (its lambda, named). -/
def compatEntry (tx : TxId) (mode : LockMode) (p : TxId × LockMode) :
    Bool :=
  p.1 == tx || (mode == .Shared && p.2 == .Shared)

/-- The model's `canAcquire` is the `all` of `compatEntry`. -/
theorem canAcquire_eq_all_compat (locks : LockTable) (tx : TxId)
    (k : Key) (mode : LockMode) :
    canAcquire locks tx k mode =
      (holders locks k).all (compatEntry tx mode) :=
  rfl

/-- Pointwise duality: an entry conflicts iff it is not
compatible. Case split on the request mode and the held mode;
the transaction-id test is common to both sides. -/
theorem conflictEntry_eq_not_compat (tx : TxId) (mode : LockMode)
    (p : TxId × LockMode) :
    conflictEntry tx mode p = !compatEntry tx mode p := by
  have hb : ∀ a b : TxId, (a != b) = !(a == b) := fun a b => rfl
  have e1 : (LockMode.Shared == LockMode.Exclusive) = false := by
    decide
  have e2 : (LockMode.Exclusive == LockMode.Shared) = false := by
    decide
  rcases mode with _ | _ <;> rcases p with ⟨a, _ | _⟩ <;>
    simp [conflictEntry, compatEntry, hb, e1, e2]

/-- List duality: a conflict exists in the holder list iff not
every entry is compatible. -/
theorem any_conflict_eq_not_all_compat
    (hs : List (TxId × LockMode)) (tx : TxId) (mode : LockMode) :
    hs.any (conflictEntry tx mode) = ! hs.all (compatEntry tx mode) := by
  induction hs with
  | nil => rfl
  | cons p hs ih =>
    rw [List.any_cons, List.all_cons, ih,
      conflictEntry_eq_not_compat, Bool.not_and]

/-- What `canAcquire` grants, entry by entry. -/
theorem compat_of_canAcquire {locks : LockTable} {tx : TxId}
    {k : Key} {mode : LockMode}
    (h : canAcquire locks tx k mode = true) {p : TxId × LockMode}
    (hp : p ∈ holders locks k) : compatEntry tx mode p = true := by
  rw [canAcquire_eq_all_compat] at h
  exact List.all_eq_true.mp h p hp

/-- A compatible entry held by ANOTHER transaction forces both
the request and the held mode to be Shared. -/
theorem compat_other {tx : TxId} {mode : LockMode}
    {p : TxId × LockMode} (h : compatEntry tx mode p = true)
    (hne : p.1 ≠ tx) : mode = .Shared ∧ p.2 = .Shared := by
  have h1 : (p.1 == tx) = false := by simp [hne]
  simp only [compatEntry, h1, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at h
  exact h

-- ------------------------------------------------------------------
-- The pure per-key core of `tryAcquire`, and its lift to tables.
-- ------------------------------------------------------------------

/-- The model's self-entry update, named (it is `lockAcquire`'s
map function): a self entry's mode becomes Exclusive iff the
request is Exclusive; other entries are untouched. -/
def updEntry (tx : TxId) (mode : LockMode) (p : TxId × LockMode) :
    TxId × LockMode :=
  if p.1 == tx then
    (p.1, if mode == .Exclusive then .Exclusive else p.2)
  else p

/-- The code's in-place update on an Exclusive request
(`tryAcquire`'s `holders.map` in the `heldBySelf` branch). -/
def updEntryX (tx : TxId) (p : TxId × LockMode) : TxId × LockMode :=
  if p.1 == tx then (p.1, .Exclusive) else p

theorem updEntry_fst (tx : TxId) (mode : LockMode)
    (p : TxId × LockMode) : (updEntry tx mode p).1 = p.1 := by
  unfold updEntry
  split <;> rfl

theorem updEntry_other {tx : TxId} {mode : LockMode}
    {p : TxId × LockMode} (h : p.1 ≠ tx) : updEntry tx mode p = p := by
  have h1 : (p.1 == tx) = false := by simp [h]
  simp [updEntry, h1]

theorem updEntry_shared (tx : TxId) (p : TxId × LockMode) :
    updEntry tx .Shared p = p := by
  unfold updEntry
  by_cases h : (p.1 == tx) = true <;> simp [h]

theorem updEntryX_eq (tx : TxId) (p : TxId × LockMode) :
    updEntryX tx p = updEntry tx .Exclusive p := by
  unfold updEntryX updEntry
  by_cases h : (p.1 == tx) = true <;> simp [h]

/-- LockMode `==` on concrete constructors, for simp. -/
theorem beq_shared_exclusive :
    (LockMode.Shared == LockMode.Exclusive) = false := by decide

theorem beq_exclusive_shared :
    (LockMode.Exclusive == LockMode.Shared) = false := by decide

theorem beq_shared_shared :
    (LockMode.Shared == LockMode.Shared) = true := by decide

theorem beq_exclusive_exclusive :
    (LockMode.Exclusive == LockMode.Exclusive) = true := by decide

/-- A map congruence helper (pointwise equality on members). -/
theorem map_congr_hs
    {f g : TxId × LockMode → TxId × LockMode}
    (hs : List (TxId × LockMode)) (h : ∀ p ∈ hs, f p = g p) :
    hs.map f = hs.map g := by
  induction hs with
  | nil => rfl
  | cons p hs ih =>
    rw [List.map_cons, List.map_cons, h p (by simp),
      ih (fun q hq => h q (List.mem_cons_of_mem p hq))]

theorem map_updEntry_shared (hs : List (TxId × LockMode))
    (tx : TxId) : hs.map (updEntry tx .Shared) = hs := by
  induction hs with
  | nil => rfl
  | cons p hs ih => rw [List.map_cons, updEntry_shared, ih]

theorem map_updEntryX_eq (hs : List (TxId × LockMode)) (tx : TxId) :
    hs.map (updEntryX tx) = hs.map (updEntry tx .Exclusive) :=
  map_congr_hs hs (fun p _ => updEntryX_eq tx p)

/-- The per-key list effect of a successful acquire, exactly
`lockAcquire`'s body at the key: update self entries in place
if already a holder, else append. -/
def listAcquire (hs : List (TxId × LockMode)) (tx : TxId)
    (mode : LockMode) : List (TxId × LockMode) :=
  if hs.any (fun p => p.1 == tx) then hs.map (updEntry tx mode)
  else hs ++ [(tx, mode)]

/-- The pure per-key core of `tryAcquire`, branch for branch
(see the module header): conflict scan over OTHER holders;
else in-place update if already a holder; else append. The
boolean is the code's return value. -/
def acquireCore (hs : List (TxId × LockMode)) (tx : TxId)
    (mode : LockMode) : List (TxId × LockMode) × Bool :=
  if hs.any (conflictEntry tx mode) then
    (hs, false)
  else if hs.any (fun p => p.1 == tx) then
    (if mode == .Exclusive then hs.map (updEntryX tx) else hs, true)
  else
    (hs ++ [(tx, mode)], true)

/-- The point-update lift of `acquireCore` to a lock table:
only key `k`'s holder list is recomputed. -/
def acquireTable (locks : LockTable) (tx : TxId) (k : Key)
    (mode : LockMode) : LockTable × Bool :=
  ((fun k' => if k' == k then (acquireCore (holders locks k) tx mode).1
     else holders locks k'),
   (acquireCore (holders locks k) tx mode).2)

theorem acquireCore_denied {hs : List (TxId × LockMode)}
    {tx : TxId} {mode : LockMode}
    (h : hs.any (conflictEntry tx mode) = true) :
    acquireCore hs tx mode = (hs, false) := by
  simp [acquireCore, h]

theorem acquireCore_snd (hs : List (TxId × LockMode)) (tx : TxId)
    (mode : LockMode) :
    (acquireCore hs tx mode).2 = ! hs.any (conflictEntry tx mode) := by
  cases ha : hs.any (conflictEntry tx mode) <;>
    cases hb : hs.any (fun p => p.1 == tx) <;>
    simp [acquireCore, ha, hb]

/-- On success the core's effect is exactly the model's
per-key acquire (`listAcquire`): in-place upgrade, no
duplication, no downgrade. -/
theorem acquireCore_of_no_conflict {hs : List (TxId × LockMode)}
    {tx : TxId} {mode : LockMode}
    (h : hs.any (conflictEntry tx mode) = false) :
    acquireCore hs tx mode = (listAcquire hs tx mode, true) := by
  by_cases hself : hs.any (fun p => p.1 == tx) = true
  · rcases mode with _ | _
    · -- Shared request, already a holder: code stores nothing;
      -- the model's map is the identity here.
      simp [acquireCore, listAcquire, h, hself, beq_shared_exclusive,
        map_updEntry_shared]
    · simp [acquireCore, listAcquire, h, hself, map_updEntryX_eq]
  · have hself' : hs.any (fun p => p.1 == tx) = false := by
      cases e : hs.any (fun p => p.1 == tx) with
      | true => exact absurd e hself
      | false => rfl
    simp [acquireCore, listAcquire, h, hself']

theorem holders_acquireTable_self (locks : LockTable) (tx : TxId)
    (k : Key) (mode : LockMode) :
    holders (acquireTable locks tx k mode).1 k =
      (acquireCore (holders locks k) tx mode).1 := by
  show (if k == k then (acquireCore (holders locks k) tx mode).1
        else holders locks k) = _
  rw [if_pos (show (k == k) = true by simp)]

theorem holders_acquireTable_other {locks : LockTable} {tx : TxId}
    {k k' : Key} {mode : LockMode} (h : (k' == k) = false) :
    holders (acquireTable locks tx k mode).1 k' = holders locks k' := by
  show (if k' == k then (acquireCore (holders locks k) tx mode).1
        else holders locks k') = holders locks k'
  rw [if_neg (show ¬ ((k' == k) = true) by simp [h])]

/-- `lockAcquire` at the acquired key is `listAcquire`. -/
theorem lockAcquire_holders_self (locks : LockTable) (tx : TxId)
    (k : Key) (mode : LockMode) :
    holders (lockAcquire locks tx k mode) k =
      listAcquire (holders locks k) tx mode := by
  show (lockAcquire locks tx k mode) k =
    listAcquire (holders locks k) tx mode
  unfold lockAcquire
  rw [if_pos (show (k == k) = true by simp)]
  show (if (holders locks k).any (fun p => p.1 == tx) then
        (holders locks k).map (fun p => if p.1 == tx then
          (p.1, if mode == .Exclusive then .Exclusive else p.2) else p)
        else (holders locks k) ++ [(tx, mode)]) =
      listAcquire (holders locks k) tx mode
  unfold listAcquire
  by_cases hself : (holders locks k).any (fun p => p.1 == tx) = true
  · rw [if_pos hself, if_pos hself]
    exact map_congr_hs _ (fun p _ => rfl)
  · have hself' : (holders locks k).any (fun p => p.1 == tx) = false := by
      cases e : (holders locks k).any (fun p => p.1 == tx) with
      | true => exact absurd e hself
      | false => rfl
    rw [if_neg hself, if_neg hself]

theorem lockAcquire_holders_other {locks : LockTable} {tx : TxId}
    {k k' : Key} {mode : LockMode} (h : (k' == k) = false) :
    holders (lockAcquire locks tx k mode) k' = holders locks k' := by
  simp [lockAcquire, holders, h]

-- ------------------------------------------------------------------
-- NoWait semantics: the decision half and the effect half.
-- ------------------------------------------------------------------

/-- Decision half: a request is granted iff the model's
conflict check passes. The state machine has no third outcome
and no waiting. -/
theorem acquireTable_granted_iff (locks : LockTable) (tx : TxId)
    (k : Key) (mode : LockMode) :
    (acquireTable locks tx k mode).2 = true ↔
      canAcquire locks tx k mode = true := by
  have h2 : (acquireTable locks tx k mode).2 =
      (acquireCore (holders locks k) tx mode).2 := rfl
  rw [h2, acquireCore_snd, canAcquire_eq_all_compat,
    any_conflict_eq_not_all_compat]
  simp

/-- Effect half, success: a granted acquire is exactly the
model's `lockAcquire`, including the in-place S→X upgrade and
no-downgrade. -/
theorem acquireTable_eq_lockAcquire (locks : LockTable)
    (tx : TxId) (k : Key) (mode : LockMode)
    (h : (acquireTable locks tx k mode).2 = true) :
    (acquireTable locks tx k mode).1 = lockAcquire locks tx k mode := by
  have hcan : canAcquire locks tx k mode = true :=
    (acquireTable_granted_iff locks tx k mode).mp h
  have hnc : (holders locks k).any (conflictEntry tx mode) = false := by
    have e := any_conflict_eq_not_all_compat (holders locks k) tx mode
    rw [canAcquire_eq_all_compat] at hcan
    simp [e, hcan]
  funext k'
  show holders (acquireTable locks tx k mode).1 k' =
    holders (lockAcquire locks tx k mode) k'
  by_cases hk : (k' == k) = true
  · have hkk : k' = k := by simpa using hk
    subst hkk
    rw [holders_acquireTable_self, lockAcquire_holders_self,
      acquireCore_of_no_conflict hnc]
  · have hkf : (k' == k) = false := by
      cases e : (k' == k) with
      | true => exact absurd e hk
      | false => rfl
    rw [holders_acquireTable_other hkf, lockAcquire_holders_other hkf]

/-- Effect half, denial: a denied request changes nothing. -/
theorem acquireTable_denied (locks : LockTable) (tx : TxId)
    (k : Key) (mode : LockMode)
    (h : (acquireTable locks tx k mode).2 = false) :
    (acquireTable locks tx k mode).1 = locks := by
  have h2 : (acquireTable locks tx k mode).2 =
      (acquireCore (holders locks k) tx mode).2 := rfl
  rw [h2, acquireCore_snd] at h
  have hc : (holders locks k).any (conflictEntry tx mode) = true := by
    cases e : (holders locks k).any (conflictEntry tx mode) with
    | true => rfl
    | false => simp [e] at h
  funext k'
  show holders (acquireTable locks tx k mode).1 k' = holders locks k'
  by_cases hk : (k' == k) = true
  · have hkk : k' = k := by simpa using hk
    subst hkk
    rw [holders_acquireTable_self, acquireCore_denied hc]
  · have hkf : (k' == k) = false := by
      cases e : (k' == k) with
      | true => exact absurd e hk
      | false => rfl
    rw [holders_acquireTable_other hkf]

/-- An acquire touches only its own key's holder list. -/
theorem acquireTable_point_update (locks : LockTable) (tx : TxId)
    (k : Key) (mode : LockMode) {k' : Key} (h : k' ≠ k) :
    holders (acquireTable locks tx k mode).1 k' = holders locks k' := by
  have hf : (k' == k) = false := by simp [h]
  exact holders_acquireTable_other hf

/-- The stripe bound: `stripeIndex` is the FNV-1a fold followed
by `% 64`, and the bound is all that matters — every key's
operations route through one of the `lockStripes = 64`
stripes. -/
theorem stripeIndex_lt (k : Key) :
    JomoDB.LockManager.stripeIndex k < 64 := by
  have hbound : ∀ r : UInt64, (r % 64).toNat < 64 := by
    intro r
    have h : (r % 64).toNat = r.toNat % 64 := by
      simp only [UInt64.toNat_mod, UInt64.toNat_ofNat]
    rw [h]
    exact Nat.mod_lt _ (by decide)
  unfold JomoDB.LockManager.stripeIndex
  simp only [Id.run_bind, Id.run_pure]
  exact hbound _

-- ------------------------------------------------------------------
-- Conflict exclusion: no two distinct holders of one key ever
-- hold conflicting modes, in any reachable state.
-- ------------------------------------------------------------------

/-- The conflict-freedom invariant: on every key, any two
entries of DISTINCT transactions are both Shared. -/
def ConflictFree (locks : LockTable) : Prop :=
  ∀ k, ∀ p ∈ holders locks k, ∀ q ∈ holders locks k,
    p.1 ≠ q.1 → p.2 = LockMode.Shared ∧ q.2 = LockMode.Shared

theorem conflictFree_empty : ConflictFree (fun _ => []) := by
  intro k p hp
  simp [holders] at hp

theorem conflictFree_lockReleaseAll {locks : LockTable}
    {tx : TxId} (h : ConflictFree locks) :
    ConflictFree (lockReleaseAll locks tx) := by
  intro k p hp q hq hne
  simp [lockReleaseAll, holders, List.mem_filter] at hp hq
  exact h k p hp.1 q hq.1 hne

theorem conflictFree_lockAcquire {locks : LockTable} {tx : TxId}
    {k : Key} {mode : LockMode}
    (hcan : canAcquire locks tx k mode = true)
    (h : ConflictFree locks) :
    ConflictFree (lockAcquire locks tx k mode) := by
  intro k' p hp q hq hne
  by_cases hk : (k' == k) = true
  · have hkk : k' = k := by simpa using hk
    have hps : holders (lockAcquire locks tx k mode) k' =
        listAcquire (holders locks k) tx mode := by
      rw [hkk]
      exact lockAcquire_holders_self locks tx k mode
    rw [hps] at hp hq
    unfold listAcquire at hp hq
    by_cases hself : (holders locks k).any (fun p => p.1 == tx) = true
    · rw [if_pos hself] at hp hq
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      rw [updEntry_fst, updEntry_fst] at hne
      by_cases hp₀t : p₀.1 = tx
      · by_cases hq₀t : q₀.1 = tx
        · exact absurd (hp₀t.trans hq₀t.symm) hne
        · -- p₀ is self, q₀ is another holder: compatibility of
          -- q₀ forces the request Shared, and the old invariant
          -- gives p₀'s held mode Shared.
          have hcomp := compat_other (compat_of_canAcquire hcan hq₀) hq₀t
          obtain ⟨hmode, hqmode⟩ := hcomp
          have hpmod : p₀.2 = .Shared :=
            (h k p₀ hp₀ q₀ hq₀ (fun he => hq₀t (he.symm.trans hp₀t))).1
          constructor
          · -- (updEntry tx mode p₀).2 with mode = Shared is p₀.2
            have : updEntry tx mode p₀ = p₀ := by
              rw [hmode]; exact updEntry_shared tx p₀
            rw [this]; exact hpmod
          · have : updEntry tx mode q₀ = q₀ := updEntry_other hq₀t
            rw [this]; exact hqmode
      · by_cases hq₀t : q₀.1 = tx
        · have hcomp := compat_other (compat_of_canAcquire hcan hp₀) hp₀t
          obtain ⟨hmode, hpmode⟩ := hcomp
          have hqmod : q₀.2 = .Shared :=
            (h k p₀ hp₀ q₀ hq₀ hne).2
          constructor
          · have : updEntry tx mode p₀ = p₀ := updEntry_other hp₀t
            rw [this]; exact hpmode
          · have : updEntry tx mode q₀ = q₀ := by
              rw [hmode]; exact updEntry_shared tx q₀
            rw [this]; exact hqmod
        · rw [updEntry_other hp₀t, updEntry_other hq₀t]
          exact h k p₀ hp₀ q₀ hq₀ hne
    · rw [if_neg hself] at hp hq
      rw [List.mem_append] at hp hq
      rcases hp with hp | hp
      · rcases hq with hq | hq
        · exact h k p hp q hq hne
        · -- q is the new entry (tx, mode); p is an old holder.
          have hq' : q = (tx, mode) := by
            simpa using hq
          have hpt : p.1 ≠ tx := by
            rw [hq'] at hne
            exact fun he => hne (by simp [he])
          have hcomp := compat_other (compat_of_canAcquire hcan hp) hpt
          obtain ⟨hmode, hpmode⟩ := hcomp
          exact ⟨hpmode, by rw [hq', hmode]⟩
      · rcases hq with hq | hq
        · have hp' : p = (tx, mode) := by
            simpa using hp
          have hqt : q.1 ≠ tx := by
            rw [hp'] at hne
            exact fun he => hne (by simp [he])
          have hcomp := compat_other (compat_of_canAcquire hcan hq) hqt
          obtain ⟨hmode, hqmode⟩ := hcomp
          exact ⟨by rw [hp', hmode], hqmode⟩
        · have hp' : p = (tx, mode) := by simpa using hp
          have hq' : q = (tx, mode) := by simpa using hq
          rw [hp', hq'] at hne
          exact absurd rfl hne
  · have hkf : (k' == k) = false := by
      cases e : (k' == k) with
      | true => exact absurd e hk
      | false => rfl
    rw [lockAcquire_holders_other hkf] at hp hq
    exact h k' p hp q hq hne

/-- One step of the lock state machine: a granted acquire (the
model's `lockAcquire`, gated on `canAcquire`), or a release-all
by one transaction. -/
inductive LockStep : LockTable → LockTable → Prop where
  | acquire {locks : LockTable} {tx : TxId} {k : Key}
      {mode : LockMode} (h : canAcquire locks tx k mode = true) :
      LockStep locks (lockAcquire locks tx k mode)
  | releaseAll {locks : LockTable} {tx : TxId} :
      LockStep locks (lockReleaseAll locks tx)

/-- Reachability in the lock state machine. -/
inductive LockReach : LockTable → LockTable → Prop where
  | refl {locks : LockTable} : LockReach locks locks
  | tail {a b c : LockTable} (h : LockReach a b) (hs : LockStep b c) :
      LockReach a c

/-- Headline: two holders of conflicting modes on one key are
impossible in any state reachable from the empty table. -/
theorem reachable_conflictFree {locks : LockTable}
    (h : LockReach (fun _ => []) locks) : ConflictFree locks := by
  induction h with
  | refl => exact conflictFree_empty
  | tail _ hstep ih =>
    cases hstep with
    | acquire hc => exact conflictFree_lockAcquire hc ih
    | releaseAll => exact conflictFree_lockReleaseAll ih

-- ------------------------------------------------------------------
-- Hold-to-end: a transaction's holdings are removed only by its
-- own release-all.
-- ------------------------------------------------------------------

/-- Another transaction's release-all does not touch `tx`'s
entries, on any key, in either direction. -/
theorem lockReleaseAll_other {locks : LockTable} {tx tx' : TxId}
    {k : Key} {m : LockMode} (h : tx' ≠ tx) :
    (tx, m) ∈ holders (lockReleaseAll locks tx') k ↔
      (tx, m) ∈ holders locks k := by
  have h2 : tx ≠ tx' := fun he => h he.symm
  simp [lockReleaseAll, holders, List.mem_filter, h2]

/-- A transaction's own release-all removes all of its entries,
on every key (see the header for the `lockKeys` call-site
correspondence). -/
theorem lockReleaseAll_self {locks : LockTable} {tx : TxId}
    {k : Key} {m : LockMode} :
    (tx, m) ∉ holders (lockReleaseAll locks tx) k := by
  simp [lockReleaseAll, holders, List.mem_filter]

/-- Membership in the holder-id projection, as an existential. -/
theorem mem_fst_iff {l : List (TxId × LockMode)} {tx : TxId} :
    tx ∈ l.map Prod.fst ↔ ∃ m, (tx, m) ∈ l := by
  constructor
  · intro h
    obtain ⟨x, hx, hxf⟩ := List.mem_map.mp h
    refine ⟨x.2, ?_⟩
    have hx2 : (x.1, x.2) ∈ l := hx
    rwa [hxf] at hx2
  · rintro ⟨m, hm⟩
    exact List.mem_map.mpr ⟨(tx, m), hm, rfl⟩

/-- A granted acquire never removes a holder id from a key's
list: at other keys the list is unchanged; at the acquired key
entries are updated in place (same id) or appended to. -/
theorem mem_holders_lockAcquire_fst {locks : LockTable}
    {tx tx' : TxId} {k k' : Key} {mode : LockMode} {m : LockMode}
    (h : (tx, m) ∈ holders locks k) :
    tx ∈ (holders (lockAcquire locks tx' k' mode) k).map Prod.fst := by
  by_cases hk : (k == k') = true
  · have hkk : k = k' := by simpa using hk
    subst hkk
    rw [lockAcquire_holders_self]
    unfold listAcquire
    by_cases hself : (holders locks k).any (fun p => p.1 == tx') = true
    · rw [if_pos hself]
      exact List.mem_map.mpr
        ⟨updEntry tx' mode (tx, m),
          List.mem_map.mpr ⟨(tx, m), h, rfl⟩, updEntry_fst tx' mode (tx, m)⟩
    · rw [if_neg hself]
      exact List.mem_map.mpr ⟨(tx, m), List.mem_append_left _ h, rfl⟩
  · have hkf : (k == k') = false := by
      cases e : (k == k') with
      | true => exact absurd e hk
      | false => rfl
    rw [lockAcquire_holders_other hkf]
    exact List.mem_map.mpr ⟨(tx, m), h, rfl⟩

/-- Reachability with NO release-all step by `tx`: acquires by
anyone, and release-alls by other transactions only. -/
inductive LockReachNoRelease (tx : TxId) :
    LockTable → LockTable → Prop where
  | refl {locks : LockTable} : LockReachNoRelease tx locks locks
  | acquire {a b : LockTable} {tx' : TxId} {k : Key}
      {mode : LockMode} (h : LockReachNoRelease tx a b)
      (hc : canAcquire b tx' k mode = true) :
      LockReachNoRelease tx a (lockAcquire b tx' k mode)
  | releaseOther {a b : LockTable} {tx' : TxId}
      (h : LockReachNoRelease tx a b) (hne : tx' ≠ tx) :
      LockReachNoRelease tx a (lockReleaseAll b tx')

/-- Hold-to-end: along any trace with no release-all by `tx`,
a key `tx` holds stays held by `tx`. Only `tx`'s own
release-all (excluded here) can remove its holdings; other
transactions' steps and its own acquires cannot. -/
theorem holder_persists {tx : TxId} {locks locks' : LockTable}
    {k : Key} (h : LockReachNoRelease tx locks locks') :
    tx ∈ (holders locks k).map Prod.fst →
      tx ∈ (holders locks' k).map Prod.fst := by
  induction h with
  | refl => exact id
  | acquire _ _ ih =>
    intro hm
    obtain ⟨m, hm'⟩ := mem_fst_iff.mp (ih hm)
    exact mem_holders_lockAcquire_fst hm'
  | releaseOther _ hne ih =>
    intro hm
    obtain ⟨m, hm'⟩ := mem_fst_iff.mp (ih hm)
    exact mem_fst_iff.mpr ⟨m, (lockReleaseAll_other hne).mpr hm'⟩

end JomoDB.Proofs

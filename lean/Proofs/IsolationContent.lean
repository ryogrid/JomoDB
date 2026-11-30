/-
Stage 6 — Theorem A, content-coherence invariant package
(TODO-PROOF.md, Stage 6): the speculative fold of
`Proofs/Model.lean` (`SpecState`, `specStep`, `specEval`)
against the model's operational content.

WHAT THIS MODULE PROVES.

  * `effContent`: the effective content of a speculative
    state — the committed content with every pending
    after-image applied in order.
  * `contentLookup_effContent`: the per-key characterisation
    of that fold — the value at `k` is the LAST pending
    image on `k`, if any, else the committed lookup.
  * The lock-side invariant package over executions, carried
    by the step invariant `InvR` below (conflict-freedom of
    the lock table; every pending writer holds its key
    Exclusive; every pending writer is an active
    transaction):
      - `pending_single_writer`: two pending entries on one
        key belong to the same transaction;
      - `pending_holds_exclusive`: a pending writer holds
        its key Exclusive in the final state;
      - `conflictFree_of_execution`: every reachable lock
        table is conflict-free.

WHAT IS *NOT* PROVED HERE, AND WHY (falsification report).

  * The content-coherence statement
      contentLookup s.content k =
        contentLookup (effContent (specEval init tr)) k
    over ARBITRARY executions is FALSE as stated in this
    model, by the same UInt64 wrap phenomenon that Round 3
    found for the WAL tx-id seed (and that Theorem B's
    adopted form excludes by the explicit bound
    `tr.length + 1 < 2^64`).  `Step.begin` issues
    `s.nextTxId` with no side condition, so after `2^64 - 1`
    further begins the counter wraps and an id is REUSED
    while its first incarnation is still active: the fresh
    `setTx … {}` resets that transaction's write set, but
    the speculative `pending` list and the lock table still
    carry the first incarnation's write.  Concretely, over
    initial content `[(k, v₀)]`:
      begin 1; put 1 k a;  (begin …) × (2^64 - 1)  [counter
      wraps];  begin 1;  put 1 k b;  rollback 1.
    The second `put` is granted (the holder of `k` is
    transaction 1 itself), its before-image is `a`, and the
    rollback undoes only the SECOND incarnation's write
    set, leaving `contentLookup content k = a`; but the
    speculative fold discards BOTH pending writes of
    transaction 1 at the rollback, so
    `contentLookup (effContent …) k = v₀ ≠ a`.
    The invariant that breaks is exactly the
    pending ↔ write-set correspondence, and it breaks at
    the reuse `begin` step itself (pending still lists the
    old write; the new write set is empty).  The statement
    becomes provable under a no-wrap hypothesis of the
    Theorem B form; that strengthened version is a decision
    point for Ryo and is NOT silently substituted here.
    The three lock-side exports above are unaffected by
    the wrap: release of locks and removal of pending
    entries happen at exactly the same (ending) labels for
    a reused id as for a fresh one, and a re-`begin` touches
    neither the lock table nor `pending`.
-/
import Proofs.Model
import Proofs.LockManager
import Proofs.TxReadWrite
import Proofs.RecoveryFacts
import Proofs.WalEvolution

namespace JomoDB.Proofs

open JomoDB
open JomoDB.Proofs.Model
open JomoDB.Proofs.RecoveryFacts

-- ------------------------------------------------------------------
-- 1. The effective content of a speculative state.
-- ------------------------------------------------------------------

/-- The effective content of a speculative state: the
committed content with every pending after-image applied
in order (`some v` writes, `none` erases). -/
def effContent (ss : SpecState) : Content :=
  ss.pending.foldl (fun c e => contentApplyImage c e.2.1 e.2.2) ss.committed

/-- The fold characterisation, for an arbitrary entry list:
the lookup at `k` after folding the images over `c` is the
last entry on `k`'s image, or the lookup in `c` if there is
no entry on `k`.  Proof by snoc induction (the fold and the
`getLast?` both look at the last entry). -/
theorem lookup_foldl_apply_last :
    ∀ (l : List (TxId × Key × Option Value)) (c : Content) (k : Key),
      contentLookup
          (l.foldl (fun c e => contentApplyImage c e.2.1 e.2.2) c) k =
        match (l.filter (fun e => e.2.1 == k)).getLast? with
        | some e => e.2.2
        | none => contentLookup c k := by
  intro l
  induction l using JomoDB.Proofs.WalEvolution.snoc_induction with
  | h0 => intro c k; rfl
  | hs l e ih =>
    intro c k
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [List.filter_append]
    by_cases hek : (e.2.1 == k) = true
    · have he : e.2.1 = k := beq_iff_eq.mp hek
      have hfilt : [e].filter (fun e => e.2.1 == k) = [e] := by
        simp [List.filter_cons, hek]
      rw [hfilt]
      have hlast : ((l.filter (fun e => e.2.1 == k)) ++ [e]).getLast?
          = some e := by simp
      rw [hlast, ← he]
      exact lookup_applyImage_self _ _ _
    · have hne : e.2.1 ≠ k := by
        intro hcon
        rw [beq_iff_eq.mpr hcon] at hek
        simp at hek
      have hfilt : [e].filter (fun e => e.2.1 == k) = [] := by
        simp [List.filter_cons, hek]
      rw [hfilt, List.append_nil,
        lookup_applyImage_of_ne _ _ _ _ (Ne.symm hne)]
      exact ih c k

/-- Export 2: the lookup characterisation of `effContent` —
the last pending image on `k`, else the committed lookup. -/
theorem contentLookup_effContent (ss : SpecState) (k : Key) :
    contentLookup (effContent ss) k =
      match (ss.pending.filter (fun e => e.2.1 == k)).getLast? with
      | some e => e.2.2
      | none => contentLookup ss.committed k :=
  lookup_foldl_apply_last ss.pending ss.committed k

-- ------------------------------------------------------------------
-- 2. Small facts about the speculative step and the state
--    functions, used by the invariant induction.
-- ------------------------------------------------------------------

theorem specStep_begin (ss : SpecState) (tx : TxId) :
    specStep ss (.begin tx) = ss := rfl

theorem specStep_get (ss : SpecState) (tx : TxId) (k : Key)
    (r : Option Value) :
    specStep ss (.get tx k r) = ss := rfl

theorem specStep_scan (ss : SpecState) (tx : TxId) (a b : Key)
    (r : List (Key × Value)) :
    specStep ss (.scan tx a b r) = ss := rfl

theorem specStep_deleteNotFound (ss : SpecState) (tx : TxId)
    (k : Key) :
    specStep ss (.deleteNotFound tx k) = ss := rfl

theorem specStep_flushDb (ss : SpecState) :
    specStep ss .flushDb = ss := rfl

theorem specStep_flushWal (ss : SpecState) :
    specStep ss .flushWal = ss := rfl

theorem specStep_checkpoint (ss : SpecState) :
    specStep ss .checkpoint = ss := rfl

theorem specStep_put (ss : SpecState) (tx : TxId) (k : Key)
    (v : Value) :
    specStep ss (.put tx k v) =
      { ss with pending := ss.pending ++ [(tx, k, some v)] } := rfl

theorem specStep_delete (ss : SpecState) (tx : TxId) (k : Key) :
    specStep ss (.delete tx k) =
      { ss with pending := ss.pending ++ [(tx, k, none)] } := rfl

theorem specStep_abort (ss : SpecState) (tx : TxId) :
    specStep ss (.rollback tx) =
      { ss with pending := ss.pending.filter (fun e => !(e.1 == tx)) } ∧
    specStep ss (.denied tx) =
      { ss with pending := ss.pending.filter (fun e => !(e.1 == tx)) } ∧
    specStep ss (.forceAbort tx) =
      { ss with pending := ss.pending.filter (fun e => !(e.1 == tx)) } :=
  ⟨rfl, rfl, rfl⟩

theorem specStep_commit_pending (ss : SpecState) (tx : TxId) :
    (specStep ss (.commit tx)).pending =
      ss.pending.filter (fun e => !(e.1 == tx)) := rfl

/-- `setTx` at another id leaves the transaction map alone. -/
theorem setTx_txs_ne {s : State} {tx w : TxId} {info : TxInfo}
    (h : w ≠ tx) : (setTx s tx info).txs w = s.txs w := by
  have hf : (w == tx) = false := beq_false_of_ne h
  show (if w == tx then some info else s.txs w) = s.txs w
  rw [hf]
  exact if_neg (by simp)

/-- The transaction map of `abortState`, away from the
aborting transaction: unchanged (the optional Abort append
touches only the WAL). -/
theorem abortState_txs_ne {s : State} {tx w : TxId} {info : TxInfo}
    (h : w ≠ tx) : (abortState s tx info).txs w = s.txs w := by
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [abortState, appendFor, setTx, he, h]

/-- The transaction map of `commitState`, away from the
committing transaction: unchanged. -/
theorem commitState_txs_ne {s : State} {tx w : TxId} {info : TxInfo}
    (h : w ≠ tx) : (commitState s tx info).txs w = s.txs w := by
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [commitState, appendFor, setTx, he, h]

/-- A fold of `noteLock` (the `scanOk` info update) preserves
the phase. -/
theorem foldl_noteLock_phase (es : List (Key × Value)) (info : TxInfo) :
    (es.foldl (fun inf e => noteLock inf e.1) info).phase = info.phase := by
  induction es generalizing info with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih]
    exact noteLock_phase info e.1

/-- A holding at mode Exclusive survives a granted acquire,
still at Exclusive (the only mode change `lockAcquire`
makes is Shared → Exclusive). -/
theorem lockAcquire_holder_x {locks : LockTable} {a tx : TxId}
    {k k' : Key} {mode : LockMode}
    (h : (tx, .Exclusive) ∈ holders locks k) :
    (tx, .Exclusive) ∈ holders (lockAcquire locks a k' mode) k := by
  obtain ⟨m', hm', hmode⟩ := lockAcquire_holder h
  rcases hmode with h1 | ⟨h1, -⟩
  · rwa [h1] at hm'
  · simp at h1

/-- After a granted Delete on a present key, the writer
holds the key Exclusive (as `putOk_holds_x`, for delete). -/
theorem deleteOk_holds_x {s s' : State} {tx : TxId} {k : Key}
    (h : Step s (.delete tx k) s') :
    (tx, .Exclusive) ∈ holders s'.locks k := by
  cases h with
  | deleteOk _ _ _ _ => exact lockAcquire_self_exclusive s.locks tx k

-- ------------------------------------------------------------------
-- 3. Conflict-freedom through a scan's lock fold.
--
-- The `scanOk` step folds Shared acquires by the scanner over
-- the returned entries.  The step hypothesis gives
-- `canAcquire` against the PRE-state for every returned key;
-- the fold needs it against each intermediate state.  A
-- Shared acquire by `tx` never makes a later Shared request
-- by `tx` fail: the only entries it changes are `tx`'s own,
-- which are always compatible with `tx`.
-- ------------------------------------------------------------------

/-- One own Shared acquire preserves `tx`'s Shared
`canAcquire` on every key. -/
theorem canAcquire_shared_step {locks : LockTable} {tx : TxId}
    {k k' : Key} (h : canAcquire locks tx k .Shared = true) :
    canAcquire (lockAcquire locks tx k' .Shared) tx k .Shared = true := by
  by_cases hk : (k == k') = true
  · have hkk : k = k' := beq_iff_eq.mp hk
    subst hkk
    rw [canAcquire_eq_all_compat, lockAcquire_holders_self]
    unfold listAcquire
    by_cases hself : (holders locks k).any (fun p => p.1 == tx) = true
    · rw [if_pos hself, map_updEntry_shared]
      rwa [canAcquire_eq_all_compat] at h
    · rw [if_neg hself, List.all_append]
      rw [canAcquire_eq_all_compat] at h
      simp [h, compatEntry]
  · have hkf : (k == k') = false := by
      cases e : (k == k') with
      | true => exact absurd e hk
      | false => rfl
    rw [canAcquire_eq_all_compat, lockAcquire_holders_other hkf,
      ← canAcquire_eq_all_compat]
    exact h

/-- Conflict-freedom through the scan fold: every entry's
Shared request is grantable at its fold step (by
`canAcquire_shared_step` from the pre-state grant), so each
fold step is a `conflictFree_lockAcquire`. -/
theorem conflictFree_foldl_scanAcquire {tx : TxId}
    (es : List (Key × Value)) :
    ∀ {locks : LockTable},
      (∀ e ∈ es, canAcquire locks tx e.1 .Shared = true) →
      ConflictFree locks →
      ConflictFree
        (es.foldl (fun ls e => lockAcquire ls tx e.1 .Shared) locks) := by
  induction es with
  | nil => intro locks _ h; exact h
  | cons e es ih =>
    intro locks hcan hcf
    simp only [List.foldl_cons]
    apply ih
    · intro e' he'
      exact canAcquire_shared_step
        (hcan e' (List.mem_cons_of_mem e he'))
    · exact conflictFree_lockAcquire (hcan e List.mem_cons_self) hcf

/-- Holdings at Exclusive survive the scan fold. -/
theorem foldl_scanAcquire_holder_x {tx a : TxId} {k : Key}
    (es : List (Key × Value)) :
    ∀ {locks : LockTable},
      (a, .Exclusive) ∈ holders locks k →
      (a, .Exclusive) ∈ holders
        (es.foldl (fun ls e => lockAcquire ls tx e.1 .Shared) locks) k := by
  induction es with
  | nil => intro locks h; exact h
  | cons e es ih =>
    intro locks h
    simp only [List.foldl_cons]
    exact ih (lockAcquire_holder_x h)

-- ------------------------------------------------------------------
-- 4. The lock-side invariant package.
--
-- `InvR s ss` relates a model state to a speculative state:
-- the lock table is conflict-free, every pending writer
-- holds its key Exclusive, and every pending writer is an
-- active transaction.  Unlike the pending ↔ write-set
-- correspondence (see the header's falsification note),
-- these three components are preserved by every step —
-- including a wrapping `begin`, which touches neither the
-- lock table nor `pending`, and whose transaction is active
-- in the post-state whether or not its id was reused.
-- ------------------------------------------------------------------

/-- The lock-side invariant over (state, speculative state)
pairs. -/
def InvR (s : State) (ss : SpecState) : Prop :=
  ConflictFree s.locks ∧
  (∀ e ∈ ss.pending, (e.1, .Exclusive) ∈ holders s.locks e.2.1) ∧
  (∀ e ∈ ss.pending, ∃ info, s.txs e.1 = some info ∧
    info.phase = .Active)

/-- Membership in the abort-filtered pending list gives
inequality with the filtered transaction. -/
theorem ne_of_mem_filter_not {l : List (TxId × Key × Option Value)}
    {e : TxId × Key × Option Value} {tx : TxId}
    (he : e ∈ l.filter (fun e => !(e.1 == tx))) : e.1 ≠ tx := by
  obtain ⟨-, h2⟩ := List.mem_filter.mp he
  intro hcon
  rw [hcon] at h2
  simp at h2

/-- Conflict-freedom of an abort state, from the pre-state. -/
theorem conflictFree_abortState {s : State} {tx : TxId}
    {info : TxInfo} (h : ConflictFree s.locks) :
    ConflictFree (abortState s tx info).locks := by
  have hfun : (abortState s tx info).locks = lockReleaseAll s.locks tx :=
    funext fun k => abortState_locks s tx info k
  rw [hfun]
  exact conflictFree_lockReleaseAll h

/-- Conflict-freedom of a commit state, from the pre-state. -/
theorem conflictFree_commitState {s : State} {tx : TxId}
    {info : TxInfo} (h : ConflictFree s.locks) :
    ConflictFree (commitState s tx info).locks := by
  have hfun : (commitState s tx info).locks = lockReleaseAll s.locks tx :=
    funext fun k => commitState_locks s tx info k
  rw [hfun]
  exact conflictFree_lockReleaseAll h

/-- Activeness is preserved by a `setTx` post-state whose
base has the pre-state's transaction map and whose new info
is Active: the actor stays Active (with the new info), and
every other transaction keeps its info. -/
theorem active_of_setTx {s t : State} (ht : t.txs = s.txs)
    {actor : TxId} {newinfo : TxInfo}
    (hnew : newinfo.phase = .Active) :
    ∀ {w : TxId} {info : TxInfo}, s.txs w = some info →
      info.phase = .Active →
      ∃ info', (setTx t actor newinfo).txs w = some info' ∧
        info'.phase = .Active := by
  intro w info htx hph
  by_cases hw : w = actor
  · subst hw
    exact ⟨newinfo, by simp [setTx], hnew⟩
  · exact ⟨info, by rw [setTx_txs_ne hw, ht]; exact htx, hph⟩

/-- `setTx` at its own id. -/
theorem setTx_txs_self (s : State) (tx : TxId) (info : TxInfo) :
    (setTx s tx info).txs tx = some info := by
  simp [setTx]

/-- The phase of a write step's post info (the `putOk` /
`deleteOk` shape): the structure update touches the write
set and the chain head only, so the phase is `noteLock`'s,
which is the pre-state info's. -/
theorem writePostInfo_phase (s : State) {info : TxInfo} {k : Key}
    (h : info.phase = .Active) :
    (({ noteLock info k with
        writeSet := info.writeSet ++
          [{ key := k, before := contentLookup s.content k }]
        lastLsn := (walByteLength s.wal).toUInt64 } : TxInfo)).phase =
      .Active := by
  show (noteLock info k).phase = .Active
  rw [noteLock_phase]
  exact h

/-- Inversion for `Step.getOk`: the post-state is exactly
the Shared `lockAcquire` plus `noteLock`. -/
theorem getOk_post {s s' : State} {tx : TxId} {k : Key}
    {res : Option Value} (h : Step s (.get tx k res) s') :
    ∃ info, s.txs tx = some info ∧ info.phase = .Active ∧
      canAcquire s.locks tx k .Shared = true ∧
      s' = setTx { s with locks := lockAcquire s.locks tx k .Shared }
        tx (noteLock info k) := by
  cases h with
  | getOk hTx hPhase hLock => exact ⟨_, hTx, hPhase, hLock, rfl⟩

/-- Inversion for `Step.scanOk`: the post-state is exactly
the fold of Shared acquires plus the fold of `noteLock`. -/
theorem scanOk_post {s s' : State} {tx : TxId} {a b : Key}
    {res : List (Key × Value)} (h : Step s (.scan tx a b res) s') :
    res = scanEntries s.content a b ∧
    ∃ info, s.txs tx = some info ∧ info.phase = .Active ∧
      (∀ e ∈ scanEntries s.content a b,
        canAcquire s.locks tx e.1 .Shared = true) ∧
      s' = setTx
        { s with locks := (scanEntries s.content a b).foldl (fun ls e => lockAcquire ls tx e.1 .Shared) s.locks }
        tx ((scanEntries s.content a b).foldl (fun inf e => noteLock inf e.1) info) := by
  cases h with
  | scanOk hTx hPhase hLock => exact ⟨rfl, _, hTx, hPhase, hLock, rfl⟩

/-- `InvR` depends on the speculative state only through
its pending list. -/
theorem invR_pending_congr {s : State} {ss ss' : SpecState}
    (h : ss.pending = ss'.pending) (hInv : InvR s ss) : InvR s ss' := by
  cases ss with
  | mk c₁ p₁ =>
    cases ss' with
    | mk c₂ p₂ =>
      simp only [] at h
      subst h
      exact hInv

/-- The abort family (`rollback` / `denied` / `forceAbort`)
preserves `InvR`, landing in the speculative state with the
aborting transaction's pending entries dropped: locks are
released for exactly that transaction, and the surviving
pending writers are exactly the other transactions'. -/
theorem invR_of_abort {s : State} {tx : TxId} {info : TxInfo}
    {ss : SpecState} (hInv : InvR s ss) :
    InvR (abortState s tx info)
      { ss with pending := ss.pending.filter (fun e => !(e.1 == tx)) } := by
  obtain ⟨hcf, hholds, hact⟩ := hInv
  refine ⟨conflictFree_abortState hcf, ?_, ?_⟩
  · intro e he
    have hne : e.1 ≠ tx := ne_of_mem_filter_not he
    have hmem : e ∈ ss.pending := (List.mem_filter.mp he).1
    rw [abortState_locks]
    exact (lockReleaseAll_other (Ne.symm hne)).mpr (hholds e hmem)
  · intro e he
    have hne : e.1 ≠ tx := ne_of_mem_filter_not he
    have hmem : e ∈ ss.pending := (List.mem_filter.mp he).1
    obtain ⟨winfo, htx, hph⟩ := hact e hmem
    exact ⟨winfo, by rwa [abortState_txs_ne hne], hph⟩

/-- Commit preserves `InvR`, landing in the speculative
state with the committing transaction's pending entries
dropped (the committed component of the speculative state
is invisible to `InvR`). -/
theorem invR_of_commit {s : State} {tx : TxId} {info : TxInfo}
    {ss : SpecState} (hInv : InvR s ss) :
    InvR (commitState s tx info)
      { ss with pending := ss.pending.filter (fun e => !(e.1 == tx)) } := by
  obtain ⟨hcf, hholds, hact⟩ := hInv
  refine ⟨conflictFree_commitState hcf, ?_, ?_⟩
  · intro e he
    have hne : e.1 ≠ tx := ne_of_mem_filter_not he
    have hmem : e ∈ ss.pending := (List.mem_filter.mp he).1
    rw [commitState_locks]
    exact (lockReleaseAll_other (Ne.symm hne)).mpr (hholds e hmem)
  · intro e he
    have hne : e.1 ≠ tx := ne_of_mem_filter_not he
    have hmem : e ∈ ss.pending := (List.mem_filter.mp he).1
    obtain ⟨winfo, htx, hph⟩ := hact e hmem
    exact ⟨winfo, by rwa [commitState_txs_ne hne], hph⟩

/-- One step preserves `InvR`.  Granted acquires preserve
conflict-freedom (Stage 3) and holdings (Stage 4); ending
steps are `invR_of_abort` / `invR_of_commit`; the remaining
steps move neither locks nor pending. -/
theorem invR_step {s s' : State} {l : Label} (hStep : Step s l s')
    {ss : SpecState} (hInv : InvR s ss) : InvR s' (specStep ss l) := by
  obtain ⟨hcf, hholds, hact⟩ := hInv
  cases l with
  | begin tx =>
    cases hStep
    rw [specStep_begin]
    refine ⟨hcf, hholds, ?_⟩
    intro e he
    obtain ⟨winfo, htx, hph⟩ := hact e he
    exact active_of_setTx rfl (show ({} : TxInfo).phase = .Active from rfl)
      htx hph
  | get tx k res =>
    obtain ⟨info, hTx, hPhase, hLock, rfl⟩ := getOk_post hStep
    rw [specStep_get]
    refine ⟨conflictFree_lockAcquire hLock hcf, ?_, ?_⟩
    · intro e he
      exact lockAcquire_holder_x (hholds e he)
    · intro e he
      obtain ⟨winfo, htx, hph⟩ := hact e he
      exact active_of_setTx rfl
        (by rw [noteLock_phase]; exact hPhase) htx hph
  | put tx k v =>
    obtain ⟨info, hTx, hPhase, hLock, rfl⟩ := putOk_post hStep
    rw [specStep_put]
    refine ⟨conflictFree_lockAcquire hLock hcf, ?_, ?_⟩
    · intro e he
      rw [List.mem_append] at he
      rcases he with he | he
      · exact lockAcquire_holder_x (hholds e he)
      · have heq : e = (tx, k, some v) := List.mem_singleton.mp he
        rw [heq]
        exact lockAcquire_self_exclusive _ _ _
    · intro e he
      rw [List.mem_append] at he
      rcases he with he | he
      · obtain ⟨winfo, htx, hph⟩ := hact e he
        exact active_of_setTx rfl (writePostInfo_phase s hPhase) htx hph
      · have heq : e = (tx, k, some v) := List.mem_singleton.mp he
        rw [heq]
        exact ⟨_, setTx_txs_self _ _ _, writePostInfo_phase s hPhase⟩
  | delete tx k =>
    obtain ⟨info, hTx, hPhase, hLock, _, rfl⟩ := deleteOk_post hStep
    rw [specStep_delete]
    refine ⟨conflictFree_lockAcquire hLock hcf, ?_, ?_⟩
    · intro e he
      rw [List.mem_append] at he
      rcases he with he | he
      · exact lockAcquire_holder_x (hholds e he)
      · have heq : e = (tx, k, none) := List.mem_singleton.mp he
        rw [heq]
        exact lockAcquire_self_exclusive _ _ _
    · intro e he
      rw [List.mem_append] at he
      rcases he with he | he
      · obtain ⟨winfo, htx, hph⟩ := hact e he
        exact active_of_setTx rfl (writePostInfo_phase s hPhase) htx hph
      · have heq : e = (tx, k, none) := List.mem_singleton.mp he
        rw [heq]
        exact ⟨_, setTx_txs_self _ _ _, writePostInfo_phase s hPhase⟩
  | deleteNotFound tx k =>
    obtain ⟨info, hTx, hPhase, hLock, _, rfl, -, -, -, -, -⟩ :=
      deleteMissing_post hStep
    rw [specStep_deleteNotFound]
    refine ⟨conflictFree_lockAcquire hLock hcf, ?_, ?_⟩
    · intro e he
      exact lockAcquire_holder_x (hholds e he)
    · intro e he
      obtain ⟨winfo, htx, hph⟩ := hact e he
      exact active_of_setTx rfl
        (by rw [noteLock_phase]; exact hPhase) htx hph
  | scan tx a b res =>
    obtain ⟨hres, info, hTx, hPhase, hLock, rfl⟩ := scanOk_post hStep
    rw [specStep_scan]
    refine ⟨conflictFree_foldl_scanAcquire _ hLock hcf, ?_, ?_⟩
    · intro e he
      exact foldl_scanAcquire_holder_x _ (hholds e he)
    · intro e he
      obtain ⟨winfo, htx, hph⟩ := hact e he
      exact active_of_setTx rfl
        (by rw [foldl_noteLock_phase]; exact hPhase) htx hph
  | commit tx =>
    cases hStep
    exact invR_pending_congr (specStep_commit_pending ss tx).symm
      (invR_of_commit ⟨hcf, hholds, hact⟩)
  | rollback tx =>
    cases hStep
    rw [(specStep_abort ss tx).1]
    exact invR_of_abort ⟨hcf, hholds, hact⟩
  | denied tx =>
    cases hStep <;>
      · rw [(specStep_abort ss tx).2.1]
        exact invR_of_abort ⟨hcf, hholds, hact⟩
  | forceAbort tx =>
    cases hStep
    rw [(specStep_abort ss tx).2.2]
    exact invR_of_abort ⟨hcf, hholds, hact⟩
  | flushDb =>
    cases hStep
    rw [specStep_flushDb]
    exact ⟨hcf, hholds, hact⟩
  | flushWal =>
    cases hStep
    rw [specStep_flushWal]
    exact ⟨hcf, hholds, hact⟩
  | checkpoint =>
    cases hStep
    rw [specStep_checkpoint]
    exact ⟨hcf, hholds, hact⟩

/-- `InvR` over a whole execution: induction on `Execution`,
with the speculative state folded alongside. -/
theorem invR_execution {s s' : State} {tr : List Label}
    (h : Execution s tr s') :
    ∀ {ss : SpecState}, InvR s ss → InvR s' (tr.foldl specStep ss) := by
  induction h with
  | nil => intro ss hInv; exact hInv
  | cons hStep _ ih =>
    intro ss hInv
    exact ih (invR_step hStep hInv)

/-- The initial pair satisfies `InvR`: empty lock table,
empty pending. -/
theorem invR_initial (init : Content) :
    InvR (initialState init) { committed := init, pending := [] } := by
  refine ⟨conflictFree_empty, ?_, ?_⟩
  · intro e he
    simp at he
  · intro e he
    simp at he

-- ------------------------------------------------------------------
-- 5. The fixed exports over executions.
-- ------------------------------------------------------------------

/-- Export 6: every lock table reached by an execution is
conflict-free. -/
theorem conflictFree_of_execution {init : Content} {tr : List Label}
    {s : State} (h : Execution (initialState init) tr s) :
    ConflictFree s.locks :=
  (invR_execution h (invR_initial init)).1

/-- Export 5: a pending writer holds its key Exclusive in
the final state. -/
theorem pending_holds_exclusive {init : Content} {tr : List Label}
    {s : State} (h : Execution (initialState init) tr s)
    {tx : TxId} {k : Key} {ov : Option Value} :
    (tx, k, ov) ∈ (specEval init tr).pending →
    (tx, LockMode.Exclusive) ∈ holders s.locks k :=
  (invR_execution h (invR_initial init)).2.1 (tx, k, ov)

/-- Export 4: pending entries on one key belong to a single
transaction — two distinct writers would both hold the key
Exclusive, contradicting conflict-freedom. -/
theorem pending_single_writer {init : Content} {tr : List Label}
    {s : State} (h : Execution (initialState init) tr s)
    {tx u : TxId} {k : Key} {ov ov' : Option Value} :
    (tx, k, ov) ∈ (specEval init tr).pending →
    (u, k, ov') ∈ (specEval init tr).pending → tx = u := by
  intro h1 h2
  have hInv := invR_execution h (invR_initial init)
  have hx1 : (tx, .Exclusive) ∈ holders s.locks k := hInv.2.1 _ h1
  have hx2 : (u, .Exclusive) ∈ holders s.locks k := hInv.2.1 _ h2
  by_cases hEq : tx = u
  · exact hEq
  · have hboth := hInv.1 k (tx, .Exclusive) hx1 (u, .Exclusive) hx2 hEq
    have hcon : LockMode.Exclusive = LockMode.Shared := hboth.1
    cases hcon

-- ------------------------------------------------------------------
-- 6. Bounded content coherence (Round 8 addendum).
--
-- The headline coherence statement of the module header is
-- FALSE over arbitrary executions (the UInt64 tx-id wrap
-- lets `Step.begin` reuse a live id, breaking the
-- pending ↔ write-set correspondence).  This section proves
-- the strongest true form: the same statement under the
-- no-wrap bound `tr.length + 1 < 2^64`, in exactly the form
-- Round 7 adopted as Theorem B's antecedent.  The bound
-- makes every `begin` issue a genuinely fresh id, so the
-- correspondence is born clean at `begin` and preserved by
-- every step.  The invariant package `InvC` below extends
-- `InvR` with: freshness of issued ids against `nextTxId`;
-- the pending ↔ write-set key correspondence for active
-- transactions; first-before-image correctness against the
-- speculative state with the writer's own pending removed;
-- and the coherence equation itself.
-- ------------------------------------------------------------------

/-- `tx`'s pending entries, in order. -/
def pendOf (ss : SpecState) (tx : TxId) :
    List (TxId × Key × Option Value) :=
  ss.pending.filter (fun e => e.1 == tx)

/-- The speculative state with `tx`'s pending entries
removed (the abort reduct; also the commit reduct's pending
component). -/
def specWithout (ss : SpecState) (tx : TxId) : SpecState :=
  { ss with pending := ss.pending.filter (fun e => !(e.1 == tx)) }

/-- A filter by an everywhere-true predicate is the
identity. -/
theorem filter_all_true {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true) → l.filter p = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    have hx : p x = true := h x List.mem_cons_self
    have hxs : xs.filter p = xs :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [List.filter_cons, hx, hxs]

/-- A filter by an everywhere-false predicate is empty. -/
theorem filter_all_false {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = false) → l.filter p = [] := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    have hx : p x = false := h x List.mem_cons_self
    have hxs : xs.filter p = [] :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [List.filter_cons, hx, hxs]

/-- Boolean filters commute. -/
theorem filter_comm_bool {α : Type} {p q : α → Bool} (l : List α) :
    (l.filter p).filter q = (l.filter q).filter p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp [List.filter_cons, hp, hq, ih]

/-- Filtering out `a`'s entries does not affect the pending
entries of a different transaction `b`. -/
theorem filter_not_filter_pend {a b : TxId} (h : b ≠ a)
    (l : List (TxId × Key × Option Value)) :
    (l.filter (fun e => !(e.1 == a))).filter (fun e => e.1 == b) =
      l.filter (fun e => e.1 == b) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  by_cases hb : (e.1 == b) = true
  · have heb : e.1 = b := beq_iff_eq.mp hb
    have hnea : (e.1 == a) = false :=
      beq_false_of_ne (by rw [heb]; exact h)
    simp [hb, hnea]
  · have hbf : (e.1 == b) = false := by
      cases hc : (e.1 == b) with
      | true => exact absurd hc hb
      | false => rfl
    simp [hbf]

/-- The head of an append whose left part has a head is that
head. -/
theorem head?_append_of_head? {α : Type} {l l' : List α} {x : α}
    (h : l.head? = some x) : (l ++ l').head? = some x := by
  rw [List.head?_append, h]; simp

/-- The last entry of a snoc is the appended entry. -/
theorem getLast?_append_singleton_gen {α : Type} (l : List α)
    (x : α) : (l ++ [x]).getLast? = some x := by
  simp [List.getLast?_append]

/-- Removing a transaction with no pending entry on `k`
does not change the effective lookup at `k`. -/
theorem effLookup_without_of_no_pending {ss : SpecState}
    {tx : TxId} {k : Key}
    (h : ∀ e ∈ ss.pending, ¬ (e.1 = tx ∧ e.2.1 = k)) :
    contentLookup (effContent (specWithout ss tx)) k =
      contentLookup (effContent ss) k := by
  rw [contentLookup_effContent, contentLookup_effContent]
  have hf : (specWithout ss tx).pending.filter (fun e => e.2.1 == k) =
      ss.pending.filter (fun e => e.2.1 == k) := by
    show (ss.pending.filter (fun e => !(e.1 == tx))).filter
        (fun e => e.2.1 == k) = _
    rw [filter_comm_bool]
    apply filter_all_true
    intro e he
    have hmem : e ∈ ss.pending := (List.mem_filter.mp he).1
    have hk : e.2.1 = k := beq_iff_eq.mp (List.mem_filter.mp he).2
    have hne : e.1 ≠ tx := fun hc => h e hmem ⟨hc, hk⟩
    simp [beq_false_of_ne hne]
  have hcom : (specWithout ss tx).committed = ss.committed := rfl
  rw [hcom, hf]

/-- Single-writer-per-key, directly from `InvR` (the
argument of `pending_single_writer`, packaged). -/
theorem invR_single_writer {s : State} {ss : SpecState}
    (hInv : InvR s ss)
    {e e' : TxId × Key × Option Value} (he : e ∈ ss.pending)
    (he' : e' ∈ ss.pending) (hk : e.2.1 = e'.2.1) : e.1 = e'.1 := by
  have hx1 : (e.1, .Exclusive) ∈ holders s.locks e.2.1 :=
    hInv.2.1 _ he
  have hx2 : (e'.1, .Exclusive) ∈ holders s.locks e.2.1 := by
    have h2 := hInv.2.1 _ he'
    rwa [← hk] at h2
  by_cases hEq : e.1 = e'.1
  · exact hEq
  · have hboth := hInv.1 e.2.1 (e.1, .Exclusive) hx1
      (e'.1, .Exclusive) hx2 hEq
    have hcon : LockMode.Exclusive = LockMode.Shared := hboth.1
    cases hcon

/-- A pending writer of `k` in a state where `tx`'s
Exclusive request on `k` is grantable must be `tx` itself. -/
theorem pending_writer_of_canAcquire_x {s : State}
    {ss : SpecState} (hInv : InvR s ss) {tx : TxId} {k : Key}
    (hLock : canAcquire s.locks tx k .Exclusive = true)
    {e : TxId × Key × Option Value} (he : e ∈ ss.pending)
    (hk : e.2.1 = k) : e.1 = tx := by
  have hx : (e.1, .Exclusive) ∈ holders s.locks k :=
    hk ▸ hInv.2.1 _ he
  rw [canAcquire_eq_all_compat] at hLock
  have hall := List.all_eq_true.mp hLock (e.1, .Exclusive) hx
  have hbeq : (e.1 == tx) = true := by
    simpa [compatEntry] using hall
  exact beq_iff_eq.mp hbeq

/-- The abort fold, characterised per key: folding the
REVERSED write set's before-images over `c` lands on the
FIRST entry's before-image for keys the write set touches,
and leaves other keys at their value in `c`.  The first
before-image is abstracted as `g`, supplied by the
first-before invariant component.  Proof by snoc induction:
the last write is applied first and is overwritten by any
earlier write to the same key. -/
theorem lookup_abortFold (g : Key → Option Value) :
    ∀ (ws : List TxState.WriteEntry) (c : Content) (k : Key),
      (∀ k' we, (ws.filter (fun e => e.key == k')).head? = some we →
        we.before = g k') →
      contentLookup
          (ws.reverse.foldl
            (fun c e => contentApplyImage c e.key e.before) c) k =
        match (ws.filter (fun e => e.key == k)).head? with
        | some _ => g k
        | none => contentLookup c k := by
  intro ws
  induction ws using JomoDB.Proofs.WalEvolution.snoc_induction with
  | h0 => intro c k _; rfl
  | hs ws we ih =>
    intro c k hg
    have hrev : (ws ++ [we]).reverse = we :: ws.reverse := by
      simp [List.reverse_append]
    rw [hrev, List.foldl_cons]
    have hg' : ∀ k' we',
        (ws.filter (fun e => e.key == k')).head? = some we' →
        we'.before = g k' := by
      intro k' we' hhead
      apply hg k' we'
      rw [List.filter_append, head?_append_of_head? hhead]
    rw [ih (contentApplyImage c we.key we.before) k hg']
    have hfilt : (ws ++ [we]).filter (fun e => e.key == k) =
        ws.filter (fun e => e.key == k) ++
          [we].filter (fun e => e.key == k) := List.filter_append _ _
    cases hhead : (ws.filter (fun e => e.key == k)).head? with
    | none =>
      have hnil : ws.filter (fun e => e.key == k) = [] :=
        List.head?_eq_none_iff.mp hhead
      by_cases hwek : (we.key == k) = true
      · have hkeq : we.key = k := beq_iff_eq.mp hwek
        have hfil : [we].filter (fun e => e.key == k) = [we] := by
          simp [hwek]
        have hRh : ((ws ++ [we]).filter (fun e => e.key == k)).head? =
            some we := by
          rw [hfilt, hnil, List.nil_append, hfil]; rfl
        have h1 : contentLookup (contentApplyImage c we.key we.before) k =
            we.before := by
          rw [← hkeq]; exact lookup_applyImage_self _ _ _
        have h2 : we.before = g k := by
          apply hg k we
          rw [hfilt, hnil, List.nil_append, hfil]; rfl
        rw [hRh]
        exact h1.trans h2
      · have hne : we.key ≠ k := by
          intro hcon
          rw [beq_iff_eq.mpr hcon] at hwek
          simp at hwek
        have hfil : [we].filter (fun e => e.key == k) = [] := by
          simp [hwek]
        have hRh : ((ws ++ [we]).filter (fun e => e.key == k)).head? =
            none := by
          rw [hfilt, hnil, List.nil_append, hfil]; rfl
        rw [hRh]
        exact lookup_applyImage_of_ne c we.key k we.before (Ne.symm hne)
    | some x =>
      have hRh : ((ws ++ [we]).filter (fun e => e.key == k)).head? =
          some x := by
        rw [hfilt]; exact head?_append_of_head? hhead
      rw [hRh]

/-- The content of an abort state is exactly the undo fold
over the pre-state content (the optional Abort append
touches only the WAL). -/
theorem abortState_content (s : State) (tx : TxId) (info : TxInfo) :
    (abortState s tx info).content =
      info.writeSet.reverse.foldl
        (fun c e => contentApplyImage c e.key e.before) s.content := by
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [abortState, appendFor, setTx, he]

/-- Commit does not change the content. -/
theorem commitState_content (s : State) (tx : TxId)
    (info : TxInfo) : (commitState s tx info).content = s.content := by
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [commitState, appendFor, setTx, he]

/-- `setTx` does not move the id counter. -/
theorem setTx_nextTxId (s : State) (tx : TxId) (info : TxInfo) :
    (setTx s tx info).nextTxId = s.nextTxId := rfl

/-- The abort state does not move the id counter. -/
theorem abortState_nextTxId (s : State) (tx : TxId)
    (info : TxInfo) :
    (abortState s tx info).nextTxId = s.nextTxId := by
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [abortState, appendFor, setTx, he]

/-- The commit state does not move the id counter. -/
theorem commitState_nextTxId (s : State) (tx : TxId)
    (info : TxInfo) :
    (commitState s tx info).nextTxId = s.nextTxId := by
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [commitState, appendFor, setTx, he]

/-- The successor of a UInt64 below the wrap bound is the
natural successor. -/
theorem uint64_succ_toNat {n : UInt64}
    (h : n.toNat + 1 < 18446744073709551616) :
    (n + 1).toNat = n.toNat + 1 := by
  rw [UInt64.toNat_add]; simp; omega

/-- A scan's `noteLock` fold does not change the write
set. -/
theorem foldl_noteLock_writeSet (es : List (Key × Value))
    (info : TxInfo) :
    (es.foldl (fun inf e => noteLock inf e.1) info).writeSet =
      info.writeSet := by
  induction es generalizing info with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih, noteLock_writeSet]

/-- Commit moves a transaction's pending entries into the
committed component without changing any effective lookup,
provided each key has a single pending writer: per key, the
pending entries are either all the committer's (the last
one becomes the committed lookup, and no others remain) or
all another transaction's (the committed component is
unchanged at that key and the entries remain pending). -/
theorem effLookup_commit_eq {ss : SpecState} {tx : TxId}
    (hSingle : ∀ e ∈ ss.pending, ∀ e' ∈ ss.pending,
      e.2.1 = e'.2.1 → e.1 = e'.1) (k : Key) :
    contentLookup (effContent (specStep ss (.commit tx))) k =
      contentLookup (effContent ss) k := by
  have hspec : specStep ss (.commit tx) =
      { committed := (ss.pending.filter (fun e => e.1 == tx)).foldl
          (fun c e => contentApplyImage c e.2.1 e.2.2) ss.committed,
        pending := ss.pending.filter (fun e => !(e.1 == tx)) } := rfl
  rw [hspec]
  simp only [contentLookup_effContent, lookup_foldl_apply_last]
  have hmine : (ss.pending.filter (fun e => e.1 == tx)).filter
        (fun e => e.2.1 == k) =
      (ss.pending.filter (fun e => e.2.1 == k)).filter
        (fun e => e.1 == tx) := filter_comm_bool _
  have hother : (ss.pending.filter (fun e => !(e.1 == tx))).filter
        (fun e => e.2.1 == k) =
      (ss.pending.filter (fun e => e.2.1 == k)).filter
        (fun e => !(e.1 == tx)) := filter_comm_bool _
  rw [hmine, hother]
  cases hlast : (ss.pending.filter (fun e => e.2.1 == k)).getLast? with
  | none =>
    have hnil : ss.pending.filter (fun e => e.2.1 == k) = [] :=
      List.getLast?_eq_none_iff.mp hlast
    simp [hnil]
  | some e =>
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
    have he_mem : e ∈ ss.pending.filter (fun e => e.2.1 == k) := by
      rw [hys]; simp
    have he_pend : e ∈ ss.pending := (List.mem_filter.mp he_mem).1
    have he_key : e.2.1 = k := beq_iff_eq.mp (List.mem_filter.mp he_mem).2
    have hall : ∀ x ∈ ss.pending.filter (fun e => e.2.1 == k),
        x.1 = e.1 := by
      intro x hx
      have hx_pend : x ∈ ss.pending := (List.mem_filter.mp hx).1
      have hx_key : x.2.1 = k := beq_iff_eq.mp (List.mem_filter.mp hx).2
      exact hSingle x hx_pend e he_pend (by rw [hx_key, he_key])
    by_cases hetx : e.1 = tx
    · have hother' : (ss.pending.filter (fun e => e.2.1 == k)).filter
            (fun e => !(e.1 == tx)) = [] := by
        apply filter_all_false
        intro x hx
        have hxtx : x.1 = tx := by rw [hall x hx, hetx]
        simp [hxtx]
      have hmine' : (ss.pending.filter (fun e => e.2.1 == k)).filter
            (fun e => e.1 == tx) =
          ss.pending.filter (fun e => e.2.1 == k) := by
        apply filter_all_true
        intro x hx
        have hxtx : x.1 = tx := by rw [hall x hx, hetx]
        simp [hxtx]
      rw [hother', hmine', hlast]
      simp
    · have hmine' : (ss.pending.filter (fun e => e.2.1 == k)).filter
            (fun e => e.1 == tx) = [] := by
        apply filter_all_false
        intro x hx
        have hx1 : x.1 = e.1 := hall x hx
        have hxf : (x.1 == tx) = false :=
          beq_false_of_ne (by rw [hx1]; exact hetx)
        simp [hxf]
      have hother' : (ss.pending.filter (fun e => e.2.1 == k)).filter
            (fun e => !(e.1 == tx)) =
          ss.pending.filter (fun e => e.2.1 == k) := by
        apply filter_all_true
        intro x hx
        have hx1 : x.1 = e.1 := hall x hx
        have hxf : (x.1 == tx) = false :=
          beq_false_of_ne (by rw [hx1]; exact hetx)
        simp [hxf]
      rw [hmine', hother', hlast]

/-- Removing `w`'s entries commutes with committing `tx`
(for `tx ≠ w`): the committer's entries survive the
removal, and the two pending filters commute. -/
theorem specWithout_commit (ss : SpecState) {tx w : TxId}
    (h : tx ≠ w) :
    specWithout (specStep ss (.commit tx)) w =
      specStep (specWithout ss w) (.commit tx) := by
  cases ss with
  | mk c p =>
    have h1 : (p.filter (fun e => !(e.1 == w))).filter
          (fun e => e.1 == tx)
        = p.filter (fun e => e.1 == tx) := filter_not_filter_pend h p
    have h2 : (p.filter (fun e => !(e.1 == tx))).filter
          (fun e => !(e.1 == w))
        = (p.filter (fun e => !(e.1 == w))).filter
          (fun e => !(e.1 == tx)) := filter_comm_bool _
    show SpecState.mk
          ((p.filter (fun e => e.1 == tx)).foldl
            (fun cc e => contentApplyImage cc e.2.1 e.2.2) c)
          ((p.filter (fun e => !(e.1 == tx))).filter
            (fun e => !(e.1 == w))) =
        SpecState.mk
          (((p.filter (fun e => !(e.1 == w))).filter
              (fun e => e.1 == tx)).foldl
            (fun cc e => contentApplyImage cc e.2.1 e.2.2) c)
          ((p.filter (fun e => !(e.1 == w))).filter
            (fun e => !(e.1 == tx)))
    rw [h1, h2]

/-- Removing one transaction's entries from the speculative
state of an abort commutes with removing another's. -/
theorem specWithout_specWithout (ss : SpecState) (a b : TxId) :
    specWithout (specWithout ss a) b = specWithout (specWithout ss b) a := by
  cases ss with
  | mk c p =>
    show SpecState.mk c
          ((p.filter (fun e => !(e.1 == a))).filter
            (fun e => !(e.1 == b))) =
        SpecState.mk c
          ((p.filter (fun e => !(e.1 == b))).filter
            (fun e => !(e.1 == a)))
    rw [filter_comm_bool]

/-- The non-lock part of the bounded coherence invariant:
freshness of every recorded transaction id against the
counter, the coherence equation, the pending ↔ write-set
key correspondence for active transactions, and
first-before-image correctness for active transactions. -/
def InvQ (s : State) (ss : SpecState) : Prop :=
  (∀ tx info, s.txs tx = some info →
    tx.toNat < s.nextTxId.toNat) ∧
  (∀ k, contentLookup s.content k =
    contentLookup (effContent ss) k) ∧
  (∀ tx info, s.txs tx = some info → info.phase = .Active →
    (pendOf ss tx).map (fun e => e.2.1) =
      info.writeSet.map (fun e => e.key)) ∧
  (∀ tx info, s.txs tx = some info → info.phase = .Active →
    ∀ k we, (info.writeSet.filter (fun e => e.key == k)).head? =
        some we →
      we.before =
        contentLookup (effContent (specWithout ss tx)) k)

/-- The full bounded coherence invariant over (state,
speculative state) pairs: `InvR` plus `InvQ`. -/
def InvC (s : State) (ss : SpecState) : Prop :=
  InvR s ss ∧ InvQ s ss

/-- The initial pair satisfies `InvC`: no transactions, no
pending, counter at 1, content equal to the initial
content. -/
theorem invC_initial (init : Content) :
    InvC (initialState init) { committed := init, pending := [] } := by
  refine ⟨invR_initial init, ?_, ?_, ?_, ?_⟩
  · intro tx info h
    simp [initialState] at h
  · intro k
    rfl
  · intro tx info h
    simp [initialState] at h
  · intro tx info h
    simp [initialState] at h

/-- Freshness is preserved by a `setTx` post-state whose
base has the pre-state's transaction map and whose new info
belongs to a transaction that already existed. -/
theorem fresh_of_setTx {s t : State} (ht : t.txs = s.txs)
    {actor : TxId} {info₀ newinfo : TxInfo}
    (hactor : s.txs actor = some info₀) {N : Nat}
    (h : ∀ tx info, s.txs tx = some info → tx.toNat < N) :
    ∀ tx info, (setTx t actor newinfo).txs tx = some info →
      tx.toNat < N := by
  intro w info hw
  by_cases hwA : w = actor
  · rw [hwA]
    exact h actor info₀ hactor
  · have hne : (setTx t actor newinfo).txs w = t.txs w :=
      setTx_txs_ne hwA
    rw [hne, ht] at hw
    exact h w info hw

/-- The phase recorded at the aborting transaction after
`abortState` is `Aborted`. -/
theorem phase_abortState_self {s : State} {tx : TxId}
    {info info' : TxInfo} (hTx : s.txs tx = some info)
    (h : (abortState s tx info).txs tx = some info') :
    info'.phase = .Aborted := by
  have hself : (abortState s tx info).txs tx =
      some { info with phase := .Aborted, lockKeys := [] } := by
    by_cases he : info.writeSet.isEmpty = true <;>
      simp [abortState, appendFor, setTx, he]
  rw [hself] at h
  have heq : info' = { info with phase := .Aborted, lockKeys := [] } :=
    (Option.some.inj h).symm
  rw [heq]

/-- The phase recorded at the committing transaction after
`commitState` is `Committed`. -/
theorem phase_commitState_self {s : State} {tx : TxId}
    {info info' : TxInfo} (hTx : s.txs tx = some info)
    (h : (commitState s tx info).txs tx = some info') :
    info'.phase = .Committed := by
  have hself : (commitState s tx info).txs tx =
      some { info with phase := .Committed, lockKeys := [] } := by
    by_cases he : info.writeSet.isEmpty = true <;>
      simp [commitState, appendFor, setTx, he]
  rw [hself] at h
  have heq : info' = { info with phase := .Committed, lockKeys := [] } :=
    (Option.some.inj h).symm
  rw [heq]

/-- `InvQ` is preserved by a lock-only `setTx` step (Get,
Delete-of-absent-key, Scan): the base state has the
pre-state's transaction map, content and counter; the new
info has the pre-state info's write set and is Active; the
speculative state does not move. -/
theorem invQ_quiet_setTx {s t : State} {actor : TxId}
    {info newinfo : TxInfo}
    (ht_txs : t.txs = s.txs) (ht_content : t.content = s.content)
    (ht_next : t.nextTxId = s.nextTxId)
    (hTx : s.txs actor = some info) (hPhase : info.phase = .Active)
    (hws : newinfo.writeSet = info.writeSet)
    (hph : newinfo.phase = .Active)
    {ss : SpecState} (hInv : InvQ s ss) :
    InvQ (setTx t actor newinfo) ss := by
  obtain ⟨hFresh, hCoh, hKeys, hFirst⟩ := hInv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w infow hw
    show w.toNat < (setTx t actor newinfo).nextTxId.toNat
    rw [setTx_nextTxId, ht_next]
    exact fresh_of_setTx ht_txs hTx hFresh w infow hw
  · intro k
    show contentLookup t.content k = contentLookup (effContent ss) k
    rw [ht_content]
    exact hCoh k
  · intro w infow hw hphw
    by_cases hwA : w = actor
    · have hself : (setTx t actor newinfo).txs w = some newinfo := by
        rw [hwA]; exact setTx_txs_self _ _ _
      rw [hself] at hw
      have hinfow : infow = newinfo := (Option.some.inj hw).symm
      subst hinfow
      rw [hwA, hws]
      exact hKeys actor info hTx hPhase
    · have hne : (setTx t actor newinfo).txs w = s.txs w := by
        rw [setTx_txs_ne hwA, ht_txs]
      rw [hne] at hw
      exact hKeys w infow hw hphw
  · intro w infow hw hphw k we hhead
    by_cases hwA : w = actor
    · have hself : (setTx t actor newinfo).txs w = some newinfo := by
        rw [hwA]; exact setTx_txs_self _ _ _
      rw [hself] at hw
      have hinfow : infow = newinfo := (Option.some.inj hw).symm
      subst hinfow
      rw [hws] at hhead
      rw [hwA]
      exact hFirst actor info hTx hPhase k we hhead
    · have hne : (setTx t actor newinfo).txs w = s.txs w := by
        rw [setTx_txs_ne hwA, ht_txs]
      rw [hne] at hw
      exact hFirst w infow hw hphw k we hhead

/-- `InvQ` is preserved by `begin` under the no-wrap bound
for this step: the issued id is fresh (its pending list is
empty, since every pending writer is a recorded
transaction with a smaller id), starts with an empty write
set, and every previously recorded id stays below the new
counter value. -/
theorem invQ_begin {s : State} {ss : SpecState}
    (hInv : InvC s ss)
    (hNext : s.nextTxId.toNat + 1 < 18446744073709551616) :
    InvQ (setTx { s with nextTxId := s.nextTxId + 1 }
        s.nextTxId {}) ss := by
  obtain ⟨hFresh, hCoh, hKeys, hFirst⟩ := hInv.2
  have hsucc : (s.nextTxId + 1).toNat = s.nextTxId.toNat + 1 :=
    uint64_succ_toNat hNext
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w infow hw
    show w.toNat < (setTx { s with nextTxId := s.nextTxId + 1 }
      s.nextTxId {}).nextTxId.toNat
    show w.toNat < (s.nextTxId + 1).toNat
    rw [hsucc]
    by_cases hwA : w = s.nextTxId
    · rw [hwA]; omega
    · have hne : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs w = s.txs w := setTx_txs_ne hwA
      rw [hne] at hw
      have := hFresh w infow hw
      omega
  · intro k
    exact hCoh k
  · intro w infow hw hphw
    by_cases hwA : w = s.nextTxId
    · have hself : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs w = some ({} : TxInfo) := by
        rw [hwA]; exact setTx_txs_self _ _ _
      rw [hself] at hw
      have hinfow : infow = ({} : TxInfo) := (Option.some.inj hw).symm
      subst hinfow
      have hpend : pendOf ss w = [] := by
        apply filter_all_false
        intro e he
        obtain ⟨einfo, heTx, -⟩ := hInv.1.2.2 e he
        have hlt : e.1.toNat < s.nextTxId.toNat := hFresh e.1 einfo heTx
        have hne : e.1 ≠ w := by
          rw [hwA]
          intro hcon
          have hnat : e.1.toNat = s.nextTxId.toNat :=
            congrArg UInt64.toNat hcon
          omega
        simp [beq_false_of_ne hne]
      simp [hpend]
    · have hne : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs w = s.txs w := setTx_txs_ne hwA
      rw [hne] at hw
      exact hKeys w infow hw hphw
  · intro w infow hw hphw k we hhead
    by_cases hwA : w = s.nextTxId
    · have hself : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs w = some ({} : TxInfo) := by
        rw [hwA]; exact setTx_txs_self _ _ _
      rw [hself] at hw
      have hinfow : infow = ({} : TxInfo) := (Option.some.inj hw).symm
      subst hinfow
      simp at hhead
    · have hne : (setTx { s with nextTxId := s.nextTxId + 1 }
          s.nextTxId {}).txs w = s.txs w := setTx_txs_ne hwA
      rw [hne] at hw
      exact hFirst w infow hw hphw k we hhead

/-- Removing the writer's own entries from the speculative
state after its write step gives the same state as removing
them before: the appended entry is the writer's own and is
filtered out. -/
theorem specWithout_append_self (ss : SpecState) (tx : TxId)
    (k : Key) (img : Option Value) :
    specWithout { ss with pending := ss.pending ++ [(tx, k, img)] } tx =
      specWithout ss tx := by
  cases ss with
  | mk c p =>
    show SpecState.mk c
          ((p ++ [(tx, k, img)]).filter (fun e => !(e.1 == tx))) =
        SpecState.mk c (p.filter (fun e => !(e.1 == tx)))
    rw [List.filter_append]
    simp

/-- `InvQ` is preserved by a write step (Put, or Delete of
a present key): the base state has the pre-state's
transaction map and counter, its content is the pre-state
content with the step's image applied at `k`, the actor's
post info appends the write-set entry with the pre-state
lookup as before-image, and the speculative state appends
the same image to pending.  The Exclusive grant is what
keeps every other transaction's pending entries off `k`. -/
theorem invQ_write {s t : State} {tx : TxId}
    {info postinfo : TxInfo} {k : Key} {img : Option Value}
    {b : Option Value}
    (ht_txs : t.txs = s.txs) (ht_next : t.nextTxId = s.nextTxId)
    (ht_content : t.content = contentApplyImage s.content k img)
    (hTx : s.txs tx = some info) (hPhase : info.phase = .Active)
    (hLock : canAcquire s.locks tx k .Exclusive = true)
    (hws : postinfo.writeSet =
      info.writeSet ++ [TxState.WriteEntry.mk k b])
    (hb : b = contentLookup s.content k)
    (hph : postinfo.phase = .Active)
    {ss : SpecState} (hInv : InvC s ss) :
    InvQ (setTx t tx postinfo)
      { ss with pending := ss.pending ++ [(tx, k, img)] } := by
  obtain ⟨hFresh, hCoh, hKeys, hFirst⟩ := hInv.2
  have hNoOther : ∀ e ∈ ss.pending, e.2.1 = k → e.1 = tx :=
    fun e he hk => pending_writer_of_canAcquire_x hInv.1 hLock he hk
  have hWithoutSelf :
      specWithout { ss with pending := ss.pending ++ [(tx, k, img)] } tx =
        specWithout ss tx :=
    specWithout_append_self ss tx k img
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w infow hw
    show w.toNat < (setTx t tx postinfo).nextTxId.toNat
    rw [setTx_nextTxId, ht_next]
    exact fresh_of_setTx ht_txs hTx hFresh w infow hw
  · intro k'
    show contentLookup t.content k' =
      contentLookup
        (effContent { ss with pending := ss.pending ++ [(tx, k, img)] }) k'
    by_cases hk' : k' = k
    · rw [hk']
      rw [ht_content, lookup_applyImage_self, contentLookup_effContent]
      have hf : (ss.pending ++ [(tx, k, img)]).filter
            (fun e => e.2.1 == k) =
          ss.pending.filter (fun e => e.2.1 == k) ++ [(tx, k, img)] := by
        rw [List.filter_append]
        congr 1
        simp
      rw [hf, getLast?_append_singleton_gen]
    · rw [ht_content, lookup_applyImage_of_ne _ _ _ _ hk',
        contentLookup_effContent]
      have hf : (ss.pending ++ [(tx, k, img)]).filter
            (fun e => e.2.1 == k') =
          ss.pending.filter (fun e => e.2.1 == k') := by
        rw [List.filter_append]
        have hfil : [(tx, k, img)].filter (fun e => e.2.1 == k') = [] := by
          simp [beq_false_of_ne (Ne.symm hk')]
        rw [hfil, List.append_nil]
      rw [hf, ← contentLookup_effContent]
      exact hCoh k'
  · intro w infow hw hphw
    by_cases hwA : w = tx
    · have hself : (setTx t tx postinfo).txs w = some postinfo := by
        rw [hwA]; exact setTx_txs_self _ _ _
      rw [hself] at hw
      have hinfow : infow = postinfo := (Option.some.inj hw).symm
      subst hinfow
      have hpend : pendOf
            { ss with pending := ss.pending ++ [(tx, k, img)] } w =
          pendOf ss tx ++ [(tx, k, img)] := by
        show (ss.pending ++ [(tx, k, img)]).filter (fun e => e.1 == w) =
          ss.pending.filter (fun e => e.1 == tx) ++ [(tx, k, img)]
        rw [hwA, List.filter_append]
        congr 1
        simp
      rw [hpend, hws, List.map_append, List.map_append,
        hKeys tx info hTx hPhase]
      rfl
    · have hne : (setTx t tx postinfo).txs w = s.txs w := by
        rw [setTx_txs_ne hwA, ht_txs]
      rw [hne] at hw
      have hpend : pendOf
            { ss with pending := ss.pending ++ [(tx, k, img)] } w =
          pendOf ss w := by
        show (ss.pending ++ [(tx, k, img)]).filter (fun e => e.1 == w) =
          ss.pending.filter (fun e => e.1 == w)
        rw [List.filter_append]
        have hfil : [(tx, k, img)].filter (fun e => e.1 == w) = [] := by
          simp [beq_false_of_ne (Ne.symm hwA)]
        rw [hfil, List.append_nil]
      rw [hpend]
      exact hKeys w infow hw hphw
  · intro w infow hw hphw k₀ we hhead
    by_cases hwA : w = tx
    · have hself : (setTx t tx postinfo).txs w = some postinfo := by
        rw [hwA]; exact setTx_txs_self _ _ _
      rw [hself] at hw
      have hinfow : infow = postinfo := (Option.some.inj hw).symm
      subst hinfow
      rw [hws] at hhead
      have hfilt : (info.writeSet ++ [TxState.WriteEntry.mk k b]).filter
            (fun e => e.key == k₀) =
          info.writeSet.filter (fun e => e.key == k₀) ++
            ([TxState.WriteEntry.mk k b] : List TxState.WriteEntry).filter
              (fun e => e.key == k₀) :=
        List.filter_append _ _
      rw [hfilt] at hhead
      by_cases hk₀ : k₀ = k
      · rw [hk₀] at hhead
        rw [hk₀]
        have hfilnew : ([TxState.WriteEntry.mk k b] :
              List TxState.WriteEntry).filter
              (fun e => e.key == k) = [TxState.WriteEntry.mk k b] := by
          simp
        rw [hfilnew] at hhead
        cases hheadws : (info.writeSet.filter
            (fun e => e.key == k)).head? with
        | some x =>
          have hRh : (info.writeSet.filter (fun e => e.key == k) ++
              [TxState.WriteEntry.mk k b]).head? = some x :=
            head?_append_of_head? hheadws
          rw [hRh] at hhead
          have hwe : x = we := Option.some.inj hhead
          rw [hwA, hWithoutSelf, ← hwe]
          exact hFirst tx info hTx hPhase k x hheadws
        | none =>
          have hnil : info.writeSet.filter (fun e => e.key == k) = [] :=
            List.head?_eq_none_iff.mp hheadws
          rw [hnil, List.nil_append] at hhead
          have hwe : we = TxState.WriteEntry.mk k b := by
            have h1 : ([TxState.WriteEntry.mk k b] :
                List TxState.WriteEntry).head? =
                some (TxState.WriteEntry.mk k b) := rfl
            rw [h1] at hhead
            exact (Option.some.inj hhead).symm
          have hwb : we.before = b := by rw [hwe]
          have h1 : contentLookup (effContent (specWithout ss tx)) k =
              contentLookup ss.committed k := by
            rw [contentLookup_effContent]
            have hf : (specWithout ss tx).pending.filter
                  (fun e => e.2.1 == k) = [] := by
              apply filter_all_false
              intro e he
              have hne : e.1 ≠ tx := ne_of_mem_filter_not he
              cases hc : (e.2.1 == k) with
              | true =>
                exact absurd
                  (hNoOther e (List.mem_filter.mp he).1
                    (beq_iff_eq.mp hc)) hne
              | false => rfl
            rw [hf]
            rfl
          have h2 : contentLookup (effContent ss) k =
              contentLookup ss.committed k := by
            rw [contentLookup_effContent]
            have hf : ss.pending.filter (fun e => e.2.1 == k) = [] := by
              apply filter_all_false
              intro e he
              cases hc : (e.2.1 == k) with
              | true =>
                have hke : e.2.1 = k := beq_iff_eq.mp hc
                have het : e.1 = tx := hNoOther e he hke
                have hmem : e ∈ pendOf ss tx :=
                  List.mem_filter.mpr ⟨he, beq_iff_eq.mpr het⟩
                have hkmem : k ∈ (pendOf ss tx).map (fun e => e.2.1) :=
                  List.mem_map.mpr ⟨e, hmem, hke⟩
                rw [hKeys tx info hTx hPhase] at hkmem
                obtain ⟨we', hwe'mem, hwe'key⟩ := List.mem_map.mp hkmem
                have hwe'mem' : we' ∈ info.writeSet.filter
                      (fun e => e.key == k) :=
                    List.mem_filter.mpr ⟨hwe'mem, beq_iff_eq.mpr hwe'key⟩
                rw [hnil] at hwe'mem'
                simp at hwe'mem'
              | false => rfl
            rw [hf]
            rfl
          rw [hwA, hwb, hWithoutSelf, h1, ← h2, ← hCoh]
          exact hb
      · have hfilnew : ([TxState.WriteEntry.mk k b] :
              List TxState.WriteEntry).filter
              (fun e => e.key == k₀) = [] := by
          simp [beq_false_of_ne (Ne.symm hk₀)]
        rw [hfilnew, List.append_nil] at hhead
        rw [hwA, hWithoutSelf]
        exact hFirst tx info hTx hPhase k₀ we hhead
    · have hne : (setTx t tx postinfo).txs w = s.txs w := by
        rw [setTx_txs_ne hwA, ht_txs]
      rw [hne] at hw
      have hk₀ne : k₀ ≠ k := by
        intro hkk
        have hwe1 : we ∈ infow.writeSet :=
          (List.mem_filter.mp (List.mem_of_head? hhead)).1
        have hwe2 : we.key = k₀ :=
          beq_iff_eq.mp (List.mem_filter.mp (List.mem_of_head? hhead)).2
        have hkmem : k₀ ∈ (pendOf ss w).map (fun e => e.2.1) := by
          rw [hKeys w infow hw hphw]
          exact List.mem_map.mpr ⟨we, hwe1, hwe2⟩
        obtain ⟨e, he_pendof, he_key⟩ := List.mem_map.mp hkmem
        have he_pend : e ∈ ss.pending := (List.mem_filter.mp he_pendof).1
        have he_w : e.1 = w := beq_iff_eq.mp (List.mem_filter.mp he_pendof).2
        have het : e.1 = tx := hNoOther e he_pend (by rw [he_key, hkk])
        rw [he_w] at het
        exact hwA het
      have hRHS : contentLookup
            (effContent (specWithout
              { ss with pending := ss.pending ++ [(tx, k, img)] } w)) k₀ =
          contentLookup (effContent (specWithout ss w)) k₀ := by
        rw [contentLookup_effContent, contentLookup_effContent]
        have hf : ((specWithout
              { ss with pending := ss.pending ++ [(tx, k, img)] } w).pending).filter
              (fun e => e.2.1 == k₀) =
            (specWithout ss w).pending.filter (fun e => e.2.1 == k₀) := by
          show ((ss.pending ++ [(tx, k, img)]).filter
                (fun e => !(e.1 == w))).filter (fun e => e.2.1 == k₀) =
            (ss.pending.filter (fun e => !(e.1 == w))).filter
              (fun e => e.2.1 == k₀)
          rw [List.filter_append]
          have h1 : [(tx, k, img)].filter (fun e => !(e.1 == w)) =
              [(tx, k, img)] := by
            simp [beq_false_of_ne (Ne.symm hwA)]
          rw [h1, List.filter_append]
          have h2 : [(tx, k, img)].filter (fun e => e.2.1 == k₀) = [] := by
            simp [beq_false_of_ne (Ne.symm hk₀ne)]
          rw [h2, List.append_nil]
        have hcom : (specWithout
              { ss with pending := ss.pending ++ [(tx, k, img)] } w).committed =
            (specWithout ss w).committed := rfl
        rw [hcom, hf]
      rw [hRHS]
      exact hFirst w infow hw hphw k₀ we hhead

/-- `InvQ` is preserved by the abort family (rollback,
denied, forceAbort — all land in `abortState`): the undo
fold restores, per key, the aborting transaction's first
before-image, which by the first-before component is
exactly the effective lookup with that transaction's
pending entries removed; keys the write set does not touch
keep their pre-state value, and the aborting transaction
has no pending entry on them. -/
theorem invQ_abort {s : State} {tx : TxId} {info : TxInfo}
    (hTx : s.txs tx = some info) (hPhase : info.phase = .Active)
    {ss : SpecState} (hInv : InvC s ss) :
    InvQ (abortState s tx info) (specWithout ss tx) := by
  obtain ⟨hFresh, hCoh, hKeys, hFirst⟩ := hInv.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w infow hw
    show w.toNat < (abortState s tx info).nextTxId.toNat
    rw [abortState_nextTxId]
    by_cases hwA : w = tx
    · rw [hwA]; exact hFresh tx info hTx
    · have hne : (abortState s tx info).txs w = s.txs w :=
        abortState_txs_ne hwA
      rw [hne] at hw
      exact hFresh w infow hw
  · intro k
    rw [abortState_content]
    have hgo : ∀ k' we, (info.writeSet.filter
          (fun e => e.key == k')).head? = some we →
        we.before = contentLookup (effContent (specWithout ss tx)) k' :=
      fun k' we h => hFirst tx info hTx hPhase k' we h
    rw [lookup_abortFold
      (fun k => contentLookup (effContent (specWithout ss tx)) k)
      info.writeSet s.content k hgo]
    cases hhead : (info.writeSet.filter (fun e => e.key == k)).head? with
    | some we => rfl
    | none =>
      have hno : ∀ e ∈ ss.pending, ¬ (e.1 = tx ∧ e.2.1 = k) := by
        intro e he hcon
        have hmem : e ∈ pendOf ss tx :=
          List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hcon.1⟩
        have hkmem : k ∈ (pendOf ss tx).map (fun e => e.2.1) :=
          List.mem_map.mpr ⟨e, hmem, hcon.2⟩
        rw [hKeys tx info hTx hPhase] at hkmem
        obtain ⟨we', hwe'mem, hwe'key⟩ := List.mem_map.mp hkmem
        have hwe'mem' : we' ∈ info.writeSet.filter
              (fun e => e.key == k) :=
          List.mem_filter.mpr ⟨hwe'mem, beq_iff_eq.mpr hwe'key⟩
        cases hfil : info.writeSet.filter (fun e => e.key == k) with
        | nil =>
          rw [hfil] at hwe'mem'
          simp at hwe'mem'
        | cons x xs =>
          rw [hfil] at hhead
          simp at hhead
      show contentLookup s.content k =
        contentLookup (effContent (specWithout ss tx)) k
      rw [effLookup_without_of_no_pending hno]
      exact hCoh k
  · intro w infow hw hphw
    by_cases hwA : w = tx
    · have hph : infow.phase = .Aborted := by
        rw [hwA] at hw
        exact phase_abortState_self hTx hw
      rw [hph] at hphw
      cases hphw
    · have hne : (abortState s tx info).txs w = s.txs w :=
        abortState_txs_ne hwA
      rw [hne] at hw
      have hpend : pendOf (specWithout ss tx) w = pendOf ss w := by
        show (ss.pending.filter (fun e => !(e.1 == tx))).filter
            (fun e => e.1 == w) = ss.pending.filter (fun e => e.1 == w)
        exact filter_not_filter_pend hwA _
      rw [hpend]
      exact hKeys w infow hw hphw
  · intro w infow hw hphw k₀ we hhead
    by_cases hwA : w = tx
    · have hph : infow.phase = .Aborted := by
        rw [hwA] at hw
        exact phase_abortState_self hTx hw
      rw [hph] at hphw
      cases hphw
    · have hne : (abortState s tx info).txs w = s.txs w :=
        abortState_txs_ne hwA
      rw [hne] at hw
      have hno : ∀ e ∈ (specWithout ss w).pending,
          ¬ (e.1 = tx ∧ e.2.1 = k₀) := by
        intro e he hcon
        have he_pend : e ∈ ss.pending := (List.mem_filter.mp he).1
        have hwe1 : we ∈ infow.writeSet :=
          (List.mem_filter.mp (List.mem_of_head? hhead)).1
        have hwe2 : we.key = k₀ :=
          beq_iff_eq.mp (List.mem_filter.mp (List.mem_of_head? hhead)).2
        have hkmem : k₀ ∈ (pendOf ss w).map (fun e => e.2.1) := by
          rw [hKeys w infow hw hphw]
          exact List.mem_map.mpr ⟨we, hwe1, hwe2⟩
        obtain ⟨e', he'pendof, he'key⟩ := List.mem_map.mp hkmem
        have he'pend : e' ∈ ss.pending :=
          (List.mem_filter.mp he'pendof).1
        have he'w : e'.1 = w :=
          beq_iff_eq.mp (List.mem_filter.mp he'pendof).2
        have hsingle : e.1 = e'.1 :=
          invR_single_writer hInv.1 he_pend he'pend
            (by rw [hcon.2, he'key])
        rw [hcon.1, he'w] at hsingle
        exact hwA hsingle.symm
      have hRHS : contentLookup
            (effContent (specWithout (specWithout ss tx) w)) k₀ =
          contentLookup (effContent (specWithout ss w)) k₀ := by
        rw [specWithout_specWithout ss tx w]
        exact effLookup_without_of_no_pending hno
      rw [hRHS]
      exact hFirst w infow hw hphw k₀ we hhead

/-- `InvQ` is preserved by commit: the content does not
move, and the speculative commit reduct has the same
effective content by `effLookup_commit_eq`; the committing
transaction's correspondence obligations end with its
phase. -/
theorem invQ_commit {s : State} {tx : TxId} {info : TxInfo}
    (hTx : s.txs tx = some info) (hPhase : info.phase = .Active)
    {ss : SpecState} (hInv : InvC s ss) :
    InvQ (commitState s tx info) (specStep ss (.commit tx)) := by
  obtain ⟨hFresh, hCoh, hKeys, hFirst⟩ := hInv.2
  have hSingle : ∀ e ∈ ss.pending, ∀ e' ∈ ss.pending,
      e.2.1 = e'.2.1 → e.1 = e'.1 :=
    fun e he e' he' hk => invR_single_writer hInv.1 he he' hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w infow hw
    show w.toNat < (commitState s tx info).nextTxId.toNat
    rw [commitState_nextTxId]
    by_cases hwA : w = tx
    · rw [hwA]; exact hFresh tx info hTx
    · have hne : (commitState s tx info).txs w = s.txs w :=
        commitState_txs_ne hwA
      rw [hne] at hw
      exact hFresh w infow hw
  · intro k
    rw [commitState_content, effLookup_commit_eq hSingle k]
    exact hCoh k
  · intro w infow hw hphw
    by_cases hwA : w = tx
    · have hph : infow.phase = .Committed := by
        rw [hwA] at hw
        exact phase_commitState_self hTx hw
      rw [hph] at hphw
      cases hphw
    · have hne : (commitState s tx info).txs w = s.txs w :=
        commitState_txs_ne hwA
      rw [hne] at hw
      have hpend : pendOf (specStep ss (.commit tx)) w =
          pendOf ss w := by
        show (specStep ss (.commit tx)).pending.filter
            (fun e => e.1 == w) = ss.pending.filter (fun e => e.1 == w)
        rw [specStep_commit_pending]
        exact filter_not_filter_pend hwA _
      rw [hpend]
      exact hKeys w infow hw hphw
  · intro w infow hw hphw k₀ we hhead
    by_cases hwA : w = tx
    · have hph : infow.phase = .Committed := by
        rw [hwA] at hw
        exact phase_commitState_self hTx hw
      rw [hph] at hphw
      cases hphw
    · have hne : (commitState s tx info).txs w = s.txs w :=
        commitState_txs_ne hwA
      rw [hne] at hw
      have hSingleW : ∀ e ∈ (specWithout ss w).pending,
          ∀ e' ∈ (specWithout ss w).pending,
          e.2.1 = e'.2.1 → e.1 = e'.1 :=
        fun e he e' he' hk =>
          hSingle e (List.mem_filter.mp he).1 e'
            (List.mem_filter.mp he').1 hk
      have hRHS : contentLookup
            (effContent (specWithout (specStep ss (.commit tx)) w)) k₀ =
          contentLookup (effContent (specWithout ss w)) k₀ := by
        rw [specWithout_commit ss (Ne.symm hwA)]
        exact effLookup_commit_eq hSingleW k₀
      rw [hRHS]
      exact hFirst w infow hw hphw k₀ we hhead

/-- One step preserves `InvC`, and the counter stays
within the remaining budget: a `begin` consumes one unit
of budget (its id is the counter's current value, which
the budget keeps below the wrap point), and every other
step leaves the counter alone. -/
theorem invC_step {s s' : State} {l : Label} {rest : List Label}
    (hStep : Step s l s') {ss : SpecState} (hInv : InvC s ss)
    (hBud : s.nextTxId.toNat + (rest.length + 1) <
      18446744073709551616) :
    InvC s' (specStep ss l) ∧
      s'.nextTxId.toNat + rest.length < 18446744073709551616 := by
  have hR' : InvR s' (specStep ss l) := invR_step hStep hInv.1
  cases l with
  | begin tx =>
    cases hStep
    refine ⟨⟨hR', ?_⟩, ?_⟩
    · rw [specStep_begin]
      exact invQ_begin hInv (by omega)
    · show (s.nextTxId + 1).toNat + rest.length <
        18446744073709551616
      rw [uint64_succ_toNat (show s.nextTxId.toNat + 1 <
        18446744073709551616 by omega)]
      omega
  | get tx k res =>
    obtain ⟨info, hTx, hPhase, hLock, rfl⟩ := getOk_post hStep
    refine ⟨⟨hR', ?_⟩, ?_⟩
    · rw [specStep_get]
      exact invQ_quiet_setTx rfl rfl rfl hTx hPhase
        (noteLock_writeSet info k)
        (by rw [noteLock_phase]; exact hPhase) hInv.2
    · show s.nextTxId.toNat + rest.length < 18446744073709551616
      omega
  | put tx k v =>
    obtain ⟨info, hTx, hPhase, hLock, rfl⟩ := putOk_post hStep
    refine ⟨⟨hR', ?_⟩, ?_⟩
    · rw [specStep_put]
      refine invQ_write (b := contentLookup s.content k) ?_ ?_ ?_ hTx hPhase hLock ?_ ?_
        (writePostInfo_phase s hPhase) hInv
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    · show s.nextTxId.toNat + rest.length < 18446744073709551616
      omega
  | delete tx k =>
    obtain ⟨info, hTx, hPhase, hLock, _, rfl⟩ := deleteOk_post hStep
    refine ⟨⟨hR', ?_⟩, ?_⟩
    · rw [specStep_delete]
      refine invQ_write (b := contentLookup s.content k) ?_ ?_ ?_ hTx hPhase hLock ?_ ?_
        (writePostInfo_phase s hPhase) hInv
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    · show s.nextTxId.toNat + rest.length < 18446744073709551616
      omega
  | deleteNotFound tx k =>
    obtain ⟨info, hTx, hPhase, hLock, _, rfl, -, -, -, -, -⟩ :=
      deleteMissing_post hStep
    refine ⟨⟨hR', ?_⟩, ?_⟩
    · rw [specStep_deleteNotFound]
      exact invQ_quiet_setTx rfl rfl rfl hTx hPhase
        (noteLock_writeSet info k)
        (by rw [noteLock_phase]; exact hPhase) hInv.2
    · show s.nextTxId.toNat + rest.length < 18446744073709551616
      omega
  | scan tx a b res =>
    obtain ⟨_, info, hTx, hPhase, hLock, rfl⟩ := scanOk_post hStep
    refine ⟨⟨hR', ?_⟩, ?_⟩
    · rw [specStep_scan]
      exact invQ_quiet_setTx rfl rfl rfl hTx hPhase
        (foldl_noteLock_writeSet _ info)
        (by rw [foldl_noteLock_phase]; exact hPhase) hInv.2
    · show s.nextTxId.toNat + rest.length < 18446744073709551616
      omega
  | commit tx =>
    cases hStep with
    | commit hTx hPhase =>
      refine ⟨⟨hR', ?_⟩, ?_⟩
      · exact invQ_commit hTx hPhase hInv
      · rw [commitState_nextTxId]
        omega
  | rollback tx =>
    cases hStep with
    | rollback hTx hPhase =>
      refine ⟨⟨hR', ?_⟩, ?_⟩
      · rw [(specStep_abort ss tx).1]
        exact invQ_abort hTx hPhase hInv
      · rw [abortState_nextTxId]
        omega
  | denied tx =>
    obtain ⟨info, hTx, hPhase, rfl⟩ := denied_post hStep
    refine ⟨⟨hR', ?_⟩, ?_⟩
    · rw [(specStep_abort ss tx).2.1]
      exact invQ_abort hTx hPhase hInv
    · rw [abortState_nextTxId]
      omega
  | forceAbort tx =>
    cases hStep with
    | forceAbort hTx hPhase =>
      refine ⟨⟨hR', ?_⟩, ?_⟩
      · rw [(specStep_abort ss tx).2.2]
        exact invQ_abort hTx hPhase hInv
      · rw [abortState_nextTxId]
        omega
  | flushDb =>
    cases hStep
    refine ⟨⟨hR', ?_⟩, ?_⟩
    · rw [specStep_flushDb]
      exact hInv.2
    · show s.nextTxId.toNat + rest.length < 18446744073709551616
      omega
  | flushWal =>
    cases hStep
    refine ⟨⟨hR', ?_⟩, ?_⟩
    · rw [specStep_flushWal]
      exact hInv.2
    · show s.nextTxId.toNat + rest.length < 18446744073709551616
      omega
  | checkpoint =>
    cases hStep
    refine ⟨⟨hR', ?_⟩, ?_⟩
    · rw [specStep_checkpoint]
      exact hInv.2
    · show s.nextTxId.toNat + rest.length < 18446744073709551616
      omega

/-- `InvC` over a whole execution, with the no-wrap budget
threaded through: induction on `Execution`, the
speculative state folded alongside. -/
theorem invC_execution {s s' : State} {tr : List Label}
    (h : Execution s tr s') :
    ∀ {ss : SpecState}, InvC s ss →
      s.nextTxId.toNat + tr.length < 18446744073709551616 →
      InvC s' (tr.foldl specStep ss) := by
  induction h with
  | nil =>
    intro ss hInv _
    exact hInv
  | cons hStep _ ih =>
    intro ss hInv hBud
    obtain ⟨hInv', hBud'⟩ := invC_step hStep hInv hBud
    exact ih hInv' hBud'

/-- The bounded strongest-true form of the module's
headline coherence statement: over executions whose
length satisfies the no-wrap bound `tr.length + 1 < 2^64`
— exactly the antecedent Round 7 adopted for Theorem B —
the model's operational content agrees, at every key, with
the effective content of the speculative fold.  The bound
is what the falsified unbounded statement lacked: it keeps
`Step.begin` from ever reusing a live transaction id, so
the pending ↔ write-set correspondence on which coherence
rests is never broken. -/
theorem contentLookup_of_execution_of_length_lt {init : Content}
    {tr : List Label} {s : State}
    (h : Execution (initialState init) tr s)
    (hLen : tr.length + 1 < 18446744073709551616) (k : Key) :
    contentLookup s.content k =
      contentLookup (effContent (specEval init tr)) k := by
  have hBud : (initialState init).nextTxId.toNat + tr.length <
      18446744073709551616 := by
    show (1 : Nat) + tr.length < 18446744073709551616
    omega
  have hInv := invC_execution h (invC_initial init) hBud
  exact hInv.2.2.1 k

end JomoDB.Proofs

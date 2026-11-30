/-
Stage 4 — Tx discipline audit, items 1+2 (TODO-PROOF.md,
Stage 4): the Get / Put / Delete paths of `JomoDB/Tx.lean`,
proved at the level of the Stage 0 model (`Proofs/Model.lean`)
on top of the Stage 3 lock theory (`Proofs/LockManager.lean`).

WHAT THIS MODULE PROVES (model level).

  * Hold-to-end over executions (`holder_persists_execution`):
    if a transaction holds a key in state `s` and an execution
    `Execution s tr s'` contains NO label that ends that
    transaction (no `.commit tx`, `.rollback tx`, `.denied tx`
    or `.forceAbort tx` — note a denied step by `tx` is exactly
    an ending step for `tx`, since denial runs the abort
    procedure), then the transaction still holds the key in
    `s'`, with the same mode or with Shared upgraded to
    Exclusive by its own later acquisition. The proof is by
    induction on `Execution`; the single-step lemma
    (`step_holder_preserves`) case-splits on `Step`: ending
    steps by OTHER transactions act through
    `Model.lockReleaseAll`, which is pointwise the identity on
    `tx`'s entries (`lockReleaseAll_other`, Stage 3), and
    acquisition steps act through `Model.lockAcquire`, which
    never removes a holder (`lockAcquire_holder` below: other
    transactions' entries are untouched; the holder's own
    entries are updated in place, Shared → Exclusive at most).

  * Write-ahead characterisation of the write steps
    (`putOk_post`, `deleteOk_post`): inversion lemmas stating
    the post-state EXACTLY. For `putOk` the appended record is
    `updRecord tx info k (contentLookup s.content k) (some v)`
    — the before-image is the PRE-state lookup, read under the
    lock, and the record is in the WAL of the post-state whose
    content is already updated: the model's single atomic step
    contains append-before-apply, which is the write-ahead
    order the code audit (below) confirms line by line.

  * Denial is exactly the abort procedure (`denied_post`):
    every step labelled `.denied tx` lands in
    `abortState s tx info`, the single state function Stage 6
    reasons about. `deleteMissing_post` pins the lock-only
    step: content, WAL, write set and chain head unchanged;
    only the locks and `lockKeys` move.

  * Point-of-acquisition holdings (`getOk_holds`,
    `putOk_holds_x`): after a granted Get the reader holds the
    key Shared or (already) Exclusive; after a granted Put the
    writer holds it Exclusive.

WHAT IS AUDITED, NOT PROVED HERE (code level; see the Stage 4
entries in TODO-PROOF.md for the full audit text). The IO
sequencing inside one model step — `checkUsable` first,
argument validation next (with `Tx.put`'s
`absoluteMaxValueSize` check BEFORE the lock at Tx.lean:224,
and its per-leaf limit check AFTER the lock at Tx.lean:244,
leaving the transaction active and holding the lock, as
recorded in Model.lean's step-relation comment), the lock
before the before-image read, `appendRecord` before the tree
apply, the write-set push between them, and
`abortTransaction` on every error path except Get's NotFound
and Delete's absent-key NotFound — is verified by inspection
of `JomoDB/Tx.lean`; the theorems above are about the model
states those sequences produce. `Tx.acquireLock` records a
key in `lockKeys` only on success and only on first
acquisition (Tx.lean:90–94), matching `Model.noteLock`; a
failed `tryAcquire` changes no lock state, which is Stage 3's
`acquireTable_denied` at the manager level.
-/
import Proofs.Model
import Proofs.LockManager

namespace JomoDB.Proofs

open JomoDB
open JomoDB.Proofs.Model

-- ------------------------------------------------------------------
-- Ending labels.
-- ------------------------------------------------------------------

/-- Whether label `l` ends transaction `tx`: its commit, its
rollback, a no-wait denial of one of its steps (denial runs
the abort procedure, so it ends the requester), or a forced
abort of it. Labels not listed never end any transaction. -/
def labelEndsTx (tx : TxId) (l : Label) : Prop :=
  match l with
  | .commit t => t = tx
  | .rollback t => t = tx
  | .denied t => t = tx
  | .forceAbort t => t = tx
  | _ => False

/-- The mode relation of hold-to-end is transitive: a mode is
preserved, or upgraded Shared → Exclusive, at each step, and
the composite is again preservation-or-one-upgrade. -/
theorem modeStep_trans {m m' m'' : LockMode}
    (h₁ : m' = m ∨ (m = .Shared ∧ m' = .Exclusive))
    (h₂ : m'' = m' ∨ (m' = .Shared ∧ m'' = .Exclusive)) :
    m'' = m ∨ (m = .Shared ∧ m'' = .Exclusive) := by
  rcases h₁ with rfl | ⟨rfl, rfl⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨h, -⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd h (by decide)

-- ------------------------------------------------------------------
-- What one `lockAcquire` does to an existing holding.
-- ------------------------------------------------------------------

/-- Per-key core: a holder entry survives `listAcquire`, with
its mode preserved or upgraded Shared → Exclusive (the
in-place update of `updEntry`; entries of other transactions
are untouched because `updEntry` rewrites only self entries
of the ACQUIRER, and the entry here is the HOLDER's). -/
theorem listAcquire_holder {hs : List (TxId × LockMode)}
    {a tx : TxId} {mode m : LockMode} (h : (tx, m) ∈ hs) :
    ∃ m', (tx, m') ∈ listAcquire hs a mode ∧
      (m' = m ∨ (m = .Shared ∧ m' = .Exclusive)) := by
  unfold listAcquire
  by_cases hself : hs.any (fun p => p.1 == a) = true
  · rw [if_pos hself]
    refine ⟨(updEntry a mode (tx, m)).2,
      List.mem_map.mpr ⟨(tx, m), h, ?_⟩, ?_⟩
    · -- The image entry is `(tx, its mode)`: its first
      -- component is `tx` by `updEntry_fst`.
      have hf : (updEntry a mode (tx, m)).1 = tx := updEntry_fst a mode (tx, m)
      exact Prod.ext hf rfl
    · by_cases ht : (tx == a) = true
      · rcases mode with _ | _
        · have : updEntry a .Shared (tx, m) = (tx, m) := updEntry_shared a (tx, m)
          rw [this]; exact Or.inl rfl
        · have hup : updEntry a .Exclusive (tx, m) = (tx, .Exclusive) := by
            unfold updEntry
            simp [ht]
          rw [hup]
          rcases m with _ | _
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl rfl
      · have htf : (tx == a) = false := by
          cases e : (tx == a) with
          | true => exact absurd e ht
          | false => rfl
        have : updEntry a mode (tx, m) = (tx, m) := by
          unfold updEntry; simp [htf]
        rw [this]; exact Or.inl rfl
  · rw [if_neg hself]
    exact ⟨m, List.mem_append_left _ h, Or.inl rfl⟩

/-- A holding survives any single granted acquire, by anyone,
on any key: at other keys the holder list is unchanged; at
the acquired key it is `listAcquire`. -/
theorem lockAcquire_holder {locks : LockTable} {a tx : TxId}
    {k k' : Key} {mode m : LockMode}
    (h : (tx, m) ∈ holders locks k) :
    ∃ m', (tx, m') ∈ holders (lockAcquire locks a k' mode) k ∧
      (m' = m ∨ (m = .Shared ∧ m' = .Exclusive)) := by
  by_cases hkk : k = k'
  · subst hkk
    rw [lockAcquire_holders_self]
    exact listAcquire_holder h
  · have hkf : (k == k') = false := by simp [hkk]
    rw [lockAcquire_holders_other hkf]
    exact ⟨m, h, Or.inl rfl⟩

/-- A scan's fold of shared acquires preserves holdings, step
by step (the fold is over the returned entries; the acquirer
and mode are fixed). -/
theorem lockAcquire_foldl_holder {es : List (Key × Value)}
    {a tx : TxId} {k : Key} :
    ∀ {locks : LockTable} {m : LockMode},
      (tx, m) ∈ holders locks k →
      ∃ m', (tx, m') ∈ holders
          (es.foldl (fun ls e => lockAcquire ls a e.1 .Shared) locks) k ∧
        (m' = m ∨ (m = .Shared ∧ m' = .Exclusive)) := by
  induction es with
  | nil => intro locks m h; exact ⟨m, h, Or.inl rfl⟩
  | cons e es ih =>
    intro locks m h
    obtain ⟨m', hm', hmode⟩ := lockAcquire_holder h
    obtain ⟨m'', hm'', hmode2⟩ := ih hm'
    exact ⟨m'', hm'', modeStep_trans hmode hmode2⟩

-- ------------------------------------------------------------------
-- The lock effect of the abort / commit state functions.
-- ------------------------------------------------------------------

/-- `abortState` releases exactly the aborting transaction's
locks, over the pre-state table (the optional Abort append
touches only the WAL). -/
theorem abortState_locks (s : State) (tx : TxId) (info : TxInfo)
    (k : Key) :
    holders (abortState s tx info).locks k =
      holders (lockReleaseAll s.locks tx) k := by
  unfold abortState
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [he, appendFor, setTx, lockReleaseAll, holders]

/-- `commitState` releases exactly the committing
transaction's locks, over the pre-state table. -/
theorem commitState_locks (s : State) (tx : TxId) (info : TxInfo)
    (k : Key) :
    holders (commitState s tx info).locks k =
      holders (lockReleaseAll s.locks tx) k := by
  unfold commitState
  by_cases he : info.writeSet.isEmpty = true <;>
    simp [he, appendFor, setTx, lockReleaseAll, holders]

-- ------------------------------------------------------------------
-- Hold-to-end: one step, then executions.
-- ------------------------------------------------------------------

/-- One step that does not end `tx` preserves every holding
of `tx`, up to its own Shared → Exclusive upgrade. Ending
steps of OTHER transactions act through `lockReleaseAll` by
that transaction; every other step either leaves the lock
table alone or acquires. -/
theorem step_holder_preserves {s s' : State} {l : Label}
    {tx : TxId} {k : Key} {m : LockMode}
    (hStep : Step s l s') (hEnd : ¬ labelEndsTx tx l)
    (hHold : (tx, m) ∈ holders s.locks k) :
    ∃ m', (tx, m') ∈ holders s'.locks k ∧
      (m' = m ∨ (m = .Shared ∧ m' = .Exclusive)) := by
  cases hStep with
  | begin => exact ⟨m, hHold, Or.inl rfl⟩
  | getOk _ _ _ => exact lockAcquire_holder hHold
  | getDenied _ _ _ =>
    have ha : _ ≠ tx := hEnd
    rw [abortState_locks]
    exact ⟨m, (lockReleaseAll_other ha).mpr hHold, Or.inl rfl⟩
  | putOk _ _ _ => exact lockAcquire_holder hHold
  | putDenied _ _ _ =>
    have ha : _ ≠ tx := hEnd
    rw [abortState_locks]
    exact ⟨m, (lockReleaseAll_other ha).mpr hHold, Or.inl rfl⟩
  | deleteOk _ _ _ _ => exact lockAcquire_holder hHold
  | deleteMissing _ _ _ _ => exact lockAcquire_holder hHold
  | deleteDenied _ _ _ =>
    have ha : _ ≠ tx := hEnd
    rw [abortState_locks]
    exact ⟨m, (lockReleaseAll_other ha).mpr hHold, Or.inl rfl⟩
  | scanOk _ _ _ => exact lockAcquire_foldl_holder hHold
  | scanDenied _ _ _ =>
    have ha : _ ≠ tx := hEnd
    rw [abortState_locks]
    exact ⟨m, (lockReleaseAll_other ha).mpr hHold, Or.inl rfl⟩
  | commit _ _ =>
    have ha : _ ≠ tx := hEnd
    rw [commitState_locks]
    exact ⟨m, (lockReleaseAll_other ha).mpr hHold, Or.inl rfl⟩
  | rollback _ _ =>
    have ha : _ ≠ tx := hEnd
    rw [abortState_locks]
    exact ⟨m, (lockReleaseAll_other ha).mpr hHold, Or.inl rfl⟩
  | forceAbort _ _ =>
    have ha : _ ≠ tx := hEnd
    rw [abortState_locks]
    exact ⟨m, (lockReleaseAll_other ha).mpr hHold, Or.inl rfl⟩
  | flushDb => exact ⟨m, hHold, Or.inl rfl⟩
  | flushWal => exact ⟨m, hHold, Or.inl rfl⟩
  | checkpoint _ _ => exact ⟨m, hHold, Or.inl rfl⟩

/-- THE headline of Stage 4 items 1+2: hold-to-end over
executions. If `tx` holds `k` in `s` and no label of the
execution ends `tx`, then `tx` still holds `k` in the final
state — same mode, or Shared upgraded to Exclusive by `tx`'s
own later acquisition. In particular a holding is removed
only by a step that ends its holder (commit, rollback,
denial, forced abort — all of which run `lockReleaseAll` on
exactly that transaction, or the commit/abort state functions
built on it). -/
theorem holder_persists_execution {s s' : State}
    {tr : List Label} {tx : TxId} {k : Key}
    (hExec : Execution s tr s') :
    ∀ (hNoEnd : ∀ l ∈ tr, ¬ labelEndsTx tx l) (m : LockMode),
      (tx, m) ∈ holders s.locks k →
      ∃ m', (tx, m') ∈ holders s'.locks k ∧
        (m' = m ∨ (m = .Shared ∧ m' = .Exclusive)) := by
  induction hExec with
  | nil => intro _ m h; exact ⟨m, h, Or.inl rfl⟩
  | cons hStep hRest ih =>
    intro hNoEnd m hHold
    have hHead : ¬ labelEndsTx tx _ :=
      hNoEnd _ List.mem_cons_self
    obtain ⟨m', hm', hmode⟩ := step_holder_preserves hStep hHead hHold
    obtain ⟨m'', hm'', hmode2⟩ :=
      ih (fun l hl => hNoEnd l (List.mem_cons_of_mem _ hl)) m' hm'
    exact ⟨m'', hm'', modeStep_trans hmode hmode2⟩

-- ------------------------------------------------------------------
-- Write-ahead characterisation of the write steps.
-- ------------------------------------------------------------------

/-- Inversion for `Step.putOk`: the post-state is EXACTLY the
pre-state with the exclusive lock acquired, the Update record
appended — its before-image the PRE-state lookup
(`contentLookup s.content k`), i.e. the image read under the
lock before the apply, and the record present in the
post-state WAL whose content is already updated: append
before apply, the write-ahead order — the content set to
`v`, and `tx`'s info updated with the write-set entry (same
before-image) and the chain head at the pre-state WAL's byte
length. -/
theorem putOk_post {s s' : State} {tx : TxId} {k : Key}
    {v : Value} (h : Step s (.put tx k v) s') :
    ∃ info, s.txs tx = some info ∧ info.phase = .Active ∧
      canAcquire s.locks tx k .Exclusive = true ∧
      s' = setTx
        { s with
          locks := lockAcquire s.locks tx k .Exclusive
          wal := s.wal ++ [updRecord tx info k
            (contentLookup s.content k) (some v)]
          content := contentSet s.content k v }
        tx
        { noteLock info k with
          writeSet := info.writeSet ++
            [{ key := k, before := contentLookup s.content k }]
          lastLsn := (walByteLength s.wal).toUInt64 } := by
  cases h with
  | putOk hTx hPhase hLock =>
    exact ⟨_, hTx, hPhase, hLock, rfl⟩

/-- Inversion for `Step.deleteOk`: as `putOk_post`, with
`after := none` and the content erased. The deleted key was
present in the pre-state. -/
theorem deleteOk_post {s s' : State} {tx : TxId} {k : Key}
    (h : Step s (.delete tx k) s') :
    ∃ info, s.txs tx = some info ∧ info.phase = .Active ∧
      canAcquire s.locks tx k .Exclusive = true ∧
      (contentLookup s.content k).isSome = true ∧
      s' = setTx
        { s with
          locks := lockAcquire s.locks tx k .Exclusive
          wal := s.wal ++ [updRecord tx info k
            (contentLookup s.content k) none]
          content := contentErase s.content k }
        tx
        { noteLock info k with
          writeSet := info.writeSet ++
            [{ key := k, before := contentLookup s.content k }]
          lastLsn := (walByteLength s.wal).toUInt64 } := by
  cases h with
  | deleteOk hTx hPhase hLock hPresent =>
    exact ⟨_, hTx, hPhase, hLock, hPresent, rfl⟩

/-- Denial steps are exactly `abortState`: any step labelled
`.denied tx` (a denied Get, Put, Delete — or Scan) lands in
the abort state of the pre-state, with no other effect. This
is the form Stage 6 consumes: one state function for every
denial. -/
theorem denied_post {s s' : State} {tx : TxId}
    (h : Step s (.denied tx) s') :
    ∃ info, s.txs tx = some info ∧ info.phase = .Active ∧
      s' = abortState s tx info := by
  cases h with
  | getDenied hTx hPhase _ => exact ⟨_, hTx, hPhase, rfl⟩
  | putDenied hTx hPhase _ => exact ⟨_, hTx, hPhase, rfl⟩
  | deleteDenied hTx hPhase _ => exact ⟨_, hTx, hPhase, rfl⟩
  | scanDenied hTx hPhase _ => exact ⟨_, hTx, hPhase, rfl⟩

/-- `noteLock` touches only `lockKeys`: write set, chain head
and phase are preserved (used by `deleteMissing_post`). -/
theorem noteLock_writeSet (info : TxInfo) (k : Key) :
    (noteLock info k).writeSet = info.writeSet := by
  unfold noteLock; split <;> rfl

theorem noteLock_lastLsn (info : TxInfo) (k : Key) :
    (noteLock info k).lastLsn = info.lastLsn := by
  unfold noteLock; split <;> rfl

theorem noteLock_phase (info : TxInfo) (k : Key) :
    (noteLock info k).phase = info.phase := by
  unfold noteLock; split <;> rfl

/-- The lock-only step: `Step.deleteMissing` (Delete of an
absent key) changes ONLY the locks and `tx`'s `lockKeys` —
content, WAL, write set and chain head are the pre-state's,
and the transaction's phase stays Active (it continues).
This pins the model's counterpart of the code's absent-key
path (Tx.lean:313–317: lock held, nothing logged,
`Error.NotFound` returned). -/
theorem deleteMissing_post {s s' : State} {tx : TxId} {k : Key}
    (h : Step s (.deleteNotFound tx k) s') :
    ∃ info, s.txs tx = some info ∧ info.phase = .Active ∧
      canAcquire s.locks tx k .Exclusive = true ∧
      contentLookup s.content k = none ∧
      s' = setTx { s with locks := lockAcquire s.locks tx k .Exclusive }
        tx (noteLock info k) ∧
      s'.content = s.content ∧ s'.wal = s.wal ∧
      (noteLock info k).writeSet = info.writeSet ∧
      (noteLock info k).lastLsn = info.lastLsn ∧
      (noteLock info k).phase = info.phase := by
  cases h with
  | deleteMissing hTx hPhase hLock hAbsent =>
    exact ⟨_, hTx, hPhase, hLock, hAbsent, rfl, rfl, rfl,
      noteLock_writeSet _ _, noteLock_lastLsn _ _, noteLock_phase _ _⟩

-- ------------------------------------------------------------------
-- Point-of-acquisition holdings.
-- ------------------------------------------------------------------

/-- After its own granted Shared acquire, a transaction holds
the key — Shared if it was not a holder, or with its previous
mode (Shared or Exclusive) if it was: a Shared request never
downgrades and never duplicates (`listAcquire`'s in-place
branch with `updEntry … .Shared` the identity). -/
theorem lockAcquire_self_shared (locks : LockTable) (tx : TxId)
    (k : Key) :
    (tx, .Shared) ∈ holders (lockAcquire locks tx k .Shared) k ∨
    (tx, .Exclusive) ∈ holders (lockAcquire locks tx k .Shared) k := by
  rw [lockAcquire_holders_self]
  unfold listAcquire
  by_cases hself : (holders locks k).any (fun p => p.1 == tx) = true
  · rw [if_pos hself]
    obtain ⟨p, hp, hpt⟩ := List.any_eq_true.mp hself
    rcases p with ⟨pid, pmode⟩
    have hpid : pid = tx := by simpa using hpt
    rw [hpid] at hp
    have hmem : updEntry tx .Shared (tx, pmode) ∈
        (holders locks k).map (updEntry tx .Shared) :=
      List.mem_map.mpr ⟨(tx, pmode), hp, rfl⟩
    rw [updEntry_shared] at hmem
    rcases pmode with _ | _
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rw [if_neg hself]
    exact Or.inl (List.mem_append_right _ (by simp))

/-- After its own granted Exclusive acquire, a transaction
holds the key Exclusive: appended if it was not a holder,
upgraded in place if it was (`updEntry … .Exclusive`). -/
theorem lockAcquire_self_exclusive (locks : LockTable)
    (tx : TxId) (k : Key) :
    (tx, .Exclusive) ∈ holders (lockAcquire locks tx k .Exclusive) k := by
  rw [lockAcquire_holders_self]
  unfold listAcquire
  by_cases hself : (holders locks k).any (fun p => p.1 == tx) = true
  · rw [if_pos hself]
    obtain ⟨p, hp, hpt⟩ := List.any_eq_true.mp hself
    rcases p with ⟨pid, pmode⟩
    have hpid : pid = tx := by simpa using hpt
    rw [hpid] at hp
    have hmem : updEntry tx .Exclusive (tx, pmode) ∈
        (holders locks k).map (updEntry tx .Exclusive) :=
      List.mem_map.mpr ⟨(tx, pmode), hp, rfl⟩
    have hup : updEntry tx .Exclusive (tx, pmode) = (tx, .Exclusive) := by
      unfold updEntry
      simp
    rwa [hup] at hmem
  · rw [if_neg hself]
    exact List.mem_append_right _ (by simp)

/-- After a granted Get step, the reader holds the key,
Shared or Exclusive. -/
theorem getOk_holds {s s' : State} {tx : TxId} {k : Key}
    {res : Option Value} (h : Step s (.get tx k res) s') :
    (tx, .Shared) ∈ holders s'.locks k ∨
    (tx, .Exclusive) ∈ holders s'.locks k := by
  cases h with
  | getOk _ _ _ => exact lockAcquire_self_shared s.locks tx k

/-- After a granted Put step, the writer holds the key
Exclusive. -/
theorem putOk_holds_x {s s' : State} {tx : TxId} {k : Key}
    {v : Value} (h : Step s (.put tx k v) s') :
    (tx, .Exclusive) ∈ holders s'.locks k := by
  cases h with
  | putOk _ _ _ => exact lockAcquire_self_exclusive s.locks tx k

end JomoDB.Proofs

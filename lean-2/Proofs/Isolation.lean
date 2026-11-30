/-
Stage 6 — Theorem A assembly (isolation) over the interleaving model.

This module proves the ANSI REPEATABLE READ form of Theorem A from the
model's own `Step` relation (`Proofs/Model.lean`).  Everything is stated
over `Model`'s definitions; the only platform input is the explicit
`PlatformMutexAtomicity` antecedent of `TheoremA`.

The proof is organised around one state invariant `Inv` (Section 4)
maintained by every step of every execution from `initialState init`:

* `content` — the model's tree content, read key-by-key, is the
  speculative fold of `specEval init tr` (`committed` plus every live
  transaction's pending writes, in order);
* `consistent` — every entry of the content list carries its own key's
  lookup value (needed for the scan clause: a scan returns list
  entries, not lookups);
* `txUndo` — undoing a live transaction's write set from the
  speculative fold leaves exactly the fold with that transaction's
  pending writes removed (the before-image chain);
* `wsPending` / `wsCover` — a live transaction's write-set keys are
  exactly its pending keys;
* `writers` — every pending writer holds `Exclusive` on its key;
* `soleX` — an `Exclusive` holder is the only holder of its key.

Two statement-level qualifications are recorded by executable
counterexample / explicit hypothesis (see the end of the file):

1. `TheoremA` as literally stated is FALSE for an arbitrary initial
   content list with duplicate keys: a scan returns both entries of a
   duplicated key while `readExpected` returns the first.  The strongest
   true form carries `ContentConsistent init`.
2. Transaction ids are `UInt64` and `Step.begin` allocates
   `s.nextTxId + 1`; after `2^64` allocations the counter wraps and an
   id can be reused, which breaks the transaction-identity reading of
   non-repeatable reads.  The proved form carries the explicit
   no-reuse hypothesis `TxIdNoReuse` (automatic for any trace with
   fewer than `2^64` begins, i.e. every physically realizable one).
-/
import Proofs.RecoveryFacts

namespace JomoDB.Proofs

open JomoDB
open JomoDB.Proofs.Model
open JomoDB.Proofs.RecoveryFacts

-- ------------------------------------------------------------------
-- Section 1 — speculative content and its lookup behaviour.
-- ------------------------------------------------------------------

/-- Apply a list of pending (transaction, key, after-image) writes to
content, in order. -/
def applyPending (c : Content) (ps : List (TxId × Key × Option Value)) :
    Content :=
  ps.foldl (fun c e => contentApplyImage c e.2.1 e.2.2) c

/-- The speculative content of a `SpecState`: committed content with
every live transaction's pending writes applied in order. -/
def foldPending (ss : SpecState) : Content :=
  applyPending ss.committed ss.pending

/-- The speculative state with `tx`'s pending writes discarded (the
effect of that transaction ending). -/
def dropPending (ss : SpecState) (tx : TxId) : SpecState :=
  { ss with pending := ss.pending.filter (fun e => !(e.1 == tx)) }

/-- Undo a write set through its before-images, newest first: exactly
the fold `abortState` performs. -/
def undoContent (c : Content) (ws : List TxState.WriteEntry) : Content :=
  ws.reverse.foldl (fun c e => contentApplyImage c e.key e.before) c

/-- Lookup in an `applyPending` fold: the value of the last pending write
to the key, else the base lookup. -/
theorem lookup_applyPending (c : Content)
    (ps : List (TxId × Key × Option Value)) (k : Key) :
    contentLookup (applyPending c ps) k =
      match (ps.filter (fun e => e.2.1 == k)).getLast? with
      | some e => e.2.2
      | none => contentLookup c k := by
  induction ps generalizing c with
  | nil => simp [applyPending]
  | cons e es ih =>
    show contentLookup
        (applyPending (contentApplyImage c e.2.1 e.2.2) es) k = _
    rw [ih]
    by_cases hk : (e.2.1 == k) = true
    · have hkey : e.2.1 = k := beq_iff_eq.mp hk
      rw [List.filter_cons, hk]
      simp only [ite_true]
      rw [List.getLast?_cons]
      cases hl : (es.filter (fun e => e.2.1 == k)).getLast? with
      | none =>
        simp only [Option.getD_none]
        rw [← hkey]
        exact lookup_applyImage_self c e.2.1 e.2.2
      | some x =>
        simp only [Option.getD_some]
    · have hkf : (e.2.1 == k) = false := by
        cases h : (e.2.1 == k) <;> simp_all
      rw [List.filter_cons, hkf]
      simp only [Bool.false_eq_true, ite_false]
      have hne : k ≠ e.2.1 := by
        intro h
        have ht : (e.2.1 == k) = true := beq_iff_eq.mpr h.symm
        rw [hkf] at ht
        exact Bool.false_ne_true ht
      rw [lookup_applyImage_of_ne c e.2.1 k e.2.2 hne]

/-- The same lookup formula for `foldPending`. -/
theorem lookup_foldPending (ss : SpecState) (k : Key) :
    contentLookup (foldPending ss) k =
      match (ss.pending.filter (fun e => e.2.1 == k)).getLast? with
      | some e => e.2.2
      | none => contentLookup ss.committed k :=
  lookup_applyPending ss.committed ss.pending k

/-- Content in which every entry carries its key's lookup value.  This is
the property of a real tree content (one entry per key); it is the
extra initial-content hypothesis the literal `TheoremA` omits. -/
def ContentConsistent (c : Content) : Prop :=
  ∀ e ∈ c, contentLookup c e.1 = some e.2

/-- `contentApplyImage` preserves `ContentConsistent`. -/
theorem contentConsistent_applyImage (c : Content) (k : Key)
    (img : Option Value) (h : ContentConsistent c) :
    ContentConsistent (contentApplyImage c k img) := by
  intro e he
  cases img with
  | none =>
    have he' : e ∈ c.filter (fun e => !(e.1 == k)) := he
    rw [List.mem_filter] at he'
    have hne : e.1 ≠ k := by
      intro hek
      have := he'.2
      rw [hek] at this
      simp at this
    show contentLookup (contentErase c k) e.1 = some e.2
    rw [lookup_erase_of_ne c k e.1 hne]
    exact h e he'.1
  | some v =>
    have he' : e ∈ (k, v) :: c.filter (fun e => !(e.1 == k)) := he
    rcases List.mem_cons.mp he' with heq | hmem
    · subst heq
      exact lookup_applyImage_self c k (some v)
    · rw [List.mem_filter] at hmem
      have hne : e.1 ≠ k := by
        intro hek
        have := hmem.2
        rw [hek] at this
        simp at this
      show contentLookup (contentSet c k v) e.1 = some e.2
      rw [lookup_set_of_ne c k e.1 v hne]
      exact h e hmem.1

/-- `applyPending` preserves `ContentConsistent`. -/
theorem contentConsistent_applyPending (c : Content)
    (ps : List (TxId × Key × Option Value)) (h : ContentConsistent c) :
    ContentConsistent (applyPending c ps) := by
  induction ps generalizing c with
  | nil => exact h
  | cons e es ih =>
    exact ih _ (contentConsistent_applyImage c e.2.1 e.2.2 h)

/-- `foldPending` preserves `ContentConsistent`. -/
theorem contentConsistent_foldPending (ss : SpecState)
    (h : ContentConsistent ss.committed) :
    ContentConsistent (foldPending ss) :=
  contentConsistent_applyPending ss.committed ss.pending h

/-- Applying one image respects lookup equality of the input. -/
theorem lookup_applyImage_congr (c₁ c₂ : Content) (k : Key)
    (img : Option Value)
    (h : ∀ j, contentLookup c₁ j = contentLookup c₂ j) :
    ∀ j, contentLookup (contentApplyImage c₁ k img) j =
      contentLookup (contentApplyImage c₂ k img) j := by
  intro j
  by_cases hjk : j = k
  · rw [hjk]
    rw [lookup_applyImage_self, lookup_applyImage_self]
  · rw [lookup_applyImage_of_ne c₁ k j img hjk,
        lookup_applyImage_of_ne c₂ k j img hjk]
    exact h j

/-- A `foldl` of image applications respects lookup equality of its seed. -/
theorem lookup_foldl_applyImage_congr (l : List TxState.WriteEntry)
    (c₁ c₂ : Content)
    (h : ∀ k, contentLookup c₁ k = contentLookup c₂ k) :
    ∀ k, contentLookup (l.foldl (fun c e => contentApplyImage c e.key e.before) c₁) k =
      contentLookup (l.foldl (fun c e => contentApplyImage c e.key e.before) c₂) k := by
  induction l generalizing c₁ c₂ with
  | nil => exact h
  | cons e es ih =>
    exact ih _ _ (lookup_applyImage_congr c₁ c₂ e.key e.before h)

/-- Undo respects lookup equality of its input. -/
theorem lookup_undoContent_congr (c₁ c₂ : Content)
    (ws : List TxState.WriteEntry)
    (h : ∀ k, contentLookup c₁ k = contentLookup c₂ k) :
    ∀ k, contentLookup (undoContent c₁ ws) k =
      contentLookup (undoContent c₂ ws) k :=
  lookup_foldl_applyImage_congr ws.reverse c₁ c₂ h


-- ------------------------------------------------------------------
-- Section 2 — lock-table facts.
-- ------------------------------------------------------------------

/-- Holder list after a lock acquisition, at an arbitrary key. -/
theorem holders_lockAcquire_eq (l : LockTable) (tx : TxId) (k : Key)
    (mode : LockMode) (k' : Key) :
    holders (lockAcquire l tx k mode) k' =
      (if (k' == k) = true then
        (let hs := holders l k
         if (hs.any (fun p => p.1 == tx)) = true then
           hs.map (fun p => if (p.1 == tx) = true then
             (p.1, if (mode == .Exclusive) = true then .Exclusive else p.2) else p)
         else hs ++ [(tx, mode)])
      else holders l k') := by
  simp only [lockAcquire, holders]

/-- Holder list after a lock acquisition, at the acquired key. -/
theorem holders_lockAcquire_self_eq (l : LockTable) (tx : TxId) (k : Key)
    (mode : LockMode) :
    holders (lockAcquire l tx k mode) k =
      (let hs := holders l k
       if (hs.any (fun p => p.1 == tx)) = true then
         hs.map (fun p => if (p.1 == tx) = true then
           (p.1, if (mode == .Exclusive) = true then .Exclusive else p.2) else p)
       else hs ++ [(tx, mode)]) := by
  rw [holders_lockAcquire_eq]
  simp only [beq_self_eq_true, ite_true]

/-- Holder list after releasing a transaction. -/
theorem holders_lockRelease_eq (l : LockTable) (tx : TxId) (k : Key) :
    holders (lockReleaseAll l tx) k =
      (holders l k).filter (fun p => !(p.1 == tx)) := rfl

/-- `canAcquire` in shared mode: every other holder, if any, must be
shared; in particular an exclusive holder must be the requester. -/
theorem canAcquire_shared {l : LockTable} {tx : TxId} {k : Key}
    (h : canAcquire l tx k .Shared = true) :
    ∀ p ∈ holders l k, p.1 = tx ∨ p.2 = .Shared := by
  intro p hp
  have hall := List.all_eq_true.mp h
  have hp' := hall p hp
  unfold canAcquire at hp'
  rcases Bool.or_eq_true_iff.mp hp' with htx | hs
  · exact Or.inl (beq_iff_eq.mp htx)
  · rcases Bool.and_eq_true_iff.mp hs with ⟨_, hsh⟩
    exact Or.inr (beq_iff_eq.mp hsh)

/-- `canAcquire` in exclusive mode: the requester is the only holder. -/
theorem canAcquire_exclusive {l : LockTable} {tx : TxId} {k : Key}
    (h : canAcquire l tx k .Exclusive = true) :
    ∀ p ∈ holders l k, p.1 = tx := by
  intro p hp
  have hall := List.all_eq_true.mp h
  have hp' := hall p hp
  unfold canAcquire at hp'
  rcases Bool.or_eq_true_iff.mp hp' with htx | hs
  · exact beq_iff_eq.mp htx
  · rcases Bool.and_eq_true_iff.mp hs with ⟨hmode, _⟩
    simp at hmode

/-- Any holder of a key after an acquisition is either an old holder or
the requesting transaction. -/
theorem mem_lockAcquire_cases {l : LockTable} {tx : TxId} {k : Key}
    {mode : LockMode} {p : TxId × LockMode} {k' : Key}
    (h : p ∈ holders (lockAcquire l tx k mode) k') :
    p ∈ holders l k' ∨ p.1 = tx := by
  rw [holders_lockAcquire_eq] at h
  by_cases hkk : (k' == k) = true
  · rw [if_pos hkk] at h
    have hkeq : k' = k := beq_iff_eq.mp hkk
    rw [hkeq]
    by_cases hany : ((holders l k).any (fun p => p.1 == tx)) = true
    · rw [if_pos hany] at h
      rcases List.mem_map.mp h with ⟨q, hq, hqeq⟩
      by_cases hqtx : (q.1 == tx) = true
      · rw [if_pos hqtx] at hqeq
        exact Or.inr (by rw [← hqeq]; exact beq_iff_eq.mp hqtx)
      · rw [if_neg hqtx] at hqeq
        exact Or.inl (by rw [← hqeq]; exact hq)
    · rw [if_neg hany] at h
      rcases List.mem_append.mp h with hold | hnew
      · exact Or.inl hold
      · rcases List.mem_singleton.mp hnew with heq
        exact Or.inr (by rw [heq])
  · rw [if_neg hkk] at h
    exact Or.inl h

/-- An old holder other than the requester survives an acquisition. -/
theorem mem_lockAcquire_of_mem {l : LockTable} {tx : TxId} {k : Key}
    {mode : LockMode} {p : TxId × LockMode} {k' : Key}
    (hp : p ∈ holders l k') (hne : p.1 ≠ tx) :
    p ∈ holders (lockAcquire l tx k mode) k' := by
  rw [holders_lockAcquire_eq]
  by_cases hkk : (k' == k) = true
  · rw [if_pos hkk]
    have hkeq : k' = k := beq_iff_eq.mp hkk
    rw [hkeq] at hp
    by_cases hany : ((holders l k).any (fun p => p.1 == tx)) = true
    · rw [if_pos hany]
      exact List.mem_map.mpr ⟨p, hp, by
        rw [if_neg (by simpa using hne)]⟩
    · rw [if_neg hany]
      exact List.mem_append.mpr (Or.inl hp)
  · rw [if_neg hkk]
    exact hp

/-- The requester holds the key after an acquisition (some mode). -/
theorem mem_lockAcquire_self {l : LockTable} {tx : TxId} {k : Key}
    {mode : LockMode} :
    ∃ m, (tx, m) ∈ holders (lockAcquire l tx k mode) k := by
  rw [holders_lockAcquire_self_eq]
  by_cases hany : ((holders l k).any (fun p => p.1 == tx)) = true
  · rw [if_pos hany]
    rcases List.any_eq_true.mp hany with ⟨p, hp, hptx⟩
    refine ⟨if mode == .Exclusive then .Exclusive else p.2, ?_⟩
    exact List.mem_map.mpr ⟨p, hp, by
      rw [if_pos hptx, beq_iff_eq.mp hptx]⟩
  · rw [if_neg hany]
    exact ⟨mode, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))⟩

/-- The requester holds `Exclusive` after an exclusive acquisition. -/
theorem mem_lockAcquire_excl_self {l : LockTable} {tx : TxId} {k : Key} :
    (tx, .Exclusive) ∈ holders (lockAcquire l tx k .Exclusive) k := by
  rw [holders_lockAcquire_self_eq]
  by_cases hany : ((holders l k).any (fun p => p.1 == tx)) = true
  · rw [if_pos hany]
    rcases List.any_eq_true.mp hany with ⟨p, hp, hptx⟩
    exact List.mem_map.mpr ⟨p, hp, by
      rw [if_pos hptx]
      simp only [beq_self_eq_true, ite_true]
      rw [beq_iff_eq.mp hptx]⟩
  · rw [if_neg hany]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))

/-- An old exclusive holder survives any acquisition. -/
theorem mem_lockAcquire_excl_of_mem {l : LockTable} {tx : TxId} {k : Key}
    {mode : LockMode} {tx0 : TxId} {k' : Key}
    (hp : (tx0, .Exclusive) ∈ holders l k') :
    (tx0, .Exclusive) ∈ holders (lockAcquire l tx k mode) k' := by
  by_cases hne : tx0 = tx
  · subst tx0
    rw [holders_lockAcquire_eq]
    by_cases hkk : (k' == k) = true
    · rw [if_pos hkk]
      have hkeq : k' = k := beq_iff_eq.mp hkk
      rw [hkeq] at hp
      by_cases hany : ((holders l k).any (fun p => p.1 == tx)) = true
      · rw [if_pos hany]
        refine List.mem_map.mpr ⟨(tx, .Exclusive), hp, ?_⟩
        rw [beq_self_eq_true]
        by_cases hm : (mode == .Exclusive) = true
        · simp [hm]
        · simp [hm]
      · rw [if_neg hany]
        exact List.mem_append.mpr (Or.inl hp)
    · rw [if_neg hkk]
      exact hp
  · exact mem_lockAcquire_of_mem hp hne

/-- Acquiring a shared lock never creates an exclusive holder: exclusive
holders of the key are exactly the old ones. -/
theorem mem_excl_lockAcquire_shared_iff {l : LockTable} {tx : TxId}
    {k : Key} {tx0 : TxId} :
    (tx0, .Exclusive) ∈ holders (lockAcquire l tx k .Shared) k ↔
      (tx0, .Exclusive) ∈ holders l k := by
  constructor
  · intro h
    rw [holders_lockAcquire_self_eq] at h
    by_cases hany : ((holders l k).any (fun p => p.1 == tx)) = true
    · rw [if_pos hany] at h
      rcases List.mem_map.mp h with ⟨q, hq, hqeq⟩
      rcases q with ⟨q1, q2⟩
      have hq' : (q1, q2) = (tx0, .Exclusive) := by
        by_cases hqtx : (q1 == tx) = true
        · rw [if_pos hqtx] at hqeq
          simpa using hqeq
        · rw [if_neg hqtx] at hqeq
          exact hqeq
      rw [hq'] at hq
      exact hq
    · rw [if_neg hany] at h
      rcases List.mem_append.mp h with hold | hnew
      · exact hold
      · simp at hnew
  · intro hp
    exact mem_lockAcquire_excl_of_mem (mode := .Shared) hp

/-- Shared acquisition preserves any `canAcquire … .Shared = true`. -/
theorem canAcquire_shared_lockAcquire_shared {l : LockTable} {tx : TxId}
    {k k' : Key} (h : canAcquire l tx k .Shared = true) :
    canAcquire (lockAcquire l tx k' .Shared) tx k .Shared = true := by
  rw [canAcquire, List.all_eq_true] at h ⊢
  intro p hp
  rcases mem_lockAcquire_cases hp with hold | hself
  · exact h p hold
  · rw [hself]
    simp

/-- An exclusive holder is the only holder of its key. -/
def SoleX (l : LockTable) : Prop :=
  ∀ tx k p, (tx, .Exclusive) ∈ holders l k →
    p ∈ holders l k → p.1 = tx

/-- Acquiring `Exclusive` makes the requester the only holder.
(`canAcquire` refuses the request otherwise.) -/
theorem soleX_lockAcquire_exclusive {l : LockTable} {tx : TxId}
    {k : Key} (hsole : SoleX l)
    (hcan : canAcquire l tx k .Exclusive = true) :
    SoleX (lockAcquire l tx k .Exclusive) := by
  intro tx0 k0 p hX hp
  by_cases hkk : (k0 == k) = true
  · have hkeq : k0 = k := beq_iff_eq.mp hkk
    rw [hkeq] at hX hp
    have hall : ∀ q ∈ holders l k, q.1 = tx := canAcquire_exclusive hcan
    have hnewall : ∀ q ∈ holders (lockAcquire l tx k .Exclusive) k, q.1 = tx := by
      intro q hq
      rcases mem_lockAcquire_cases (p := q) (k' := k) hq with hold | hself
      · exact hall q hold
      · exact hself
    have htx0 : tx0 = tx := hnewall (tx0, .Exclusive) hX
    rw [htx0]
    exact hnewall p hp
  · have hX' : (tx0, .Exclusive) ∈ holders l k0 := by
      rw [holders_lockAcquire_eq] at hX
      rw [if_neg hkk] at hX
      exact hX
    have hp' : p ∈ holders l k0 := by
      rw [holders_lockAcquire_eq] at hp
      rw [if_neg hkk] at hp
      exact hp
    exact hsole tx0 k0 p hX' hp'

/-- Acquiring `Shared` preserves `SoleX`. -/
theorem soleX_lockAcquire_shared {l : LockTable} {tx : TxId} {k : Key}
    (hsole : SoleX l) (hcan : canAcquire l tx k .Shared = true) :
    SoleX (lockAcquire l tx k .Shared) := by
  intro tx0 k0 p hX hp
  by_cases hkk : (k0 == k) = true
  · have hkeq : k0 = k := beq_iff_eq.mp hkk
    rw [hkeq] at hX hp
    have hXold : (tx0, .Exclusive) ∈ holders l k :=
      (mem_excl_lockAcquire_shared_iff).mp hX
    have htx0 : tx0 = tx := by
      rcases canAcquire_shared hcan (tx0, .Exclusive) hXold with h | hm
      · exact h
      · simp at hm
    have hsolek : ∀ q ∈ holders l k, q.1 = tx0 := by
      intro q hq
      exact hsole tx0 k q hXold hq
    rcases mem_lockAcquire_cases hp with hold | hself
    · exact hsolek p hold
    · rw [htx0]
      exact hself
  · have hX' : (tx0, .Exclusive) ∈ holders l k0 := by
      rw [holders_lockAcquire_eq] at hX
      rw [if_neg hkk] at hX
      exact hX
    have hp' : p ∈ holders l k0 := by
      rw [holders_lockAcquire_eq] at hp
      rw [if_neg hkk] at hp
      exact hp
    exact hsole tx0 k0 p hX' hp'

/-- `SoleX` is preserved by a whole scan's sequence of shared
acquisitions, provided each requested key is shared-acquirable at the
time it is requested. -/
theorem soleX_fold_lockAcquire_shared (ks : List Key) (l : LockTable)
    (tx : TxId) (hsole : SoleX l)
    (hcan : ∀ k ∈ ks, canAcquire l tx k .Shared = true) :
    SoleX (ks.foldl (fun ls k => lockAcquire ls tx k .Shared) l) := by
  induction ks generalizing l with
  | nil => exact hsole
  | cons k ks ih =>
    rw [List.foldl_cons]
    have hsole' : SoleX (lockAcquire l tx k .Shared) :=
      soleX_lockAcquire_shared hsole (hcan k (List.mem_cons_self ..))
    exact ih (lockAcquire l tx k .Shared) hsole' (fun k' hk' =>
      canAcquire_shared_lockAcquire_shared
        (hcan k' (List.mem_cons_of_mem k hk')))

/-- An old holder other than the ending transaction survives a
release. -/
theorem mem_lockRelease_of_mem {l : LockTable} {tx : TxId}
    {p : TxId × LockMode} {k : Key}
    (hp : p ∈ holders l k) (hne : p.1 ≠ tx) :
    p ∈ holders (lockReleaseAll l tx) k := by
  rw [holders_lockRelease_eq]
  exact List.mem_filter.mpr ⟨hp, by simpa using beq_false_of_ne hne⟩

/-- A transaction's own holders are all gone after its release. -/
theorem mem_lockRelease_self_absent {l : LockTable} {tx : TxId}
    {k : Key} {m : LockMode} :
    (tx, m) ∉ holders (lockReleaseAll l tx) k := by
  rw [holders_lockRelease_eq]
  intro h
  rcases List.mem_filter.mp h with ⟨_, hnot⟩
  simp at hnot

/-- Release preserves `SoleX`. -/
theorem soleX_lockReleaseAll {l : LockTable} {tx : TxId}
    (hsole : SoleX l) : SoleX (lockReleaseAll l tx) := by
  intro tx0 k p hX hp
  rw [holders_lockRelease_eq] at hX hp
  exact hsole tx0 k p (List.mem_filter.mp hX).1 (List.mem_filter.mp hp).1


-- ------------------------------------------------------------------
-- Section 3 — speculative-state lemmas.
-- ------------------------------------------------------------------

/-- The speculative state a commit produces. -/
def commitPending (ss : SpecState) (tx : TxId) : SpecState :=
  { committed := applyPending ss.committed
      (ss.pending.filter (fun e => e.1 == tx)),
    pending := ss.pending.filter (fun e => !(e.1 == tx)) }

theorem specStep_commit (ss : SpecState) (tx : TxId) :
    specStep ss (.commit tx) = commitPending ss tx := rfl

theorem specStep_put (ss : SpecState) (tx : TxId) (k : Key)
    (v : Value) :
    specStep ss (.put tx k v) =
      { ss with pending := ss.pending ++ [(tx, k, some v)] } := rfl

theorem specStep_delete (ss : SpecState) (tx : TxId) (k : Key) :
    specStep ss (.delete tx k) =
      { ss with pending := ss.pending ++ [(tx, k, none)] } := rfl

theorem specStep_abort (ss : SpecState) (tx : TxId) :
    specStep ss (.rollback tx) = dropPending ss tx := rfl

theorem specStep_denied (ss : SpecState) (tx : TxId) :
    specStep ss (.denied tx) = dropPending ss tx := rfl

theorem specStep_forceAbort (ss : SpecState) (tx : TxId) :
    specStep ss (.forceAbort tx) = dropPending ss tx := rfl

/-- A pending entry's transaction has some pending write of its key. -/
theorem pendingLookup_isSome_of_mem {ss : SpecState}
    {e : TxId × Key × Option Value} (he : e ∈ ss.pending) {k : Key}
    (hk : (e.2.1 == k) = true) :
    (pendingLookup ss e.1 k).isSome = true := by
  unfold pendingLookup
  have hmem : e ∈ ss.pending.filter
      (fun e' => e'.1 == e.1 && e'.2.1 == k) := by
    rw [List.mem_filter]
    exact ⟨he, by simp [hk]⟩
  have hne : ss.pending.filter (fun e' => e'.1 == e.1 && e'.2.1 == k) ≠ [] :=
    List.ne_nil_of_mem hmem
  cases h : (ss.pending.filter (fun e' => e'.1 == e.1 && e'.2.1 == k)).getLast? with
  | none => rw [List.getLast?_eq_none_iff] at h; exact absurd h hne
  | some x => rfl

/-- An entry's own last pending write at a key: the value is remembered. -/
theorem exists_mem_pendingLookup {ss : SpecState} {tx : TxId} {k : Key}
    {ov : Option Value} (h : pendingLookup ss tx k = some ov) :
    ∃ e ∈ ss.pending, e.1 = tx ∧ e.2.1 = k := by
  unfold pendingLookup at h
  cases hh : (ss.pending.filter (fun e => e.1 == tx && e.2.1 == k)).getLast? with
  | none => rw [hh] at h; simp at h
  | some e =>
    have hmem : e ∈ ss.pending.filter (fun e => e.1 == tx && e.2.1 == k) := by
      have hne : (ss.pending.filter (fun e => e.1 == tx && e.2.1 == k)) ≠ [] := by
        intro hnil; rw [hnil] at hh; simp at hh
      rw [List.getLast?_eq_some_iff] at hh
      rcases hh with ⟨ys, hys⟩
      rw [hys]
      simp
    rw [List.mem_filter] at hmem
    rcases Bool.and_eq_true_iff.mp hmem.2 with ⟨h1, h2⟩
    exact ⟨e, hmem.1, beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩

theorem pendingLookup_append_same (ss : SpecState) (tx : TxId)
    (k : Key) (ov : Option Value) :
    pendingLookup { ss with pending := ss.pending ++ [(tx, k, ov)] } tx k =
      some ov := by
  unfold pendingLookup
  rw [List.filter_append]
  simp only [List.filter_cons, List.filter_nil]
  have hpred : (tx == tx && k == k) = true := by simp
  rw [hpred]
  simp

/-- Appending a non-matching entry leaves a lookup unchanged. -/
theorem pendingLookup_append_of_not (ss : SpecState) {tx : TxId}
    {k : Key} {e : TxId × Key × Option Value}
    (h : ¬ (e.1 == tx && e.2.1 == k) = true) :
    pendingLookup { ss with pending := ss.pending ++ [e] } tx k =
      pendingLookup ss tx k := by
  unfold pendingLookup
  rw [List.filter_append]
  simp only [List.filter_cons, List.filter_nil]
  rw [if_neg h]
  simp

/-- A transaction has no pending writes after it is dropped. -/
theorem pendingLookup_drop_same (ss : SpecState) (tx : TxId) (k : Key) :
    pendingLookup (dropPending ss tx) tx k = none := by
  unfold pendingLookup dropPending
  have hempty : (ss.pending.filter (fun e => !(e.1 == tx))).filter
      (fun e => e.1 == tx && e.2.1 == k) = [] := by
    rw [List.filter_filter, List.filter_eq_nil_iff]
    intro a _ ha
    rw [Bool.and_eq_true_iff] at ha
    have hnot : (a.1 == tx) = false := by
      have := ha.2
      simpa using this
    simp [hnot] at ha
  rw [hempty]
  rfl

/-- Dropping another transaction leaves a lookup unchanged. -/
theorem pendingLookup_drop_other (ss : SpecState) {tx tx' : TxId}
    (h : tx' ≠ tx) (k : Key) :
    pendingLookup (dropPending ss tx) tx' k =
      pendingLookup ss tx' k := by
  unfold pendingLookup dropPending
  have hf : (ss.pending.filter (fun e => !(e.1 == tx))).filter
        (fun e => e.1 == tx' && e.2.1 == k) =
      ss.pending.filter (fun e => e.1 == tx' && e.2.1 == k) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases hp : (a.1 == tx' && a.2.1 == k) = true
    · have htx : (a.1 == tx') = true := (Bool.and_eq_true_iff.mp hp).1
      have hne : (a.1 == tx) = false := by
        cases hh : (a.1 == tx)
        · rfl
        · have h1 : a.1 = tx := beq_iff_eq.mp hh
          have h2 : a.1 = tx' := beq_iff_eq.mp htx
          exact absurd (h2.symm.trans h1) h
      simp [hp, hne]
    · simp [hp]
  rw [hf]

/-- All pending writes to one key belong to one transaction. -/
theorem pending_key_const {ss : SpecState}
    (hdisj : ∀ tx tx' k ov ov', pendingLookup ss tx k = some ov →
      pendingLookup ss tx' k = some ov' → tx = tx') :
    ∀ e1 ∈ ss.pending, ∀ e2 ∈ ss.pending,
      e1.2.1 = e2.2.1 → e1.1 = e2.1 := by
  intro e1 he1 e2 he2 hk
  have h1 : (pendingLookup ss e1.1 e2.2.1).isSome = true := by
    rw [← hk]
    exact pendingLookup_isSome_of_mem he1 (beq_self_eq_true e1.2.1)
  have h2 : (pendingLookup ss e2.1 e2.2.1).isSome = true :=
    pendingLookup_isSome_of_mem he2 (beq_self_eq_true e2.2.1)
  obtain ⟨ov1, hov1⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨ov2, hov2⟩ := Option.isSome_iff_exists.mp h2
  exact hdisj e1.1 e2.1 e2.2.1 ov1 ov2 hov1 hov2

/-- Re-grouping pending writes by transaction does not change any key's
value, provided all writes to one key belong to one transaction. -/
theorem applyPending_partition_lookup
    (l : List (TxId × Key × Option Value)) (tx : TxId) (c : Content)
    (hkey : ∀ e1 ∈ l, ∀ e2 ∈ l, e1.2.1 = e2.2.1 → e1.1 = e2.1)
    (k : Key) :
    contentLookup (applyPending c
        (l.filter (fun e => e.1 == tx) ++
         l.filter (fun e => !(e.1 == tx)))) k =
      contentLookup (applyPending c l) k := by
  rw [lookup_applyPending, lookup_applyPending]
  have hEq : (l.filter (fun e => e.1 == tx) ++
        l.filter (fun e => !(e.1 == tx))).filter
          (fun e => e.2.1 == k) =
      l.filter (fun e => e.2.1 == k) := by
    rw [List.filter_append]
    by_cases hO : (l.filter (fun e => !(e.1 == tx))).filter
        (fun e => e.2.1 == k) = []
    · have hM : (l.filter (fun e => e.1 == tx)).filter
          (fun e => e.2.1 == k) = l.filter (fun e => e.2.1 == k) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro e he
        by_cases hk : (e.2.1 == k) = true
        · have hp : (e.1 == tx) = true := by
            by_cases hp : (e.1 == tx) = true
            · exact hp
            · have hpf : (e.1 == tx) = false := by
                cases hh : (e.1 == tx) <;> simp_all
              have hmem : e ∈ (l.filter (fun e => !(e.1 == tx))).filter
                  (fun e => e.2.1 == k) := by
                rw [List.mem_filter]
                exact ⟨by rw [List.mem_filter]; exact ⟨he, by simpa using hpf⟩, hk⟩
              rw [hO] at hmem
              simp at hmem
          simp [hk, hp]
        · simp [hk]
      rw [hO, List.append_nil, hM]
    · have hM : (l.filter (fun e => e.1 == tx)).filter
          (fun e => e.2.1 == k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e heM hk
        rw [List.mem_filter] at heM
        obtain ⟨e2, he2⟩ := List.exists_mem_of_ne_nil _ hO
        rw [List.mem_filter] at he2
        have h1 : e.1 = tx := beq_iff_eq.mp heM.2
        have h2 : (e2.1 == tx) = false := by
          have hnot : (!(e2.1 == tx)) = true := (List.mem_filter.mp he2.1).2
          simpa using hnot
        have hk2 : e.2.1 = e2.2.1 := by
          rw [beq_iff_eq.mp hk, beq_iff_eq.mp he2.2]
        have hconst := hkey e heM.1 e2 (List.mem_filter.mp he2.1).1 hk2
        rw [h1] at hconst
        rw [← hconst] at h2
        simp at h2
      have hOeq : (l.filter (fun e => !(e.1 == tx))).filter
            (fun e => e.2.1 == k) = l.filter (fun e => e.2.1 == k) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro e he
        by_cases hk : (e.2.1 == k) = true
        · have hp : (e.1 == tx) = false := by
            by_cases hp : (e.1 == tx) = true
            · have hmem : e ∈ (l.filter (fun e => e.1 == tx)).filter
                  (fun e => e.2.1 == k) := by
                rw [List.mem_filter]
                exact ⟨by rw [List.mem_filter]; exact ⟨he, hp⟩, hk⟩
              rw [hM] at hmem
              simp at hmem
            · cases hh : (e.1 == tx) <;> simp_all
          simp [hk, hp]
        · simp [hk]
      rw [hM, List.nil_append, hOeq]
  rw [hEq]

/-- Commit does not change any key's speculative value, provided no two
live transactions write the same key. -/
theorem lookup_foldPending_commit (ss : SpecState) (tx : TxId)
    (hdisj : ∀ tx tx' k ov ov', pendingLookup ss tx k = some ov →
      pendingLookup ss tx' k = some ov' → tx = tx') (k : Key) :
    contentLookup (foldPending ss) k =
      contentLookup (foldPending (commitPending ss tx)) k := by
  have hkey := pending_key_const hdisj
  unfold foldPending commitPending
  have hfold : applyPending
        (applyPending ss.committed (ss.pending.filter (fun e => e.1 == tx)))
        (ss.pending.filter (fun e => !(e.1 == tx))) =
      applyPending ss.committed
        (ss.pending.filter (fun e => e.1 == tx) ++
         ss.pending.filter (fun e => !(e.1 == tx))) := by
    simp [applyPending, List.foldl_append]
  rw [hfold]
  exact (applyPending_partition_lookup ss.pending tx ss.committed hkey k).symm

/-- Dropping a transaction absent from the pending set leaves the
speculative state unchanged. -/
theorem dropPending_eq_self {ss : SpecState} {tx : TxId}
    (h : ∀ e ∈ ss.pending, e.1 ≠ tx) : dropPending ss tx = ss := by
  unfold dropPending
  have hf : ss.pending.filter (fun e => !(e.1 == tx)) = ss.pending := by
    rw [List.filter_eq_self]
    intro e he
    simpa using beq_false_of_ne (h e he)
  rw [hf]


-- ------------------------------------------------------------------
-- Section 4 — the invariant and its one-step preservation.
-- ------------------------------------------------------------------

/-- Every pending entry belongs to a transaction still present in the
state (possibly ended, but recorded). -/
def PendingLive (s : State) (ss : SpecState) : Prop :=
  ∀ e ∈ ss.pending, ∃ info, s.txs e.1 = some info

/-- The combined invariant maintained by every step from
`initialState init`. -/
structure Inv (init : Content) (tr : List Label) (s : State) : Prop where
  /-- Every key's model content is the speculative fold. -/
  content : ∀ k, contentLookup s.content k =
    contentLookup (foldPending (specEval init tr)) k
  /-- The content list carries each entry's own key value. -/
  consistent : ContentConsistent s.content
  /-- Undoing a live transaction's write set removes exactly its pending
  writes from the speculative fold. -/
  txUndo : ∀ tx info, s.txs tx = some info → info.phase = .Active →
    ∀ k, contentLookup
          (undoContent (foldPending (specEval init tr)) info.writeSet) k =
        contentLookup
          (foldPending (dropPending (specEval init tr) tx)) k
  /-- A live write-set entry has a pending write. -/
  wsPending : ∀ tx info, s.txs tx = some info → info.phase = .Active →
    ∀ e ∈ info.writeSet,
      ∃ ov, pendingLookup (specEval init tr) tx e.key = some ov
  /-- A live pending key appears in the write set. -/
  wsCover : ∀ tx info, s.txs tx = some info → info.phase = .Active →
    ∀ k ov, pendingLookup (specEval init tr) tx k = some ov →
      ∃ e ∈ info.writeSet, e.key = k
  /-- Every pending writer holds `Exclusive` on its key. -/
  writers : ∀ tx k ov, pendingLookup (specEval init tr) tx k = some ov →
    (tx, .Exclusive) ∈ holders s.locks k
  /-- An exclusive holder is the only holder of its key. -/
  soleX : SoleX s.locks
  /-- Pending entries stay attached to live transactions. -/
  pendingLive : PendingLive s (specEval init tr)

/-- Appending one label to a trace appends its `specStep`. -/
theorem specEval_append (init : Content) (tr : List Label) (l : Label) :
    specEval init (tr ++ [l]) = specStep (specEval init tr) l := by
  unfold specEval
  rw [List.foldl_append]
  rfl

/-- `specEval` of the empty trace. -/
theorem specEval_nil (init : Content) :
    specEval init [] = { committed := init, pending := [] } := rfl

/-- `foldPending` after a put. -/
theorem foldPending_put (ss : SpecState) (tx : TxId) (k : Key)
    (v : Value) :
    foldPending (specStep ss (.put tx k v)) =
      applyPending (foldPending ss) [(tx, k, some v)] := by
  unfold foldPending
  rw [specStep_put]
  simp [applyPending, List.foldl_append]

/-- `foldPending` after a delete. -/
theorem foldPending_delete (ss : SpecState) (tx : TxId) (k : Key) :
    foldPending (specStep ss (.delete tx k)) =
      applyPending (foldPending ss) [(tx, k, none)] := by
  unfold foldPending
  rw [specStep_delete]
  simp [applyPending, List.foldl_append]

/-- `foldPending` after an abort. -/
theorem foldPending_abort (ss : SpecState) (tx : TxId) :
    foldPending (specStep ss (.rollback tx)) = foldPending (dropPending ss tx) :=
  rfl

/-- A single-write `applyPending` is one `contentApplyImage`. -/
theorem applyPending_single (c : Content) (tx : TxId) (k : Key)
    (img : Option Value) :
    applyPending c [(tx, k, img)] = contentApplyImage c k img := rfl

/-- Undo with one more (last) write: the write is undone first. -/
theorem undoContent_append_single (c : Content)
    (ws : List TxState.WriteEntry) (e : TxState.WriteEntry) :
    undoContent c (ws ++ [e]) =
      undoContent (contentApplyImage c e.key e.before) ws := by
  unfold undoContent
  rw [List.reverse_append]
  simp

/-- Applying an image and then restoring the recorded before-value leaves
every lookup unchanged. -/
theorem lookup_applyImage_applyImage_self (c : Content) (k : Key)
    (img : Option Value) (before : Option Value)
    (h : before = contentLookup c k) :
    ∀ j, contentLookup (contentApplyImage
          (contentApplyImage c k img) k before) j =
        contentLookup c j := by
  intro j
  by_cases hjk : j = k
  · rw [hjk]
    rw [lookup_applyImage_self, h]
  · rw [lookup_applyImage_of_ne _ k j before hjk,
        lookup_applyImage_of_ne c k j img hjk]

/-- Undo of an oldest-first write list: the oldest write is undone last. -/
theorem undoContent_cons (c : Content) (e : TxState.WriteEntry)
    (es : List TxState.WriteEntry) :
    undoContent c (e :: es) =
      contentApplyImage (undoContent c es) e.key e.before := by
  unfold undoContent
  rw [List.reverse_cons, List.foldl_append]
  simp [List.foldl_cons]

/-- `ContentConsistent` is preserved by undo. -/
theorem contentConsistent_undoContent (c : Content)
    (ws : List TxState.WriteEntry) (h : ContentConsistent c) :
    ContentConsistent (undoContent c ws) := by
  induction ws generalizing c with
  | nil => exact h
  | cons e es ih =>
    rw [undoContent_cons]
    exact contentConsistent_applyImage _ e.key e.before (ih c h)

/-- A fold of image applications that never writes a key leaves its lookup
unchanged. -/
theorem lookup_foldl_applyImage_of_no_key (l : List TxState.WriteEntry)
    (k : Key) (h : ∀ e ∈ l, e.key ≠ k) :
    ∀ c, contentLookup
        (l.foldl (fun c e => contentApplyImage c e.key e.before) c) k =
      contentLookup c k := by
  induction l with
  | nil => intro c; rfl
  | cons e es ih =>
    intro c
    simp only [List.foldl_cons]
    rw [ih (fun e' he' => h e' (List.mem_cons_of_mem e he'))]
    exact lookup_applyImage_of_ne c e.key k e.before
      (Ne.symm (h e List.mem_cons_self))

/-- In a fold of image applications, a key written by the list has a
value independent of the seed. -/
theorem lookup_foldl_applyImage_of_mem (l : List TxState.WriteEntry)
    (k : Key) (hk : k ∈ l.map (fun e => e.key)) :
    ∀ c₁ c₂, contentLookup
        (l.foldl (fun c e => contentApplyImage c e.key e.before) c₁) k =
      contentLookup
        (l.foldl (fun c e => contentApplyImage c e.key e.before) c₂) k := by
  induction l with
  | nil => simp at hk
  | cons e es ih =>
    intro c₁ c₂
    simp only [List.foldl_cons]
    by_cases hes : k ∈ es.map (fun e => e.key)
    · exact ih hes _ _
    · have hke : e.key = k := by
        rcases List.mem_cons.mp hk with h | h
        · exact h.symm
        · exact absurd h hes
      have hno : ∀ e' ∈ es, e'.key ≠ k := by
        intro e' he' hk'
        exact hes (List.mem_map.mpr ⟨e', he', hk'⟩)
      rw [lookup_foldl_applyImage_of_no_key es k hno
            (contentApplyImage c₁ e.key e.before),
          lookup_foldl_applyImage_of_no_key es k hno
            (contentApplyImage c₂ e.key e.before)]
      rw [hke, lookup_applyImage_self, lookup_applyImage_self]

/-- At a key written by the write set, undo's result does not depend on
the seed. -/
theorem lookup_undoContent_of_mem_key (c₁ c₂ : Content)
    (ws : List TxState.WriteEntry) (k : Key)
    (hk : k ∈ ws.map (fun e => e.key)) :
    contentLookup (undoContent c₁ ws) k =
      contentLookup (undoContent c₂ ws) k := by
  unfold undoContent
  have hk' : k ∈ ws.reverse.map (fun e => e.key) := by
    rw [List.map_reverse]
    exact List.mem_reverse.mpr hk
  exact lookup_foldl_applyImage_of_mem ws.reverse k hk' c₁ c₂


-- ------------------------------------------------------------------
-- Section 4b — state/spec bookkeeping helpers.
-- ------------------------------------------------------------------

theorem setTx_self (s : State) (tx : TxId) (info : TxInfo) :
    (setTx s tx info).txs tx = some info := by
  simp [setTx]

theorem setTx_other (s : State) (tx tx' : TxId) (info : TxInfo)
    (h : tx' ≠ tx) : (setTx s tx info).txs tx' = s.txs tx' := by
  simp [setTx, h]

theorem abortState_txs_other (s : State) (tx tx' : TxId)
    (info : TxInfo) (h : tx' ≠ tx) :
    (abortState s tx info).txs tx' = s.txs tx' := by
  unfold abortState
  split <;> simp [setTx, h, appendFor]

theorem commitState_txs_other (s : State) (tx tx' : TxId)
    (info : TxInfo) (h : tx' ≠ tx) :
    (commitState s tx info).txs tx' = s.txs tx' := by
  unfold commitState
  split <;> simp [setTx, h, appendFor]

theorem abortState_phase (s : State) (tx : TxId) (info : TxInfo) :
    (abortState s tx info).txs tx = some { info with phase := .Aborted, lockKeys := [] } := by
  simp [abortState, setTx]

theorem commitState_phase (s : State) (tx : TxId) (info : TxInfo) :
    (commitState s tx info).txs tx = some { info with phase := .Committed, lockKeys := [] } := by
  simp [commitState, setTx]

/-- Disjointness of pending writers, derived from exclusive-lock
exclusivity. -/
theorem Inv.pending_disjoint {init : Content} {tr : List Label}
    {s : State} (h : Inv init tr s) :
    ∀ tx tx' k ov ov', pendingLookup (specEval init tr) tx k = some ov →
      pendingLookup (specEval init tr) tx' k = some ov' → tx = tx' := by
  intro tx tx' k ov ov' h1 h2
  have hX1 := h.writers tx k ov h1
  have hX2 := h.writers tx' k ov' h2
  exact (h.soleX tx k (tx', .Exclusive) hX1 hX2).symm

/-- Key-constancy of pending writers. -/
theorem Inv.pending_key_const {init : Content} {tr : List Label}
    {s : State} (h : Inv init tr s) :
    ∀ e1 ∈ (specEval init tr).pending,
      ∀ e2 ∈ (specEval init tr).pending,
        e1.2.1 = e2.2.1 → e1.1 = e2.1 :=
  JomoDB.Proofs.pending_key_const (h.pending_disjoint)

/-- Single-write lookup at the written key. -/
theorem lookup_applyPending_single_self (c : Content) (tx : TxId)
    (k : Key) (img : Option Value) :
    contentLookup (applyPending c [(tx, k, img)]) k = img := by
  rw [applyPending_single]
  exact lookup_applyImage_self c k img

/-- Single-write lookup at another key. -/
theorem lookup_applyPending_single_of_ne (c : Content) (tx : TxId)
    (k k' : Key) (img : Option Value) (h : k' ≠ k) :
    contentLookup (applyPending c [(tx, k, img)]) k' =
      contentLookup c k' := by
  rw [applyPending_single]
  exact lookup_applyImage_of_ne c k k' img h

/-- A key absent from the write set is absent from the pending set. -/
theorem Inv.pending_none_of_key_absent {init : Content} {tr : List Label}
    {s : State} (h : Inv init tr s) {tx : TxId} {info : TxInfo}
    (hTx : s.txs tx = some info) (hAct : info.phase = .Active)
    {k : Key} (habsent : ∀ e ∈ info.writeSet, e.key ≠ k) :
    pendingLookup (specEval init tr) tx k = none := by
  by_cases hp : pendingLookup (specEval init tr) tx k = none
  · exact hp
  · obtain ⟨ov, hov⟩ : ∃ ov, pendingLookup (specEval init tr) tx k = some ov := by
      cases hh : pendingLookup (specEval init tr) tx k with
      | none => exact absurd hh hp
      | some ov => exact ⟨ov, rfl⟩
    obtain ⟨e, he, hk⟩ := h.wsCover tx info hTx hAct k ov hov
    exact absurd hk (habsent e he)


-- ------------------------------------------------------------------
-- Section 4c — transfer lemmas for the write-set undo invariant.
-- ------------------------------------------------------------------

theorem noteLock_writeSet (info : TxInfo) (k : Key) :
    (noteLock info k).writeSet = info.writeSet := by
  unfold noteLock
  split <;> rfl

theorem noteLock_phase (info : TxInfo) (k : Key) :
    (noteLock info k).phase = info.phase := by
  unfold noteLock
  split <;> rfl

theorem foldl_noteLock_writeSet (ks : List Key) (info : TxInfo) :
    (ks.foldl (fun inf k => noteLock inf k) info).writeSet = info.writeSet := by
  induction ks generalizing info with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons]
    rw [ih (noteLock info k), noteLock_writeSet]

theorem foldl_noteLock_phase (ks : List Key) (info : TxInfo) :
    (ks.foldl (fun inf k => noteLock inf k) info).phase = info.phase := by
  induction ks generalizing info with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons, ih, noteLock_phase]

/-- Appending a write at a different key does not change a key's value. -/
theorem foldl_noteLock_writeSet_entries (es : List (Key × Value))
    (info : TxInfo) :
    (es.foldl (fun inf e => noteLock inf e.1) info).writeSet = info.writeSet := by
  induction es generalizing info with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih (noteLock info e.1), noteLock_writeSet]

theorem foldl_noteLock_phase_entries (es : List (Key × Value))
    (info : TxInfo) :
    (es.foldl (fun inf e => noteLock inf e.1) info).phase = info.phase := by
  induction es generalizing info with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih (noteLock info e.1), noteLock_phase]

theorem lookup_foldPending_append_of_ne (ss : SpecState) (tx : TxId)
    (k : Key) (img : Option Value) (j : Key) (h : j ≠ k) :
    contentLookup (foldPending
        { ss with pending := ss.pending ++ [(tx, k, img)] }) j =
      contentLookup (foldPending ss) j := by
  rw [show foldPending { ss with pending := ss.pending ++ [(tx, k, img)] } =
        applyPending (foldPending ss) [(tx, k, img)] by
    unfold foldPending
    simp [applyPending, List.foldl_append]]
  exact lookup_applyPending_single_of_ne (foldPending ss) tx k j img h

/-- Dropping a transaction with no pending write of a key does not change
that key's value. -/
theorem foldPending_dropPending_of_none (ss : SpecState) (tx : TxId)
    (j : Key) (h : pendingLookup ss tx j = none) :
    contentLookup (foldPending (dropPending ss tx)) j =
      contentLookup (foldPending ss) j := by
  have hdp : dropPending ss tx =
      { ss with pending := ss.pending.filter (fun e => !(e.1 == tx)) } := rfl
  rw [hdp, lookup_foldPending, lookup_foldPending]
  have hpend : ((ss.pending.filter (fun e => !(e.1 == tx))).filter
        (fun e => e.2.1 == j)) =
      (ss.pending.filter (fun e => e.2.1 == j)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro e he
    by_cases hk : (e.2.1 == j) = true
    · have htx : (e.1 == tx) = false := by
        by_cases htx : (e.1 == tx) = true
        · have his := pendingLookup_isSome_of_mem he (k := j) hk
          have hsome : (pendingLookup ss tx j).isSome = true := by
            simpa [beq_iff_eq.mp htx] using his
          rw [h] at hsome
          simp at hsome
        · cases hh : (e.1 == tx) <;> simp_all
      simp [hk, htx]
    · simp [hk]
  rw [hpend]

/-- Undo does not touch a key absent from the write set. -/
theorem lookup_undoContent_of_no_key (c : Content)
    (ws : List TxState.WriteEntry) (k : Key)
    (h : ∀ e ∈ ws, e.key ≠ k) :
    contentLookup (undoContent c ws) k = contentLookup c k := by
  unfold undoContent
  rw [lookup_foldl_applyImage_of_no_key ws.reverse k
    (fun e he => h e (List.mem_reverse.mp he)) c]

/-- Generic transfer of the undo invariant to a new speculative state that
changes only keys outside the transaction's write set. -/
theorem txUndo_transfer {ss ss' : SpecState} {tx' : TxId}
    {ws : List TxState.WriteEntry}
    (hOld : ∀ j, contentLookup
        (undoContent (foldPending ss) ws) j =
      contentLookup (foldPending (dropPending ss tx')) j)
    (hR : ∀ j, j ∈ ws.map (fun e => e.key) →
      contentLookup (foldPending (dropPending ss' tx')) j =
        contentLookup (foldPending (dropPending ss tx')) j)
    (hNone : ∀ j, j ∉ ws.map (fun e => e.key) →
      pendingLookup ss' tx' j = none) :
    ∀ j, contentLookup
        (undoContent (foldPending ss') ws) j =
      contentLookup (foldPending (dropPending ss' tx')) j := by
  intro j
  by_cases hj : j ∈ ws.map (fun e => e.key)
  · rw [lookup_undoContent_of_mem_key (foldPending ss') (foldPending ss)
      ws j hj, hOld j, hR j hj]
  · have hno : ∀ e ∈ ws, e.key ≠ j := by
      intro e he hk
      exact hj (List.mem_map.mpr ⟨e, he, hk⟩)
    rw [lookup_undoContent_of_no_key (foldPending ss') ws j hno,
        foldPending_dropPending_of_none ss' tx' j (hNone j hj)]

/-- Dropping two transactions commutes. -/
theorem dropPending_comm (ss : SpecState) (tx tx' : TxId) :
    dropPending (dropPending ss tx) tx' =
      dropPending (dropPending ss tx') tx := by
  unfold dropPending
  simp only
  rw [SpecState.mk.injEq]
  constructor
  · rfl
  · rw [List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro e _
    rw [Bool.and_comm]

/-- Dropping the committing transaction commutes with committing another. -/
theorem dropPending_commit_eq (ss : SpecState) (tx tx' : TxId)
    (h : tx' ≠ tx) :
    dropPending (commitPending ss tx) tx' =
      commitPending (dropPending ss tx') tx := by
  unfold dropPending commitPending
  simp only
  rw [SpecState.mk.injEq]
  constructor
  · congr 1
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    by_cases htx : (e.1 == tx) = true
    · have hntx' : (e.1 == tx') = false := by
        have he : e.1 = tx := beq_iff_eq.mp htx
        rw [he]
        exact beq_false_of_ne (Ne.symm h)
      simp [htx, hntx']
    · simp [htx]
  · rw [List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro e _
    rw [Bool.and_comm]

/-- An exclusive holder survives a whole scan's shared acquisitions. -/
theorem mem_excl_fold_lockAcquire_shared (ks : List Key) (l : LockTable)
    (tx tx0 : TxId) (k : Key)
    (h : (tx0, .Exclusive) ∈ holders l k) :
    (tx0, .Exclusive) ∈ holders
      (ks.foldl (fun ls k' => lockAcquire ls tx k' .Shared) l) k := by
  induction ks generalizing l with
  | nil => exact h
  | cons k' ks ih =>
    exact ih (lockAcquire l tx k' .Shared)
      (mem_lockAcquire_excl_of_mem (mode := .Shared) h)


theorem Inv.pending_none_of_other_ws {init : Content} {tr : List Label}
    {s : State} (h : Inv init tr s) {tx tx' : TxId} {info' : TxInfo}
    (hTx' : s.txs tx' = some info') (hAct' : info'.phase = .Active)
    (hne : tx' ≠ tx) {j : Key}
    (hj : j ∈ info'.writeSet.map (fun e => e.key)) :
    pendingLookup (specEval init tr) tx j = none := by
  by_cases hp : pendingLookup (specEval init tr) tx j = none
  · exact hp
  · obtain ⟨ov, hov⟩ : ∃ ov,
        pendingLookup (specEval init tr) tx j = some ov := by
      cases hh : pendingLookup (specEval init tr) tx j with
      | none => exact absurd hh hp
      | some ov => exact ⟨ov, rfl⟩
    rcases List.mem_map.mp hj with ⟨e, he, hk⟩
    obtain ⟨ov', hov'⟩ := h.wsPending tx' info' hTx' hAct' e he
    rw [hk] at hov'
    exact absurd (h.pending_disjoint tx tx' j ov ov' hov hov').symm hne

-- ------------------------------------------------------------------
-- Section 4d — invariant preservation for the abort procedure.
-- ------------------------------------------------------------------

theorem abortState_content (s : State) (tx : TxId) (info : TxInfo) :
    (abortState s tx info).content =
      undoContent s.content info.writeSet := by
  unfold abortState undoContent setTx
  split <;> rfl

theorem abortState_locks (s : State) (tx : TxId) (info : TxInfo) :
    (abortState s tx info).locks = lockReleaseAll s.locks tx := by
  unfold abortState setTx
  split <;> rfl

theorem Inv.pending_none_of_key_absent' {init : Content} {tr : List Label}
    {s : State} (h : Inv init tr s) {tx : TxId} {info : TxInfo}
    (hTx : s.txs tx = some info) (hAct : info.phase = .Active)
    {j : Key} (habsent : ∀ e ∈ info.writeSet, e.key ≠ j) :
    pendingLookup (specEval init tr) tx j = none :=
  h.pending_none_of_key_absent hTx hAct habsent

theorem abortState_active_ne {s : State} {tx : TxId} {info : TxInfo}
    {tx' : TxId} {info' : TxInfo}
    (hTx' : (abortState s tx info).txs tx' = some info')
    (hAct' : info'.phase = .Active) : tx' ≠ tx := by
  intro heq
  subst heq
  rw [abortState_phase] at hTx'
  have hinfo' : info' = { info with phase := .Aborted, lockKeys := [] } :=
    (Option.some.inj hTx').symm
  rw [hinfo'] at hAct'
  simp at hAct'

/-- The abort procedure preserves the invariant.  `hspec` says the
label's `specStep` is exactly `dropPending`. -/
theorem Inv.abort {init : Content} {tr : List Label} {s : State}
    (h : Inv init tr s) {tx : TxId} {info : TxInfo} {l : Label}
    (hTx : s.txs tx = some info) (hAct : info.phase = .Active)
    (hspec : specEval init (tr ++ [l]) = dropPending (specEval init tr) tx) :
    Inv init (tr ++ [l]) (abortState s tx info) := by
  have hss : specEval init (tr ++ [l]) = dropPending (specEval init tr) tx := hspec
  refine {
    content := ?_
    consistent := ?_
    txUndo := ?_
    wsPending := ?_
    wsCover := ?_
    writers := ?_
    soleX := ?_
    pendingLive := ?_ }
  · intro k
    rw [abortState_content]
    rw [lookup_undoContent_congr s.content
      (foldPending (specEval init tr)) info.writeSet h.content k]
    rw [hss]
    exact h.txUndo tx info hTx hAct k
  · rw [abortState_content]
    exact contentConsistent_undoContent s.content info.writeSet h.consistent
  · intro tx' info' hTx' hAct' k
    have hne := abortState_active_ne hTx' hAct'
    have hTxs : s.txs tx' = some info' := by
      have := hTx'
      rw [abortState_txs_other s tx tx' info hne] at this
      exact this
    have hOld := h.txUndo tx' info' hTxs hAct'
    have hR : ∀ j, j ∈ info'.writeSet.map (fun e => e.key) →
        contentLookup (foldPending
          (dropPending (dropPending (specEval init tr) tx) tx')) j =
        contentLookup (foldPending
          (dropPending (specEval init tr) tx')) j := by
      intro j hj
      rw [dropPending_comm]
      apply foldPending_dropPending_of_none
      rw [pendingLookup_drop_other (ss := specEval init tr)
        (tx := tx') (tx' := tx) (Ne.symm hne) j]
      exact h.pending_none_of_other_ws hTxs hAct' hne hj
    have hNone : ∀ j, j ∉ info'.writeSet.map (fun e => e.key) →
        pendingLookup (dropPending (specEval init tr) tx) tx' j = none := by
      intro j hj
      rw [pendingLookup_drop_other (ss := specEval init tr)
        (tx := tx) (tx' := tx') hne j]
      exact h.pending_none_of_key_absent' hTxs hAct'
        (fun e he hk => hj (List.mem_map.mpr ⟨e, he, hk⟩))
    rw [hss]
    exact txUndo_transfer hOld hR hNone k
  · intro tx' info' hTx' hAct' e he
    have hne := abortState_active_ne hTx' hAct'
    have hTxs : s.txs tx' = some info' := by
      have := hTx'
      rw [abortState_txs_other s tx tx' info hne] at this
      exact this
    obtain ⟨ov, hov⟩ := h.wsPending tx' info' hTxs hAct' e he
    exact ⟨ov, by
      rw [hss, pendingLookup_drop_other (ss := specEval init tr)
        (tx := tx) (tx' := tx') hne e.key]
      exact hov⟩
  · intro tx' info' hTx' hAct' k ov hov
    have hne := abortState_active_ne hTx' hAct'
    have hTxs : s.txs tx' = some info' := by
      have := hTx'
      rw [abortState_txs_other s tx tx' info hne] at this
      exact this
    have hovOld : pendingLookup (specEval init tr) tx' k = some ov := by
      have := hov
      rw [hss] at this
      rwa [pendingLookup_drop_other (ss := specEval init tr)
        (tx := tx) (tx' := tx') hne k] at this
    exact h.wsCover tx' info' hTxs hAct' k ov hovOld
  · intro tx' k ov hov
    have hovOld : pendingLookup (specEval init tr) tx' k = some ov := by
      have := hov
      rw [hss] at this
      have hne : tx' ≠ tx := by
        intro heq
        subst heq
        rw [pendingLookup_drop_same] at this
        simp at this
      rwa [pendingLookup_drop_other (ss := specEval init tr)
        (tx := tx) (tx' := tx') hne k] at this
    have hne : tx' ≠ tx := by
      intro heq
      subst heq
      rw [hss, pendingLookup_drop_same] at hov
      simp at hov
    rw [abortState_locks]
    exact mem_lockRelease_of_mem (h.writers tx' k ov hovOld) hne
  · rw [abortState_locks]
    exact soleX_lockReleaseAll h.soleX
  · intro e he
    have heOld : e ∈ (specEval init tr).pending := by
      rw [hss] at he
      exact (List.mem_filter.mp he).1
    obtain ⟨info0, hinfo0⟩ := h.pendingLive e heOld
    by_cases hex : e.1 = tx
    · refine ⟨{ info with phase := .Aborted, lockKeys := [] }, ?_⟩
      rw [hex]
      exact abortState_phase s tx info
    · exact ⟨info0, by
        rw [abortState_txs_other s tx e.1 info hex]
        exact hinfo0⟩


theorem commitState_locks (s : State) (tx : TxId) (info : TxInfo) :
    (commitState s tx info).locks = lockReleaseAll s.locks tx := by
  unfold commitState setTx
  split <;> rfl

theorem commitState_content (s : State) (tx : TxId) (info : TxInfo) :
    (commitState s tx info).content = s.content := by
  unfold commitState setTx
  split <;> rfl

theorem commitPending_pending_eq_drop (ss : SpecState) (tx : TxId) :
    (commitPending ss tx).pending = (dropPending ss tx).pending := rfl

theorem pendingLookup_commit_other (ss : SpecState) {tx tx' : TxId}
    (h : tx' ≠ tx) (k : Key) :
    pendingLookup (commitPending ss tx) tx' k =
      pendingLookup ss tx' k := by
  have h1 : pendingLookup (commitPending ss tx) tx' k =
      pendingLookup (dropPending ss tx) tx' k := rfl
  rw [h1]
  exact pendingLookup_drop_other ss h k

theorem pendingLookup_commit_same (ss : SpecState) (tx : TxId) (k : Key) :
    pendingLookup (commitPending ss tx) tx k = none := by
  have h1 : pendingLookup (commitPending ss tx) tx k =
      pendingLookup (dropPending ss tx) tx k := rfl
  rw [h1, pendingLookup_drop_same]

theorem Inv.pending_disjoint_drop {init : Content} {tr : List Label}
    {s : State} (h : Inv init tr s) (tx0 : TxId) :
    ∀ tx tx' k ov ov',
      pendingLookup (dropPending (specEval init tr) tx0) tx k = some ov →
      pendingLookup (dropPending (specEval init tr) tx0) tx' k = some ov' →
      tx = tx' := by
  intro tx tx' k ov ov' h1 h2
  by_cases htx : tx = tx0
  · subst htx
    rw [pendingLookup_drop_same] at h1
    simp at h1
  · have h1' : pendingLookup (specEval init tr) tx k = some ov := by
      rwa [pendingLookup_drop_other (ss := specEval init tr)
        (tx := tx0) (tx' := tx) htx k] at h1
    by_cases htx' : tx' = tx0
    · subst htx'
      rw [pendingLookup_drop_same] at h2
      simp at h2
    · have h2' : pendingLookup (specEval init tr) tx' k = some ov' := by
        rwa [pendingLookup_drop_other (ss := specEval init tr)
          (tx := tx0) (tx' := tx') htx' k] at h2
      exact h.pending_disjoint tx tx' k ov ov' h1' h2'

/-- The commit procedure preserves the invariant. -/
theorem Inv.commit {init : Content} {tr : List Label} {s : State}
    (h : Inv init tr s) {tx : TxId} {info : TxInfo} {l : Label}
    (_hTx : s.txs tx = some info) (_hAct : info.phase = .Active)
    (hspec : specEval init (tr ++ [l]) = commitPending (specEval init tr) tx) :
    Inv init (tr ++ [l]) (commitState s tx info) := by
  have hss : specEval init (tr ++ [l]) = commitPending (specEval init tr) tx := hspec
  refine {
    content := ?_
    consistent := ?_
    txUndo := ?_
    wsPending := ?_
    wsCover := ?_
    writers := ?_
    soleX := ?_
    pendingLive := ?_ }
  · intro k
    rw [commitState_content, hss, h.content k]
    exact lookup_foldPending_commit (specEval init tr) tx h.pending_disjoint k
  · rw [commitState_content]
    exact h.consistent
  · intro tx' info' hTx' hAct' k
    have hne : tx' ≠ tx := by
      intro heq
      rw [heq] at hTx'
      rw [commitState_phase] at hTx'
      have hinfo' : info' = { info with phase := .Committed, lockKeys := [] } :=
        (Option.some.inj hTx').symm
      rw [hinfo'] at hAct'
      simp at hAct'
    have hTxs : s.txs tx' = some info' := by
      have := hTx'
      rw [commitState_txs_other s tx tx' info hne] at this
      exact this
    have hOld := h.txUndo tx' info' hTxs hAct'
    have hR : ∀ j, j ∈ info'.writeSet.map (fun e => e.key) →
        contentLookup (foldPending
          (dropPending (commitPending (specEval init tr) tx) tx')) j =
        contentLookup (foldPending
          (dropPending (specEval init tr) tx')) j := by
      intro j hj
      rw [dropPending_commit_eq (specEval init tr) tx tx' hne]
      exact (lookup_foldPending_commit
        (dropPending (specEval init tr) tx') tx
        (h.pending_disjoint_drop tx') j).symm
    have hNone : ∀ j, j ∉ info'.writeSet.map (fun e => e.key) →
        pendingLookup (commitPending (specEval init tr) tx) tx' j = none := by
      intro j hj
      rw [pendingLookup_commit_other (specEval init tr) hne j]
      exact h.pending_none_of_key_absent' hTxs hAct'
        (fun e he hk => hj (List.mem_map.mpr ⟨e, he, hk⟩))
    rw [hss]
    exact txUndo_transfer hOld hR hNone k
  · intro tx' info' hTx' hAct' e he
    have hne : tx' ≠ tx := by
      intro heq
      rw [heq] at hTx'
      rw [commitState_phase] at hTx'
      have hinfo' : info' = { info with phase := .Committed, lockKeys := [] } :=
        (Option.some.inj hTx').symm
      rw [hinfo'] at hAct'
      simp at hAct'
    have hTxs : s.txs tx' = some info' := by
      have := hTx'
      rw [commitState_txs_other s tx tx' info hne] at this
      exact this
    obtain ⟨ov, hov⟩ := h.wsPending tx' info' hTxs hAct' e he
    exact ⟨ov, by
      rw [hss, pendingLookup_commit_other (specEval init tr) hne e.key]
      exact hov⟩
  · intro tx' info' hTx' hAct' k ov hov
    have hne : tx' ≠ tx := by
      intro heq
      rw [heq] at hTx'
      rw [commitState_phase] at hTx'
      have hinfo' : info' = { info with phase := .Committed, lockKeys := [] } :=
        (Option.some.inj hTx').symm
      rw [hinfo'] at hAct'
      simp at hAct'
    have hTxs : s.txs tx' = some info' := by
      have := hTx'
      rw [commitState_txs_other s tx tx' info hne] at this
      exact this
    have hovOld : pendingLookup (specEval init tr) tx' k = some ov := by
      have := hov
      rw [hss] at this
      rwa [pendingLookup_commit_other (specEval init tr) hne k] at this
    exact h.wsCover tx' info' hTxs hAct' k ov hovOld
  · intro tx' k ov hov
    have hne : tx' ≠ tx := by
      intro heq
      rw [heq] at hov
      rw [hss, pendingLookup_commit_same] at hov
      simp at hov
    have hovOld : pendingLookup (specEval init tr) tx' k = some ov := by
      have := hov
      rw [hss, pendingLookup_commit_other (specEval init tr) hne k] at this
      exact this
    rw [commitState_locks]
    exact mem_lockRelease_of_mem (h.writers tx' k ov hovOld) hne
  · rw [commitState_locks]
    exact soleX_lockReleaseAll h.soleX
  · intro e he
    have heOld : e ∈ (specEval init tr).pending := by
      rw [hss] at he
      rw [show (commitPending (specEval init tr) tx).pending =
            (dropPending (specEval init tr) tx).pending from rfl] at he
      exact (List.mem_filter.mp he).1
    obtain ⟨info0, hinfo0⟩ := h.pendingLive e heOld
    by_cases hex : e.1 = tx
    · refine ⟨{ info with phase := .Committed, lockKeys := [] }, ?_⟩
      rw [hex]
      exact commitState_phase s tx info
    · exact ⟨info0, by
        rw [commitState_txs_other s tx e.1 info hex]
        exact hinfo0⟩


theorem pendingLookup_append_other (ss : SpecState) {tx tx' : TxId}
    (h : tx' ≠ tx) (k k' : Key) (img : Option Value) :
    pendingLookup { ss with pending := ss.pending ++ [(tx, k, img)] } tx' k' =
      pendingLookup ss tx' k' := by
  apply pendingLookup_append_of_not
  have hb : (tx == tx') = false := beq_false_of_ne (Ne.symm h)
  simp [hb]

/-- The updated per-transaction info of a put. -/
def putInfo (info : TxInfo) (k : Key) (before : Option Value)
    (lsn : Lsn) : TxInfo :=
  { noteLock info k with
    writeSet := info.writeSet ++ [{ key := k, before := before }]
    lastLsn := lsn }

/-- The state produced by `Tx.put` (the `putOk` constructor). -/
def putState (s : State) (tx : TxId) (info : TxInfo) (k : Key)
    (v : Value) : State :=
  setTx
    { s with
      locks := lockAcquire s.locks tx k .Exclusive
      wal := s.wal ++ [updRecord tx info k
        (contentLookup s.content k) (some v)]
      content := contentSet s.content k v }
    tx (putInfo info k (contentLookup s.content k)
      (walByteLength s.wal).toUInt64)

theorem putState_content (s : State) (tx : TxId) (info : TxInfo)
    (k : Key) (v : Value) :
    (putState s tx info k v).content = contentSet s.content k v := by
  simp [putState, setTx]

theorem putState_locks (s : State) (tx : TxId) (info : TxInfo)
    (k : Key) (v : Value) :
    (putState s tx info k v).locks =
      lockAcquire s.locks tx k .Exclusive := by
  simp [putState, setTx]

theorem putState_txs_other (s : State) (tx tx' : TxId) (info : TxInfo)
    (k : Key) (v : Value) (h : tx' ≠ tx) :
    (putState s tx info k v).txs tx' = s.txs tx' := by
  simp [putState, setTx, h]

theorem putInfo_writeSet (info : TxInfo) (k : Key) (before : Option Value)
    (lsn : Lsn) :
    (putInfo info k before lsn).writeSet =
      info.writeSet ++ [{ key := k, before := before }] := rfl

theorem putInfo_phase (info : TxInfo) (k : Key) (before : Option Value)
    (lsn : Lsn) :
    (putInfo info k before lsn).phase = info.phase := by
  simp [putInfo, noteLock_phase]

theorem putState_phase (s : State) (tx : TxId) (info : TxInfo)
    (k : Key) (v : Value) :
    (putState s tx info k v).txs tx =
      some (putInfo info k (contentLookup s.content k)
        (walByteLength s.wal).toUInt64) := by
  simp [putState, setTx]

/-- The state produced by a successful `Tx.delete_` (the `deleteOk`
constructor). -/
def deleteState (s : State) (tx : TxId) (info : TxInfo)
    (k : Key) : State :=
  setTx
    { s with
      locks := lockAcquire s.locks tx k .Exclusive
      wal := s.wal ++ [updRecord tx info k (contentLookup s.content k) none]
      content := contentErase s.content k }
    tx (putInfo info k (contentLookup s.content k)
      (walByteLength s.wal).toUInt64)

theorem deleteState_content (s : State) (tx : TxId) (info : TxInfo)
    (k : Key) :
    (deleteState s tx info k).content = contentErase s.content k := by
  simp [deleteState, setTx]

theorem deleteState_locks (s : State) (tx : TxId) (info : TxInfo)
    (k : Key) :
    (deleteState s tx info k).locks =
      lockAcquire s.locks tx k .Exclusive := by
  simp [deleteState, setTx]

theorem deleteState_txs_other (s : State) (tx tx' : TxId) (info : TxInfo)
    (k : Key) (h : tx' ≠ tx) :
    (deleteState s tx info k).txs tx' = s.txs tx' := by
  simp [deleteState, setTx, h]

theorem deleteState_phase (s : State) (tx : TxId) (info : TxInfo)
    (k : Key) :
    (deleteState s tx info k).txs tx =
      some (putInfo info k (contentLookup s.content k)
        (walByteLength s.wal).toUInt64) := by
  simp [deleteState, setTx]

/-- The exclusive lock acquisition of a put. -/
theorem Inv.put {init : Content} {tr : List Label} {s : State}
    (h : Inv init tr s) {tx : TxId} {info : TxInfo} {k : Key} {v : Value}
    {l : Label} (hTx : s.txs tx = some info) (hAct : info.phase = .Active)
    (hLock : canAcquire s.locks tx k .Exclusive = true)
    (hspec : specEval init (tr ++ [l]) =
      specStep (specEval init tr) (.put tx k v)) :
    Inv init (tr ++ [l]) (putState s tx info k v) := by
  have hssStep : specEval init (tr ++ [l]) =
      specStep (specEval init tr) (.put tx k v) := hspec
  have hssRec : specEval init (tr ++ [l]) =
      { specEval init tr with
        pending := (specEval init tr).pending ++ [(tx, k, (some v))] } := by
    rw [hssStep, specStep_put]
  have hdropSelf : dropPending
      { specEval init tr with
        pending := (specEval init tr).pending ++ [(tx, k, (some v))] } tx =
      dropPending (specEval init tr) tx := by
    unfold dropPending
    simp only
    rw [List.filter_append]
    simp
  refine {
    content := ?_
    consistent := ?_
    txUndo := ?_
    wsPending := ?_
    wsCover := ?_
    writers := ?_
    soleX := ?_
    pendingLive := ?_ }
  · intro j
    rw [putState_content, hssStep, foldPending_put]
    by_cases hjk : j = k
    · rw [hjk]
      rw [lookup_applyPending_single_self]
      show contentLookup (contentSet s.content k v) k = some v
      rw [show contentSet s.content k v =
          contentApplyImage s.content k (some v) from rfl]
      exact lookup_applyImage_self s.content k (some v)
    · rw [lookup_applyPending_single_of_ne
        (foldPending (specEval init tr)) tx k j (some v) hjk]
      rw [lookup_set_of_ne s.content k j v hjk]
      exact h.content j
  · rw [putState_content]
    exact contentConsistent_applyImage s.content k (some v) h.consistent
  · intro tx' info' hTx' hAct' j
    by_cases hsame : tx' = tx
    · subst tx'
      rw [putState_phase] at hTx'
      have hinfo' : info' = putInfo info k (contentLookup s.content k)
          (walByteLength s.wal).toUInt64 := (Option.some.inj hTx').symm
      subst info'
      rw [hssStep, foldPending_put, putInfo_writeSet, undoContent_append_single]
      have hbefore : contentLookup s.content k =
          contentLookup (foldPending (specEval init tr)) k := h.content k
      rw [lookup_undoContent_congr
        (contentApplyImage (applyPending (foldPending (specEval init tr))
            [(tx, k, (some v))]) k (contentLookup s.content k))
        (foldPending (specEval init tr))
        (info.writeSet)
        (lookup_applyImage_applyImage_self
          (foldPending (specEval init tr)) k (some v)
          (contentLookup s.content k) hbefore) j]
      rw [h.txUndo tx info hTx hAct j, specStep_put, hdropSelf]
    · have hne : tx' ≠ tx := hsame
      have hTxs : s.txs tx' = some info' := by
        have := hTx'
        rw [putState_txs_other s tx tx' info k v hne] at this
        exact this
      have hOld := h.txUndo tx' info' hTxs hAct'
      have hknot : ∀ e ∈ info'.writeSet, e.key ≠ k := by
        intro e he hek
        obtain ⟨ov, hov⟩ := h.wsPending tx' info' hTxs hAct' e he
        rw [hek] at hov
        have hX := h.writers tx' k ov hov
        have hAll := canAcquire_exclusive hLock
        exact hne (hAll (tx', .Exclusive) hX)
      have hR : ∀ j, j ∈ info'.writeSet.map (fun e => e.key) →
          contentLookup (foldPending
            (dropPending { specEval init tr with
              pending := (specEval init tr).pending ++ [(tx, k, (some v))] } tx')) j =
          contentLookup (foldPending
            (dropPending (specEval init tr) tx')) j := by
        intro j hj
        rcases List.mem_map.mp hj with ⟨e, he, hk⟩
        have hjk : j ≠ k := by
          intro heq
          exact hknot e he (hk.trans heq)
        have hdrop : dropPending { specEval init tr with
              pending := (specEval init tr).pending ++ [(tx, k, (some v))] } tx' =
            { dropPending (specEval init tr) tx' with
              pending := (dropPending (specEval init tr) tx').pending ++
                [(tx, k, (some v))] } := by
          unfold dropPending
          simp only
          rw [List.filter_append]
          have hkeep : ([(tx, k, (some v))].filter
                (fun e => !(e.1 == tx'))) = [(tx, k, (some v))] := by
            rw [List.filter_eq_self]
            intro e he
            simp at he
            subst he
            simp [Ne.symm hne]
          rw [hkeep]
        rw [hdrop]
        exact lookup_foldPending_append_of_ne
          (dropPending (specEval init tr) tx') tx k (some v) j hjk
      have hNone : ∀ j, j ∉ info'.writeSet.map (fun e => e.key) →
          pendingLookup { specEval init tr with
            pending := (specEval init tr).pending ++ [(tx, k, (some v))] } tx' j = none := by
        intro j hj
        rw [pendingLookup_append_other (ss := specEval init tr) hne k j (some v)]
        exact h.pending_none_of_key_absent' hTxs hAct'
          (fun e he hek => hj (List.mem_map.mpr ⟨e, he, hek⟩))
      rw [hssStep]
      exact txUndo_transfer hOld hR hNone j
  · intro tx' info' hTx' hAct' e he
    by_cases hsame : tx' = tx
    · subst tx'
      rw [putState_phase] at hTx'
      have hinfo' : info' = putInfo info k (contentLookup s.content k)
          (walByteLength s.wal).toUInt64 := (Option.some.inj hTx').symm
      subst info'
      rw [putInfo_writeSet] at he
      rw [List.mem_append] at he
      rcases he with hold | hnew
      · obtain ⟨ov, hov⟩ := h.wsPending tx info hTx hAct e hold
        by_cases hek : e.key = k
        · exact ⟨some v, by
            rw [hssRec, hek, pendingLookup_append_same]⟩
        · have hnot : ¬ ((tx, k, (some v)).1 == tx && (tx, k, (some v)).2.1 == e.key) = true := by
            have hkk : (k == e.key) = false := beq_false_of_ne (Ne.symm hek)
            simp [hkk]
          exact ⟨ov, by
            rw [hssRec, pendingLookup_append_of_not (ss := specEval init tr)
              (e := (tx, k, (some v))) (tx := tx) (k := e.key) hnot]
            exact hov⟩
      · rw [List.mem_singleton] at hnew
        subst hnew
        exact ⟨some v, by rw [hssRec, pendingLookup_append_same]⟩
    · have hne : tx' ≠ tx := hsame
      have hTxs : s.txs tx' = some info' := by
        have := hTx'
        rw [putState_txs_other s tx tx' info k v hne] at this
        exact this
      obtain ⟨ov, hov⟩ := h.wsPending tx' info' hTxs hAct' e he
      exact ⟨ov, by
        rw [hssRec, pendingLookup_append_other (ss := specEval init tr) hne k e.key (some v)]
        exact hov⟩
  · intro tx' info' hTx' hAct' k' ov hov
    by_cases hsame : tx' = tx
    · subst tx'
      rw [putState_phase] at hTx'
      have hinfo' : info' = putInfo info k (contentLookup s.content k)
          (walByteLength s.wal).toUInt64 := (Option.some.inj hTx').symm
      subst info'
      rw [putInfo_writeSet] 
      rw [hssRec] at hov
      by_cases hk : k' = k
      · rw [hk]
        refine ⟨{ key := k, before := contentLookup s.content k }, ?_, rfl⟩
        simp
      · have hnot : ¬ ((tx, k, (some v)).1 == tx && (tx, k, (some v)).2.1 == k') = true := by
          have hkk : (k == k') = false := beq_false_of_ne (Ne.symm hk)
          simp [hkk]
        have hovOld : pendingLookup (specEval init tr) tx k' = some ov := by
          rwa [pendingLookup_append_of_not (ss := specEval init tr)
            (e := (tx, k, (some v))) (tx := tx) (k := k') hnot] at hov
        obtain ⟨e, he, hk'⟩ := h.wsCover tx info hTx hAct k' ov hovOld
        exact ⟨e, List.mem_append.mpr (Or.inl he), hk'⟩
    · have hne : tx' ≠ tx := hsame
      have hTxs : s.txs tx' = some info' := by
        have := hTx'
        rw [putState_txs_other s tx tx' info k v hne] at this
        exact this
      have hovOld : pendingLookup (specEval init tr) tx' k' = some ov := by
        rwa [hssRec, pendingLookup_append_other (ss := specEval init tr) hne k k' (some v)] at hov
      exact h.wsCover tx' info' hTxs hAct' k' ov hovOld
  · intro tx' k' ov hov
    by_cases hsame : tx' = tx
    · subst tx'
      rw [hssRec] at hov
      rw [putState_locks]
      by_cases hk : k' = k
      · rw [hk]
        exact mem_lockAcquire_excl_self
      · have hnot : ¬ ((tx, k, (some v)).1 == tx && (tx, k, (some v)).2.1 == k') = true := by
          have hkk : (k == k') = false := beq_false_of_ne (Ne.symm hk)
          simp [hkk]
        have hovOld : pendingLookup (specEval init tr) tx k' = some ov := by
          rwa [pendingLookup_append_of_not (ss := specEval init tr)
            (e := (tx, k, (some v))) (tx := tx) (k := k') hnot] at hov
        exact mem_lockAcquire_excl_of_mem (mode := .Exclusive)
          (h.writers tx k' ov hovOld)
    · have hne : tx' ≠ tx := hsame
      have hovOld : pendingLookup (specEval init tr) tx' k' = some ov := by
        rwa [hssRec, pendingLookup_append_other (ss := specEval init tr) hne k k' (some v)] at hov
      rw [putState_locks]
      exact mem_lockAcquire_excl_of_mem (mode := .Exclusive)
        (h.writers tx' k' ov hovOld)
  · rw [putState_locks]
    exact soleX_lockAcquire_exclusive h.soleX hLock
  · intro e he
    rw [hssRec] at he
    rw [List.mem_append] at he
    rcases he with hold | hnew
    · obtain ⟨info0, hinfo0⟩ := h.pendingLive e hold
      by_cases hex : e.1 = tx
      · rw [hex]
        exact ⟨putInfo info k (contentLookup s.content k)
            (walByteLength s.wal).toUInt64, putState_phase s tx info k v⟩
      · exact ⟨info0, by
          rw [putState_txs_other s tx e.1 info k v hex]
          exact hinfo0⟩
    · rw [List.mem_singleton] at hnew
      subst hnew
      exact ⟨putInfo info k (contentLookup s.content k)
          (walByteLength s.wal).toUInt64, putState_phase s tx info k v⟩


theorem Inv.delete {init : Content} {tr : List Label} {s : State}
    (h : Inv init tr s) {tx : TxId} {info : TxInfo} {k : Key}
    {l : Label} (hTx : s.txs tx = some info) (hAct : info.phase = .Active)
    (hLock : canAcquire s.locks tx k .Exclusive = true)
    (hspec : specEval init (tr ++ [l]) =
      specStep (specEval init tr) (.delete tx k)) :
    Inv init (tr ++ [l]) (deleteState s tx info k) := by
  have hssStep : specEval init (tr ++ [l]) =
      specStep (specEval init tr) (.delete tx k) := hspec
  have hssRec : specEval init (tr ++ [l]) =
      { specEval init tr with
        pending := (specEval init tr).pending ++ [(tx, k, (none : Option Value))] } := by
    rw [hssStep, specStep_delete]
  have hdropSelf : dropPending
      { specEval init tr with
        pending := (specEval init tr).pending ++ [(tx, k, (none : Option Value))] } tx =
      dropPending (specEval init tr) tx := by
    unfold dropPending
    simp only
    rw [List.filter_append]
    simp
  refine {
    content := ?_
    consistent := ?_
    txUndo := ?_
    wsPending := ?_
    wsCover := ?_
    writers := ?_
    soleX := ?_
    pendingLive := ?_ }
  · intro j
    rw [deleteState_content, hssStep, foldPending_delete]
    by_cases hjk : j = k
    · rw [hjk]
      rw [lookup_applyPending_single_self]
      show contentLookup (contentErase s.content k) k = none
      rw [show contentErase s.content k =
          contentApplyImage s.content k none from rfl]
      exact lookup_applyImage_self s.content k none
    · rw [lookup_applyPending_single_of_ne
        (foldPending (specEval init tr)) tx k j none hjk]
      rw [lookup_erase_of_ne s.content k j hjk]
      exact h.content j
  · rw [deleteState_content]
    exact contentConsistent_applyImage s.content k none h.consistent
  · intro tx' info' hTx' hAct' j
    by_cases hsame : tx' = tx
    · subst tx'
      rw [deleteState_phase] at hTx'
      have hinfo' : info' = putInfo info k (contentLookup s.content k)
          (walByteLength s.wal).toUInt64 := (Option.some.inj hTx').symm
      subst info'
      rw [hssStep, foldPending_delete, putInfo_writeSet, undoContent_append_single]
      have hbefore : contentLookup s.content k =
          contentLookup (foldPending (specEval init tr)) k := h.content k
      rw [lookup_undoContent_congr
        (contentApplyImage (applyPending (foldPending (specEval init tr))
            [(tx, k, (none : Option Value))]) k (contentLookup s.content k))
        (foldPending (specEval init tr))
        (info.writeSet)
        (lookup_applyImage_applyImage_self
          (foldPending (specEval init tr)) k none
          (contentLookup s.content k) hbefore) j]
      rw [h.txUndo tx info hTx hAct j, specStep_delete, hdropSelf]
    · have hne : tx' ≠ tx := hsame
      have hTxs : s.txs tx' = some info' := by
        have := hTx'
        rw [deleteState_txs_other s tx tx' info k hne] at this
        exact this
      have hOld := h.txUndo tx' info' hTxs hAct'
      have hknot : ∀ e ∈ info'.writeSet, e.key ≠ k := by
        intro e he hek
        obtain ⟨ov, hov⟩ := h.wsPending tx' info' hTxs hAct' e he
        rw [hek] at hov
        have hX := h.writers tx' k ov hov
        have hAll := canAcquire_exclusive hLock
        exact hne (hAll (tx', .Exclusive) hX)
      have hR : ∀ j, j ∈ info'.writeSet.map (fun e => e.key) →
          contentLookup (foldPending
            (dropPending { specEval init tr with
              pending := (specEval init tr).pending ++ [(tx, k, (none : Option Value))] } tx')) j =
          contentLookup (foldPending
            (dropPending (specEval init tr) tx')) j := by
        intro j hj
        rcases List.mem_map.mp hj with ⟨e, he, hk⟩
        have hjk : j ≠ k := by
          intro heq
          exact hknot e he (hk.trans heq)
        have hdrop : dropPending { specEval init tr with
              pending := (specEval init tr).pending ++ [(tx, k, (none : Option Value))] } tx' =
            { dropPending (specEval init tr) tx' with
              pending := (dropPending (specEval init tr) tx').pending ++
                [(tx, k, (none : Option Value))] } := by
          unfold dropPending
          simp only
          rw [List.filter_append]
          have hkeep : ([(tx, k, (none : Option Value))].filter
                (fun e => !(e.1 == tx'))) = [(tx, k, (none : Option Value))] := by
            rw [List.filter_eq_self]
            intro e he
            simp at he
            subst he
            simp [Ne.symm hne]
          rw [hkeep]
        rw [hdrop]
        exact lookup_foldPending_append_of_ne
          (dropPending (specEval init tr) tx') tx k (none : Option Value) j hjk
      have hNone : ∀ j, j ∉ info'.writeSet.map (fun e => e.key) →
          pendingLookup { specEval init tr with
            pending := (specEval init tr).pending ++ [(tx, k, (none : Option Value))] } tx' j = none := by
        intro j hj
        rw [pendingLookup_append_other (ss := specEval init tr) hne k j none]
        exact h.pending_none_of_key_absent' hTxs hAct'
          (fun e he hek => hj (List.mem_map.mpr ⟨e, he, hek⟩))
      rw [hssStep]
      exact txUndo_transfer hOld hR hNone j
  · intro tx' info' hTx' hAct' e he
    by_cases hsame : tx' = tx
    · subst tx'
      rw [deleteState_phase] at hTx'
      have hinfo' : info' = putInfo info k (contentLookup s.content k)
          (walByteLength s.wal).toUInt64 := (Option.some.inj hTx').symm
      subst info'
      rw [putInfo_writeSet] at he
      rw [List.mem_append] at he
      rcases he with hold | hnew
      · obtain ⟨ov, hov⟩ := h.wsPending tx info hTx hAct e hold
        by_cases hek : e.key = k
        · exact ⟨none, by
            rw [hssRec, hek, pendingLookup_append_same]⟩
        · have hnot : ¬ ((tx, k, (none : Option Value)).1 == tx && (tx, k, (none : Option Value)).2.1 == e.key) = true := by
            have hkk : (k == e.key) = false := beq_false_of_ne (Ne.symm hek)
            simp [hkk]
          exact ⟨ov, by
            rw [hssRec, pendingLookup_append_of_not (ss := specEval init tr)
              (e := (tx, k, (none : Option Value))) (tx := tx) (k := e.key) hnot]
            exact hov⟩
      · rw [List.mem_singleton] at hnew
        subst hnew
        exact ⟨none, by rw [hssRec, pendingLookup_append_same]⟩
    · have hne : tx' ≠ tx := hsame
      have hTxs : s.txs tx' = some info' := by
        have := hTx'
        rw [deleteState_txs_other s tx tx' info k hne] at this
        exact this
      obtain ⟨ov, hov⟩ := h.wsPending tx' info' hTxs hAct' e he
      exact ⟨ov, by
        rw [hssRec, pendingLookup_append_other (ss := specEval init tr) hne k e.key none]
        exact hov⟩
  · intro tx' info' hTx' hAct' k' ov hov
    by_cases hsame : tx' = tx
    · subst tx'
      rw [deleteState_phase] at hTx'
      have hinfo' : info' = putInfo info k (contentLookup s.content k)
          (walByteLength s.wal).toUInt64 := (Option.some.inj hTx').symm
      subst info'
      rw [putInfo_writeSet] 
      rw [hssRec] at hov
      by_cases hk : k' = k
      · rw [hk]
        refine ⟨{ key := k, before := contentLookup s.content k }, ?_, rfl⟩
        simp
      · have hnot : ¬ ((tx, k, (none : Option Value)).1 == tx && (tx, k, (none : Option Value)).2.1 == k') = true := by
          have hkk : (k == k') = false := beq_false_of_ne (Ne.symm hk)
          simp [hkk]
        have hovOld : pendingLookup (specEval init tr) tx k' = some ov := by
          rwa [pendingLookup_append_of_not (ss := specEval init tr)
            (e := (tx, k, (none : Option Value))) (tx := tx) (k := k') hnot] at hov
        obtain ⟨e, he, hk'⟩ := h.wsCover tx info hTx hAct k' ov hovOld
        exact ⟨e, List.mem_append.mpr (Or.inl he), hk'⟩
    · have hne : tx' ≠ tx := hsame
      have hTxs : s.txs tx' = some info' := by
        have := hTx'
        rw [deleteState_txs_other s tx tx' info k hne] at this
        exact this
      have hovOld : pendingLookup (specEval init tr) tx' k' = some ov := by
        rwa [hssRec, pendingLookup_append_other (ss := specEval init tr) hne k k' none] at hov
      exact h.wsCover tx' info' hTxs hAct' k' ov hovOld
  · intro tx' k' ov hov
    by_cases hsame : tx' = tx
    · subst tx'
      rw [hssRec] at hov
      rw [deleteState_locks]
      by_cases hk : k' = k
      · rw [hk]
        exact mem_lockAcquire_excl_self
      · have hnot : ¬ ((tx, k, (none : Option Value)).1 == tx && (tx, k, (none : Option Value)).2.1 == k') = true := by
          have hkk : (k == k') = false := beq_false_of_ne (Ne.symm hk)
          simp [hkk]
        have hovOld : pendingLookup (specEval init tr) tx k' = some ov := by
          rwa [pendingLookup_append_of_not (ss := specEval init tr)
            (e := (tx, k, (none : Option Value))) (tx := tx) (k := k') hnot] at hov
        exact mem_lockAcquire_excl_of_mem (mode := .Exclusive)
          (h.writers tx k' ov hovOld)
    · have hne : tx' ≠ tx := hsame
      have hovOld : pendingLookup (specEval init tr) tx' k' = some ov := by
        rwa [hssRec, pendingLookup_append_other (ss := specEval init tr) hne k k' none] at hov
      rw [deleteState_locks]
      exact mem_lockAcquire_excl_of_mem (mode := .Exclusive)
        (h.writers tx' k' ov hovOld)
  · rw [deleteState_locks]
    exact soleX_lockAcquire_exclusive h.soleX hLock
  · intro e he
    rw [hssRec] at he
    rw [List.mem_append] at he
    rcases he with hold | hnew
    · obtain ⟨info0, hinfo0⟩ := h.pendingLive e hold
      by_cases hex : e.1 = tx
      · rw [hex]
        exact ⟨putInfo info k (contentLookup s.content k)
            (walByteLength s.wal).toUInt64, deleteState_phase s tx info k⟩
      · exact ⟨info0, by
          rw [deleteState_txs_other s tx e.1 info k hex]
          exact hinfo0⟩
    · rw [List.mem_singleton] at hnew
      subst hnew
      exact ⟨putInfo info k (contentLookup s.content k)
          (walByteLength s.wal).toUInt64, deleteState_phase s tx info k⟩


-- ------------------------------------------------------------------
-- Section 5 — the literal statement is false: an executable
-- counterexample with a duplicated key in the initial content.
-- ------------------------------------------------------------------

/-- A concrete key. -/
def cexKey : Key := ByteArray.mk #[0]

/-- Two distinct values for the same key. -/
def cexV1 : Value := ByteArray.empty
def cexV2 : Value := ByteArray.mk #[1]

theorem cexV1_ne_cexV2 : cexV1 ≠ cexV2 := by decide

/-- Initial content with two entries for one key. -/
def cexInit : Content := [(cexKey, cexV1), (cexKey, cexV2)]

/-- The trace: begin a transaction, then scan the whole database. -/
def cexTrace : List Label :=
  [.begin 1, .scan 1 ByteArray.empty ByteArray.empty cexInit]

def cexS1 : State :=
  setTx { initialState cexInit with nextTxId := 1 + 1 } 1 ({} : TxInfo)

def cexS2 : State :=
  setTx
    { cexS1 with
      locks := (scanEntries cexS1.content ByteArray.empty ByteArray.empty).foldl
        (fun ls e => lockAcquire ls 1 e.1 .Shared) cexS1.locks }
    1
    ((scanEntries cexS1.content ByteArray.empty ByteArray.empty).foldl
      (fun inf e => noteLock inf e.1) ({} : TxInfo))

theorem cex_scanEntries : scanEntries cexInit ByteArray.empty ByteArray.empty =
    cexInit := rfl

theorem cex_step1 : Step (initialState cexInit) (.begin 1) cexS1 :=
  Step.begin

theorem cex_step2 : Step cexS1
    (.scan 1 ByteArray.empty ByteArray.empty cexInit) cexS2 := by
  apply Step.scanOk
  · rfl
  · rfl
  · intro e he
    simp [canAcquire, holders, cexS1, setTx, initialState]

theorem cex_execution : Execution (initialState cexInit) cexTrace cexS2 :=
  Execution.cons cex_step1 (Execution.cons cex_step2 Execution.nil)

/-- The scan observes both entries of the duplicated key. -/
theorem cex_not_dirty : ¬ NoDirtyReads cexInit cexTrace := by
  intro h
  rcases h with ⟨_, hscan⟩
  have hm : (cexKey, cexV2) ∈ cexInit := by simp [cexInit]
  have hres := hscan [.begin 1] 1 ByteArray.empty ByteArray.empty cexInit
    [] cexKey cexV2 rfl hm
  rw [show readExpected (specEval cexInit [.begin 1]) 1 cexKey =
      some cexV1 from rfl] at hres
  have hv : cexV1 = cexV2 := Option.some.inj hres
  exact cexV1_ne_cexV2 hv

/-- The literal `TheoremA` is false. -/
theorem theoremA_literal_false : ¬ TheoremA := by
  intro hTA
  let Realizable : List Label → Prop :=
    fun tr => ∃ s, Execution (initialState cexInit) tr s
  have hPMA : PlatformMutexAtomicity cexInit Realizable := by
    intro tr hr
    exact hr
  have hreal : Realizable cexTrace := ⟨cexS2, cex_execution⟩
  exact cex_not_dirty (hTA cexInit Realizable hPMA cexTrace hreal).1


-- ------------------------------------------------------------------
-- Section 4e — transparent and lock-only steps.
-- ------------------------------------------------------------------

/-- A step that changes neither content, locks, transactions, nor the
speculative state. -/
theorem Inv.frame {init : Content} {tr : List Label} {s : State}
    (h : Inv init tr s) {s' : State} {l : Label}
    (hspec : specEval init (tr ++ [l]) = specEval init tr)
    (hc : s'.content = s.content)
    (hl : s'.locks = s.locks)
    (ht : s'.txs = s.txs) :
    Inv init (tr ++ [l]) s' := by
  refine {
    content := ?_
    consistent := ?_
    txUndo := ?_
    wsPending := ?_
    wsCover := ?_
    writers := ?_
    soleX := ?_
    pendingLive := ?_ }
  · intro k; rw [hc, hspec]; exact h.content k
  · rw [hc]; exact h.consistent
  · intro tx info hTx hAct k
    rw [ht] at hTx
    rw [hspec]
    rw [h.txUndo tx info hTx hAct k]
  · intro tx info hTx hAct e he
    rw [ht] at hTx
    rw [hspec]
    exact h.wsPending tx info hTx hAct e he
  · intro tx info hTx hAct k ov hov
    rw [ht] at hTx
    rw [hspec] at hov
    exact h.wsCover tx info hTx hAct k ov hov
  · intro tx k ov hov
    rw [hspec] at hov
    rw [hl]
    exact h.writers tx k ov hov
  · rw [hl]; exact h.soleX
  · intro e he
    rw [hspec] at he
    obtain ⟨info, hinfo⟩ := h.pendingLive e he
    exact ⟨info, by rw [ht]; exact hinfo⟩

/-- A step that only acquires one lock for `tx` and records it in `tx`'s
transaction info (the `getOk` / `deleteMissing` shape). -/
theorem Inv.lockNote {init : Content} {tr : List Label} {s : State}
    (h : Inv init tr s) {s' : State} {l : Label} {tx : TxId}
    {info : TxInfo} {k : Key} {mode : LockMode}
    (hTx : s.txs tx = some info) (hAct : info.phase = .Active)
    (hspec : specEval init (tr ++ [l]) = specEval init tr)
    (hc : s'.content = s.content)
    (_hl : s'.locks = lockAcquire s.locks tx k mode)
    (hself : s'.txs tx = some (noteLock info k))
    (hother : ∀ tx', tx' ≠ tx → s'.txs tx' = s.txs tx')
    (hsole : SoleX s'.locks)
    (hXpres : ∀ tx' k' ov, pendingLookup (specEval init tr) tx' k' = some ov →
      (tx', .Exclusive) ∈ holders s'.locks k') :
    Inv init (tr ++ [l]) s' := by
  refine {
    content := ?_
    consistent := ?_
    txUndo := ?_
    wsPending := ?_
    wsCover := ?_
    writers := ?_
    soleX := ?_
    pendingLive := ?_ }
  · intro j; rw [hc, hspec]; exact h.content j
  · rw [hc]; exact h.consistent
  · intro tx' info' hTx' hAct' j
    by_cases hsame : tx' = tx
    · subst tx'
      rw [hself] at hTx'
      have hinfo' : info' = noteLock info k := (Option.some.inj hTx').symm
      subst info'
      rw [hspec, noteLock_writeSet]
      exact h.txUndo tx info hTx hAct j
    · have hTxs : s.txs tx' = some info' := by
        have := hTx'
        rw [hother tx' hsame] at this
        exact this
      rw [hspec]
      exact h.txUndo tx' info' hTxs hAct' j
  · intro tx' info' hTx' hAct' e he
    by_cases hsame : tx' = tx
    · subst tx'
      rw [hself] at hTx'
      have hinfo' : info' = noteLock info k := (Option.some.inj hTx').symm
      subst info'
      rw [hspec]
      rw [noteLock_writeSet] at he
      exact h.wsPending tx info hTx hAct e he
    · have hTxs : s.txs tx' = some info' := by
        have := hTx'
        rw [hother tx' hsame] at this
        exact this
      rw [hspec]
      exact h.wsPending tx' info' hTxs hAct' e he
  · intro tx' info' hTx' hAct' k' ov hov
    by_cases hsame : tx' = tx
    · subst tx'
      rw [hself] at hTx'
      have hinfo' : info' = noteLock info k := (Option.some.inj hTx').symm
      subst info'
      rw [hspec] at hov
      obtain ⟨e, he, hk⟩ := h.wsCover tx info hTx hAct k' ov hov
      refine ⟨e, ?_, hk⟩
      rw [noteLock_writeSet]
      exact he
    · have hTxs : s.txs tx' = some info' := by
        have := hTx'
        rw [hother tx' hsame] at this
        exact this
      rw [hspec] at hov
      exact h.wsCover tx' info' hTxs hAct' k' ov hov
  · intro tx' k' ov hov
    rw [hspec] at hov
    exact hXpres tx' k' ov hov
  · exact hsole
  · intro e he
    rw [hspec] at he
    obtain ⟨info0, hinfo0⟩ := h.pendingLive e he
    by_cases hex : e.1 = tx
    · rw [hex]
      exact ⟨noteLock info k, hself⟩
    · exact ⟨info0, by rw [hother e.1 hex]; exact hinfo0⟩

/-- A step that acquires shared locks on a list of keys and records them
in `tx`'s info (the `scanOk` shape). -/
theorem Inv.acquireKeys {init : Content} {tr : List Label} {s : State}
    (h : Inv init tr s) {s' : State} {l : Label} {tx : TxId}
    {info : TxInfo} {keys : List Key} {info' : TxInfo}
    (hTx : s.txs tx = some info) (hAct : info.phase = .Active)
    (hspec : specEval init (tr ++ [l]) = specEval init tr)
    (hc : s'.content = s.content)
    (_hl : s'.locks = keys.foldl (fun ls k => lockAcquire ls tx k .Shared) s.locks)
    (hself : s'.txs tx = some info')
    (hws : info'.writeSet = info.writeSet)
    (_hph : info'.phase = info.phase)
    (hother : ∀ tx', tx' ≠ tx → s'.txs tx' = s.txs tx')
    (hsole : SoleX s'.locks)
    (hXpres : ∀ tx' k' ov, pendingLookup (specEval init tr) tx' k' = some ov →
      (tx', .Exclusive) ∈ holders s'.locks k') :
    Inv init (tr ++ [l]) s' := by
  refine {
    content := ?_
    consistent := ?_
    txUndo := ?_
    wsPending := ?_
    wsCover := ?_
    writers := ?_
    soleX := ?_
    pendingLive := ?_ }
  · intro j; rw [hc, hspec]; exact h.content j
  · rw [hc]; exact h.consistent
  · intro tx' info'' hTx' hAct' j
    by_cases hsame : tx' = tx
    · subst tx'
      rw [hself] at hTx'
      have hinfo' : info'' = info' := (Option.some.inj hTx').symm
      subst info''
      rw [hspec, hws]
      exact h.txUndo tx info hTx hAct j
    · have hTxs : s.txs tx' = some info'' := by
        have := hTx'
        rw [hother tx' hsame] at this
        exact this
      rw [hspec]
      exact h.txUndo tx' info'' hTxs hAct' j
  · intro tx' info'' hTx' hAct' e he
    by_cases hsame : tx' = tx
    · subst tx'
      rw [hself] at hTx'
      have hinfo' : info'' = info' := (Option.some.inj hTx').symm
      subst info''
      rw [hspec]
      rw [hws] at he
      exact h.wsPending tx info hTx hAct e he
    · have hTxs : s.txs tx' = some info'' := by
        have := hTx'
        rw [hother tx' hsame] at this
        exact this
      rw [hspec]
      exact h.wsPending tx' info'' hTxs hAct' e he
  · intro tx' info'' hTx' hAct' k' ov hov
    by_cases hsame : tx' = tx
    · subst tx'
      rw [hself] at hTx'
      have hinfo' : info'' = info' := (Option.some.inj hTx').symm
      subst info''
      rw [hspec] at hov
      obtain ⟨e, he, hk⟩ := h.wsCover tx info hTx hAct k' ov hov
      refine ⟨e, ?_, hk⟩
      rw [hws]
      exact he
    · have hTxs : s.txs tx' = some info'' := by
        have := hTx'
        rw [hother tx' hsame] at this
        exact this
      rw [hspec] at hov
      exact h.wsCover tx' info'' hTxs hAct' k' ov hov
  · intro tx' k' ov hov
    rw [hspec] at hov
    exact hXpres tx' k' ov hov
  · exact hsole
  · intro e he
    rw [hspec] at he
    obtain ⟨info0, hinfo0⟩ := h.pendingLive e he
    by_cases hex : e.1 = tx
    · rw [hex]
      exact ⟨info', hself⟩
    · exact ⟨info0, by rw [hother e.1 hex]; exact hinfo0⟩

/-- A step that begins a fresh transaction id. -/
theorem Inv.begin {init : Content} {tr : List Label} {s : State}
    (h : Inv init tr s) {s' : State} {l : Label} {tx : TxId}
    {info : TxInfo}
    (hspec : specEval init (tr ++ [l]) = specEval init tr)
    (hc : s'.content = s.content)
    (hl : s'.locks = s.locks)
    (hself : s'.txs tx = some info)
    (hws : info.writeSet = [])
    (hother : ∀ tx', tx' ≠ tx → s'.txs tx' = s.txs tx')
    (hNoPending : ∀ e ∈ (specEval init tr).pending, e.1 ≠ tx) :
    Inv init (tr ++ [l]) s' := by
  refine {
    content := ?_
    consistent := ?_
    txUndo := ?_
    wsPending := ?_
    wsCover := ?_
    writers := ?_
    soleX := ?_
    pendingLive := ?_ }
  · intro k; rw [hc, hspec]; exact h.content k
  · rw [hc]; exact h.consistent
  · intro tx' info' hTx' hAct' j
    by_cases hsame : tx' = tx
    · subst tx'
      rw [hself] at hTx'
      have hinfo' : info' = info := (Option.some.inj hTx').symm
      subst info'
      rw [hspec, hws, dropPending_eq_self hNoPending]
      simp [undoContent]
    · have hTxs : s.txs tx' = some info' := by
        have := hTx'
        rw [hother tx' hsame] at this
        exact this
      rw [hspec]
      exact h.txUndo tx' info' hTxs hAct' j
  · intro tx' info' hTx' hAct' e he
    by_cases hsame : tx' = tx
    · subst tx'
      rw [hself] at hTx'
      have hinfo' : info' = info := (Option.some.inj hTx').symm
      subst info'
      rw [hws] at he
      simp at he
    · have hTxs : s.txs tx' = some info' := by
        have := hTx'
        rw [hother tx' hsame] at this
        exact this
      rw [hspec]
      exact h.wsPending tx' info' hTxs hAct' e he
  · intro tx' info' hTx' hAct' k' ov hov
    have hne : tx' ≠ tx := by
      intro heq
      rw [heq] at hov
      rw [hspec] at hov
      obtain ⟨e, he, htx, hkey⟩ := exists_mem_pendingLookup hov
      exact hNoPending e he htx
    have hTxs : s.txs tx' = some info' := by
      have := hTx'
      rw [hother tx' hne] at this
      exact this
    rw [hspec] at hov
    exact h.wsCover tx' info' hTxs hAct' k' ov hov
  · intro tx' k' ov hov
    rw [hspec] at hov
    rw [hl]
    exact h.writers tx' k' ov hov
  · rw [hl]; exact h.soleX
  · intro e he
    rw [hspec] at he
    have hne : e.1 ≠ tx := hNoPending e he
    obtain ⟨info0, hinfo0⟩ := h.pendingLive e he
    exact ⟨info0, by rw [hother e.1 hne]; exact hinfo0⟩


-- ------------------------------------------------------------------
-- Section 4f — initial invariant, execution splitting, freshness.
-- ------------------------------------------------------------------

/-- The invariant at the initial state, under consistent initial
content. -/
theorem Inv.initial (init : Content) (hcons : ContentConsistent init) :
    Inv init [] (initialState init) := by
  refine {
    content := ?_
    consistent := ?_
    txUndo := ?_
    wsPending := ?_
    wsCover := ?_
    writers := ?_
    soleX := ?_
    pendingLive := ?_ }
  · intro k; rfl
  · exact hcons
  · intro tx info hTx _ k; simp [initialState] at hTx
  · intro tx info hTx _ e he; simp [initialState] at hTx
  · intro tx info hTx _ k ov hov; simp [specEval, pendingLookup] at hov
  · intro tx k ov hov; simp [specEval, pendingLookup] at hov
  · intro tx k p hX hp
    change (tx, .Exclusive) ∈ ([] : List (TxId × LockMode)) at hX
    cases hX
  · intro e he
    change e ∈ ([] : List (TxId × Key × Option Value)) at he
    cases he

/-- Freshness relative to a start state: every `.begin tx` starts with
`tx` absent. -/
def FreshFrom (s0 : State) (tr : List Label) : Prop :=
  ∀ (pre : List Label) (tx : TxId) (post : List Label) (s : State),
    tr = pre ++ .begin tx :: post →
    Execution s0 pre s → s.txs tx = none

/-- No transaction-id reuse from the initial state.  This is the explicit
`UInt64`-wrap qualification on the adopted Theorem A (`TxId = UInt64`,
`begin` uses `nextTxId + 1`, so after `2^64` allocations the counter
wraps). -/
def BeginFresh (init : Content) (tr : List Label) : Prop :=
  FreshFrom (initialState init) tr

/-- Concatenate executions. -/
theorem Execution.append {s s' s'' : State} {a b : List Label}
    (ha : Execution s a s') (hb : Execution s' b s'') :
    Execution s (a ++ b) s'' := by
  induction a generalizing s with
  | nil => cases ha; simpa using hb
  | cons l a ih =>
    cases ha with
    | cons hstep hrest =>
      exact Execution.cons hstep (ih hrest)

/-- Split an execution at an append of traces. -/
theorem execution_split {s : State} {a b : List Label} {s' : State}
    (h : Execution s (a ++ b) s') :
    ∃ t, Execution s a t ∧ Execution t b s' := by
  induction a generalizing s with
  | nil => exact ⟨s, Execution.nil, by simpa using h⟩
  | cons l a ih =>
    rw [List.cons_append] at h
    cases h with
    | cons hstep hrest =>
      obtain ⟨t, he1, he2⟩ := ih hrest
      exact ⟨t, Execution.cons hstep he1, he2⟩

/-- Head decomposition of an execution. -/
theorem execution_cons {s s' : State} {l : Label} {tr : List Label}
    (h : Execution s (l :: tr) s') :
    ∃ s1, Step s l s1 ∧ Execution s1 tr s' := by
  cases h with
  | cons hstep hrest => exact ⟨_, hstep, hrest⟩

/-- Freshness passes to the suffix after an executed prefix. -/
theorem FreshFrom.after {s0 s1 : State} {a tr : List Label}
    (h : FreshFrom s0 (a ++ tr)) (ha : Execution s0 a s1) :
    FreshFrom s1 tr := by
  intro pre tx post s hpre hexec
  exact h (a ++ pre) tx post s (by
    rw [List.append_assoc, hpre]) (Execution.append ha hexec)

/-- Freshness descends to a prefix. -/
theorem FreshFrom.prefix {s0 : State} {tr pre post : List Label}
    (h : FreshFrom s0 tr) (hsplit : tr = pre ++ post) :
    FreshFrom s0 pre := by
  intro a tx b s hab he
  exact h a tx (b ++ post) s (by
    rw [hsplit, hab]
    simp [List.append_assoc]) he

theorem BeginFresh.prefix {init : Content} {tr pre post : List Label}
    (h : BeginFresh init tr) (hsplit : tr = pre ++ post) :
    BeginFresh init pre :=
  FreshFrom.prefix h hsplit

/-- A non-active phase is preserved by every step whose `begin` label is
fresh. -/
theorem setTx_ne_of_phase {s : State} {tx0 : TxId} {info0 : TxInfo}
    {tx : TxId} {info : TxInfo}
    (hTx0 : s.txs tx0 = some info0) (hAct0 : info0.phase = .Active)
    (hTx : s.txs tx = some info) (hAct : info.phase ≠ .Active) :
    tx ≠ tx0 := by
  intro heq
  rw [← heq] at hTx0
  rw [hTx] at hTx0
  have hinfo : info0 = info := (Option.some.inj hTx0).symm
  rw [hinfo] at hAct0
  exact hAct hAct0

theorem step_phase_nonactive {s s' : State} {l : Label}
    (hstep : Step s l s')
    (hNoBegin : ∀ tx, l = .begin tx → s.txs tx = none)
    {tx : TxId} {info : TxInfo}
    (hTx : s.txs tx = some info) (hAct : info.phase ≠ .Active) :
    ∃ info', s'.txs tx = some info' ∧ info'.phase ≠ .Active := by
  cases hstep with
  | begin =>
    by_cases hsame : tx = s.nextTxId
    · rw [hsame] at hTx
      exact absurd hTx (by rw [hNoBegin s.nextTxId rfl]; simp)
    · refine ⟨info, ?_, hAct⟩
      rw [setTx_other _ _ _ _ hsame]
      exact hTx
  | getOk hTx0 hAct0 hLock =>
    refine ⟨info, ?_, hAct⟩
    rw [setTx_other _ _ _ _ (setTx_ne_of_phase hTx0 hAct0 hTx hAct)]
    exact hTx
  | putOk hTx0 hAct0 hLock =>
    refine ⟨info, ?_, hAct⟩
    rw [setTx_other _ _ _ _ (setTx_ne_of_phase hTx0 hAct0 hTx hAct)]
    exact hTx
  | deleteOk hTx0 hAct0 hLock hPresent =>
    refine ⟨info, ?_, hAct⟩
    rw [setTx_other _ _ _ _ (setTx_ne_of_phase hTx0 hAct0 hTx hAct)]
    exact hTx
  | deleteMissing hTx0 hAct0 hLock hAbsent =>
    refine ⟨info, ?_, hAct⟩
    rw [setTx_other _ _ _ _ (setTx_ne_of_phase hTx0 hAct0 hTx hAct)]
    exact hTx
  | scanOk hTx0 hAct0 hLock =>
    refine ⟨info, ?_, hAct⟩
    rw [setTx_other _ _ _ _ (setTx_ne_of_phase hTx0 hAct0 hTx hAct)]
    exact hTx
  | getDenied hTx0 hAct0 hLock =>
    refine ⟨info, ?_, hAct⟩
    rw [abortState_txs_other _ _ _ _ (setTx_ne_of_phase hTx0 hAct0 hTx hAct)]
    exact hTx
  | putDenied hTx0 hAct0 hLock =>
    refine ⟨info, ?_, hAct⟩
    rw [abortState_txs_other _ _ _ _ (setTx_ne_of_phase hTx0 hAct0 hTx hAct)]
    exact hTx
  | deleteDenied hTx0 hAct0 hLock =>
    refine ⟨info, ?_, hAct⟩
    rw [abortState_txs_other _ _ _ _ (setTx_ne_of_phase hTx0 hAct0 hTx hAct)]
    exact hTx
  | scanDenied hTx0 hAct0 hLock =>
    refine ⟨info, ?_, hAct⟩
    rw [abortState_txs_other _ _ _ _ (setTx_ne_of_phase hTx0 hAct0 hTx hAct)]
    exact hTx
  | commit hTx0 hAct0 =>
    refine ⟨info, ?_, hAct⟩
    rw [commitState_txs_other _ _ _ _ (setTx_ne_of_phase hTx0 hAct0 hTx hAct)]
    exact hTx
  | rollback hTx0 hAct0 =>
    refine ⟨info, ?_, hAct⟩
    rw [abortState_txs_other _ _ _ _ (setTx_ne_of_phase hTx0 hAct0 hTx hAct)]
    exact hTx
  | forceAbort hTx0 hAct0 =>
    refine ⟨info, ?_, hAct⟩
    rw [abortState_txs_other _ _ _ _ (setTx_ne_of_phase hTx0 hAct0 hTx hAct)]
    exact hTx
  | flushDb => exact ⟨info, hTx, hAct⟩
  | flushWal => exact ⟨info, hTx, hAct⟩
  | checkpoint hNoActive hDurable => exact ⟨info, hTx, hAct⟩

/-- A non-active phase persists to the end of any suffix execution with
fresh `begin` labels. -/
theorem execution_phase_nonactive {init : Content} {T pre suf : List Label}
    {s s' : State} (hT : T = pre ++ suf)
    (hFresh : BeginFresh init T)
    (hpre : Execution (initialState init) pre s)
    (hsuf : Execution s suf s')
    {tx : TxId} {info : TxInfo}
    (hTx : s.txs tx = some info) (hAct : info.phase ≠ .Active) :
    ∃ info', s'.txs tx = some info' ∧ info'.phase ≠ .Active := by
  induction suf generalizing pre s info with
  | nil =>
    cases hsuf
    exact ⟨info, hTx, hAct⟩
  | cons l suf ih =>
    cases hsuf with
    | cons hstep hrest =>
      have hT' : T = (pre ++ [l]) ++ suf := by
        rw [hT]; simp [List.append_assoc]
      have hNoBegin : ∀ tx0, l = .begin tx0 → s.txs tx0 = none := by
        intro tx0 hb
        exact hFresh pre tx0 suf s (by rw [hT, hb]) hpre
      obtain ⟨info1, hTx1, hAct1⟩ :=
        step_phase_nonactive hstep hNoBegin hTx hAct
      exact ih hT' (Execution.append hpre (Execution.cons hstep Execution.nil))
        hrest hTx1 hAct1


-- ------------------------------------------------------------------
-- Section 4g — the one-step preservation dispatch.
-- ------------------------------------------------------------------

theorem Inv.step {init : Content} {tr : List Label} {s s' : State}
    {l : Label} (h : Inv init tr s) (hstep : Step s l s')
    (hNoBegin : ∀ tx, l = .begin tx → s.txs tx = none) :
    Inv init (tr ++ [l]) s' := by
  cases hstep with
  | begin =>
    refine Inv.begin h (by rw [specEval_append]; rfl) (by rfl) (by rfl)
      (by exact setTx_self _ _ _) (by rfl)
      (by intro tx' hne; exact setTx_other _ _ _ _ hne) ?_
    intro e he htx
    obtain ⟨info0, hinfo0⟩ := h.pendingLive e he
    rw [htx] at hinfo0
    exact absurd hinfo0 (by rw [hNoBegin s.nextTxId rfl]; simp)
  | getOk hTx hAct hLock =>
    exact Inv.lockNote h hTx hAct (by rw [specEval_append]; rfl) (by rfl) (by rfl)
      (by exact setTx_self _ _ _)
      (by intro tx' hne; exact setTx_other _ _ _ _ hne)
      (by exact soleX_lockAcquire_shared h.soleX hLock)
      (by intro tx' k' ov hov
          exact mem_lockAcquire_excl_of_mem (mode := .Shared)
            (h.writers tx' k' ov hov))
  | getDenied hTx hAct hLock =>
    exact Inv.abort h hTx hAct (by rw [specEval_append]; rfl)
  | putOk hTx hAct hLock =>
    exact Inv.put h hTx hAct hLock (by rw [specEval_append])
  | putDenied hTx hAct hLock =>
    exact Inv.abort h hTx hAct (by rw [specEval_append]; rfl)
  | deleteOk hTx hAct hLock hPresent =>
    exact Inv.delete h hTx hAct hLock (by rw [specEval_append])
  | deleteMissing hTx hAct hLock hAbsent =>
    exact Inv.lockNote h hTx hAct (by rw [specEval_append]; rfl) (by rfl) (by rfl)
      (by exact setTx_self _ _ _)
      (by intro tx' hne; exact setTx_other _ _ _ _ hne)
      (by exact soleX_lockAcquire_exclusive h.soleX hLock)
      (by intro tx' k' ov hov
          exact mem_lockAcquire_excl_of_mem (mode := .Exclusive)
            (h.writers tx' k' ov hov))
  | deleteDenied hTx hAct hLock =>
    exact Inv.abort h hTx hAct (by rw [specEval_append]; rfl)
  | scanOk hTx hAct hLock =>
    rename_i tx info start end_
    let keys := (scanEntries s.content start end_).map (fun e => e.1)
    let info' := (scanEntries s.content start end_).foldl
      (fun inf e => noteLock inf e.1) info
    have hlock : (setTx
          { s with
            locks := (scanEntries s.content start end_).foldl
              (fun ls e => lockAcquire ls tx e.1 .Shared) s.locks }
          tx info').locks =
        keys.foldl (fun ls k => lockAcquire ls tx k .Shared) s.locks := by
      simp only [setTx, keys]
      rw [List.foldl_map]
    have hself : (setTx
          { s with
            locks := (scanEntries s.content start end_).foldl
              (fun ls e => lockAcquire ls tx e.1 .Shared) s.locks }
          tx info').txs tx = some info' := by
      exact setTx_self _ _ _
    have hws : info'.writeSet = info.writeSet := by
      simp only [info']
      exact foldl_noteLock_writeSet_entries _ _
    have hph : info'.phase = info.phase := by
      simp only [info']
      exact foldl_noteLock_phase_entries _ _
    have hother : ∀ tx', tx' ≠ tx →
        (setTx
          { s with
            locks := (scanEntries s.content start end_).foldl
              (fun ls e => lockAcquire ls tx e.1 .Shared) s.locks }
          tx info').txs tx' = s.txs tx' := by
      intro tx' hne
      exact setTx_other _ _ _ _ hne
    have hsole : SoleX (setTx
          { s with
            locks := (scanEntries s.content start end_).foldl
              (fun ls e => lockAcquire ls tx e.1 .Shared) s.locks }
          tx info').locks := by
      rw [show (setTx
          { s with
            locks := (scanEntries s.content start end_).foldl
              (fun ls e => lockAcquire ls tx e.1 .Shared) s.locks }
          tx info').locks =
          keys.foldl (fun ls k => lockAcquire ls tx k .Shared) s.locks from hlock]
      exact soleX_fold_lockAcquire_shared keys s.locks tx h.soleX (by
        intro k hk
        rcases List.mem_map.mp hk with ⟨e, he, rfl⟩
        exact hLock e he)
    have hXpres : ∀ tx' k' ov, pendingLookup (specEval init tr) tx' k' = some ov →
        (tx', .Exclusive) ∈ holders (setTx
          { s with
            locks := (scanEntries s.content start end_).foldl
              (fun ls e => lockAcquire ls tx e.1 .Shared) s.locks }
          tx info').locks k' := by
      intro tx' k' ov hov
      rw [show (setTx
          { s with
            locks := (scanEntries s.content start end_).foldl
              (fun ls e => lockAcquire ls tx e.1 .Shared) s.locks }
          tx info').locks =
          keys.foldl (fun ls k => lockAcquire ls tx k .Shared) s.locks from hlock]
      exact mem_excl_fold_lockAcquire_shared keys s.locks tx tx' k'
        (h.writers tx' k' ov hov)
    exact Inv.acquireKeys h hTx hAct (by rw [specEval_append]; rfl) (by rfl)
      hlock hself hws hph hother hsole hXpres
  | scanDenied hTx hAct hLock =>
    exact Inv.abort h hTx hAct (by rw [specEval_append]; rfl)
  | commit hTx hAct =>
    exact Inv.commit h hTx hAct (by rw [specEval_append]; rfl)
  | rollback hTx hAct =>
    exact Inv.abort h hTx hAct (by rw [specEval_append]; rfl)
  | forceAbort hTx hAct =>
    exact Inv.abort h hTx hAct (by rw [specEval_append]; rfl)
  | flushDb =>
    exact Inv.frame h (by rw [specEval_append]; rfl) (by rfl) (by rfl) (by rfl)
  | flushWal =>
    exact Inv.frame h (by rw [specEval_append]; rfl) (by rfl) (by rfl) (by rfl)
  | checkpoint hNoActive hDurable =>
    exact Inv.frame h (by rw [specEval_append]; rfl) (by rfl) (by rfl) (by rfl)

/-- Extend the invariant along an execution suffix from an arbitrary
state, appending the suffix's labels to the speculative prefix. -/
theorem Inv.execution_suffix {init : Content} {pre suf : List Label}
    {s0 : State} (hinv : Inv init pre s0) :
    FreshFrom s0 suf → ∀ {s : State}, Execution s0 suf s →
      Inv init (pre ++ suf) s := by
  induction suf generalizing pre s0 with
  | nil =>
    intro hFresh s hexec
    cases hexec
    simpa using hinv
  | cons l suf ih =>
    intro hFresh s hexec
    have hsplit : Execution s0 ([l] ++ suf) s := by simpa using hexec
    obtain ⟨s1, hpre1, hrest1⟩ := execution_split hsplit
    cases hpre1 with
    | cons hstep hnil =>
      cases hnil
      have hNoBegin : ∀ tx, l = .begin tx → s0.txs tx = none := by
        intro tx hb
        exact hFresh [] tx suf s0 (by simp [hb]) Execution.nil
      have hinv1 : Inv init (pre ++ [l]) s1 := Inv.step hinv hstep hNoBegin
      have hfresh1 : FreshFrom s1 suf :=
        FreshFrom.after (a := [l]) (tr := suf) hFresh
          (Execution.cons hstep Execution.nil)
      simpa [List.append_assoc] using
        ih (pre := pre ++ [l]) (s0 := s1) hinv1 hfresh1 hrest1

/-- The invariant holds throughout any execution with fresh begin ids. -/
theorem Inv.execution {init : Content} {T : List Label}
    (hcons : ContentConsistent init) (hFresh : BeginFresh init T) :
    ∀ {s : State}, Execution (initialState init) T s → Inv init T s := by
  intro s hexec
  have h0 : Inv init ([] : List Label) (initialState init) :=
    Inv.initial init hcons
  simpa using Inv.execution_suffix (init := init) (pre := [])
    (s0 := initialState init) h0 hFresh hexec


-- ------------------------------------------------------------------
-- Section 5 — no dirty reads.
-- ------------------------------------------------------------------

/-- If no other transaction has a pending write of `k`, the speculative
fold's value at `k` is exactly what a read by `tx` must return. -/
theorem lookup_foldPending_eq_readExpected (ss : SpecState) (tx : TxId)
    (k : Key)
    (hother : ∀ tx' ov', tx' ≠ tx →
      pendingLookup ss tx' k = some ov' → False) :
    contentLookup (foldPending ss) k = readExpected ss tx k := by
  rw [lookup_foldPending]
  have hP : (ss.pending.filter (fun e => e.2.1 == k)) =
      (ss.pending.filter (fun e => e.1 == tx && e.2.1 == k)) := by
    apply List.filter_congr
    intro e he
    by_cases hk : (e.2.1 == k) = true
    · have htx : (e.1 == tx) = true := by
        by_cases htx : (e.1 == tx) = true
        · exact htx
        · have hne : e.1 ≠ tx := by
            intro heq
            exact htx (beq_iff_eq.mpr heq)
          have his := pendingLookup_isSome_of_mem he (k := k) hk
          obtain ⟨ov, hov⟩ := Option.isSome_iff_exists.mp his
          exact absurd (hother e.1 ov hne hov) (by simp)
      simp [hk, htx]
    · simp [hk]
  rw [hP]
  unfold readExpected pendingLookup
  cases (ss.pending.filter (fun e => e.1 == tx && e.2.1 == k)).getLast? <;> rfl

/-- The value a granted `get` returns is the speculative expected value. -/
theorem get_expected_of_inv {init : Content} {tr : List Label}
    {s s' : State} (h : Inv init tr s) {tx : TxId} {k : Key}
    {res : Option Value} (hStep : Step s (.get tx k res) s') :
    res = readExpected (specEval init tr) tx k := by
  cases hStep with
  | getOk hTx hAct hLock =>
    have hno : ∀ tx' ov', tx' ≠ tx →
        pendingLookup (specEval init tr) tx' k = some ov' → False := by
      intro tx' ov' hne hov
      have hX := h.writers tx' k ov' hov
      rcases canAcquire_shared hLock (tx', .Exclusive) hX with htx | hmode
      · exact hne htx
      · simp at hmode
    rw [h.content k]
    exact lookup_foldPending_eq_readExpected (specEval init tr) tx k hno

/-- The value of every entry a granted scan returns is the speculative
expected value. -/
theorem scan_expected_of_inv {init : Content} {tr : List Label}
    {s s' : State} (h : Inv init tr s) {tx : TxId} {start end_ : Key}
    {result : List (Key × Value)} {k : Key} {v : Value}
    (hStep : Step s (.scan tx start end_ result) s')
    (hmem : (k, v) ∈ result) :
    readExpected (specEval init tr) tx k = some v := by
  cases hStep with
  | scanOk hTx hAct hLock =>
    have hmemC : (k, v) ∈ s.content := List.mem_filter.mp hmem |>.1
    have hcons := h.consistent (k, v) hmemC
    have hcan := hLock (k, v) hmem
    have hno : ∀ tx' ov', tx' ≠ tx →
        pendingLookup (specEval init tr) tx' k = some ov' → False := by
      intro tx' ov' hne hov
      have hX := h.writers tx' k ov' hov
      rcases canAcquire_shared hcan (tx', .Exclusive) hX with htx | hmode
      · exact hne htx
      · simp at hmode
    have hcons' : contentLookup (foldPending (specEval init tr)) k = some v := by
      rwa [h.content k] at hcons
    rw [← lookup_foldPending_eq_readExpected (specEval init tr) tx k hno]
    exact hcons'

/-- No dirty reads for every execution with fresh begin ids. -/
theorem noDirtyReads_of_execution {init : Content} {tr : List Label}
    {s : State} (hcons : ContentConsistent init) (hFresh : BeginFresh init tr)
    (hexec : Execution (initialState init) tr s) :
    NoDirtyReads init tr := by
  constructor
  · intro pre tx k res post hsplit
    have hT : Execution (initialState init)
        (pre ++ (.get tx k res) :: post) s := by
      simpa [hsplit] using hexec
    obtain ⟨s0, hpre, hrest⟩ := execution_split hT
    cases hrest with
    | cons hstep _ =>
      have hpreFresh : BeginFresh init pre :=
        BeginFresh.prefix hFresh (by rw [hsplit])
      have hinv : Inv init pre s0 := Inv.execution hcons hpreFresh hpre
      exact get_expected_of_inv hinv hstep
  · intro pre tx start end_ result post k v hsplit hmem
    have hT : Execution (initialState init)
        (pre ++ (.scan tx start end_ result) :: post) s := by
      simpa [hsplit] using hexec
    obtain ⟨s0, hpre, hrest⟩ := execution_split hT
    cases hrest with
    | cons hstep _ =>
      have hpreFresh : BeginFresh init pre :=
        BeginFresh.prefix hFresh (by rw [hsplit])
      have hinv : Inv init pre s0 := Inv.execution hcons hpreFresh hpre
      exact scan_expected_of_inv hinv hstep hmem


-- ------------------------------------------------------------------
-- Section 6 — no non-repeatable reads.
-- ------------------------------------------------------------------

/-- `tx` holds some lock on `k`. -/
def HoldsSomeLock (l : LockTable) (tx : TxId) (k : Key) : Prop :=
  ∃ m, (tx, m) ∈ holders l k

/-- `l` ends `tx`. -/
def endsTx (l : Label) (tx : TxId) : Prop :=
  match l with
  | .commit t => t = tx
  | .rollback t => t = tx
  | .denied t => t = tx
  | .forceAbort t => t = tx
  | _ => False

theorem holdsSome_lockAcquire {l : LockTable} {tx : TxId} {k : Key}
    (h : HoldsSomeLock l tx k) (tx0 : TxId) (k0 : Key)
    (mode : LockMode) :
    HoldsSomeLock (lockAcquire l tx0 k0 mode) tx k := by
  rcases h with ⟨m, hm⟩
  by_cases hkk : k = k0
  · subst hkk
    by_cases htx : tx = tx0
    · subst htx
      exact mem_lockAcquire_self
    · exact ⟨m, mem_lockAcquire_of_mem hm htx⟩
  · refine ⟨m, ?_⟩
    rw [holders_lockAcquire_eq]
    rw [if_neg (by simpa using beq_false_of_ne hkk)]
    exact hm

theorem holdsSome_fold_preserve {keys : List Key} {l : LockTable}
    {tx0 tx : TxId} {k : Key} (h : HoldsSomeLock l tx k) :
    HoldsSomeLock (keys.foldl (fun ls k' => lockAcquire ls tx0 k' .Shared) l)
      tx k := by
  induction keys generalizing l with
  | nil => exact h
  | cons k' keys ih =>
    rw [List.foldl_cons]
    exact ih (holdsSome_lockAcquire h tx0 k' .Shared)

theorem holdsSome_fold_lockAcquire {keys : List Key} {l : LockTable}
    {tx0 : TxId} {k : Key} (h : k ∈ keys) :
    HoldsSomeLock (keys.foldl (fun ls k' => lockAcquire ls tx0 k' .Shared) l)
      tx0 k := by
  induction keys generalizing l with
  | nil => simp at h
  | cons k' keys ih =>
    rw [List.foldl_cons]
    by_cases hkk : k = k'
    · rw [hkk]
      exact holdsSome_fold_preserve (keys := keys)
        (mem_lockAcquire_self (mode := .Shared) (l := l) (tx := tx0) (k := k'))
    · have hmem : k ∈ keys := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h hkk
        · exact h
      exact ih (l := lockAcquire l tx0 k' .Shared) hmem

theorem holdsSome_fold_entries_preserve {es : List (Key × Value)}
    {l : LockTable} {tx0 tx : TxId} {k : Key}
    (h : HoldsSomeLock l tx k) :
    HoldsSomeLock (es.foldl (fun ls e => lockAcquire ls tx0 e.1 .Shared) l)
      tx k := by
  induction es generalizing l with
  | nil => exact h
  | cons e es ih =>
    rw [List.foldl_cons]
    exact ih (holdsSome_lockAcquire h tx0 e.1 .Shared)

theorem holdsSome_lockRelease {l : LockTable} {tx tx0 : TxId} {k : Key}
    (h : HoldsSomeLock l tx k) (hne : tx ≠ tx0) :
    HoldsSomeLock (lockReleaseAll l tx0) tx k := by
  rcases h with ⟨m, hm⟩
  exact ⟨m, mem_lockRelease_of_mem hm hne⟩

/-- Lock acquisition/release steps preserve an existing holder unless the
step ends that transaction. -/
theorem holdsSome_step {s s' : State} {l : Label} {tx : TxId} {k : Key}
    (hstep : Step s l s') (h : HoldsSomeLock s.locks tx k)
    (hnoend : ¬ endsTx l tx) :
    HoldsSomeLock s'.locks tx k := by
  cases hstep with
  | begin => exact h
  | getOk => exact holdsSome_lockAcquire h _ _ _
  | putOk => exact holdsSome_lockAcquire h _ _ _
  | deleteOk => exact holdsSome_lockAcquire h _ _ _
  | deleteMissing => exact holdsSome_lockAcquire h _ _ _
  | scanOk => exact holdsSome_fold_entries_preserve (es := _) h
  | getDenied hTx hAct hLock =>
    rw [abortState_locks]
    exact holdsSome_lockRelease h (by
      intro heq; exact hnoend (by simp [endsTx, heq]))
  | putDenied hTx hAct hLock =>
    rw [abortState_locks]
    exact holdsSome_lockRelease h (by
      intro heq; exact hnoend (by simp [endsTx, heq]))
  | deleteDenied hTx hAct hLock =>
    rw [abortState_locks]
    exact holdsSome_lockRelease h (by
      intro heq; exact hnoend (by simp [endsTx, heq]))
  | scanDenied hTx hAct hLock =>
    rw [abortState_locks]
    exact holdsSome_lockRelease h (by
      intro heq; exact hnoend (by simp [endsTx, heq]))
  | commit hTx hAct =>
    rw [commitState_locks]
    exact holdsSome_lockRelease h (by
      intro heq; exact hnoend (by simp [endsTx, heq]))
  | rollback hTx hAct =>
    rw [abortState_locks]
    exact holdsSome_lockRelease h (by
      intro heq; exact hnoend (by simp [endsTx, heq]))
  | forceAbort hTx hAct =>
    rw [abortState_locks]
    exact holdsSome_lockRelease h (by
      intro heq; exact hnoend (by simp [endsTx, heq]))
  | flushDb => exact h
  | flushWal => exact h
  | checkpoint hNoActive hDurable => exact h


theorem holdsSome_exec {s : State} {tr : List Label} {s' : State}
    {tx : TxId} {k : Key} (h : Execution s tr s')
    (hHold : HoldsSomeLock s.locks tx k)
    (hnoend : ∀ l ∈ tr, ¬ endsTx l tx) :
    HoldsSomeLock s'.locks tx k := by
  induction tr generalizing s with
  | nil => cases h; exact hHold
  | cons l tr ih =>
    cases h with
    | cons hstep hrest =>
      have h1 := holdsSome_step hstep hHold (hnoend l (List.mem_cons_self ..))
      exact ih hrest h1 (fun l' hl' => hnoend l' (List.mem_cons_of_mem l hl'))

theorem abortState_nonactive_exists {s : State} {tx : TxId} {info : TxInfo}
    (_h : s.txs tx = some info) :
    ∃ info', (abortState s tx info).txs tx = some info' ∧
      info'.phase ≠ .Active :=
  ⟨{ info with phase := .Aborted, lockKeys := [] },
    abortState_phase s tx info, by simp⟩

theorem commitState_nonactive_exists {s : State} {tx : TxId} {info : TxInfo}
    (_h : s.txs tx = some info) :
    ∃ info', (commitState s tx info).txs tx = some info' ∧
      info'.phase ≠ .Active :=
  ⟨{ info with phase := .Committed, lockKeys := [] },
    commitState_phase s tx info, by simp⟩

/-- An ending label leaves its transaction non-active. -/
theorem endsTx_step_nonactive {s s' : State} {l : Label} {tx : TxId}
    (hstep : Step s l s') (hend : endsTx l tx) :
    ∃ info, s'.txs tx = some info ∧ info.phase ≠ .Active := by
  cases hstep with
  | commit hTx hAct =>
    rw [hend] at hTx ⊢
    exact commitState_nonactive_exists hTx
  | rollback hTx hAct =>
    rw [hend] at hTx ⊢
    exact abortState_nonactive_exists hTx
  | forceAbort hTx hAct =>
    rw [hend] at hTx ⊢
    exact abortState_nonactive_exists hTx
  | getDenied hTx hAct hLock =>
    rw [hend] at hTx ⊢
    exact abortState_nonactive_exists hTx
  | putDenied hTx hAct hLock =>
    rw [hend] at hTx ⊢
    exact abortState_nonactive_exists hTx
  | deleteDenied hTx hAct hLock =>
    rw [hend] at hTx ⊢
    exact abortState_nonactive_exists hTx
  | scanDenied hTx hAct hLock =>
    rw [hend] at hTx ⊢
    exact abortState_nonactive_exists hTx
  | _ => exact False.elim hend


/-- No label in a suffix ends a transaction that is active at the
suffix's end. -/
theorem no_end_of_active {init : Content} {T pre suf : List Label}
    {s s' : State} {tx : TxId} (hT : T = pre ++ suf)
    (hFresh : BeginFresh init T)
    (hpre : Execution (initialState init) pre s)
    (hsuf : Execution s suf s')
    (hActive : ∃ info, s'.txs tx = some info ∧ info.phase = .Active) :
    ∀ l ∈ suf, ¬ endsTx l tx := by
  induction suf generalizing pre s with
  | nil => intro l hl; simp at hl
  | cons a rest ih =>
    intro l hl
    have hsplit : Execution s ([a] ++ rest) s' := by simpa using hsuf
    obtain ⟨s1, hpre1, hrest1⟩ := execution_split hsplit
    cases hpre1 with
    | cons hstep hnil =>
      cases hnil
      have hpre' : Execution (initialState init) (pre ++ [a]) s1 :=
        Execution.append hpre (Execution.cons hstep Execution.nil)
      have hT' : T = (pre ++ [a]) ++ rest := by
        rw [hT]; simp [List.append_assoc]
      rcases List.mem_cons.mp hl with rfl | hmem
      · intro hend
        obtain ⟨info1, hTx1, hAct1⟩ :=
          endsTx_step_nonactive hstep hend
        obtain ⟨info2, hTx2, hAct2⟩ :=
          execution_phase_nonactive hT' hFresh hpre' hrest1 hTx1 hAct1
        rcases hActive with ⟨info3, hTx3, hAct3⟩
        have hEq : info2 = info3 := by
          exact Option.some.inj (hTx2.symm.trans hTx3)
        rw [hEq] at hAct2
        exact hAct2 hAct3
      · exact ih hT' hpre' hrest1 l hmem


/-- A pending fold whose entries all avoid `k` leaves `k` unchanged. -/
theorem lookup_applyPending_of_no_key (c : Content)
    (ps : List (TxId × Key × Option Value)) (k : Key)
    (h : ∀ e ∈ ps, e.2.1 ≠ k) :
    contentLookup (applyPending c ps) k = contentLookup c k := by
  induction ps generalizing c with
  | nil => rfl
  | cons e es ih =>
    show contentLookup (applyPending (contentApplyImage c e.2.1 e.2.2) es) k = _
    rw [ih _ (fun e' he' => h e' (List.mem_cons_of_mem e he'))]
    exact lookup_applyImage_of_ne c e.2.1 k e.2.2
      (Ne.symm (h e List.mem_cons_self))

/-- A commit by a transaction with no pending write of `k` does not change
the committed value at `k`. -/
theorem commitPending_committed_lookup_of_none (ss : SpecState) (tx : TxId)
    (k : Key) (h : pendingLookup ss tx k = none) :
    contentLookup (commitPending ss tx).committed k =
      contentLookup ss.committed k := by
  unfold commitPending
  apply lookup_applyPending_of_no_key
  intro e he hk
  rw [List.mem_filter] at he
  have hmem := he.1
  have htx : (e.1 == tx) = true := he.2
  have his := pendingLookup_isSome_of_mem hmem (k := k) (by rw [hk]; exact beq_self_eq_true k)
  have hsome : (pendingLookup ss tx k).isSome = true := by
    simpa [beq_iff_eq.mp htx] using his
  rw [h] at hsome
  simp at hsome

/-- One label that neither writes `k` on behalf of `tx`, nor ends `tx`,
nor commits another transaction's pending write of `k`, leaves the
expected read value unchanged. -/
theorem readExpected_specStep_eq (ss : SpecState) (l : Label) (tx : TxId)
    (k : Key) (hnotWrite : ¬ l.writesOwn tx k)
    (hnotEnd : ¬ endsTx l tx)
    (hnoCommit : ∀ tx', l = .commit tx' → tx' ≠ tx →
      pendingLookup ss tx' k = none) :
    readExpected (specStep ss l) tx k = readExpected ss tx k := by
  cases l with
  | begin => rfl
  | get t k' res => rfl
  | scan t s e res => rfl
  | deleteNotFound t k' => rfl
  | flushDb => rfl
  | flushWal => rfl
  | checkpoint => rfl
  | put t k' v =>
    by_cases htx : t = tx
    · rw [htx] at hnotWrite ⊢
      have hk : k' ≠ k := by
        intro heq
        exact hnotWrite ⟨rfl, heq⟩
      rw [specStep_put]
      unfold readExpected
      rw [pendingLookup_append_of_not (ss := ss) (e := (tx, k', some v))
        (tx := tx) (k := k) (by
          have hb : (k' == k) = false := beq_false_of_ne hk
          simp [hb])]
    · rw [specStep_put]
      unfold readExpected
      rw [pendingLookup_append_other (ss := ss) (Ne.symm htx) k' k (some v)]
  | delete t k' =>
    by_cases htx : t = tx
    · rw [htx] at hnotWrite ⊢
      have hk : k' ≠ k := by
        intro heq
        exact hnotWrite ⟨rfl, heq⟩
      rw [specStep_delete]
      unfold readExpected
      rw [pendingLookup_append_of_not (ss := ss) (e := (tx, k', (none : Option Value)))
        (tx := tx) (k := k) (by
          have hb : (k' == k) = false := beq_false_of_ne hk
          simp [hb])]
    · rw [specStep_delete]
      unfold readExpected
      rw [pendingLookup_append_other (ss := ss) (Ne.symm htx) k' k (none : Option Value)]
  | commit t =>
    by_cases htx : t = tx
    · rw [htx] at hnotEnd
      exact absurd (by rfl : endsTx (.commit tx) tx) hnotEnd
    · have hnc := hnoCommit t rfl htx
      rw [specStep_commit]
      unfold readExpected
      rw [pendingLookup_commit_other ss (Ne.symm htx) k]
      cases hp : pendingLookup ss tx k with
      | some ov => rfl
      | none =>
        rw [commitPending_committed_lookup_of_none ss t k hnc]
  | rollback t =>
    by_cases htx : t = tx
    · rw [htx] at hnotEnd
      exact absurd (by rfl : endsTx (.rollback tx) tx) hnotEnd
    · rw [specStep_abort]
      unfold readExpected
      rw [pendingLookup_drop_other ss (Ne.symm htx) k]
      rw [show (dropPending ss t).committed = ss.committed from rfl]
  | denied t =>
    by_cases htx : t = tx
    · rw [htx] at hnotEnd
      exact absurd (by rfl : endsTx (.denied tx) tx) hnotEnd
    · rw [specStep_denied]
      unfold readExpected
      rw [pendingLookup_drop_other ss (Ne.symm htx) k]
      rw [show (dropPending ss t).committed = ss.committed from rfl]
  | forceAbort t =>
    by_cases htx : t = tx
    · rw [htx] at hnotEnd
      exact absurd (by rfl : endsTx (.forceAbort tx) tx) hnotEnd
    · rw [specStep_forceAbort]
      unfold readExpected
      rw [pendingLookup_drop_other ss (Ne.symm htx) k]
      rw [show (dropPending ss t).committed = ss.committed from rfl]


/-- The expected read value is unchanged across a suffix in which the
reader neither writes the key nor ends, and no other transaction commits
a pending write of the key. -/
theorem readExpected_stable {init : Content} {T pre suf : List Label}
    {s s' : State} {tx : TxId} {k : Key}
    (hT : T = pre ++ suf) (hFresh : BeginFresh init T)
    (hpre : Execution (initialState init) pre s)
    (hinv : Inv init pre s) (hsuf : Execution s suf s')
    (hHold : HoldsSomeLock s.locks tx k)
    (hnoend : ∀ l ∈ suf, ¬ endsTx l tx)
    (hnowrite : ∀ l ∈ suf, ¬ l.writesOwn tx k) :
    readExpected (specEval init (pre ++ suf)) tx k =
      readExpected (specEval init pre) tx k := by
  induction suf generalizing pre s with
  | nil => simp
  | cons a rest ih =>
    have hsplit : Execution s ([a] ++ rest) s' := by simpa using hsuf
    obtain ⟨s1, hpre1, hrest1⟩ := execution_split hsplit
    cases hpre1 with
    | cons hstep hnil =>
      cases hnil
      have hNoBegin : ∀ tx0, a = .begin tx0 → s.txs tx0 = none := by
        intro tx0 hb
        exact hFresh pre tx0 rest s (by rw [hT, hb]) hpre
      have hinv1 : Inv init (pre ++ [a]) s1 := Inv.step hinv hstep hNoBegin
      have hpre' : Execution (initialState init) (pre ++ [a]) s1 :=
        Execution.append hpre (Execution.cons hstep Execution.nil)
      have hHold1 : HoldsSomeLock s1.locks tx k :=
        holdsSome_step hstep hHold (hnoend a (List.mem_cons_self ..))
      have hnoend' : ∀ l ∈ rest, ¬ endsTx l tx :=
        fun l hl => hnoend l (List.mem_cons_of_mem a hl)
      have hnowrite' : ∀ l ∈ rest, ¬ l.writesOwn tx k :=
        fun l hl => hnowrite l (List.mem_cons_of_mem a hl)
      have hT' : T = (pre ++ [a]) ++ rest := by
        rw [hT]; simp [List.append_assoc]
      have hIH := ih hT' hpre' hinv1 hrest1 hHold1 hnoend' hnowrite'
      rw [show pre ++ a :: rest = (pre ++ [a]) ++ rest by
        simp [List.append_assoc]]
      rw [hIH]
      rw [specEval_append]
      apply readExpected_specStep_eq
      · exact hnowrite a (List.mem_cons_self ..)
      · exact hnoend a (List.mem_cons_self ..)
      · intro tx' ha hne
        by_cases hp : pendingLookup (specEval init pre) tx' k = none
        · exact hp
        · obtain ⟨ov, hov⟩ : ∃ ov,
              pendingLookup (specEval init pre) tx' k = some ov := by
            cases hh : pendingLookup (specEval init pre) tx' k with
            | none => exact absurd hh hp
            | some ov => exact ⟨ov, rfl⟩
          have hX := hinv.writers tx' k ov hov
          rcases hHold with ⟨m, hm⟩
          have hEq : tx = tx' := hinv.soleX tx' k (tx, m) hX hm
          exact absurd hEq.symm hne


theorem holdsSome_fold_entries_mem {es : List (Key × Value)}
    {l : LockTable} {tx0 : TxId} {k : Key}
    (h : k ∈ es.map (fun e => e.1)) :
    HoldsSomeLock (es.foldl (fun ls e => lockAcquire ls tx0 e.1 .Shared) l)
      tx0 k := by
  induction es generalizing l with
  | nil => simp at h
  | cons e es ih =>
    rw [List.foldl_cons]
    by_cases hk : k = e.1
    · rw [hk]
      exact holdsSome_fold_entries_preserve (es := es)
        (mem_lockAcquire_self (mode := .Shared) (l := l) (tx := tx0) (k := e.1))
    · have hmem : k ∈ es.map (fun e => e.1) := by
        rcases List.mem_cons.mp h with hh | hh
        · exact absurd hh hk
        · exact hh
      exact ih (l := lockAcquire l tx0 e.1 .Shared) hmem

/-- A read label does not move the speculative state. -/
theorem specStep_of_read {ss : SpecState} {l : Label} {tx : TxId} {k : Key}
    {v : Value} (hread : l.reads tx k v) :
    specStep ss l = ss := by
  cases l with
  | get t k' res => rfl
  | scan t s e res => rfl
  | begin => simp [Label.reads] at hread
  | put t k' val => simp [Label.reads] at hread
  | delete t k' => simp [Label.reads] at hread
  | deleteNotFound t k' => simp [Label.reads] at hread
  | commit t => simp [Label.reads] at hread
  | rollback t => simp [Label.reads] at hread
  | denied t => simp [Label.reads] at hread
  | forceAbort t => simp [Label.reads] at hread
  | flushDb => simp [Label.reads] at hread
  | flushWal => simp [Label.reads] at hread
  | checkpoint => simp [Label.reads] at hread

/-- The expected value of a read observation. -/
theorem read_expected_of_reads {init : Content} {pre : List Label}
    {s s' : State} {l : Label} {tx : TxId} {k : Key} {v : Value}
    (hinv : Inv init pre s) (hstep : Step s l s')
    (hread : l.reads tx k v) :
    readExpected (specEval init pre) tx k = some v := by
  cases l with
  | get t k' res =>
    cases res with
    | none => simp [Label.reads] at hread
    | some v' =>
      simp [Label.reads] at hread
      rcases hread with ⟨rfl, rfl, rfl⟩
      rw [← get_expected_of_inv hinv hstep]
  | scan t start end_ result =>
    simp [Label.reads] at hread
    rcases hread with ⟨rfl, hmem⟩
    exact scan_expected_of_inv hinv hstep hmem
  | begin => simp [Label.reads] at hread
  | put t k' val => simp [Label.reads] at hread
  | delete t k' => simp [Label.reads] at hread
  | deleteNotFound t k' => simp [Label.reads] at hread
  | commit t => simp [Label.reads] at hread
  | rollback t => simp [Label.reads] at hread
  | denied t => simp [Label.reads] at hread
  | forceAbort t => simp [Label.reads] at hread
  | flushDb => simp [Label.reads] at hread
  | flushWal => simp [Label.reads] at hread
  | checkpoint => simp [Label.reads] at hread

theorem holdsSome_of_get_step {s s' : State} {tx : TxId} {k : Key}
    {res : Option Value} (hstep : Step s (.get tx k res) s') :
    HoldsSomeLock s'.locks tx k := by
  cases hstep with
  | getOk hTx hAct hLock => exact mem_lockAcquire_self

theorem holdsSome_of_scan_step {s s' : State} {tx : TxId}
    {start end_ : Key} {result : List (Key × Value)} {k : Key} {v : Value}
    (hstep : Step s (.scan tx start end_ result) s')
    (hmem : (k, v) ∈ result) :
    HoldsSomeLock s'.locks tx k := by
  cases hstep with
  | scanOk hTx hAct hLock =>
    exact holdsSome_fold_entries_mem
      (es := scanEntries s.content start end_)
      (List.mem_map.mpr ⟨(k, v), hmem, rfl⟩)

theorem active_of_get_step {s s' : State} {tx : TxId} {k : Key}
    {res : Option Value} (hstep : Step s (.get tx k res) s') :
    ∃ info, s.txs tx = some info ∧ info.phase = .Active := by
  cases hstep with
  | getOk hTx hAct hLock => exact ⟨_, hTx, hAct⟩

theorem active_of_scan_step {s s' : State} {tx : TxId}
    {start end_ : Key} {result : List (Key × Value)} {k : Key} {v : Value}
    (hstep : Step s (.scan tx start end_ result) s')
    (hmem : (k, v) ∈ result) :
    ∃ info, s.txs tx = some info ∧ info.phase = .Active := by
  cases hstep with
  | scanOk hTx hAct hLock => exact ⟨_, hTx, hAct⟩

/-- A read step leaves the reader holding a lock on the read key. -/
theorem holdsSome_of_read_step {s s' : State} {l : Label}
    {tx : TxId} {k : Key} {v : Value}
    (hstep : Step s l s') (hread : l.reads tx k v) :
    HoldsSomeLock s'.locks tx k := by
  cases l with
  | get t k' res =>
    cases res with
    | none => simp [Label.reads] at hread
    | some v' =>
      simp [Label.reads] at hread
      rcases hread with ⟨rfl, rfl, rfl⟩
      exact holdsSome_of_get_step hstep
  | scan t start end_ result =>
    simp [Label.reads] at hread
    rcases hread with ⟨rfl, hmem⟩
    exact holdsSome_of_scan_step hstep hmem
  | begin => simp [Label.reads] at hread
  | put t k' val => simp [Label.reads] at hread
  | delete t k' => simp [Label.reads] at hread
  | deleteNotFound t k' => simp [Label.reads] at hread
  | commit t => simp [Label.reads] at hread
  | rollback t => simp [Label.reads] at hread
  | denied t => simp [Label.reads] at hread
  | forceAbort t => simp [Label.reads] at hread
  | flushDb => simp [Label.reads] at hread
  | flushWal => simp [Label.reads] at hread
  | checkpoint => simp [Label.reads] at hread

/-- The reader is active just before its read step. -/
theorem read_step_active {s s' : State} {l : Label}
    {tx : TxId} {k : Key} {v : Value}
    (hstep : Step s l s') (hread : l.reads tx k v) :
    ∃ info, s.txs tx = some info ∧ info.phase = .Active := by
  cases l with
  | get t k' res =>
    cases res with
    | none => simp [Label.reads] at hread
    | some v' =>
      simp [Label.reads] at hread
      rcases hread with ⟨rfl, rfl, rfl⟩
      exact active_of_get_step hstep
  | scan t start end_ result =>
    simp [Label.reads] at hread
    rcases hread with ⟨rfl, hmem⟩
    exact active_of_scan_step hstep hmem
  | begin => simp [Label.reads] at hread
  | put t k' val => simp [Label.reads] at hread
  | delete t k' => simp [Label.reads] at hread
  | deleteNotFound t k' => simp [Label.reads] at hread
  | commit t => simp [Label.reads] at hread
  | rollback t => simp [Label.reads] at hread
  | denied t => simp [Label.reads] at hread
  | forceAbort t => simp [Label.reads] at hread
  | flushDb => simp [Label.reads] at hread
  | flushWal => simp [Label.reads] at hread
  | checkpoint => simp [Label.reads] at hread


/-- No non-repeatable reads for every execution with fresh begin ids. -/
theorem noNonRepeatableReads_of_execution {init : Content} {tr : List Label}
    {s : State} (hcons : ContentConsistent init) (hFresh : BeginFresh init tr)
    (hexec : Execution (initialState init) tr s) :
    NoNonRepeatableReads tr := by
  intro pre l1 mid l2 post tx k v1 v2 hsplit hread1 hread2 hnowrite
  have hT : Execution (initialState init)
      (pre ++ l1 :: (mid ++ l2 :: post)) s := by
    simpa [hsplit] using hexec
  obtain ⟨s0, hpre, hrest1⟩ := execution_split hT
  obtain ⟨s1, hstep1, hrest1'⟩ := execution_cons hrest1
  have hsplit2 : Execution s1 (mid ++ [l2] ++ post) s := by
    simpa [List.append_assoc] using hrest1'
  obtain ⟨s2, hmid, hrest2⟩ := execution_split (a := mid) (b := [l2] ++ post)
    (by simpa [List.append_assoc] using hsplit2)
  have hrest2' : Execution s2 (l2 :: post) s := by simpa using hrest2
  obtain ⟨s3, hstep2, hpost⟩ := execution_cons hrest2'
  have hpreFresh : BeginFresh init pre :=
    BeginFresh.prefix (post := l1 :: (mid ++ l2 :: post)) hFresh (by rw [hsplit])
  have hinv0 : Inv init pre s0 := Inv.execution hcons hpreFresh hpre
  have hpre1 : Execution (initialState init) (pre ++ [l1]) s1 :=
    Execution.append hpre (Execution.cons hstep1 Execution.nil)
  have hpre1Fresh : BeginFresh init (pre ++ [l1]) :=
    BeginFresh.prefix (post := mid ++ l2 :: post) hFresh
      (by rw [hsplit]; simp [List.append_assoc])
  have hinv1 : Inv init (pre ++ [l1]) s1 :=
    Inv.execution hcons hpre1Fresh hpre1
  have hexp1 : readExpected (specEval init pre) tx k = some v1 :=
    read_expected_of_reads hinv0 hstep1 hread1
  have hpre2 : Execution (initialState init) (pre ++ l1 :: mid) s2 :=
    Execution.append hpre (Execution.cons hstep1 hmid)
  have hpre2Fresh : BeginFresh init (pre ++ l1 :: mid) :=
    BeginFresh.prefix (post := l2 :: post) hFresh
      (by rw [hsplit]; simp [List.append_assoc])
  have hinv2 : Inv init (pre ++ l1 :: mid) s2 :=
    Inv.execution hcons hpre2Fresh hpre2
  have hexp2 : readExpected (specEval init (pre ++ l1 :: mid)) tx k = some v2 :=
    read_expected_of_reads hinv2 hstep2 hread2
  have hHold1 : HoldsSomeLock s1.locks tx k :=
    holdsSome_of_read_step hstep1 hread1
  obtain ⟨info2, hTx2, hAct2⟩ := read_step_active hstep2 hread2
  have hnoend : ∀ l ∈ mid, ¬ endsTx l tx :=
    no_end_of_active (T := pre ++ l1 :: mid) (pre := pre ++ [l1])
      (suf := mid) (by simp [List.append_assoc]) hpre2Fresh hpre1 hmid
      ⟨info2, hTx2, hAct2⟩
  have hstable : readExpected (specEval init ((pre ++ [l1]) ++ mid)) tx k =
      readExpected (specEval init (pre ++ [l1])) tx k :=
    readExpected_stable (T := pre ++ l1 :: mid) (pre := pre ++ [l1])
      (suf := mid) (by simp [List.append_assoc]) hpre2Fresh hpre1 hinv1 hmid
      hHold1 hnoend hnowrite
  have hspec1 : specEval init (pre ++ [l1]) = specEval init pre := by
    rw [specEval_append]
    exact specStep_of_read hread1
  have hEq : readExpected (specEval init (pre ++ l1 :: mid)) tx k =
      readExpected (specEval init pre) tx k := by
    rw [show pre ++ l1 :: mid = (pre ++ [l1]) ++ mid by
      simp [List.append_assoc]]
    rw [hstable, hspec1]
  have hsome : some v2 = some v1 := by
    rw [← hexp2, hEq, hexp1]
  exact (Option.some.inj hsome).symm


-- ------------------------------------------------------------------
-- Section 7 — the adopted form of Theorem A.
-- ------------------------------------------------------------------

/-- **Theorem A, adopted form** (round 18): under consistent initial
content and the explicit no-transaction-id-reuse hypothesis (`TxId =
UInt64`, so `begin`'s counter can wrap after `2^64` allocations), every
realizable trace satisfies ANSI REPEATABLE READ: no dirty reads and no
non-repeatable reads, phantoms permitted.  The literal `Model.TheoremA`
is false for arbitrary initial `Content` (`theoremA_literal_false`); this
is the strongest true restatement. -/
def TheoremAAdopted : Prop :=
  ∀ (init : Content) (Realizable : List Label → Prop),
    ContentConsistent init →
    (∀ tr, Realizable tr → BeginFresh init tr) →
    PlatformMutexAtomicity init Realizable →
    ∀ tr, Realizable tr →
      NoDirtyReads init tr ∧ NoNonRepeatableReads tr

/-- **Theorem A holds in its adopted form.**  The only hypotheses beyond
the platform assumption are the two named statement refinements:
consistent initial content (no duplicate-key list entries; every real
tree content satisfies it) and no transaction-id reuse (`BeginFresh`,
automatic for any trace with fewer than `2^64` begins). -/
theorem theoremA_adopted : TheoremAAdopted := by
  intro init Realizable hcons hNoReuse hPMA tr hreal
  obtain ⟨s, hexec⟩ := hPMA tr hreal
  have hfresh : BeginFresh init tr := hNoReuse tr hreal
  exact ⟨noDirtyReads_of_execution hcons hfresh hexec,
    noNonRepeatableReads_of_execution hcons hfresh hexec⟩

end JomoDB.Proofs

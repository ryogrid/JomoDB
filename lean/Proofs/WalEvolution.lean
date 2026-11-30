/-
Stage 5 — the WAL-evolution bridge: the runtime's in-place
evolution of content over a WAL (apply every Update, undo a
transaction's writes on Abort) reaches, at the level of
per-key lookup, exactly the "as-if current outcome" fold
(`effFold`): an Update fires iff its transaction is committed
in the WAL or still pending in it. From quiescence (every
writer ended) `effFold` in turn agrees with recovery's
committed-state fold `committedStateFrom`. This is the bridge
Stage 5's Theorem B assembly uses to relate the durable
content an execution can produce to the committed state of
its WAL.

Everything is over the definitions of `Proofs/Model.lean`,
with the lookup facts of `Proofs/RecoveryFacts.lean`.
-/
import Proofs.Model
import Proofs.RecoveryFacts

namespace JomoDB.Proofs.WalEvolution

open JomoDB
open JomoDB.Proofs.Model
open JomoDB.Proofs.RecoveryFacts

-- ------------------------------------------------------------------
-- Definitions.
-- ------------------------------------------------------------------

/-- Whether `tx` has an end record (Commit or Abort) in `w`. -/
def endedIn (w : List LogRecord) (tx : TxId) : Bool :=
  w.any (fun r => (r.type == .Commit || r.type == .Abort) &&
    r.txId == tx)

/-- One step of the "as-if current outcome" fold over the
WHOLE WAL `w`: an Update fires iff its transaction is
committed in `w` or still pending in `w` (not ended). -/
def effStep (w : List LogRecord) (c : Content) (r : LogRecord) :
    Content :=
  if r.type == .Update && (committedIn w r.txId || !endedIn w r.txId)
    then contentApplyImage c r.key r.after
  else c

/-- The "as-if current outcome" fold: an update fires iff its
transaction is committed in `w` or still pending in `w`;
aborted transactions' updates don't fire. -/
def effFold (init : Content) (w : List LogRecord) : Content :=
  w.foldl (effStep w) init

/-- One step of the runtime's in-place WAL evolution: state is
the current content together with, per transaction, its
write set of (key, before-image) pairs in operation order.
Update applies its after-image in place and pushes its
before-image; Commit discards the write set; Abort undoes the
write set in reverse order through the before-images and
discards it; Checkpoint changes nothing. -/
def evolveStep (st : Content × (TxId → List (Key × Option Value)))
    (r : LogRecord) : Content × (TxId → List (Key × Option Value)) :=
  match r.type with
  | .Update =>
      (contentApplyImage st.1 r.key r.after,
        fun tx => if tx == r.txId then
          st.2 tx ++ [(r.key, r.before)] else st.2 tx)
  | .Commit =>
      (st.1, fun tx => if tx == r.txId then [] else st.2 tx)
  | .Abort =>
      (st.2 r.txId |>.reverse.foldl
          (fun c e => contentApplyImage c e.1 e.2) st.1,
        fun tx => if tx == r.txId then [] else st.2 tx)
  | .Checkpoint => st

/-- The runtime evolution over a whole WAL, from initial
content `init` and empty write sets. -/
def evolveWal (init : Content) (w : List LogRecord) :
    Content × (TxId → List (Key × Option Value)) :=
  w.foldl evolveStep (init, fun _ => [])

/-- The content component of the runtime evolution. -/
def evolveContent (init : Content) (w : List LogRecord) : Content :=
  (evolveWal init w).1

/-- No record of a transaction occurs after its end record. -/
def TxBlocked (w : List LogRecord) : Prop :=
  ∀ pre (r : LogRecord) post, w = pre ++ r :: post →
    (r.type = .Commit ∨ r.type = .Abort) →
    ∀ r' ∈ post, r'.txId ≠ r.txId

/-- Between two same-key Updates of different transactions,
the first transaction ends. -/
def KeyBlocked (w : List LogRecord) : Prop :=
  ∀ pre u₁ mid u₂ post, w = pre ++ u₁ :: mid ++ u₂ :: post →
    u₁.type = .Update → u₂.type = .Update → u₁.key = u₂.key →
    u₁.txId ≠ u₂.txId →
    ∃ e ∈ mid, (e.type = .Commit ∨ e.type = .Abort) ∧
      e.txId = u₁.txId

/-- Every Update record in `w` carries the before-image that
the `effFold` evolution over the preceding prefix actually
held for its key — the generation discipline of the model's
`Step.putOk` / `Step.deleteOk`, stated against `effFold`. -/
def Honest (init : Content) (w : List LogRecord) : Prop :=
  ∀ pre (r : LogRecord) post, w = pre ++ r :: post →
    r.type = .Update →
    r.before = contentLookup (effFold init pre) r.key

-- ------------------------------------------------------------------
-- Status (committedIn / endedIn) under appends.
-- ------------------------------------------------------------------

theorem committedIn_append (w : List LogRecord) (r : LogRecord)
    (tx : TxId) :
    committedIn (w ++ [r]) tx =
      (committedIn w tx || (r.type == .Commit && r.txId == tx)) := by
  simp [committedIn, List.any_append]

theorem endedIn_append (w : List LogRecord) (r : LogRecord)
    (tx : TxId) :
    endedIn (w ++ [r]) tx =
      (endedIn w tx ||
        ((r.type == .Commit || r.type == .Abort) && r.txId == tx)) := by
  simp [endedIn, List.any_append]

theorem committedIn_append_list (w w' : List LogRecord) (tx : TxId) :
    committedIn (w ++ w') tx =
      (committedIn w tx || committedIn w' tx) := by
  simp [committedIn, List.any_append]

theorem endedIn_append_list (w w' : List LogRecord) (tx : TxId) :
    endedIn (w ++ w') tx =
      (endedIn w tx || endedIn w' tx) := by
  simp [endedIn, List.any_append]

/-- A committed transaction is ended (its Commit record is an
end record). -/
theorem endedIn_of_committedIn {w : List LogRecord} {tx : TxId}
    (h : committedIn w tx = true) : endedIn w tx = true := by
  have h' : w.any (fun r => r.type == .Commit && r.txId == tx) =
      true := h
  obtain ⟨r, hr, hc⟩ := List.any_eq_true.mp h'
  rw [Bool.and_eq_true] at hc
  have hc1 : (r.type == .Commit) = true := hc.1
  have hc2 : (r.txId == tx) = true := hc.2
  have h'' : w.any (fun r => (r.type == .Commit ||
      r.type == .Abort) && r.txId == tx) = true := by
    apply List.any_eq_true.mpr
    refine ⟨r, hr, ?_⟩
    rw [Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨Or.inl hc1, hc2⟩
  exact h''

/-- Snoc decomposition of a nonempty list. -/
theorem exists_snoc {α : Type} :
    ∀ (l : List α), l ≠ [] → ∃ l' a, l = l' ++ [a] := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a as ih =>
    intro _
    cases as with
    | nil => exact ⟨[], a, rfl⟩
    | cons b bs =>
      obtain ⟨l', x, hx⟩ := ih (by simp)
      exact ⟨a :: l', x, by rw [hx]; rfl⟩

/-- Snoc induction: prove `P` for a list by the empty case and
by appending one element at a time. -/
theorem snoc_induction {α : Type} {P : List α → Prop}
    (h0 : P []) (hs : ∀ l a, P l → P (l ++ [a])) :
    ∀ l, P l := by
  have key : ∀ n (l : List α), l.length = n → P l := by
    intro n
    induction n with
    | zero =>
      intro l hl
      cases l with
      | nil => exact h0
      | cons a as => simp at hl
    | succ n ih =>
      intro l hl
      by_cases hne : l = []
      · subst hne
        exact h0
      · obtain ⟨l', a, rfl⟩ := exists_snoc l hne
        apply hs
        apply ih
        simp [List.length_append] at hl
        omega
  intro l
  exact key l.length l rfl

/-- Membership form of `committedIn`. -/
theorem committedIn_of_mem {w : List LogRecord} {r : LogRecord}
    (hr : r ∈ w) (ht : r.type = .Commit) (tx : TxId)
    (htx : r.txId = tx) : committedIn w tx = true := by
  apply List.any_eq_true.mpr
  refine ⟨r, hr, ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨beq_iff_eq.mpr ht, beq_iff_eq.mpr htx⟩

/-- Membership form of `endedIn`. -/
theorem endedIn_of_mem {w : List LogRecord} {r : LogRecord}
    (hr : r ∈ w) (ht : r.type = .Commit ∨ r.type = .Abort)
    (tx : TxId) (htx : r.txId = tx) : endedIn w tx = true := by
  apply List.any_eq_true.mpr
  refine ⟨r, hr, ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨?_, beq_iff_eq.mpr htx⟩
  rw [Bool.or_eq_true]
  cases ht with
  | inl h => exact Or.inl (beq_iff_eq.mpr h)
  | inr h => exact Or.inr (beq_iff_eq.mpr h)

/-- If `endedIn w tx` is false, no record of `w` is an end
record of `tx`. -/
theorem not_end_mem_of_not_endedIn {w : List LogRecord} {tx : TxId}
    (h : endedIn w tx = false) {r : LogRecord} (hr : r ∈ w)
    (ht : r.type = .Commit ∨ r.type = .Abort) (htx : r.txId = tx) :
    False :=
  by rw [endedIn_of_mem hr ht tx htx] at h; simp at h

/-- If `committedIn w tx` is false, no record of `w` is a
Commit record of `tx`. -/
theorem not_commit_mem_of_not_committedIn {w : List LogRecord}
    {tx : TxId} (h : committedIn w tx = false) {r : LogRecord}
    (hr : r ∈ w) (ht : r.type = .Commit) (htx : r.txId = tx) :
    False :=
  by rw [committedIn_of_mem hr ht tx htx] at h; simp at h

-- ------------------------------------------------------------------
-- Deliverable 1: generalized last-image characterization.
-- ------------------------------------------------------------------

/-- The generic status fold step, for a status function `σ`. -/
def statusStep (σ : TxId → Bool) (c : Content) (r : LogRecord) :
    Content :=
  if r.type == .Update && σ r.txId then
    contentApplyImage c r.key r.after
  else c

theorem getLast?_append_singleton (l : List LogRecord)
    (r : LogRecord) : (l ++ [r]).getLast? = some r := by
  simp

theorem getLast?_append_of_ne_nil (l : List LogRecord)
    {l' : List LogRecord} (h : l' ≠ []) :
    (l ++ l').getLast? = l'.getLast? := by
  rw [List.getLast?_append]
  cases h' : l'.getLast? with
  | some a => simp
  | none =>
    rw [List.getLast?_eq_none_iff] at h'
    exact absurd h' h

/-- Deliverable 1: in a fold that applies the after-image of
exactly the Updates whose transaction satisfies `σ`, the
final value of `k` is the after-image of the LAST such Update
of `k`, or the initial value if there is none. -/
theorem lookup_foldl_status_last (σ : TxId → Bool) :
    ∀ (w : List LogRecord) (init : Content) (k : Key),
      contentLookup
          (w.foldl (fun c r => if r.type == .Update && σ r.txId then
            contentApplyImage c r.key r.after else c) init) k =
        match (w.filter (fun r => r.type == .Update &&
            (r.key == k) && σ r.txId)).getLast? with
        | some r => r.after
        | none => contentLookup init k := by
  intro w
  induction w using snoc_induction with
  | h0 => intro init k; rfl
  | hs w r ih =>
    intro init k
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [List.filter_append]
    by_cases hcond : (r.type == .Update && (r.key == k) &&
        σ r.txId) = true
    · have hfilt : [r].filter (fun r => r.type == .Update &&
          (r.key == k) && σ r.txId) = [r] := by
        simp [List.filter_cons, hcond]
      rw [hfilt, getLast?_append_singleton]
      rw [Bool.and_eq_true, Bool.and_eq_true] at hcond
      have hty : (r.type == .Update) = true := hcond.1.1
      have hk : r.key = k := beq_iff_eq.mp hcond.1.2
      have hσ : σ r.txId = true := hcond.2
      have hstep : (if r.type == .Update && σ r.txId then
          contentApplyImage (w.foldl (fun c r => if r.type == .Update &&
            σ r.txId then contentApplyImage c r.key r.after else c) init)
            r.key r.after
          else w.foldl (fun c r => if r.type == .Update && σ r.txId then
            contentApplyImage c r.key r.after else c) init) =
          contentApplyImage (w.foldl (fun c r => if r.type == .Update &&
            σ r.txId then contentApplyImage c r.key r.after else c) init)
            r.key r.after := by
        simp [hty, hσ]
      rw [hstep, ← hk]
      exact lookup_applyImage_self _ _ _
    · have hfilt : [r].filter (fun r => r.type == .Update &&
          (r.key == k) && σ r.txId) = [] := by
        simp [List.filter_cons, hcond]
      rw [hfilt, List.append_nil]
      by_cases hstep : (r.type == .Update && σ r.txId) = true
      · rw [Bool.and_eq_true] at hstep
        have hty : (r.type == .Update) = true := hstep.1
        have hσ : σ r.txId = true := hstep.2
        have hne : r.key ≠ k := by
          intro he
          apply hcond
          rw [Bool.and_eq_true, Bool.and_eq_true]
          exact ⟨⟨hty, beq_iff_eq.mpr he⟩, hσ⟩
        have hstep' : (if r.type == .Update && σ r.txId then
            contentApplyImage (w.foldl (fun c r => if r.type == .Update &&
              σ r.txId then contentApplyImage c r.key r.after else c) init)
              r.key r.after
            else w.foldl (fun c r => if r.type == .Update && σ r.txId then
              contentApplyImage c r.key r.after else c) init) =
            contentApplyImage (w.foldl (fun c r => if r.type == .Update &&
              σ r.txId then contentApplyImage c r.key r.after else c) init)
              r.key r.after := by
          simp [hty, hσ]
        rw [hstep', lookup_applyImage_of_ne _ _ _ _ (Ne.symm hne)]
        exact ih init k
      · have hstep' : (if r.type == .Update && σ r.txId then
            contentApplyImage (w.foldl (fun c r => if r.type == .Update &&
              σ r.txId then contentApplyImage c r.key r.after else c) init)
              r.key r.after
            else w.foldl (fun c r => if r.type == .Update && σ r.txId then
              contentApplyImage c r.key r.after else c) init) =
            w.foldl (fun c r => if r.type == .Update && σ r.txId then
              contentApplyImage c r.key r.after else c) init := by
          simp [hstep]
        rw [hstep']
        exact ih init k

-- ------------------------------------------------------------------
-- Deliverable 4: lookup after an undo fold is the FIRST image.
-- ------------------------------------------------------------------

/-- Deliverable 4: folding a write set in reverse through
`contentApplyImage` (the Abort undo) leaves, for each key,
the FIRST entry's image in the original list, or the starting
value if the key never occurs. -/
theorem lookup_undoFold_first :
    ∀ (L : List (Key × Option Value)) (C : Content) (k : Key),
      contentLookup
          (L.reverse.foldl (fun c e => contentApplyImage c e.1 e.2) C) k =
        match L.find? (fun e => e.1 == k) with
        | some e => e.2
        | none => contentLookup C k := by
  intro L
  induction L with
  | nil => intro C k; rfl
  | cons e es ih =>
    intro C k
    have hrev : (e :: es).reverse = es.reverse ++ [e] := by
      simp [List.reverse_cons]
    rw [hrev, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hek : (e.1 == k) = true
    · have he : e.1 = k := beq_iff_eq.mp hek
      simp only [List.find?_cons, hek]
      rw [← he]
      exact lookup_applyImage_self _ _ _
    · have hne : e.1 ≠ k := by
        intro hcon
        rw [beq_iff_eq.mpr hcon] at hek
        simp at hek
      simp only [List.find?_cons, hek]
      rw [lookup_applyImage_of_ne _ _ _ _ (Ne.symm hne)]
      exact ih C k

-- ------------------------------------------------------------------
-- Heredity of the three hypotheses to prefixes, and the key
-- consequence of `TxBlocked` for a snoc decomposition.
-- ------------------------------------------------------------------

theorem TxBlocked_prefix {w : List LogRecord} {r : LogRecord}
    (h : TxBlocked (w ++ [r])) : TxBlocked w := by
  intro pre s post hw hend s' hs'
  exact h pre s (post ++ [r])
    (by rw [hw]; simp [List.append_assoc]) hend s'
    (List.mem_append.mpr (Or.inl hs'))

theorem KeyBlocked_prefix {w : List LogRecord} {r : LogRecord}
    (h : KeyBlocked (w ++ [r])) : KeyBlocked w := by
  intro pre u₁ mid u₂ post hw h1 h2 hk hne
  exact h pre u₁ mid u₂ (post ++ [r])
    (by rw [hw]; simp [List.append_assoc]) h1 h2 hk hne

theorem Honest_prefix {init : Content} {w : List LogRecord}
    {r : LogRecord} (h : Honest init (w ++ [r])) :
    Honest init w := by
  intro pre s post hw ht
  exact h pre s (post ++ [r])
    (by rw [hw]; simp [List.append_assoc]) ht

/-- Under `TxBlocked (w ++ [r])`, the transaction of the last
record `r` has no end record in the prefix `w` (any such record
would be followed, in `w ++ [r]`, by another record of the
same transaction, namely `r`). -/
theorem endedIn_prefix_of_snoc {w : List LogRecord}
    {r : LogRecord} (h : TxBlocked (w ++ [r])) :
    endedIn w r.txId = false := by
  by_cases hend : endedIn w r.txId = true
  · have h' : w.any (fun s => (s.type == .Commit ||
        s.type == .Abort) && s.txId == r.txId) = true := hend
    obtain ⟨e, hew, hec⟩ := List.any_eq_true.mp h'
    rw [Bool.and_eq_true, Bool.or_eq_true] at hec
    obtain ⟨hec1, hec2⟩ := hec
    have hetx : e.txId = r.txId := beq_iff_eq.mp hec2
    have hety : e.type = .Commit ∨ e.type = .Abort := by
      cases hec1 with
      | inl h1 => exact Or.inl (beq_iff_eq.mp h1)
      | inr h1 => exact Or.inr (beq_iff_eq.mp h1)
    obtain ⟨pre, post, hw⟩ := List.append_of_mem hew
    have hne := h pre e (post ++ [r]) (by
      rw [hw]; simp [List.append_assoc]) hety r (by simp)
    exact absurd hetx.symm hne
  · cases h'' : endedIn w r.txId with
    | false => rfl
    | true => exact absurd h'' hend

/-- Under `TxBlocked (w ++ [r])`, the transaction of `r` is
not committed in the prefix either. -/
theorem committedIn_prefix_of_snoc {w : List LogRecord}
    {r : LogRecord} (h : TxBlocked (w ++ [r])) :
    committedIn w r.txId = false := by
  have hend := endedIn_prefix_of_snoc h
  cases hc : committedIn w r.txId with
  | false => rfl
  | true =>
    rw [endedIn_of_committedIn hc] at hend
    simp at hend

-- ------------------------------------------------------------------
-- Deliverable 3: the write sets of the runtime evolution.
-- ------------------------------------------------------------------

theorem evolveWal_snoc (init : Content) (w : List LogRecord)
    (r : LogRecord) :
    evolveWal init (w ++ [r]) = evolveStep (evolveWal init w) r := by
  simp [evolveWal, List.foldl_append]

/-- Deliverable 3: after evolving `w`, the write set of `tx`
is empty if `tx` has ended in `w`, and otherwise exactly the
(key, before-image) pairs of `tx`'s Updates in `w`, in order. -/
theorem evolveWrites_eq (init : Content) :
    ∀ (w : List LogRecord), TxBlocked w → ∀ (tx : TxId),
      (evolveWal init w).2 tx =
        if endedIn w tx then []
        else (w.filter (fun r => r.type == .Update &&
          r.txId == tx)).map (fun r => (r.key, r.before)) := by
  intro w
  induction w using snoc_induction with
  | h0 =>
    intro _ tx
    simp [evolveWal, endedIn]
  | hs w r ih =>
    intro hTx tx
    have hTxw : TxBlocked w := TxBlocked_prefix hTx
    have ih' := ih hTxw tx
    have hnotend : endedIn w r.txId = false :=
      endedIn_prefix_of_snoc hTx
    rw [evolveWal_snoc]
    cases hrt : r.type with
    | Update =>
      have hstep : (evolveStep (evolveWal init w) r).2 tx =
          if tx == r.txId then
            (evolveWal init w).2 tx ++ [(r.key, r.before)]
          else (evolveWal init w).2 tx := by
        simp only [evolveStep, hrt]
      rw [hstep]
      by_cases htx : (tx == r.txId) = true
      · have htxe : tx = r.txId := beq_iff_eq.mp htx
        subst htxe
        rw [if_pos htx]
        have hend' : endedIn (w ++ [r]) r.txId = false := by
          rw [endedIn_append, hnotend]
          simp [hrt]
        rw [if_neg (by rw [hend']; simp), ih']
        rw [if_neg (by rw [hnotend]; simp)]
        rw [List.filter_append]
        have hf : [r].filter (fun s => s.type == .Update &&
            s.txId == r.txId) = [r] := by
          simp [hrt]
        rw [hf, List.map_append]
        simp
      · have htxne : tx ≠ r.txId := by
          intro hcon
          rw [beq_iff_eq.mpr hcon] at htx
          simp at htx
        rw [if_neg htx]
        have hend' : endedIn (w ++ [r]) tx = endedIn w tx := by
          rw [endedIn_append]
          have h2 : ((r.type == .Commit || r.type == .Abort) &&
              r.txId == tx) = false := by
            simp [beq_false_of_ne (Ne.symm htxne)]
          rw [h2, Bool.or_false]
        rw [hend', ih', List.filter_append]
        have hf : [r].filter (fun r => r.type == .Update &&
            r.txId == tx) = [] := by
          have h2 : (r.type == .Update && r.txId == tx) = false := by
            simp [beq_false_of_ne (Ne.symm htxne)]
          simp [h2]
        rw [hf, List.append_nil]
    | Commit =>
      have hstep : (evolveStep (evolveWal init w) r).2 tx =
          if tx == r.txId then [] else (evolveWal init w).2 tx := by
        simp only [evolveStep, hrt]
      rw [hstep]
      by_cases htx : (tx == r.txId) = true
      · have htxe : tx = r.txId := beq_iff_eq.mp htx
        subst htxe
        rw [if_pos htx]
        have hend' : endedIn (w ++ [r]) r.txId = true := by
          rw [endedIn_append]
          simp [hrt]
        rw [if_pos hend']
      · have htxne : tx ≠ r.txId := by
          intro hcon
          rw [beq_iff_eq.mpr hcon] at htx
          simp at htx
        rw [if_neg htx]
        have hend' : endedIn (w ++ [r]) tx = endedIn w tx := by
          rw [endedIn_append]
          have h2 : ((r.type == .Commit || r.type == .Abort) &&
              r.txId == tx) = false := by
            simp [beq_false_of_ne (Ne.symm htxne)]
          rw [h2, Bool.or_false]
        rw [hend', ih', List.filter_append]
        have hf : [r].filter (fun r => r.type == .Update &&
            r.txId == tx) = [] := by
          have h2 : (r.type == .Update && r.txId == tx) = false := by
            simp [hrt]
          simp [h2]
        rw [hf, List.append_nil]
    | Abort =>
      have hstep : (evolveStep (evolveWal init w) r).2 tx =
          if tx == r.txId then [] else (evolveWal init w).2 tx := by
        simp only [evolveStep, hrt]
      rw [hstep]
      by_cases htx : (tx == r.txId) = true
      · have htxe : tx = r.txId := beq_iff_eq.mp htx
        subst htxe
        rw [if_pos htx]
        have hend' : endedIn (w ++ [r]) r.txId = true := by
          rw [endedIn_append]
          simp [hrt]
        rw [if_pos hend']
      · have htxne : tx ≠ r.txId := by
          intro hcon
          rw [beq_iff_eq.mpr hcon] at htx
          simp at htx
        rw [if_neg htx]
        have hend' : endedIn (w ++ [r]) tx = endedIn w tx := by
          rw [endedIn_append]
          have h2 : ((r.type == .Commit || r.type == .Abort) &&
              r.txId == tx) = false := by
            simp [beq_false_of_ne (Ne.symm htxne)]
          rw [h2, Bool.or_false]
        rw [hend', ih', List.filter_append]
        have hf : [r].filter (fun r => r.type == .Update &&
            r.txId == tx) = [] := by
          have h2 : (r.type == .Update && r.txId == tx) = false := by
            simp [hrt]
          simp [h2]
        rw [hf, List.append_nil]
    | Checkpoint =>
      have hstep : (evolveStep (evolveWal init w) r).2 tx =
          (evolveWal init w).2 tx := by
        simp only [evolveStep, hrt]
      rw [hstep, ih']
      have hend' : endedIn (w ++ [r]) tx = endedIn w tx := by
        rw [endedIn_append]
        have h2 : ((r.type == .Commit || r.type == .Abort) &&
            r.txId == tx) = false := by
          simp [hrt]
        rw [h2, Bool.or_false]
      rw [hend', List.filter_append]
      have hf : [r].filter (fun r => r.type == .Update &&
          r.txId == tx) = [] := by
        have h2 : (r.type == .Update && r.txId == tx) = false := by
          simp [hrt]
        simp [h2]
      rw [hf, List.append_nil]

-- ------------------------------------------------------------------
-- Deliverable 2: the last-image characterization for `effFold`.
-- ------------------------------------------------------------------

theorem effFold_eq_statusFold (init : Content) (w : List LogRecord) :
    effFold init w =
      w.foldl (fun c r => if r.type == .Update &&
        (committedIn w r.txId || !endedIn w r.txId) then
          contentApplyImage c r.key r.after else c) init :=
  rfl

/-- Deliverable 2: the final value of `k` under `effFold` is
the after-image of the last Update of `k` whose transaction
is committed in `w` or still pending in `w`, or the initial
value if there is none. -/
theorem effFold_lookup_last (init : Content) (w : List LogRecord)
    (k : Key) :
    contentLookup (effFold init w) k =
      match (w.filter (fun r => r.type == .Update &&
          (r.key == k) && (committedIn w r.txId ||
            !endedIn w r.txId))).getLast? with
      | some r => r.after
      | none => contentLookup init k := by
  rw [effFold_eq_statusFold]
  exact lookup_foldl_status_last
    (fun tx => committedIn w tx || !endedIn w tx) w init k

/-- The analogous characterization for `committedStateFrom`
(recovery's redo fold), via Deliverable 1 with
`σ := committedIn w`. -/
theorem committedStateFrom_eq_statusFold (init : Content)
    (w : List LogRecord) :
    committedStateFrom init w =
      w.foldl (fun c r => if r.type == .Update &&
        committedIn w r.txId then
          contentApplyImage c r.key r.after else c) init :=
  rfl

theorem lookup_committedStateFrom_last (init : Content)
    (w : List LogRecord) (k : Key) :
    contentLookup (committedStateFrom init w) k =
      match (w.filter (fun r => r.type == .Update &&
          (r.key == k) && committedIn w r.txId)).getLast? with
      | some r => r.after
      | none => contentLookup init k := by
  rw [committedStateFrom_eq_statusFold]
  exact lookup_foldl_status_last (fun tx => committedIn w tx) w init k

-- ------------------------------------------------------------------
-- Deliverable 6: at quiescence, `effFold` is the committed
-- state.
-- ------------------------------------------------------------------

theorem bool_eq_false_of_not_eq_true {b : Bool} (h : ¬ b = true) :
    b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

/-- Deliverable 6: if every transaction that wrote in `w` has
ended in `w`, then `effFold`'s per-key values are exactly
`committedStateFrom`'s: a pending transaction's updates are
the only difference between the two folds, and at quiescence
there are none. -/
theorem effFold_lookup_eq_committed_of_quiescent
    (init : Content) (w : List LogRecord)
    (hq : ∀ tx, (∃ r ∈ w, r.type = .Update ∧ r.txId = tx) →
      endedIn w tx = true) (k : Key) :
    contentLookup (effFold init w) k =
      contentLookup (committedStateFrom init w) k := by
  rw [effFold_lookup_last, lookup_committedStateFrom_last]
  have hfil : w.filter (fun r => r.type == .Update &&
        (r.key == k) && (committedIn w r.txId ||
          !endedIn w r.txId)) =
      w.filter (fun r => r.type == .Update && (r.key == k) &&
        committedIn w r.txId) := by
    apply List.filter_congr
    intro r hr
    by_cases h1 : (r.type == .Update) = true
    · by_cases h2 : (r.key == k) = true
      · have hty : r.type = .Update := beq_iff_eq.mp h1
        have hended : endedIn w r.txId = true :=
          hq r.txId ⟨r, hr, hty, rfl⟩
        simp [h1, h2, hended]
      · have h2f : (r.key == k) = false :=
          bool_eq_false_of_not_eq_true h2
        simp [h2f]
    · have h1f : (r.type == .Update) = false :=
        bool_eq_false_of_not_eq_true h1
      simp [h1f]
  rw [hfil]

-- ------------------------------------------------------------------
-- Helpers for the main bridge.
-- ------------------------------------------------------------------

/-- Two folds over the same list agree if their steps agree
on every element of the list, at every accumulator. -/
theorem foldl_congr_mem {α β : Type} (l : List α)
    (f g : β → α → β) (init : β)
    (h : ∀ (c : β) (r : α), r ∈ l → f c r = g c r) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [h init a List.mem_cons_self]
    exact ih _ (fun c r hr => h c r (List.mem_cons_of_mem a hr))

/-- Decomposition at the FIRST element satisfying a Bool
predicate (the `find?` witness). -/
theorem find?_decomp {P : LogRecord → Bool} :
    ∀ (w : List LogRecord) (u : LogRecord), w.find? P = some u →
      ∃ pre suf, w = pre ++ u :: suf ∧ P u = true ∧
        ∀ s ∈ pre, P s = false := by
  intro w
  induction w with
  | nil => intro u h; simp at h
  | cons a as ih =>
    intro u h
    by_cases ha : P a = true
    · have h2 : (a :: as).find? P = some a := by simp [ha]
      rw [h2] at h
      have hau : a = u := Option.some.inj h
      subst hau
      exact ⟨[], as, rfl, ha, fun s hs => by simp at hs⟩
    · have haf : P a = false := bool_eq_false_of_not_eq_true ha
      have h2 : (a :: as).find? P = as.find? P := by simp [haf]
      rw [h2] at h
      obtain ⟨pre, suf, hw, hu, hpre⟩ := ih u h
      exact ⟨a :: pre, suf, by rw [hw]; rfl, hu,
        fun s hs => by
          cases List.mem_cons.mp hs with
          | inl he => rw [he]; exact haf
          | inr hm => exact hpre s hm⟩

/-- If `find?` finds nothing, every element fails the
predicate. -/
theorem find?_none_all_false {P : LogRecord → Bool} :
    ∀ (w : List LogRecord), w.find? P = none →
      ∀ s ∈ w, P s = false := by
  intro w
  induction w with
  | nil => intro _ s hs; simp at hs
  | cons a as ih =>
    intro h s hs
    by_cases ha : P a = true
    · have h2 : (a :: as).find? P = some a := by simp [ha]
      rw [h2] at h
      simp at h
    · have haf : P a = false := bool_eq_false_of_not_eq_true ha
      have h2 : (a :: as).find? P = as.find? P := by simp [haf]
      rw [h2] at h
      cases List.mem_cons.mp hs with
      | inl he => rw [he]; exact haf
      | inr hm => exact ih h s hm

/-- The undo write set's first entry for `k`, characterized
through the WAL: the mapped/filtered write set of `A` has,
as its first `k`-entry, the first Update of `k` by `A` in
`w`. -/
theorem find_map_filter_first (A : TxId) (k : Key) :
    ∀ (w : List LogRecord),
      ((w.filter (fun r => r.type == .Update && r.txId == A)).map
          (fun r => (r.key, r.before))).find? (fun e => e.1 == k) =
        match w.find? (fun r => r.type == .Update &&
            r.txId == A && (r.key == k)) with
        | some u => some (u.key, u.before)
        | none => none := by
  intro w
  induction w with
  | nil => rfl
  | cons s ss ih =>
    by_cases hsa : (s.type == .Update && s.txId == A) = true
    · have hf : (s :: ss).filter (fun r => r.type == .Update &&
          r.txId == A) = s :: ss.filter (fun r => r.type == .Update &&
          r.txId == A) := by
        simp [List.filter_cons, hsa]
      rw [hf, List.map_cons]
      by_cases hsk : (s.key == k) = true
      · have hpred : (s.type == .Update && s.txId == A &&
            (s.key == k)) = true := by
          rw [Bool.and_eq_true]
          exact ⟨hsa, hsk⟩
        have e1 : ((s.key, s.before) ::
            (ss.filter (fun r => r.type == .Update &&
              r.txId == A)).map
              (fun r => (r.key, r.before))).find?
              (fun e => e.1 == k) = some (s.key, s.before) := by
          simp [hsk]
        have e2 : (s :: ss).find? (fun r => r.type == .Update &&
            r.txId == A && (r.key == k)) = some s := by
          simp [hpred]
        rw [e1, e2]
      · have hskf : (s.key == k) = false :=
          bool_eq_false_of_not_eq_true hsk
        have hpred : (s.type == .Update && s.txId == A &&
            (s.key == k)) = false := by
          simp [hskf]
        have e1 : ((s.key, s.before) ::
            (ss.filter (fun r => r.type == .Update &&
              r.txId == A)).map
              (fun r => (r.key, r.before))).find?
              (fun e => e.1 == k) =
            ((ss.filter (fun r => r.type == .Update &&
              r.txId == A)).map
              (fun r => (r.key, r.before))).find?
              (fun e => e.1 == k) := by
          simp [hskf]
        have e2 : (s :: ss).find? (fun r => r.type == .Update &&
            r.txId == A && (r.key == k)) = ss.find?
            (fun r => r.type == .Update && r.txId == A &&
              (r.key == k)) := by
          simp [hpred]
        rw [e1, e2]
        exact ih
    · have hsaf : (s.type == .Update && s.txId == A) = false :=
        bool_eq_false_of_not_eq_true hsa
      have hf : (s :: ss).filter (fun r => r.type == .Update &&
          r.txId == A) = ss.filter (fun r => r.type == .Update &&
          r.txId == A) := by
        simp [List.filter_cons, hsaf]
      have hpred : (s.type == .Update && s.txId == A &&
          (s.key == k)) = false := by
        simp [hsaf]
      rw [hf]
      have e2 : (s :: ss).find? (fun r => r.type == .Update &&
          r.txId == A && (r.key == k)) = ss.find?
          (fun r => r.type == .Update && r.txId == A &&
            (r.key == k)) := by
        simp [hpred]
      rw [e2]
      exact ih

/-- Lookup after undoing `A`'s write set (as collected from
`w` by `evolveWrites_eq`'s right-hand side): the first
before-image of `A` for `k` in `w`, or the starting value. -/
theorem lookup_undoWrites (w : List LogRecord) (A : TxId)
    (C : Content) (k : Key) :
    contentLookup
        (((w.filter (fun r => r.type == .Update &&
            r.txId == A)).map
            (fun r => (r.key, r.before))).reverse.foldl
          (fun c e => contentApplyImage c e.1 e.2) C) k =
      match w.find? (fun r => r.type == .Update &&
          r.txId == A && (r.key == k)) with
      | some u => u.before
      | none => contentLookup C k := by
  rw [lookup_undoFold_first, find_map_filter_first]
  cases h : w.find? (fun r => r.type == .Update &&
      r.txId == A && (r.key == k)) with
  | none => rfl
  | some u => rfl

/-- Committedness of a transaction that has already ended in
a prefix does not change when the list is extended: any later
Commit record of it would be a record of it after its end
record, which `TxBlocked` forbids. -/
theorem committed_eq_of_ended_prefix {L p rest : List LogRecord}
    (hTx : TxBlocked L) (hL : L = p ++ rest) {B : TxId}
    {e : LogRecord} (he : e ∈ p)
    (hend : e.type = .Commit ∨ e.type = .Abort) (hetx : e.txId = B) :
    committedIn L B = committedIn p B := by
  obtain ⟨pre, suf, hp⟩ := List.append_of_mem he
  have hL' : L = pre ++ e :: (suf ++ rest) := by
    rw [hL, hp]
    simp [List.append_assoc]
  rw [hL, committedIn_append_list]
  cases hc : committedIn rest B with
  | false => simp
  | true =>
    have h' : rest.any (fun r => r.type == .Commit &&
        r.txId == B) = true := hc
    obtain ⟨c, hcres, hcc⟩ := List.any_eq_true.mp h'
    rw [Bool.and_eq_true] at hcc
    have hcty : c.type = .Commit := beq_iff_eq.mp hcc.1
    have hctx : c.txId = B := beq_iff_eq.mp hcc.2
    have hne := hTx pre e (suf ++ rest) hL' hend c
      (List.mem_append.mpr (Or.inr hcres))
    rw [hetx, hctx] at hne
    exact absurd rfl hne

-- ------------------------------------------------------------------
-- Deliverable 5: the main bridge.
-- ------------------------------------------------------------------

/-- The status of every transaction is unchanged by appending
a record whose type is neither Commit nor Abort, and also by
appending an Update (for committedness). Packaged for the
Checkpoint case: appending a Checkpoint changes no status. -/
theorem status_eq_of_checkpoint_snoc {w : List LogRecord}
    {r : LogRecord} (hrt : r.type = .Checkpoint) (tx : TxId) :
    (committedIn (w ++ [r]) tx || !endedIn (w ++ [r]) tx) =
      (committedIn w tx || !endedIn w tx) := by
  have hc : committedIn (w ++ [r]) tx = committedIn w tx := by
    rw [committedIn_append]
    have h1 : (r.type == .Commit && r.txId == tx) = false := by
      have h2 : (r.type == .Commit) = false := by rw [hrt]; rfl
      rw [h2]; rfl
    rw [h1, Bool.or_false]
  have he : endedIn (w ++ [r]) tx = endedIn w tx := by
    rw [endedIn_append]
    have h1 : ((r.type == .Commit || r.type == .Abort) &&
        r.txId == tx) = false := by
      have h2 : (r.type == .Commit) = false := by rw [hrt]; rfl
      have h3 : (r.type == .Abort) = false := by rw [hrt]; rfl
      rw [h2, h3]; rfl
    rw [h1, Bool.or_false]
  rw [hc, he]

/-- Appending an Update changes no transaction's status. -/
theorem status_eq_of_update_snoc {w : List LogRecord}
    {r : LogRecord} (hrt : r.type = .Update) (tx : TxId) :
    (committedIn (w ++ [r]) tx || !endedIn (w ++ [r]) tx) =
      (committedIn w tx || !endedIn w tx) := by
  have hc : committedIn (w ++ [r]) tx = committedIn w tx := by
    rw [committedIn_append]
    have h1 : (r.type == .Commit && r.txId == tx) = false := by
      have h2 : (r.type == .Commit) = false := by rw [hrt]; rfl
      rw [h2]; rfl
    rw [h1, Bool.or_false]
  have he : endedIn (w ++ [r]) tx = endedIn w tx := by
    rw [endedIn_append]
    have h1 : ((r.type == .Commit || r.type == .Abort) &&
        r.txId == tx) = false := by
      have h2 : (r.type == .Commit) = false := by rw [hrt]; rfl
      have h3 : (r.type == .Abort) = false := by rw [hrt]; rfl
      rw [h2, h3]; rfl
    rw [h1, Bool.or_false]
  rw [hc, he]

/-- Deliverable 5 (MAIN BRIDGE): under the blockedness
discipline (`TxBlocked`: no record of a transaction after its
end record; `KeyBlocked`: between two same-key Updates of
different transactions the first ends) and the generation
discipline (`Honest`: before-images are the `effFold` values
of the prefix), the runtime's in-place evolution of a WAL
reaches exactly the `effFold` content, at the level of
per-key lookup. -/
theorem evolveContent_lookup_eq_effFold (init : Content) :
    ∀ (w : List LogRecord), TxBlocked w → KeyBlocked w →
      Honest init w → ∀ k,
        contentLookup (evolveContent init w) k =
          contentLookup (effFold init w) k := by
  intro w
  induction w using snoc_induction with
  | h0 => intro _ _ _ k; rfl
  | hs w r ih =>
    intro hTx hKey hHon k
    have hTxw : TxBlocked w := TxBlocked_prefix hTx
    have hKeyw : KeyBlocked w := KeyBlocked_prefix hKey
    have hHonw : Honest init w := Honest_prefix hHon
    have ih' := ih hTxw hKeyw hHonw
    have hnotend : endedIn w r.txId = false :=
      endedIn_prefix_of_snoc hTx
    have hnotcommit : committedIn w r.txId = false :=
      committedIn_prefix_of_snoc hTx
    have hev : evolveContent init (w ++ [r]) =
        (evolveStep (evolveWal init w) r).1 := by
      have h : evolveWal init (w ++ [r]) =
          evolveStep (evolveWal init w) r := evolveWal_snoc init w r
      rw [evolveContent, h]
    cases hrt : r.type with
    | Checkpoint =>
      have hev' : evolveContent init (w ++ [r]) =
          evolveContent init w := by
        have h : (evolveStep (evolveWal init w) r).1 =
            (evolveWal init w).1 := by simp only [evolveStep, hrt]
        rw [hev, h]
        rfl
      have hσ : ∀ tx, (committedIn (w ++ [r]) tx ||
          !endedIn (w ++ [r]) tx) =
            (committedIn w tx || !endedIn w tx) :=
        fun tx => status_eq_of_checkpoint_snoc hrt tx
      have hfr : [r].filter (fun s => s.type == .Update &&
          (s.key == k) && (committedIn (w ++ [r]) s.txId ||
            !endedIn (w ++ [r]) s.txId)) = [] := by
        simp [hrt]
      have hfil : w.filter (fun s => s.type == .Update &&
            (s.key == k) && (committedIn (w ++ [r]) s.txId ||
              !endedIn (w ++ [r]) s.txId)) =
          w.filter (fun s => s.type == .Update && (s.key == k) &&
            (committedIn w s.txId || !endedIn w s.txId)) :=
        List.filter_congr (fun s _ => by simp only [hσ s.txId])
      have hRHS : contentLookup (effFold init (w ++ [r])) k =
          contentLookup (effFold init w) k := by
        have h1 := effFold_lookup_last init (w ++ [r]) k
        have h2 := effFold_lookup_last init w k
        rw [List.filter_append, hfr, List.append_nil, hfil] at h1
        exact h1.trans h2.symm
      rw [hev', hRHS]
      exact ih' k
    | Commit =>
      have hev' : evolveContent init (w ++ [r]) =
          evolveContent init w := by
        have h : (evolveStep (evolveWal init w) r).1 =
            (evolveWal init w).1 := by simp only [evolveStep, hrt]
        rw [hev, h]
        rfl
      have hσ : ∀ tx, (committedIn (w ++ [r]) tx ||
          !endedIn (w ++ [r]) tx) =
            (committedIn w tx || !endedIn w tx) := by
        intro tx
        by_cases htx : tx = r.txId
        · subst htx
          rw [committedIn_append, endedIn_append]
          simp [hrt, hnotcommit, hnotend]
        · rw [committedIn_append, endedIn_append]
          simp [hrt, beq_false_of_ne (Ne.symm htx)]
      have hfr : [r].filter (fun s => s.type == .Update &&
          (s.key == k) && (committedIn (w ++ [r]) s.txId ||
            !endedIn (w ++ [r]) s.txId)) = [] := by
        simp [hrt]
      have hfil : w.filter (fun s => s.type == .Update &&
            (s.key == k) && (committedIn (w ++ [r]) s.txId ||
              !endedIn (w ++ [r]) s.txId)) =
          w.filter (fun s => s.type == .Update && (s.key == k) &&
            (committedIn w s.txId || !endedIn w s.txId)) :=
        List.filter_congr (fun s _ => by simp only [hσ s.txId])
      have hRHS : contentLookup (effFold init (w ++ [r])) k =
          contentLookup (effFold init w) k := by
        have h1 := effFold_lookup_last init (w ++ [r]) k
        have h2 := effFold_lookup_last init w k
        rw [List.filter_append, hfr, List.append_nil, hfil] at h1
        exact h1.trans h2.symm
      rw [hev', hRHS]
      exact ih' k
    | Update =>
      have hev' : evolveContent init (w ++ [r]) =
          contentApplyImage (evolveContent init w) r.key r.after := by
        have h : (evolveStep (evolveWal init w) r).1 =
            contentApplyImage (evolveWal init w).1 r.key r.after := by
          simp only [evolveStep, hrt]
        rw [hev, h]
        rfl
      have hσ : ∀ tx, (committedIn (w ++ [r]) tx ||
          !endedIn (w ++ [r]) tx) =
            (committedIn w tx || !endedIn w tx) :=
        fun tx => status_eq_of_update_snoc hrt tx
      have hfil : w.filter (fun s => s.type == .Update &&
            (s.key == k) && (committedIn (w ++ [r]) s.txId ||
              !endedIn (w ++ [r]) s.txId)) =
          w.filter (fun s => s.type == .Update && (s.key == k) &&
            (committedIn w s.txId || !endedIn w s.txId)) :=
        List.filter_congr (fun s _ => by simp only [hσ s.txId])
      by_cases hk : (r.key == k) = true
      · have hkey : r.key = k := beq_iff_eq.mp hk
        have hσA : (committedIn (w ++ [r]) r.txId ||
            !endedIn (w ++ [r]) r.txId) = true := by
          rw [hσ r.txId, hnotend]
          simp
        have hfr : [r].filter (fun s => s.type == .Update &&
            (s.key == k) && (committedIn (w ++ [r]) s.txId ||
              !endedIn (w ++ [r]) s.txId)) = [r] := by
          simp [hrt, hk, hσA]
        have hRHS : contentLookup (effFold init (w ++ [r])) k =
            r.after := by
          have h1 := effFold_lookup_last init (w ++ [r]) k
          rw [List.filter_append, hfr,
            getLast?_append_singleton] at h1
          exact h1
        rw [hev', hRHS]
        have hself : contentLookup
            (contentApplyImage (evolveContent init w) r.key
              r.after) k = r.after := by
          rw [← hkey]
          exact lookup_applyImage_self _ _ _
        exact hself
      · have hkf : (r.key == k) = false :=
          bool_eq_false_of_not_eq_true hk
        have hkeyne : r.key ≠ k := by
          intro hcon
          rw [beq_iff_eq.mpr hcon] at hkf
          simp at hkf
        have hfr : [r].filter (fun s => s.type == .Update &&
            (s.key == k) && (committedIn (w ++ [r]) s.txId ||
              !endedIn (w ++ [r]) s.txId)) = [] := by
          simp [hkf]
        have hRHS : contentLookup (effFold init (w ++ [r])) k =
            contentLookup (effFold init w) k := by
          have h1 := effFold_lookup_last init (w ++ [r]) k
          have h2 := effFold_lookup_last init w k
          rw [List.filter_append, hfr, List.append_nil, hfil] at h1
          exact h1.trans h2.symm
        rw [hev', hRHS,
          lookup_applyImage_of_ne _ _ _ _ (Ne.symm hkeyne)]
        exact ih' k
    | Abort =>
      -- Status facts for the aborted transaction A = r.txId.
      have hended' : endedIn (w ++ [r]) r.txId = true := by
        rw [endedIn_append]
        simp [hrt]
      have hcommit' : committedIn (w ++ [r]) r.txId = false := by
        by_cases h : committedIn (w ++ [r]) r.txId = true
        · exfalso
          have h' : (w ++ [r]).any (fun s => s.type == .Commit &&
              s.txId == r.txId) = true := h
          obtain ⟨c, hc, hcc⟩ := List.any_eq_true.mp h'
          rw [Bool.and_eq_true] at hcc
          have hcty : c.type = .Commit := beq_iff_eq.mp hcc.1
          have hctx : c.txId = r.txId := beq_iff_eq.mp hcc.2
          cases List.mem_append.mp hc with
          | inl hcw =>
            have hce : endedIn w r.txId = true :=
              endedIn_of_mem hcw (Or.inl hcty) r.txId hctx
            rw [hnotend] at hce
            simp at hce
          | inr hcr =>
            have hcr' : c = r := List.mem_singleton.mp hcr
            rw [hcr'] at hcty
            rw [hrt] at hcty
            exact absurd hcty (by decide)
        · exact bool_eq_false_of_not_eq_true h
      have hσ'Afalse : (committedIn (w ++ [r]) r.txId ||
          !endedIn (w ++ [r]) r.txId) = false := by
        rw [hcommit', hended']
        rfl
      have hσ'ne : ∀ tx, tx ≠ r.txId →
          (committedIn (w ++ [r]) tx || !endedIn (w ++ [r]) tx) =
            (committedIn w tx || !endedIn w tx) := by
        intro tx hne
        rw [committedIn_append, endedIn_append]
        simp [beq_false_of_ne (Ne.symm hne)]
      -- The evolve side, via the write-set characterization.
      have hev' : evolveContent init (w ++ [r]) =
          ((evolveWal init w).2 r.txId).reverse.foldl
            (fun c e => contentApplyImage c e.1 e.2)
            (evolveContent init w) := by
        have h : (evolveStep (evolveWal init w) r).1 =
            ((evolveWal init w).2 r.txId).reverse.foldl
              (fun c e => contentApplyImage c e.1 e.2)
              (evolveWal init w).1 := by
          simp only [evolveStep, hrt]
        rw [hev, h]
        rfl
      have hwrites : (evolveWal init w).2 r.txId =
          (w.filter (fun s => s.type == .Update &&
            s.txId == r.txId)).map (fun s => (s.key, s.before)) := by
        have h := evolveWrites_eq init w hTxw r.txId
        rw [if_neg (by rw [hnotend]; simp)] at h
        exact h
      have hLHS : contentLookup (evolveContent init (w ++ [r])) k =
          match w.find? (fun s => s.type == .Update &&
              s.txId == r.txId && (s.key == k)) with
          | some u => u.before
          | none => contentLookup (evolveContent init w) k := by
        rw [hev', hwrites]
        exact lookup_undoWrites w r.txId (evolveContent init w) k
      -- The eff side, via the last-image characterization.
      have hfr : [r].filter (fun s => s.type == .Update &&
          (s.key == k) && (committedIn (w ++ [r]) s.txId ||
            !endedIn (w ++ [r]) s.txId)) = [] := by
        simp [hrt]
      have hRHS : contentLookup (effFold init (w ++ [r])) k =
          match (w.filter (fun s => s.type == .Update &&
              (s.key == k) && (committedIn (w ++ [r]) s.txId ||
                !endedIn (w ++ [r]) s.txId))).getLast? with
          | some s => s.after
          | none => contentLookup init k := by
        have h1 := effFold_lookup_last init (w ++ [r]) k
        rw [List.filter_append, hfr, List.append_nil] at h1
        exact h1
      by_cases hex : ∃ u ∈ w, (u.type == .Update &&
          u.txId == r.txId && (u.key == k)) = true
      · -- A wrote k in w: both sides equal the first such
        -- update's before-image.
        obtain ⟨u, hu, hup⟩ := hex
        have hfind : ∃ u₁, w.find? (fun s => s.type == .Update &&
            s.txId == r.txId && (s.key == k)) = some u₁ := by
          cases h : w.find? (fun s => s.type == .Update &&
              s.txId == r.txId && (s.key == k)) with
          | none =>
            have hall := find?_none_all_false w h u hu
            rw [hup] at hall
            simp at hall
          | some u₁ => exact ⟨u₁, rfl⟩
        obtain ⟨u₁, hfind⟩ := hfind
        obtain ⟨p₁, suf, hwdec, hu₁P, hpre⟩ := find?_decomp w u₁ hfind
        rw [Bool.and_eq_true, Bool.and_eq_true] at hu₁P
        obtain ⟨⟨hu₁ty_b, hu₁tx_b⟩, hu₁key_b⟩ := hu₁P
        have hu₁ty : u₁.type = .Update := beq_iff_eq.mp hu₁ty_b
        have hu₁tx : u₁.txId = r.txId := beq_iff_eq.mp hu₁tx_b
        have hu₁key : u₁.key = k := beq_iff_eq.mp hu₁key_b
        have hLHS' : contentLookup (evolveContent init (w ++ [r])) k =
            u₁.before := by
          rw [hLHS, hfind]
        have hHonest : u₁.before =
            contentLookup (effFold init p₁) k := by
          have hh := hHon p₁ u₁ (suf ++ [r])
            (by rw [hwdec]; simp [List.append_assoc]) hu₁ty
          rw [hu₁key] at hh
          exact hh
        -- The σ'-effective k-updates of w are exactly the
        -- σ_{p₁}-effective k-updates of p₁.
        have hfsuf : suf.filter (fun s => s.type == .Update &&
            (s.key == k) && (committedIn (w ++ [r]) s.txId ||
              !endedIn (w ++ [r]) s.txId)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro s hs hPs
          rw [Bool.and_eq_true, Bool.and_eq_true] at hPs
          obtain ⟨⟨hsty_b, hskey_b⟩, hσ_b⟩ := hPs
          have hsty : s.type = .Update := beq_iff_eq.mp hsty_b
          have hskey : s.key = k := beq_iff_eq.mp hskey_b
          have hsne : s.txId ≠ r.txId := by
            intro hcon
            rw [hcon, hσ'Afalse] at hσ_b
            simp at hσ_b
          obtain ⟨mid, post, hsuf⟩ := List.append_of_mem hs
          have hw2 : w = p₁ ++ u₁ :: mid ++ s :: post := by
            rw [hwdec, hsuf]
            simp [List.append_assoc]
          obtain ⟨e, hein, hendty, hetx⟩ := hKeyw p₁ u₁ mid s post
            hw2 hu₁ty hsty (hu₁key.trans hskey.symm)
            (by rw [hu₁tx]; exact Ne.symm hsne)
          have hew : e ∈ w := by
            rw [hwdec]
            apply List.mem_append.mpr
            right
            apply List.mem_cons_of_mem
            rw [hsuf]
            exact List.mem_append.mpr (Or.inl hein)
          have hce : endedIn w r.txId = true :=
            endedIn_of_mem hew hendty r.txId (hetx.trans hu₁tx)
          rw [hnotend] at hce
          simp at hce
        have hfu : (u₁ :: suf).filter (fun s => s.type == .Update &&
            (s.key == k) && (committedIn (w ++ [r]) s.txId ||
              !endedIn (w ++ [r]) s.txId)) =
            suf.filter (fun s => s.type == .Update &&
              (s.key == k) && (committedIn (w ++ [r]) s.txId ||
                !endedIn (w ++ [r]) s.txId)) := by
          have hPu₁ : (u₁.type == .Update && (u₁.key == k) &&
              (committedIn (w ++ [r]) u₁.txId ||
                !endedIn (w ++ [r]) u₁.txId)) = false := by
            rw [hu₁tx]
            simp [beq_iff_eq.mpr hu₁ty, beq_iff_eq.mpr hu₁key,
              hσ'Afalse]
          simp [List.filter_cons, hPu₁]
        have hfp₁ : p₁.filter (fun s => s.type == .Update &&
              (s.key == k) && (committedIn (w ++ [r]) s.txId ||
                !endedIn (w ++ [r]) s.txId)) =
            p₁.filter (fun s => s.type == .Update &&
              (s.key == k) && (committedIn p₁ s.txId ||
                !endedIn p₁ s.txId)) := by
          apply List.filter_congr
          intro s hs
          by_cases h1 : (s.type == .Update) = true
          · by_cases h2 : (s.key == k) = true
            · have hty : s.type = .Update := beq_iff_eq.mp h1
              have hky : s.key = k := beq_iff_eq.mp h2
              have hBA : s.txId ≠ r.txId := by
                intro hcon
                have hP : (s.type == .Update && s.txId == r.txId &&
                    (s.key == k)) = true := by
                  simp [h1, h2, beq_iff_eq.mpr hcon]
                have hpre' := hpre s hs
                rw [hP] at hpre'
                simp at hpre'
              have hσ : (committedIn (w ++ [r]) s.txId ||
                  !endedIn (w ++ [r]) s.txId) =
                    (committedIn p₁ s.txId ||
                      !endedIn p₁ s.txId) := by
                by_cases hendedw : endedIn w s.txId = true
                · -- B ended in w: KeyBlocked (s, u₁) puts an
                  -- end record of B in p₁, before u₁.
                  obtain ⟨q, mid₀, hq⟩ := List.append_of_mem hs
                  have hw2 : w = q ++ s :: mid₀ ++ u₁ :: suf := by
                    rw [hwdec, hq]
                  obtain ⟨e, hein, hendty, hetx⟩ :=
                    hKeyw q s mid₀ u₁ suf hw2 hty hu₁ty
                      (hky.trans hu₁key.symm)
                      (by rw [hu₁tx]; exact hBA)
                  have hep₁ : e ∈ p₁ := by
                    rw [hq]
                    exact List.mem_append.mpr
                      (Or.inr (List.mem_cons_of_mem s hein))
                  have hendedp₁ : endedIn p₁ s.txId = true :=
                    endedIn_of_mem hep₁ hendty s.txId hetx
                  have hew : e ∈ w := by
                    rw [hwdec]
                    exact List.mem_append.mpr (Or.inl hep₁)
                  have heapp : e ∈ w ++ [r] :=
                    List.mem_append.mpr (Or.inl hew)
                  have hendedapp : endedIn (w ++ [r]) s.txId =
                      true :=
                    endedIn_of_mem heapp hendty s.txId hetx
                  have hL : w ++ [r] =
                      p₁ ++ (u₁ :: suf ++ [r]) := by
                    rw [hwdec]
                    simp [List.append_assoc]
                  have hcomm : committedIn (w ++ [r]) s.txId =
                      committedIn p₁ s.txId :=
                    committed_eq_of_ended_prefix hTx hL
                      hep₁ hendty hetx
                  rw [hcomm, hendedapp, hendedp₁]
                · have hendedwf : endedIn w s.txId = false :=
                    bool_eq_false_of_not_eq_true hendedw
                  have hendedp₁ : endedIn p₁ s.txId = false := by
                    by_cases h : endedIn p₁ s.txId = true
                    · exfalso
                      have h' : p₁.any (fun t =>
                          (t.type == .Commit ||
                            t.type == .Abort) &&
                            t.txId == s.txId) = true := h
                      obtain ⟨e, he, hec⟩ := List.any_eq_true.mp h'
                      rw [Bool.and_eq_true, Bool.or_eq_true] at hec
                      obtain ⟨hec1, hec2⟩ := hec
                      have hety : e.type = .Commit ∨
                          e.type = .Abort := by
                        cases hec1 with
                        | inl h1 => exact Or.inl (beq_iff_eq.mp h1)
                        | inr h1 => exact Or.inr (beq_iff_eq.mp h1)
                      have hetx : e.txId = s.txId :=
                        beq_iff_eq.mp hec2
                      have hew : e ∈ w := by
                        rw [hwdec]
                        exact List.mem_append.mpr (Or.inl he)
                      have hce : endedIn w s.txId = true :=
                        endedIn_of_mem hew hety s.txId hetx
                      rw [hendedwf] at hce
                      simp at hce
                    · exact bool_eq_false_of_not_eq_true h
                  have hendedapp : endedIn (w ++ [r]) s.txId =
                      false := by
                    rw [endedIn_append, hendedwf]
                    simp [beq_false_of_ne (Ne.symm hBA)]
                  have hcommp₁ : committedIn p₁ s.txId = false := by
                    by_cases h : committedIn p₁ s.txId = true
                    · have hce := endedIn_of_committedIn h
                      rw [hendedp₁] at hce
                      simp at hce
                    · exact bool_eq_false_of_not_eq_true h
                  have hcommapp : committedIn (w ++ [r]) s.txId =
                      false := by
                    by_cases h : committedIn (w ++ [r]) s.txId = true
                    · have hce := endedIn_of_committedIn h
                      rw [hendedapp] at hce
                      simp at hce
                    · exact bool_eq_false_of_not_eq_true h
                  rw [hcommapp, hendedapp, hcommp₁, hendedp₁]
              simp only [h1, h2, Bool.true_and, hσ]
            · have h2f : (s.key == k) = false :=
                bool_eq_false_of_not_eq_true h2
              simp [h2f]
          · have h1f : (s.type == .Update) = false :=
              bool_eq_false_of_not_eq_true h1
            simp [h1f]
        have hfil : w.filter (fun s => s.type == .Update &&
              (s.key == k) && (committedIn (w ++ [r]) s.txId ||
                !endedIn (w ++ [r]) s.txId)) =
            p₁.filter (fun s => s.type == .Update &&
              (s.key == k) && (committedIn p₁ s.txId ||
                !endedIn p₁ s.txId)) := by
          have hwf : w.filter (fun s => s.type == .Update &&
                (s.key == k) && (committedIn (w ++ [r]) s.txId ||
                  !endedIn (w ++ [r]) s.txId)) =
              (p₁ ++ u₁ :: suf).filter (fun s =>
                s.type == .Update && (s.key == k) &&
                  (committedIn (w ++ [r]) s.txId ||
                    !endedIn (w ++ [r]) s.txId)) :=
            congrArg _ hwdec
          rw [hwf, List.filter_append, hfu, hfsuf,
            List.append_nil]
          exact hfp₁
        have hRHS' : contentLookup (effFold init (w ++ [r])) k =
            u₁.before := by
          rw [hRHS, hfil]
          have h2 := effFold_lookup_last init p₁ k
          rw [← h2]
          exact hHonest.symm
        rw [hLHS', hRHS']
      · -- A did not write k in w: the undo does not touch k,
        -- and the σ'-effective k-updates are the σ-effective
        -- ones (they differ only on A).
        have hnone : ∀ s ∈ w, (s.type == .Update &&
            s.txId == r.txId && (s.key == k)) = false := by
          intro s hs
          by_cases h : (s.type == .Update && s.txId == r.txId &&
              (s.key == k)) = true
          · exact absurd ⟨s, hs, h⟩ hex
          · exact bool_eq_false_of_not_eq_true h
        have hfind : w.find? (fun s => s.type == .Update &&
            s.txId == r.txId && (s.key == k)) = none := by
          cases h : w.find? (fun s => s.type == .Update &&
              s.txId == r.txId && (s.key == k)) with
          | none => rfl
          | some u₁ =>
            obtain ⟨p₁, suf, hwdec, hu₁P, _hpre⟩ := find?_decomp w u₁ h
            have hu₁w : u₁ ∈ w := by
              rw [hwdec]
              exact List.mem_append.mpr
                (Or.inr List.mem_cons_self)
            have hcon := hnone u₁ hu₁w
            rw [hu₁P] at hcon
            simp at hcon
        have hLHS' : contentLookup (evolveContent init (w ++ [r])) k =
            contentLookup (evolveContent init w) k := by
          rw [hLHS, hfind]
        have hfil : w.filter (fun s => s.type == .Update &&
              (s.key == k) && (committedIn (w ++ [r]) s.txId ||
                !endedIn (w ++ [r]) s.txId)) =
            w.filter (fun s => s.type == .Update &&
              (s.key == k) && (committedIn w s.txId ||
                !endedIn w s.txId)) := by
          apply List.filter_congr
          intro s hs
          by_cases h1 : (s.type == .Update) = true
          · by_cases h2 : (s.key == k) = true
            · have hBA : s.txId ≠ r.txId := by
                intro hcon
                have hP : (s.type == .Update &&
                    s.txId == r.txId && (s.key == k)) = true := by
                  simp [h1, h2, beq_iff_eq.mpr hcon]
                have hcon2 := hnone s hs
                rw [hP] at hcon2
                simp at hcon2
              simp only [h1, h2, Bool.true_and, hσ'ne s.txId hBA]
            · have h2f : (s.key == k) = false :=
                bool_eq_false_of_not_eq_true h2
              simp [h2f]
          · have h1f : (s.type == .Update) = false :=
              bool_eq_false_of_not_eq_true h1
            simp [h1f]
        have hRHS' : contentLookup (effFold init (w ++ [r])) k =
            contentLookup (effFold init w) k := by
          rw [hRHS, hfil]
          exact (effFold_lookup_last init w k).symm
        rw [hLHS', hRHS']
        exact ih' k

end JomoDB.Proofs.WalEvolution

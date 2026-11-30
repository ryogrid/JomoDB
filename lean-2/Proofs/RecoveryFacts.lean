/-
Stage 2, items 3 and 4 — redo idempotence and per-key undo
correctness on the recovery segment (TODO-PROOF.md, Stage 2).

Everything here is proved over the definitions of
`Proofs/Model.lean` — `Content`, `contentLookup`,
`contentApplyImage`, `applyCommitted`, `committedStateFrom`,
and `recover` itself — because Stage 5's Theorem B is stated
over those definitions. The segment-level definitions below
(`segCommittedKeys`, `firstBefores`, `redoSeg`, `undoSeg`) are
not new algorithms: they are exactly the folds that
`Model.recover` computes inline, and `recover_eq_undoSeg_redoSeg`
below checks by `rfl` that `recover` is redo-then-undo in this
form. Those folds in turn mirror `JomoDB/Recovery.lean`:

  * `Recovery.redoPass` (from `analysis.lastCheckpointLsn`)
    applies a segment Update record's after-image iff
    `analysis.committed.contains record.txId`, collecting
    `committedKeys` (the keys of committed Updates in the
    segment) and `loserFirstBefore` (the FIRST before-image per
    key among loser Updates in the segment);
  * `Recovery.runRecovery` phase 3 then applies, for each
    `(key, before)` in `loserFirstBefore`, that before-image
    iff `key ∉ committedKeys`.

CODE/MODEL SCOPE CHECK (performed for item 4; no mismatch
found). Both the code and the model test COMMITTEDNESS over
the WHOLE valid prefix while collecting keys and first
before-images over the SEGMENT only: the code's
`analysis.committed` is computed by `analyzeWal` over the
whole prefix and consulted inside the segment scan of
`redoPass`; the model's `committedIn recs` is likewise over
the whole prefix `recs`, while `segCommittedKeys` /
`firstBefores` fold over `seg = recs.drop (replayStart recs)`
only. The code's loser test is membership in
`analysis.losers` (transactions with an Update and no Commit,
over the whole prefix); for an Update record that is
equivalent to "not committed", which is exactly the model's
collection condition `!committedIn recs r.txId`. One genuine
presentational difference, proved harmless below: the code
iterates its undo `HashMap` in arbitrary order, the model
folds in first-occurrence order — per-key non-interference
(item 4 (c), `lookup_applyImage_of_ne` and the undo fold
lemmas) is what makes the order unobservable.

BRIDGE LEVEL REACHED (for Stage 5). `Recovery.applyImage` is
an IO operation on the B-link tree (`Tree.put` / `Tree.erase`,
tolerating `NotFound` on erase). `Model.contentApplyImage` is
the model's pure abstraction of it (see Model.lean's
docstring on that definition), and every theorem here is at
that pure `Content` level. Tree-level idempotence — that
`Tree.put` twice, or `Tree.erase` of an absent key, has the
stated effect on the tree's finite-map content — is NOT
proved here; it belongs to the Stage 2 tree-invariant items
and the Stage 5 refinement. The one bridge-shaped fact proved
is `contentErase_of_absent`: erasing an absent key is the
identity on `Content`, the content-level content of
`applyImage`'s `NotFound` tolerance.

THE SEGMENT-CONSISTENCY HYPOTHESIS (item 4 (a)). The claim
"a loser-only key's first before-image is its segment-start
value" is FALSE for arbitrary record lists: a `LogRecord`'s
`before` field can carry anything (see the executable
counterexample `firstBefore_not_segStart_without_consistency`
below). It is true for segments the implementation actually
produces, because `Tx.put`/`Tx.delete_` read the
before-image from the current content immediately before
applying the after-image (the model's `Step.putOk` /
`Step.deleteOk` record `before := contentLookup s.content k`),
and content evolves by absolute after-images of ALL updates,
committed or not. That generation discipline is packaged as
the hypothesis `SegConsistent S seg` (segment `seg`'s Update
records carry the before-images read from the all-images
evolution starting at `S`). Discharging `SegConsistent` from
model executions is a Stage 5/6 obligation; nothing here
assumes it silently — every theorem that needs it names it.
-/
import Proofs.Model

namespace JomoDB.Proofs.RecoveryFacts

open JomoDB
open JomoDB.Proofs.Model

-- ------------------------------------------------------------------
-- Section 1: content lookup basics.
--
-- `Content` is a first-match entry list; these are the lookup
-- facts every later argument uses. The proofs go by induction
-- or by controlled `simp only` because full `simp` rewrites
-- the `BEq` predicates of `contentLookup` into a `decide` form
-- that the induction hypotheses no longer match.
-- ------------------------------------------------------------------

/-- Lookup in a content filtered to drop key `k` agrees with
lookup in the original content at every other key. -/
theorem lookup_filter_not (c : Content) (k k' : Key) (h : k' ≠ k) :
    contentLookup (c.filter (fun e => !(e.1 == k))) k' =
      contentLookup c k' := by
  induction c with
  | nil => rfl
  | cons e es ih =>
    cases hek : (e.1 == k) with
    | true =>
      have h1 : e.1 = k := beq_iff_eq.mp hek
      have h2 : (e.1 == k') = false := by
        rw [h1]; exact beq_false_of_ne (Ne.symm h)
      simp only [List.filter_cons, hek, Bool.not_true, ite_false,
        contentLookup, List.find?_cons, h2]
      exact ih
    | false =>
      simp only [List.filter_cons, hek, Bool.not_false, ite_true,
        contentLookup, List.find?_cons]
      cases h3 : (e.1 == k') with
      | true => rfl
      | false => exact ih

/-- Lookup after `contentSet`, at a different key. -/
theorem lookup_set_of_ne (c : Content) (k k' : Key) (v : Value)
    (h : k' ≠ k) :
    contentLookup (contentSet c k v) k' = contentLookup c k' := by
  have hk : (k == k') = false := beq_false_of_ne (Ne.symm h)
  simp only [contentSet, contentLookup, List.find?_cons, hk]
  exact lookup_filter_not c k k' h

/-- Lookup after `contentErase`, at a different key. -/
theorem lookup_erase_of_ne (c : Content) (k k' : Key) (h : k' ≠ k) :
    contentLookup (contentErase c k) k' = contentLookup c k' :=
  lookup_filter_not c k k' h

/-- Item 4 (c), single step: applying one key's image does not
change any other key's value. -/
theorem lookup_applyImage_of_ne (c : Content) (k k' : Key)
    (img : Option Value) (h : k' ≠ k) :
    contentLookup (contentApplyImage c k img) k' =
      contentLookup c k' := by
  cases img with
  | none => exact lookup_erase_of_ne c k k' h
  | some v => exact lookup_set_of_ne c k k' v h

/-- Applying a key's image determines that key's value:
`some v` sets it, `none` deletes it. -/
theorem lookup_applyImage_self (c : Content) (k : Key)
    (img : Option Value) :
    contentLookup (contentApplyImage c k img) k = img := by
  cases img with
  | none =>
    simp [contentApplyImage, contentLookup, contentErase,
      List.find?_filter]
  | some v => simp [contentApplyImage, contentLookup, contentSet]

/-- Erasing an absent key is the identity on `Content` — the
content-level form of `Recovery.applyImage` tolerating
`NotFound` on erase. -/
theorem contentErase_of_absent (c : Content) (k : Key)
    (h : contentLookup c k = none) : contentErase c k = c := by
  induction c with
  | nil => rfl
  | cons e es ih =>
    have h1 : (e.1 == k) = false := by
      cases hek : (e.1 == k) with
      | false => rfl
      | true =>
        have : contentLookup (e :: es) k = some e.2 := by
          simp only [contentLookup, List.find?_cons, hek]
          rfl
        rw [this] at h
        exact absurd h (by simp)
    have h2 : contentLookup es k = none := by
      have h3 : contentLookup (e :: es) k = contentLookup es k := by
        simp only [contentLookup, List.find?_cons, h1]
      rw [h3] at h
      exact h
    have ih' : es.filter (fun e => !(e.1 == k)) = es := ih h2
    simp only [contentErase, List.filter_cons, h1, Bool.not_false,
      ite_true]
    rw [ih']

-- ------------------------------------------------------------------
-- Section 2: item 3 — redo idempotence.
--
-- Recovery applies ABSOLUTE after-images, so re-applying one
-- record's image is a no-op the second time. The single-record
-- apply function is the model's own, quoted from Model.lean:
--
--   def contentApplyImage (c : Content) (k : Key)
--       (img : Option Value) : Content :=
--     match img with
--     | some v => contentSet c k v
--     | none => contentErase c k
--
--   def applyCommitted (recs : List LogRecord) (c : Content)
--       (r : LogRecord) : Content :=
--     if r.type == .Update && committedIn recs r.txId then
--       contentApplyImage c r.key r.after
--     else c
--
-- (`contentSet` conses the new entry and filters out the old
-- one; `contentErase` filters the key out.)
-- ------------------------------------------------------------------

/-- `contentSet` twice with the same value is `contentSet`
once, as `Content` equality. -/
theorem contentSet_idem (c : Content) (k : Key) (v : Value) :
    contentSet (contentSet c k v) k v = contentSet c k v := by
  simp [contentSet, List.filter_filter]

/-- `contentErase` twice is `contentErase` once, as `Content`
equality. -/
theorem contentErase_idem (c : Content) (k : Key) :
    contentErase (contentErase c k) k = contentErase c k := by
  simp [contentErase, List.filter_filter]

/-- Item 3, core fact: applying one record's after-image twice
in a row equals applying it once — for BOTH after-images
(`some v`: set; `none`: delete). `Content` equality, hence in
particular equality of every key's lookup. -/
theorem contentApplyImage_idem (c : Content) (k : Key)
    (img : Option Value) :
    contentApplyImage (contentApplyImage c k img) k img =
      contentApplyImage c k img := by
  cases img with
  | none => exact contentErase_idem c k
  | some v => exact contentSet_idem c k v

/-- `r` is a committed Update of key `k` within record list
`recs` — redo's firing condition for `k` (whole-prefix
committedness, as in both the code and the model). -/
def committedUpdateFor (recs : List LogRecord) (r : LogRecord)
    (k : Key) : Prop :=
  r.type = .Update ∧ committedIn recs r.txId = true ∧ r.key = k

/-- Item 3 at the redo step: one `applyCommitted` step for a
record, applied twice in a row, equals one step. -/
theorem applyCommitted_idem (recs : List LogRecord) (c : Content)
    (r : LogRecord) :
    applyCommitted recs (applyCommitted recs c r) r =
      applyCommitted recs c r := by
  unfold applyCommitted
  by_cases h : (r.type == .Update && committedIn recs r.txId) = true
  · simp only [h, ite_true]
    exact contentApplyImage_idem c r.key r.after
  · simp [applyCommitted, h]

/-- Lookup after one redo step that does not fire for `k`
(different key, non-Update, or uncommitted writer). -/
theorem lookup_applyCommitted_of_not (recs : List LogRecord)
    (c : Content) (r : LogRecord) (k : Key)
    (h : ¬ committedUpdateFor recs r k) :
    contentLookup (applyCommitted recs c r) k =
      contentLookup c k := by
  unfold applyCommitted
  by_cases hc : (r.type == .Update && committedIn recs r.txId) = true
  · simp only [hc, ite_true]
    rw [Bool.and_eq_true] at hc
    have hne : r.key ≠ k := by
      intro he
      exact h ⟨beq_iff_eq.mp hc.1, hc.2, he⟩
    exact lookup_applyImage_of_ne c r.key k r.after (Ne.symm hne)
  · simp [applyCommitted, hc]

/-- Lookup after one redo step that fires for `k`: the value
is the record's after-image, whatever was there before. -/
theorem lookup_applyCommitted_self (recs : List LogRecord)
    (c : Content) (r : LogRecord) (k : Key)
    (h : committedUpdateFor recs r k) :
    contentLookup (applyCommitted recs c r) k = r.after := by
  unfold applyCommitted
  have hc : (r.type == .Update && committedIn recs r.txId) = true := by
    rw [Bool.and_eq_true]
    exact ⟨beq_iff_eq.mpr h.1, h.2.1⟩
  simp only [hc, ite_true]
  rw [← h.2.2]
  exact lookup_applyImage_self c r.key r.after

/-- A redo fold in which no record fires for `k` leaves `k`'s
value unchanged. -/
theorem lookup_foldl_applyCommitted_of_none (recs : List LogRecord)
    (k : Key) :
    ∀ (l : List LogRecord) (c : Content),
      (∀ r ∈ l, ¬ committedUpdateFor recs r k) →
      contentLookup (l.foldl (applyCommitted recs) c) k =
        contentLookup c k := by
  intro l
  induction l with
  | nil => intro c _; rfl
  | cons r rs ih =>
    intro c h
    simp only [List.foldl_cons]
    rw [ih (applyCommitted recs c r)
      (fun r' hr' => h r' (List.mem_cons_of_mem r hr')),
      lookup_applyCommitted_of_not recs c r k
        (h r List.mem_cons_self)]

/-- Item 3, fold form: a duplicated record inside a redo fold
is redundant — folding `l₁ ++ r :: r :: l₂` equals folding
`l₁ ++ r :: l₂`, as `Content` equality. -/
theorem foldl_applyCommitted_dup (recs : List LogRecord)
    (l₁ l₂ : List LogRecord) (r : LogRecord) (c : Content) :
    ((l₁ ++ r :: r :: l₂).foldl (applyCommitted recs) c) =
      ((l₁ ++ r :: l₂).foldl (applyCommitted recs) c) := by
  rw [List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons]
  rw [applyCommitted_idem]

/-- Duplicating an Update record does not change
`committedIn` (an Update record never witnesses a commit). -/
theorem committedIn_append_update_dup (l₁ l₂ : List LogRecord)
    (r : LogRecord) (tx : TxId) (hr : r.type = .Update) :
    committedIn (l₁ ++ r :: r :: l₂) tx =
      committedIn (l₁ ++ r :: l₂) tx := by
  simp [committedIn, List.any_append, hr]

/-- Item 3 at the `committedStateFrom` level: duplicating an
Update record in the record list does not change the
committed state. -/
theorem committedStateFrom_append_dup_update (base : Content)
    (l₁ l₂ : List LogRecord) (r : LogRecord) (hr : r.type = .Update) :
    committedStateFrom base (l₁ ++ r :: r :: l₂) =
      committedStateFrom base (l₁ ++ r :: l₂) := by
  have hfun : applyCommitted (l₁ ++ r :: r :: l₂) =
      applyCommitted (l₁ ++ r :: l₂) := by
    funext c r₀
    unfold applyCommitted
    rw [committedIn_append_update_dup l₁ l₂ r r₀.txId hr]
  unfold committedStateFrom
  rw [hfun]
  exact foldl_applyCommitted_dup _ _ _ _ _

/-- Item 3, last-image form: in a redo fold, a committed
transaction's LAST image for a key determines the key's final
value, regardless of earlier duplicates or other earlier
images for the key. `pre` is arbitrary; no record in `suf`
fires for `k`. -/
theorem lookup_foldl_applyCommitted_last (recs : List LogRecord)
    (k : Key) (pre suf : List LogRecord) (r : LogRecord)
    (c : Content) (hr : committedUpdateFor recs r k)
    (hsuf : ∀ r' ∈ suf, ¬ committedUpdateFor recs r' k) :
    contentLookup ((pre ++ r :: suf).foldl (applyCommitted recs) c) k =
      r.after := by
  rw [List.foldl_append]
  simp only [List.foldl_cons]
  rw [lookup_foldl_applyCommitted_of_none recs k suf _ hsuf,
    lookup_applyCommitted_self recs _ r k hr]

-- ------------------------------------------------------------------
-- Section 3: the recovery segment, as the model defines it.
--
-- `Model.recover` (quoted from Model.lean) computes, for
-- `recs := decodeValidPrefix d.walBytes` and
-- `seg := recs.drop (replayStart recs)`:
--
--   redone           := seg.foldl (applyCommitted recs)
--                         d.dbContent
--   segCommittedKeys := seg.foldl
--     (fun ks r => if r.type == .Update && committedIn recs
--        r.txId then r.key :: ks else ks) []
--   loserFirstBefore := seg.foldl
--     (fun acc r => if r.type == .Update &&
--        !committedIn recs r.txId &&
--        !(acc.any (fun e => e.1 == r.key))
--      then acc ++ [(r.key, r.before)] else acc) []
--   result := loserFirstBefore.foldl
--     (fun c e => if segCommittedKeys.contains e.1 then c
--      else contentApplyImage c e.1 e.2) redone
--
-- The definitions below name those folds; nothing is changed.
-- ------------------------------------------------------------------

/-- The all-images step: apply an Update record's after-image
regardless of committedness. This is how the runtime evolves
content in place (every transaction's writes land in the
tree; abort undoes them), and it is the evolution
`SegConsistent` is stated against. -/
def applyAny (c : Content) (r : LogRecord) : Content :=
  if r.type == .Update then contentApplyImage c r.key r.after
  else c

/-- Segment consistency: every Update record in `seg` carries
the before-image that the all-images evolution from `S`
actually held for its key at that point — i.e. the records
are ones the implementation's Tx paths could have written
(`Step.putOk`/`Step.deleteOk` read `before` from the current
content). Recursive on the segment, following the evolution. -/
def SegConsistent (S : Content) : List LogRecord → Prop
  | [] => True
  | r :: rest =>
      (r.type = .Update → r.before = contentLookup S r.key) ∧
        SegConsistent (applyAny S r) rest

/-- One step of the model's committed-keys collection. -/
def committedKeyStep (recs : List LogRecord) (ks : List Key)
    (r : LogRecord) : List Key :=
  if r.type == .Update && committedIn recs r.txId then
    r.key :: ks
  else ks

/-- `committedKeyStep` folded from an arbitrary starting list. -/
def committedKeysFrom (recs : List LogRecord) (ks : List Key)
    (seg : List LogRecord) : List Key :=
  seg.foldl (committedKeyStep recs) ks

/-- The keys a committed transaction wrote within the segment
(the model's `segCommittedKeys`; the code's
`RedoFacts.committedKeys`, as a list). -/
def segCommittedKeys (recs seg : List LogRecord) : List Key :=
  committedKeysFrom recs [] seg

/-- One step of the model's first-before-image collection:
append `(r.key, r.before)` iff `r` is a loser Update (writer
not committed in the WHOLE prefix) whose key is not yet
collected — first occurrence wins. -/
def firstBeforeStep (recs : List LogRecord)
    (acc : List (Key × Option Value)) (r : LogRecord) :
    List (Key × Option Value) :=
  if r.type == .Update && !committedIn recs r.txId &&
      !(acc.any (fun e => e.1 == r.key)) then
    acc ++ [(r.key, r.before)]
  else acc

/-- The model's `loserFirstBefore`: for each key a loser wrote
in the segment, the before-image of its FIRST update in the
segment, in first-occurrence order. -/
def firstBefores (recs seg : List LogRecord) :
    List (Key × Option Value) :=
  seg.foldl (firstBeforeStep recs) []

/-- The model's redo phase over the segment. -/
def redoSeg (recs seg : List LogRecord) (c : Content) : Content :=
  seg.foldl (applyCommitted recs) c

/-- One step of the model's undo phase: skip keys with a
committed writer in the segment, restore the collected
before-image for the rest. -/
def undoStep (ks : List Key) (c : Content)
    (e : Key × Option Value) : Content :=
  if ks.contains e.1 then c else contentApplyImage c e.1 e.2

/-- The model's undo phase over the segment. -/
def undoSeg (recs seg : List LogRecord) (c : Content) : Content :=
  (firstBefores recs seg).foldl (undoStep (segCommittedKeys recs seg)) c

/-- `Model.recover` IS redo-then-undo in the form above, with
the segment taken from just past the last Checkpoint of the
decodable valid prefix (D18). Definitional — this is the
quotient-free check that Sections 4–6 are about the model's
own recovery function, not a reconstruction. -/
theorem recover_eq_undoSeg_redoSeg (d : DurableState) :
    recover d =
      undoSeg (decodeValidPrefix d.walBytes)
        ((decodeValidPrefix d.walBytes).drop
          (replayStart (decodeValidPrefix d.walBytes)))
        (redoSeg (decodeValidPrefix d.walBytes)
          ((decodeValidPrefix d.walBytes).drop
            (replayStart (decodeValidPrefix d.walBytes)))
          d.dbContent) :=
  rfl

/-- Lookup after an all-images step at a different key. -/
theorem lookup_applyAny_of_ne (c : Content) (r : LogRecord)
    (k : Key) (h : k ≠ r.key) :
    contentLookup (applyAny c r) k = contentLookup c k := by
  by_cases ht : r.type = .Update
  · have hb : (r.type == .Update) = true := beq_iff_eq.mpr ht
    simp only [applyAny, hb, ite_true]
    exact lookup_applyImage_of_ne c r.key k r.after h
  · have hb : (r.type == .Update) = false := beq_false_of_ne ht
    simp [applyAny, hb]

/-- The all-images step for a non-Update record is the
identity. -/
theorem applyAny_of_not_update (c : Content) (r : LogRecord)
    (h : r.type ≠ .Update) : applyAny c r = c := by
  have hb : (r.type == .Update) = false := beq_false_of_ne h
  simp [applyAny, hb]

-- ------------------------------------------------------------------
-- Section 4: the committed-keys collection, characterized.
-- ------------------------------------------------------------------

/-- Membership in the committed-keys fold: `k` is collected
iff it starts in the accumulator or some record in the
segment is a committed Update of `k`. -/
theorem mem_committedKeysFrom (recs : List LogRecord) (k : Key) :
    ∀ (seg : List LogRecord) (ks : List Key),
      k ∈ seg.foldl (committedKeyStep recs) ks ↔
        k ∈ ks ∨ ∃ r ∈ seg, committedUpdateFor recs r k := by
  intro seg
  induction seg with
  | nil =>
    intro ks
    simp only [List.foldl_nil]
    constructor
    · intro h
      exact Or.inl h
    · intro h
      cases h with
      | inl h => exact h
      | inr hex =>
        obtain ⟨r, hr, _hc⟩ := hex
        simp at hr
  | cons r rs ih =>
    intro ks
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hc : (r.type == .Update && committedIn recs r.txId) = true
    · have hstep : committedKeyStep recs ks r = r.key :: ks := by
        simp [committedKeyStep, hc]
      rw [hstep]
      rw [Bool.and_eq_true] at hc
      constructor
      · intro h
        cases h with
        | inl hmem =>
          cases List.mem_cons.mp hmem with
          | inl he =>
            exact Or.inr ⟨r, List.mem_cons_self, beq_iff_eq.mp hc.1,
              hc.2, he.symm⟩
          | inr hks => exact Or.inl hks
        | inr hex =>
          obtain ⟨r', hr', hcuf⟩ := hex
          exact Or.inr ⟨r', List.mem_cons_of_mem r hr', hcuf⟩
      · intro h
        cases h with
        | inl hks => exact Or.inl (List.mem_cons_of_mem r.key hks)
        | inr hex =>
          obtain ⟨r', hr', hcuf⟩ := hex
          cases List.mem_cons.mp hr' with
          | inl he =>
            subst he
            exact Or.inl (List.mem_cons.mpr (Or.inl hcuf.2.2.symm))
          | inr hmem => exact Or.inr ⟨r', hmem, hcuf⟩
    · have hstep : committedKeyStep recs ks r = ks := by
        simp [committedKeyStep, hc]
      rw [hstep]
      have hncuf : ¬ committedUpdateFor recs r k := by
        intro hcon
        exact hc (by
          rw [Bool.and_eq_true]
          exact ⟨beq_iff_eq.mpr hcon.1, hcon.2.1⟩)
      constructor
      · intro h
        cases h with
        | inl hks => exact Or.inl hks
        | inr hex =>
          obtain ⟨r', hr', hcuf⟩ := hex
          exact Or.inr ⟨r', List.mem_cons_of_mem r hr', hcuf⟩
      · intro h
        cases h with
        | inl hks => exact Or.inl hks
        | inr hex =>
          obtain ⟨r', hr', hcuf⟩ := hex
          cases List.mem_cons.mp hr' with
          | inl he =>
            subst he
            exact absurd hcuf hncuf
          | inr hmem => exact Or.inr ⟨r', hmem, hcuf⟩

/-- Membership in `segCommittedKeys`: exactly the keys with a
committed Update in the segment. -/
theorem mem_segCommittedKeys (recs seg : List LogRecord) (k : Key) :
    k ∈ segCommittedKeys recs seg ↔
      ∃ r ∈ seg, committedUpdateFor recs r k := by
  have h := mem_committedKeysFrom recs k seg []
  simp only [List.not_mem_nil, false_or] at h
  exact h

/-- The committed-keys step never drops an already-collected
key. -/
theorem mem_committedKeyStep_of_mem (recs : List LogRecord)
    (ks : List Key) (r : LogRecord) {k : Key} (h : k ∈ ks) :
    k ∈ committedKeyStep recs ks r := by
  by_cases hc : (r.type == .Update && committedIn recs r.txId) = true
  · have hstep : committedKeyStep recs ks r = r.key :: ks := by
      simp [committedKeyStep, hc]
    rw [hstep]
    exact List.mem_cons_of_mem r.key h
  · have hstep : committedKeyStep recs ks r = ks := by
      simp [committedKeyStep, hc]
    rw [hstep]
    exact h

-- ------------------------------------------------------------------
-- Section 5: the first-before-image collection, characterized.
-- ------------------------------------------------------------------

/-- The first-before step, firing case. -/
theorem firstBeforeStep_of_loser_new (recs : List LogRecord)
    (acc : List (Key × Option Value)) (r : LogRecord)
    (h : (r.type == .Update && !committedIn recs r.txId &&
      !(acc.any (fun e => e.1 == r.key))) = true) :
    firstBeforeStep recs acc r = acc ++ [(r.key, r.before)] := by
  simp [firstBeforeStep, h]

/-- The first-before step, non-firing case. -/
theorem firstBeforeStep_of_not (recs : List LogRecord)
    (acc : List (Key × Option Value)) (r : LogRecord)
    (h : ¬ (r.type == .Update && !committedIn recs r.txId &&
      !(acc.any (fun e => e.1 == r.key))) = true) :
    firstBeforeStep recs acc r = acc := by
  simp [firstBeforeStep, h]

/-- Forward characterization of the collection: every
collected entry either was already in the accumulator or is
the before-image of a loser Update in the segment with that
key. -/
theorem mem_firstBeforesFrom_forward (recs : List LogRecord) :
    ∀ (seg : List LogRecord) (acc : List (Key × Option Value))
      (k : Key) (b : Option Value),
      (k, b) ∈ seg.foldl (firstBeforeStep recs) acc →
      (k, b) ∈ acc ∨ ∃ r ∈ seg, r.type = .Update ∧
        committedIn recs r.txId = false ∧ r.key = k ∧
        r.before = b := by
  intro seg
  induction seg with
  | nil =>
    intro acc k b h
    exact Or.inl h
  | cons r rs ih =>
    intro acc k b h
    simp only [List.foldl_cons] at h
    by_cases hc : (r.type == .Update && !committedIn recs r.txId &&
        !(acc.any (fun e => e.1 == r.key))) = true
    · rw [firstBeforeStep_of_loser_new recs acc r hc] at h
      cases ih _ _ _ h with
      | inl hmem =>
        cases List.mem_append.mp hmem with
        | inl hacc => exact Or.inl hacc
        | inr hsingle =>
          rw [List.mem_singleton] at hsingle
          obtain ⟨hk, hb⟩ := Prod.ext_iff.mp hsingle
          have ht : r.type = .Update := by
            have hcc := hc
            rw [Bool.and_eq_true, Bool.and_eq_true] at hcc
            exact beq_iff_eq.mp hcc.1.1
          have hcomm : committedIn recs r.txId = false := by
            have hcc := hc
            rw [Bool.and_eq_true, Bool.and_eq_true] at hcc
            have h1 := hcc.1.2
            cases hcc2 : committedIn recs r.txId with
            | false => rfl
            | true =>
              rw [hcc2] at h1
              simp at h1
          exact Or.inr ⟨r, List.mem_cons_self, ht, hcomm, hk.symm,
            hb.symm⟩
      | inr hex =>
        obtain ⟨r', hr', ht', hcomm', hk', hb'⟩ := hex
        exact Or.inr ⟨r', List.mem_cons_of_mem r hr', ht', hcomm',
          hk', hb'⟩
    · rw [firstBeforeStep_of_not recs acc r hc] at h
      cases ih _ _ _ h with
      | inl hacc => exact Or.inl hacc
      | inr hex =>
        obtain ⟨r', hr', ht', hcomm', hk', hb'⟩ := hex
        exact Or.inr ⟨r', List.mem_cons_of_mem r hr', ht', hcomm',
          hk', hb'⟩

/-- The collected keys are distinct: the collection checks
`key ∉ acc` before appending, so the key list has no
duplicates. This is what makes the undo phase's per-key
restores independent of each other and of iteration order. -/
theorem nodup_firstBeforesFrom (recs : List LogRecord) :
    ∀ (seg : List LogRecord) (acc : List (Key × Option Value)),
      (acc.map Prod.fst).Nodup →
      ((seg.foldl (firstBeforeStep recs) acc).map Prod.fst).Nodup := by
  intro seg
  induction seg with
  | nil =>
    intro acc h
    exact h
  | cons r rs ih =>
    intro acc hnd
    simp only [List.foldl_cons]
    by_cases hc : (r.type == .Update && !committedIn recs r.txId &&
        !(acc.any (fun e => e.1 == r.key))) = true
    · rw [firstBeforeStep_of_loser_new recs acc r hc]
      apply ih
      rw [List.map_append]
      simp only [List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨hnd, ?_, ?_⟩
      · simp
      · intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        intro hab
        have hany : acc.any (fun e => e.1 == r.key) = false := by
          have hcc := hc
          rw [Bool.and_eq_true] at hcc
          have h2 := hcc.2
          cases hany : acc.any (fun e => e.1 == r.key) with
          | false => rfl
          | true =>
            rw [hany] at h2
            simp at h2
        have hmem : r.key ∈ acc.map Prod.fst := hab ▸ ha
        obtain ⟨e, heacc, he1⟩ := List.mem_map.mp hmem
        have hcontra : acc.any (fun e => e.1 == r.key) = true :=
          List.any_eq_true.mpr ⟨e, heacc, beq_iff_eq.mpr he1⟩
        rw [hany] at hcontra
        simp at hcontra
    · rw [firstBeforeStep_of_not recs acc r hc]
      exact ih acc hnd

/-- The collected keys of `firstBefores` are distinct. -/
theorem nodup_firstBefores (recs seg : List LogRecord) :
    ((firstBefores recs seg).map Prod.fst).Nodup :=
  nodup_firstBeforesFrom recs seg [] (by simp)

/-- The first-before step never drops a collected key. -/
theorem mem_firstBeforeStep_map_of_mem (recs : List LogRecord)
    (acc : List (Key × Option Value)) (r : LogRecord) {k : Key}
    (h : k ∈ acc.map Prod.fst) :
    k ∈ (firstBeforeStep recs acc r).map Prod.fst := by
  by_cases hc : (r.type == .Update && !committedIn recs r.txId &&
      !(acc.any (fun e => e.1 == r.key))) = true
  · rw [firstBeforeStep_of_loser_new recs acc r hc, List.map_append]
    exact List.mem_append.mpr (Or.inl h)
  · rw [firstBeforeStep_of_not recs acc r hc]
    exact h

/-- A loser Update's key is collected by its step: either it
was already collected, or this step appends it (the `any`
check failing means an earlier entry for the key exists). -/
theorem mem_firstBeforeStep_map_of_loser (recs : List LogRecord)
    (acc : List (Key × Option Value)) (r : LogRecord) {k : Key}
    (ht : r.type = .Update) (hcomm : committedIn recs r.txId = false)
    (hk : r.key = k) :
    k ∈ (firstBeforeStep recs acc r).map Prod.fst ∨
      k ∈ acc.map Prod.fst := by
  by_cases hany : acc.any (fun e => e.1 == r.key) = true
  · obtain ⟨e, heacc, he1⟩ := List.any_eq_true.mp hany
    exact Or.inr (List.mem_map.mpr
      ⟨e, heacc, by rw [beq_iff_eq.mp he1, hk]⟩)
  · have haf : acc.any (fun e => e.1 == r.key) = false := by
      cases h : acc.any (fun e => e.1 == r.key) with
      | false => rfl
      | true => exact absurd h hany
    have hc : (r.type == .Update && !committedIn recs r.txId &&
        !(acc.any (fun e => e.1 == r.key))) = true := by
      rw [Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨beq_iff_eq.mpr ht, ?_⟩, ?_⟩
      · simp [hcomm]
      · simp [haf]
    refine Or.inl ?_
    rw [firstBeforeStep_of_loser_new recs acc r hc, List.map_append]
    apply List.mem_append.mpr
    right
    simp only [List.map_cons, List.map_nil]
    exact List.mem_singleton.mpr hk.symm

/-- Backward characterization: every loser-Update key of the
segment is collected (starting from any accumulator). -/
theorem mem_firstBeforesFrom_keys (recs : List LogRecord) (k : Key) :
    ∀ (seg : List LogRecord) (acc : List (Key × Option Value)),
      k ∈ acc.map Prod.fst ∨
        (∃ r ∈ seg, r.type = .Update ∧
          committedIn recs r.txId = false ∧ r.key = k) →
      k ∈ (seg.foldl (firstBeforeStep recs) acc).map Prod.fst := by
  intro seg
  induction seg with
  | nil =>
    intro acc h
    cases h with
    | inl h => exact h
    | inr hex =>
      obtain ⟨r, hr, _ht, _hc, _hk⟩ := hex
      simp at hr
  | cons r rs ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    cases h with
    | inl hacc =>
      exact Or.inl (mem_firstBeforeStep_map_of_mem recs acc r hacc)
    | inr hex =>
      obtain ⟨r', hr', ht', hcomm', hk'⟩ := hex
      cases List.mem_cons.mp hr' with
      | inl he =>
        subst he
        cases mem_firstBeforeStep_map_of_loser recs acc r' ht' hcomm'
            hk' with
        | inl h1 => exact Or.inl h1
        | inr h2 =>
          exact Or.inl (mem_firstBeforeStep_map_of_mem recs acc r' h2)
      | inr hmem => exact Or.inr ⟨r', hmem, ht', hcomm', hk'⟩

/-- The keys of `firstBefores` are exactly the keys of loser
Updates in the segment. -/
theorem mem_firstBefores_keys (recs seg : List LogRecord) (k : Key) :
    k ∈ (firstBefores recs seg).map Prod.fst ↔
      ∃ r ∈ seg, r.type = .Update ∧
        committedIn recs r.txId = false ∧ r.key = k := by
  constructor
  · intro h
    obtain ⟨e, he, hfe⟩ := List.mem_map.mp h
    have he' : (e.1, e.2) ∈ firstBefores recs seg := he
    cases mem_firstBeforesFrom_forward recs seg [] e.1 e.2 he' with
    | inl hnil => simp at hnil
    | inr hex =>
      obtain ⟨r, hr, ht, hcomm, hk, _hb⟩ := hex
      exact ⟨r, hr, ht, hcomm, hk.trans hfe⟩
  · intro h
    exact mem_firstBeforesFrom_keys recs k seg [] (Or.inr h)

-- ------------------------------------------------------------------
-- Section 6: item 4 (a) — the first before-image of a
-- loser-only key is its segment-start value.
--
-- The induction runs over the segment with FOUR pieces of
-- scan state, all folded in lockstep in the real passes:
-- `cur` (the all-images evolution from the segment start
-- `S`), `T` (keys of all Updates seen so far), `C` (keys of
-- committed Updates seen so far, the growing committedKeys),
-- and `acc` (the growing first-before collection). The
-- invariants are: untouched keys still hold their `S` value
-- in `cur`; every collected entry is either already known to
-- equal the `S` value or its key is already committed; and
-- every touched key is committed or collected.
-- ------------------------------------------------------------------

/-- The scan invariant for the first-before collection. -/
theorem firstBefores_invariant (recs : List LogRecord) (S : Content) :
    ∀ (seg : List LogRecord) (cur : Content) (T C : List Key)
      (acc : List (Key × Option Value)),
      SegConsistent cur seg →
      (∀ k, k ∉ T → contentLookup cur k = contentLookup S k) →
      (∀ e ∈ acc, e.2 = contentLookup S e.1 ∨ e.1 ∈ C) →
      (∀ k, k ∈ T → k ∈ C ∨ k ∈ acc.map Prod.fst) →
      ∀ e ∈ seg.foldl (firstBeforeStep recs) acc,
        e.2 = contentLookup S e.1 ∨
          e.1 ∈ committedKeysFrom recs C seg := by
  intro seg
  induction seg with
  | nil =>
    intro cur T C acc _hcons _hcur hacc _hT e he
    exact hacc e he
  | cons r rs ih =>
    intro cur T C acc hcons hcur hacc hT
    obtain ⟨hbefore, htail⟩ := hcons
    have hacc' : ∀ e ∈ firstBeforeStep recs acc r,
        e.2 = contentLookup S e.1 ∨
          e.1 ∈ committedKeyStep recs C r := by
      intro e he
      by_cases hc : (r.type == .Update && !committedIn recs r.txId &&
          !(acc.any (fun e => e.1 == r.key))) = true
      · rw [firstBeforeStep_of_loser_new recs acc r hc] at he
        cases List.mem_append.mp he with
        | inl hmem =>
          cases hacc e hmem with
          | inl h1 => exact Or.inl h1
          | inr h2 =>
            exact Or.inr (mem_committedKeyStep_of_mem recs C r h2)
        | inr hsingle =>
          rw [List.mem_singleton] at hsingle
          obtain ⟨hk1, hb1⟩ := Prod.ext_iff.mp hsingle
          have ht : r.type = .Update := by
            have hcc := hc
            rw [Bool.and_eq_true, Bool.and_eq_true] at hcc
            exact beq_iff_eq.mp hcc.1.1
          have hbef : r.before = contentLookup cur r.key := hbefore ht
          by_cases hkC : r.key ∈ C
          · refine Or.inr ?_
            rw [hk1]
            exact mem_committedKeyStep_of_mem recs C r hkC
          · refine Or.inl ?_
            have hkT : r.key ∉ T := by
              intro hmem
              cases hT r.key hmem with
              | inl hC => exact hkC hC
              | inr hmap =>
                obtain ⟨e', he'acc, he'1⟩ := List.mem_map.mp hmap
                have hany : acc.any (fun e => e.1 == r.key) = true :=
                  List.any_eq_true.mpr ⟨e', he'acc, beq_iff_eq.mpr he'1⟩
                have hcc := hc
                rw [Bool.and_eq_true] at hcc
                have h2 := hcc.2
                rw [hany] at h2
                simp at h2
            calc e.2 = r.before := hb1
              _ = contentLookup cur r.key := hbef
              _ = contentLookup S r.key := hcur r.key hkT
              _ = contentLookup S e.1 := by rw [hk1]
      · rw [firstBeforeStep_of_not recs acc r hc] at he
        cases hacc e he with
        | inl h1 => exact Or.inl h1
        | inr h2 =>
          exact Or.inr (mem_committedKeyStep_of_mem recs C r h2)
    have hT'_not : ∀ k, k ∈ T →
        k ∈ committedKeyStep recs C r ∨
          k ∈ (firstBeforeStep recs acc r).map Prod.fst := by
      intro k hk
      cases hT k hk with
      | inl hC =>
        exact Or.inl (mem_committedKeyStep_of_mem recs C r hC)
      | inr hmap =>
        exact Or.inr (mem_firstBeforeStep_map_of_mem recs acc r hmap)
    by_cases hrU : r.type = .Update
    · have hT'_upd : ∀ k, k ∈ r.key :: T →
          k ∈ committedKeyStep recs C r ∨
            k ∈ (firstBeforeStep recs acc r).map Prod.fst := by
        intro k hk
        cases List.mem_cons.mp hk with
        | inl he =>
          subst he
          by_cases hcc : (r.type == .Update &&
              committedIn recs r.txId) = true
          · refine Or.inl ?_
            rw [show committedKeyStep recs C r = r.key :: C by
              simp [committedKeyStep, hcc]]
            exact List.mem_cons_self
          · have hcomm : committedIn recs r.txId = false := by
              cases hcm : committedIn recs r.txId with
              | false => rfl
              | true =>
                exfalso
                apply hcc
                rw [Bool.and_eq_true]
                exact ⟨beq_iff_eq.mpr hrU, hcm⟩
            refine Or.inr ?_
            cases mem_firstBeforeStep_map_of_loser recs acc r hrU
                hcomm rfl with
            | inl h1 => exact h1
            | inr h2 =>
              exact mem_firstBeforeStep_map_of_mem recs acc r h2
        | inr hmem => exact hT'_not k hmem
      refine ih (applyAny cur r) (r.key :: T) _ _ htail ?_ hacc'
        hT'_upd
      intro k hk
      have hk1 : k ≠ r.key :=
        fun he => hk (List.mem_cons.mpr (Or.inl he))
      have hk2 : k ∉ T :=
        fun hmem => hk (List.mem_cons.mpr (Or.inr hmem))
      have happ : applyAny cur r =
          contentApplyImage cur r.key r.after := by
        have hb : (r.type == .Update) = true := beq_iff_eq.mpr hrU
        simp only [applyAny, hb, ite_true]
      rw [happ, lookup_applyImage_of_ne cur r.key k r.after hk1]
      exact hcur k hk2
    · refine ih (applyAny cur r) T _ _ htail ?_ hacc' hT'_not
      intro k hk
      rw [applyAny_of_not_update cur r hrU]
      exact hcur k hk

/-- Every collected first before-image either IS the
segment-start value of its key, or the key has a committed
writer in the segment (and undo will skip it). -/
theorem firstBefore_eq_or_mem_committed (recs seg : List LogRecord)
    (S : Content) (hcons : SegConsistent S seg) :
    ∀ e ∈ firstBefores recs seg,
      e.2 = contentLookup S e.1 ∨
        e.1 ∈ segCommittedKeys recs seg :=
  firstBefores_invariant recs S seg S [] [] [] hcons
    (fun k _ => rfl) (fun e he => by simp at he)
    (fun k hk => by simp at hk)

/-- Item 4 (a): for a loser-only key (no committed writer in
the segment), the collected first before-image equals the
key's segment-start value — under `SegConsistent`, the
generation discipline the implementation's Tx paths follow. -/
theorem firstBefore_eq_segStart_of_not_committed
    (recs seg : List LogRecord) (S : Content)
    (hcons : SegConsistent S seg) {k : Key} {b : Option Value}
    (hmem : (k, b) ∈ firstBefores recs seg)
    (hk : k ∉ segCommittedKeys recs seg) :
    b = contentLookup S k := by
  cases firstBefore_eq_or_mem_committed recs seg S hcons (k, b)
      hmem with
  | inl h => exact h
  | inr h => exact absurd h hk

/-- A record whose `before` field is arbitrary junk: an Update
by an uncommitted transaction whose claimed before-image
(`some ⟨#[9]⟩`) is not the value its key holds at the segment
start (`none`, the key is absent from the empty content). -/
def arbitraryBeforeRec : LogRecord :=
  { type := .Update, txId := 7, key := ⟨#[1]⟩,
    before := some ⟨#[9]⟩, after := some ⟨#[2]⟩ }

/-- FALSIFICATION, per the protocol: the UNCONDITIONED form of
item 4 (a) — "every collected first before-image equals the
segment-start value", for arbitrary record lists — is FALSE.
The collection really does pick up the junk before-image, and
undo would restore junk. `SegConsistent` is therefore a
necessary hypothesis, not a convenience; the strongest true
form is `firstBefore_eq_segStart_of_not_committed` above. -/
theorem firstBefore_not_segStart_without_consistency :
    ¬ ∀ (recs seg : List LogRecord) (S : Content) (k : Key)
        (b : Option Value),
        (k, b) ∈ firstBefores recs seg → b = contentLookup S k := by
  intro h
  have heq : firstBefores [arbitraryBeforeRec] [arbitraryBeforeRec] =
      [(⟨#[1]⟩, some ⟨#[9]⟩)] := rfl
  have hmem : (⟨#[1]⟩, some ⟨#[9]⟩) ∈
      firstBefores [arbitraryBeforeRec] [arbitraryBeforeRec] := by
    rw [heq]
    exact List.mem_singleton_self _
  have h1 := h [arbitraryBeforeRec] [arbitraryBeforeRec] []
    ⟨#[1]⟩ (some ⟨#[9]⟩) hmem
  have h2 : contentLookup ([] : Content) ⟨#[1]⟩ = none := rfl
  rw [h2] at h1
  simp at h1

/-- The counterexample record is indeed inconsistent with the
empty segment start: its `before` is not the start value of
its key. -/
theorem arbitraryBeforeRec_not_consistent :
    ¬ SegConsistent [] [arbitraryBeforeRec] := by
  intro h
  have h1 := h.1 rfl
  have h2 : (some ⟨#[9]⟩ : Option ByteArray) = none := h1
  simp at h2

-- ------------------------------------------------------------------
-- Section 7: the undo phase, per key.
-- ------------------------------------------------------------------

/-- The undo step for a key in the skip set is the identity. -/
theorem undoStep_of_contains (ks : List Key) (c : Content)
    (e : Key × Option Value) (h : ks.contains e.1 = true) :
    undoStep ks c e = c := by
  simp only [undoStep, h, ite_true]

/-- The undo step for a key outside the skip set applies its
collected image. -/
theorem undoStep_of_not_contains (ks : List Key) (c : Content)
    (e : Key × Option Value) (h : ks.contains e.1 = false) :
    undoStep ks c e = contentApplyImage c e.1 e.2 := by
  have hn : ¬ (ks.contains e.1 = true) := by
    intro hh
    rw [h] at hh
    exact Bool.false_ne_true hh
  unfold undoStep
  rw [if_neg hn]

/-- Item 4 (c), fold form: an undo fold whose entries all
concern other keys does not change `k`'s value. -/
theorem lookup_foldl_undoStep_of_ne (ks : List Key) (k : Key) :
    ∀ (entries : List (Key × Option Value)) (c : Content),
      (∀ e ∈ entries, e.1 ≠ k) →
      contentLookup (entries.foldl (undoStep ks) c) k =
        contentLookup c k := by
  intro entries
  induction entries with
  | nil => intro c _; rfl
  | cons e es ih =>
    intro c h
    simp only [List.foldl_cons]
    rw [ih (undoStep ks c e)
      (fun e' he' => h e' (List.mem_cons_of_mem e he'))]
    by_cases hcont : ks.contains e.1 = true
    · rw [undoStep_of_contains ks c e hcont]
    · have hcf : ks.contains e.1 = false := by
        cases h' : ks.contains e.1 with
        | false => rfl
        | true => exact absurd h' hcont
      rw [undoStep_of_not_contains ks c e hcf]
      exact lookup_applyImage_of_ne c e.1 k e.2
        (Ne.symm (h e List.mem_cons_self))

/-- An undo fold in which every entry for `k` is skipped does
not change `k`'s value. -/
theorem lookup_foldl_undoStep_of_skip (ks : List Key) (k : Key) :
    ∀ (entries : List (Key × Option Value)) (c : Content),
      (∀ e ∈ entries, e.1 = k → ks.contains k = true) →
      contentLookup (entries.foldl (undoStep ks) c) k =
        contentLookup c k := by
  intro entries
  induction entries with
  | nil => intro c _; rfl
  | cons e es ih =>
    intro c h
    simp only [List.foldl_cons]
    rw [ih (undoStep ks c e)
      (fun e' he' heq => h e' (List.mem_cons_of_mem e he') heq)]
    by_cases hek : e.1 = k
    · have hcont : ks.contains e.1 = true := by
        rw [hek]
        exact h e List.mem_cons_self hek
      rw [undoStep_of_contains ks c e hcont]
    · by_cases hcont : ks.contains e.1 = true
      · rw [undoStep_of_contains ks c e hcont]
      · have hcf : ks.contains e.1 = false := by
          cases h' : ks.contains e.1 with
          | false => rfl
          | true => exact absurd h' hcont
        rw [undoStep_of_not_contains ks c e hcf]
        exact lookup_applyImage_of_ne c e.1 k e.2 (Ne.symm hek)

/-- Item 4 (b), first half: undo does not touch a key with a
committed writer in the segment. -/
theorem lookup_undoSeg_of_committedKey (recs seg : List LogRecord)
    (c : Content) {k : Key} (hk : k ∈ segCommittedKeys recs seg) :
    contentLookup (undoSeg recs seg c) k = contentLookup c k :=
  lookup_foldl_undoStep_of_skip (segCommittedKeys recs seg) k
    (firstBefores recs seg) c
    (fun _e _he _heq => List.contains_iff_mem.mpr hk)

/-- Undo restores the collected first before-image of a
loser-only key: entries before it are overwritten by it,
entries after it concern other keys (collected keys are
distinct, Section 5) and do not interfere. -/
theorem lookup_undoSeg_of_firstBefore (recs seg : List LogRecord)
    (c : Content) {k : Key} {b : Option Value}
    (hmem : (k, b) ∈ firstBefores recs seg)
    (hk : k ∉ segCommittedKeys recs seg) :
    contentLookup (undoSeg recs seg c) k = b := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  have hnd : ((firstBefores recs seg).map Prod.fst).Nodup :=
    nodup_firstBefores recs seg
  rw [hsplit] at hnd
  simp only [List.map_append, List.map_cons] at hnd
  have hkpost : k ∉ post.map Prod.fst :=
    (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have hpost : ∀ e ∈ post, e.1 ≠ k := by
    intro e he heq
    apply hkpost
    rw [← heq]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hcont : (segCommittedKeys recs seg).contains k = false := by
    cases h' : (segCommittedKeys recs seg).contains k with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp h') hk
  unfold undoSeg
  rw [hsplit, List.foldl_append]
  simp only [List.foldl_cons]
  rw [lookup_foldl_undoStep_of_ne _ k post _ hpost,
    undoStep_of_not_contains _ _ (k, b) hcont]
  exact lookup_applyImage_self _ k b

/-- Undo does not touch a key the segment's losers never
wrote. -/
theorem lookup_undoSeg_of_untouched (recs seg : List LogRecord)
    (c : Content) {k : Key}
    (hno : ∀ b, (k, b) ∉ firstBefores recs seg) :
    contentLookup (undoSeg recs seg c) k = contentLookup c k := by
  apply lookup_foldl_undoStep_of_ne
  intro e he heq
  apply hno e.2
  have heta : (e.1, e.2) = e := Prod.eta e
  rw [heq] at heta
  rw [heta]
  exact he

-- ------------------------------------------------------------------
-- Section 8: item 4, assembled — plus item 3's last-image
-- corollary at segment level.
-- ------------------------------------------------------------------

/-- Decomposition at the LAST record of a segment satisfying
`P`: the segment is a prefix, that record, and a suffix in
which `P` never holds again. -/
theorem exists_last_committedUpdateFor (recs : List LogRecord)
    (k : Key) :
    ∀ (seg : List LogRecord),
      (∃ r ∈ seg, committedUpdateFor recs r k) →
      ∃ pre r suf, seg = pre ++ r :: suf ∧
        committedUpdateFor recs r k ∧
        ∀ r' ∈ suf, ¬ committedUpdateFor recs r' k := by
  intro seg
  induction seg with
  | nil =>
    intro hex
    obtain ⟨r, hr, _hc⟩ := hex
    simp at hr
  | cons a rs ih =>
    intro hex
    classical
    by_cases htail : ∃ r ∈ rs, committedUpdateFor recs r k
    · obtain ⟨pre, r, suf, hseg, hc, hsuf⟩ := ih htail
      exact ⟨a :: pre, r, suf, by simp only [hseg, List.cons_append],
        hc, hsuf⟩
    · obtain ⟨r₀, hr₀, hc₀⟩ := hex
      cases List.mem_cons.mp hr₀ with
      | inl he =>
        subst he
        exact ⟨[], r₀, rs, rfl, hc₀,
          fun r' hr' hc' => htail ⟨r', hr', hc'⟩⟩
      | inr hmem => exact absurd ⟨r₀, hmem, hc₀⟩ htail

/-- Item 3's last-image corollary at segment level, after
redo: the final value of a committed key is the after-image
of its LAST committed Update in the segment. -/
theorem redoSeg_lookup_of_committed (recs seg : List LogRecord)
    (base : Content) {k : Key}
    (h : ∃ r ∈ seg, committedUpdateFor recs r k) :
    ∃ pre r suf, seg = pre ++ r :: suf ∧
      committedUpdateFor recs r k ∧
      (∀ r' ∈ suf, ¬ committedUpdateFor recs r' k) ∧
      contentLookup (redoSeg recs seg base) k = r.after := by
  obtain ⟨pre, r, suf, hseg, hc, hsuf⟩ :=
    exists_last_committedUpdateFor recs k seg h
  refine ⟨pre, r, suf, hseg, hc, hsuf, ?_⟩
  rw [hseg]
  exact lookup_foldl_applyCommitted_last recs k pre suf r base hc
    hsuf

/-- Item 4 (b), assembled: for a key with a committed writer
in the segment, undo after redo leaves the key at its
committed value — the after-image of the last committed
Update for the key in the segment. -/
theorem undoSeg_redoSeg_committed (recs seg : List LogRecord)
    (base : Content) {k : Key}
    (h : ∃ r ∈ seg, committedUpdateFor recs r k) :
    ∃ pre r suf, seg = pre ++ r :: suf ∧
      committedUpdateFor recs r k ∧
      (∀ r' ∈ suf, ¬ committedUpdateFor recs r' k) ∧
      contentLookup (undoSeg recs seg (redoSeg recs seg base)) k =
        r.after := by
  obtain ⟨pre, r, suf, hseg, hc, hsuf, hlookup⟩ :=
    redoSeg_lookup_of_committed recs seg base h
  refine ⟨pre, r, suf, hseg, hc, hsuf, ?_⟩
  have hk : k ∈ segCommittedKeys recs seg :=
    (mem_segCommittedKeys recs seg k).mpr
      ⟨r, by
        rw [hseg]
        exact List.mem_append.mpr (Or.inr List.mem_cons_self), hc⟩
  rw [lookup_undoSeg_of_committedKey recs seg (redoSeg recs seg base)
    hk]
  exact hlookup

/-- Item 4 (a), assembled: for a loser-only key, undo after
redo restores exactly the segment-start value. -/
theorem undoSeg_redoSeg_loserOnly (recs seg : List LogRecord)
    (base S : Content) (hcons : SegConsistent S seg)
    {k : Key} {b : Option Value}
    (hmem : (k, b) ∈ firstBefores recs seg)
    (hk : k ∉ segCommittedKeys recs seg) :
    contentLookup (undoSeg recs seg (redoSeg recs seg base)) k =
      contentLookup S k := by
  rw [lookup_undoSeg_of_firstBefore recs seg (redoSeg recs seg base)
    hmem hk]
  exact firstBefore_eq_segStart_of_not_committed recs seg S hcons
    hmem hk

/-- For a key no segment Update touched at all — neither
committed nor loser — undo after redo leaves the redo-start
(the durable) value in place. (Stage 5's `DurableStateOk`
identifies that value with the committed state for such
keys.) -/
theorem undoSeg_redoSeg_untouched (recs seg : List LogRecord)
    (base : Content) {k : Key}
    (hk : k ∉ segCommittedKeys recs seg)
    (hno : ∀ b, (k, b) ∉ firstBefores recs seg) :
    contentLookup (undoSeg recs seg (redoSeg recs seg base)) k =
      contentLookup base k := by
  rw [lookup_undoSeg_of_untouched recs seg (redoSeg recs seg base)
    hno]
  exact lookup_foldl_applyCommitted_of_none recs k seg base
    (fun r hr hcuf =>
      hk ((mem_segCommittedKeys recs seg k).mpr ⟨r, hr, hcuf⟩))

/-- HEADLINE, item 4: undo after redo over the recovery
segment yields, for every key, exactly the characterization
Stage 5 consumes —
  * committed key: the after-image of its last committed
    Update in the segment (the committed fold value);
  * loser-only key: its segment-start value (under
    `SegConsistent`);
  * untouched key: the redo-start (durable) value. -/
theorem undoSeg_redoSeg_cases (recs seg : List LogRecord)
    (base S : Content) (hcons : SegConsistent S seg) (k : Key) :
    (k ∈ segCommittedKeys recs seg →
      ∃ pre r suf, seg = pre ++ r :: suf ∧
        committedUpdateFor recs r k ∧
        (∀ r' ∈ suf, ¬ committedUpdateFor recs r' k) ∧
        contentLookup (undoSeg recs seg (redoSeg recs seg base)) k =
          r.after) ∧
    ((∃ b, (k, b) ∈ firstBefores recs seg) →
      k ∉ segCommittedKeys recs seg →
      contentLookup (undoSeg recs seg (redoSeg recs seg base)) k =
        contentLookup S k) ∧
    (k ∉ segCommittedKeys recs seg →
      (∀ b, (k, b) ∉ firstBefores recs seg) →
      contentLookup (undoSeg recs seg (redoSeg recs seg base)) k =
        contentLookup base k) := by
  refine ⟨fun hk => ?_, fun hb hk => ?_, fun hk hno => ?_⟩
  · exact undoSeg_redoSeg_committed recs seg base
      ((mem_segCommittedKeys recs seg k).mp hk)
  · obtain ⟨b, hb⟩ := hb
    exact undoSeg_redoSeg_loserOnly recs seg base S hcons hb hk
  · exact undoSeg_redoSeg_untouched recs seg base hk hno

/-- HEADLINE, item 4 at the level of `Model.recover` itself:
the same three cases for the recovered content of a durable
state, with the segment taken from just past the last
Checkpoint of the decodable valid prefix (D18) and `S` the
segment-start content the segment's records were generated
from. -/
theorem recover_lookup_cases (d : DurableState) (S : Content)
    (hcons : SegConsistent S
      ((decodeValidPrefix d.walBytes).drop
        (replayStart (decodeValidPrefix d.walBytes))))
    (k : Key) :
    (k ∈ segCommittedKeys (decodeValidPrefix d.walBytes)
        ((decodeValidPrefix d.walBytes).drop
          (replayStart (decodeValidPrefix d.walBytes))) →
      ∃ pre r suf,
        (decodeValidPrefix d.walBytes).drop
            (replayStart (decodeValidPrefix d.walBytes)) =
          pre ++ r :: suf ∧
        committedUpdateFor (decodeValidPrefix d.walBytes) r k ∧
        (∀ r' ∈ suf, ¬ committedUpdateFor
          (decodeValidPrefix d.walBytes) r' k) ∧
        contentLookup (recover d) k = r.after) ∧
    ((∃ b, (k, b) ∈ firstBefores (decodeValidPrefix d.walBytes)
        ((decodeValidPrefix d.walBytes).drop
          (replayStart (decodeValidPrefix d.walBytes)))) →
      k ∉ segCommittedKeys (decodeValidPrefix d.walBytes)
        ((decodeValidPrefix d.walBytes).drop
          (replayStart (decodeValidPrefix d.walBytes))) →
      contentLookup (recover d) k = contentLookup S k) ∧
    (k ∉ segCommittedKeys (decodeValidPrefix d.walBytes)
        ((decodeValidPrefix d.walBytes).drop
          (replayStart (decodeValidPrefix d.walBytes))) →
      (∀ b, (k, b) ∉ firstBefores (decodeValidPrefix d.walBytes)
        ((decodeValidPrefix d.walBytes).drop
          (replayStart (decodeValidPrefix d.walBytes)))) →
      contentLookup (recover d) k =
        contentLookup d.dbContent k) := by
  rw [recover_eq_undoSeg_redoSeg]
  exact undoSeg_redoSeg_cases _ _ d.dbContent S hcons k

end JomoDB.Proofs.RecoveryFacts

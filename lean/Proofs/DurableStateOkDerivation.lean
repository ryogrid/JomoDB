/-
Round 8 (Stage 6) — adoption obligation (a): deriving
`Model.DurableStateOk` for the implementation's REAL crash
states, from the implementation side (TODO-PROOF.md Stage 6
item 6; the Stage 2 item 2 WAL-rule watermark obligation is
the same transfer, see the disposition note at the end).

WHY THIS MODULE EXISTS. Round 7 proved that
`DurableStateOk` is NOT derivable from the model's own
executions: `Model.Step.flushDb` copies the volatile content
to the durable content with no WAL-durability side condition,
so `begin / put / flushDb` (no `flushWal`) reaches a durable
content no durable record explains
(`Proofs/TheoremBCounterexamples.lean`'s
`durableStateOk_not_derivable`). The missing discipline is
the implementation's WAL rule — a page is written back only
after the WAL has been flushed through the page's LSN — which
the model abstracts away. This module therefore builds an
abstract IMPLEMENTATION-LEVEL write-back system at per-key
granularity, proves `DurableStateOk` for every crash state it
can reach, and records below the code audit tying the
abstraction to the implementation, plus the residual gap
(what the abstraction assumes that is not machine-checked).

THE ABSTRACTION (`WbState` / `WbReach` below). A state has a
fixed initial content `init`, the volatile content, the WAL
as a list of records in append order, a flush watermark
`flushed` (the number of leading records whose bytes are
durable), and the durable content `dcontent` (the DB file's
logical content at a crash). The crash state's record list
for Theorem B is `wal.take flushed`. Steps:

* `write r` — an Update record with an honest before-image
  (`r.before` is the content's current value of `r.key`),
  `WellFormed r`, `Canonical r`; appends `r` and applies its
  after-image to the volatile content. Justification:
  `Tx.put` / `Tx.delete_` read the before-image under the
  exclusive key lock, append the Update record, and only then
  apply through the tree (Stage 4 audit; line evidence
  below). `WellFormed` is what `Tx.appendRecord`'s argument
  validation gives (the sibling WellFormed package of this
  round); `Canonical` is by construction of the record
  literals the code appends.
* `flushTo n` — the watermark advances (never retreats, never
  past the appended end): `LogManager.flushUpTo` raising
  `flushedLsn` (monotone, by `max`).
* `writeBackKey k` — the per-key shadow of per-page
  write-back: allowed only if EVERY Update record on `k` in
  the whole WAL lies within the flushed prefix (split-index
  `< flushed`); the effect copies the current volatile value
  of `k` into the durable content. The quantification over
  the whole WAL (not just the flushed prefix) is exactly
  what makes the checkpoint clause sound: an unflushed later
  write on `k` blocks the write-back, even though the value
  it would copy is already in the volatile content.
* `checkpoint` — under the shutdown conditions (quiescence:
  the volatile content is pointwise the committed state of
  the whole WAL; full write-back: the durable content is
  pointwise the volatile content), appends the Checkpoint
  record and flushes the whole WAL past it.

CODE AUDIT (line evidence verified against the tree at
master eebf1f21).

* The WAL rule in the buffer pool: `BufferPool.writeBackFrame`
  (JomoDB/BufferPool.lean:153) reads the frame's page copy,
  calls `pool.walFlushHook (TreePage.pageLsn copy)`
  (BufferPool.lean:168) BEFORE `pool.disk.writePage pageId
  (TreePage.sealChecksum copy)` (BufferPool.lean:171); on a
  hook error nothing is written. This is the control flow
  abstracted in `Proofs/LsnWal.lean` Sections 4–5
  (`WbStep`/`WbReach`, `wal_rule_flush_covers`,
  `WbReach.covered`): a page reaches the written phase only
  after a flush certifying coverage of its page LSN.
* The hook's installation: `DbInner.new` (JomoDB/Db.lean)
  builds the pool with `(fun lsn => log.flushUpTo lsn)`
  (Db.lean:74, with the WAL-rule comment at Db.lean:72–73),
  so the hook IS `LogManager.flushUpTo`.
* The watermark: `LogManager` state carries `flushedLsn`
  (JomoDB/LogManager.lean:40), advanced only by `max` in
  `flushInner` (LogManager.lean:271 and :297), and
  `flushUpTo` (LogManager.lean:301) returns success only
  once the goal is written and synced and `flushedLsn`
  covers it. The abstraction's `flushed` counts RECORDS
  rather than bytes; the two are related by the record
  sizes (`walByteLength`), and "record index < flushed"
  here is "record's byte end ≤ flushedLsn" there.
* Page LSN stamping: every page a mutating operation
  dirties goes through `Tree.stampDirty` (JomoDB/Tree.lean:
  349), which raises the page's LSN to the given stamp
  (never lowers it) and marks the frame dirty. The stamp a
  write passes is the END of its own WAL record:
  `Tx.put` appends the Update record (`Tx.appendRecord`,
  JomoDB/Tx.lean:250; the record literal at Tx.lean:247,
  with `before := lookup.value` read under the lock) and
  then applies with `tree.put key value
  (lsn + recordSize.toUInt64)` (Tx.lean:261); `Tx.delete_`
  is the same shape (record at Tx.lean:319, append at
  Tx.lean:322, `tree.erase key (lsn + recordSize.toUInt64)`
  at Tx.lean:331). Hence a page's `pageLsn` is the log end
  at the moment it was last dirtied, which is ≥ the end
  LSN of every record affecting any key on the page (a
  record affecting a key on the page dirtied the page, and
  stamps only grow). So when `writeBackFrame` flushes
  through `pageLsn` and then writes the page, EVERY key on
  the page satisfies this module's per-key write-back side
  condition (all its Update records lie within the flushed
  prefix) — the per-page step is a simultaneous
  `writeBackKey` for each of the page's keys, each copying
  the page's current (volatile) value of that key, which is
  exactly the per-key effect here. That is why the per-key
  abstraction is a sound shadow of the per-page mechanism.
* Checkpoint: `DbInner.shutdown` (JomoDB/Tx.lean:489) first
  aborts every still-active transaction (Tx.lean:518–525)
  and verifies none remains active (Tx.lean step 1c), then
  `inner.pool.flushAll` (Tx.lean:545) and
  `inner.disk.syncDb` (Tx.lean:549) — after which the DB
  file is durable and holds the full content — and only
  then, if both succeeded, appends the Checkpoint record
  (Tx.lean:567–569, `checkpointLsn := ← inner.log.nextLsn`)
  and flushes the WAL past it with `inner.log.flushUpTo
  (lsn + encoded.size.toUInt64)` (Tx.lean:575). That is the
  abstraction's `checkpoint` step: quiescence (no active
  transaction remains, so the content is the committed
  state of the WAL), full write-back (flushAll + syncDb),
  append, and flush-to-end in one step.

WHAT IS PROVED HERE. For every state `w` reachable in the
abstraction (`WbReach init w`), `DurableStateOk init
(w.wal.take w.flushed) w.dcontent` — both clauses, no extra
hypotheses (`durableStateOk_of_writeBack`). Clause 2 is the
invariant (B): the durable value of a key is the initial
value or the after-image of a flushed Update of that key
(the before-image disjunct of `DurableStateOk` is not
needed). Clause 1 is the invariant (R) plus the observation
that this abstraction's WAL contains no Commit records, so
its committed state is pointwise the initial content: a key
the post-checkpoint segment of the flushed prefix never
updates has its durable value fixed either at the last
checkpoint (quiescence + full write-back) or by a later
write-back copying the volatile value, which the invariant
(I) — "a key no Update of the post-checkpoint segment of
the whole WAL touches still has its initial value, in both
the volatile and the durable content" — pins to the initial
value. The corollary (`durableStateOk_of_writeBack_decoded`)
restates the result over `decodeValidPrefix (walBytesOf
(wal.take flushed))`, Theorem B's exact antecedent form,
via `Proofs/DecodePrefix.lean`'s
`decodeValidPrefix_walBytesOf_eq` under the per-record
`WellFormed`/`Canonical` side conditions.

RESIDUAL GAP (what is NOT machine-checked). (1) The
refinement tie itself: that real executions of the IO code
follow the abstract step relation — that every interleaving
of buffer-pool write-backs, log flushes, transaction writes
and shutdown projects to a `WbReach` trace with the same
crash states. The audit above is the line-by-line argument;
it is prose, not a theorem. (2) The page-LSN bound the
audit argues from the stamping code: that a page's
`pageLsn` is ≥ the end LSN of every record affecting any
key on the page, in particular across splits and page
reuse, where one write stamps several pages — each dirtied
page is stamped with the same record end through
`stampDirty`, but no machine-checked invariant yet ties a
page's key set to the records stamped into it. (3) The
abstraction's crash model: a crash exposes exactly
`wal.take flushed` and `dcontent`; torn page writes at the
byte level (a page write interrupted mid-sector) are
outside it, as they are outside `Model.DurableStateOk`
itself (recovery's D8(b) rebuild is Theorem B's answer to
a corrupt DB file). (4) I/O failure paths: a failed flush
or write-back in the code latches a sticky error and
poisons the Db (Stage 6 Round 6 audit); the abstraction
models only successful steps, which is sound for
`DurableStateOk` because a failed step changes no durable
state the abstraction tracks.
-/
import Proofs.Model
import Proofs.RecoveryFacts
import Proofs.WalEvolution
import Proofs.AnalysisScan
import Proofs.DecodePrefix

namespace JomoDB.Proofs.DurableStateOkDerivation

open JomoDB
open JomoDB.Proofs.Model
open JomoDB.Proofs.RecoveryFacts

/-- The post-checkpoint segment of a record list: what
recovery replays (D18). This is the exact expression
`DurableStateOk`'s first clause quantifies over. -/
def segOf (l : List LogRecord) : List LogRecord :=
  l.drop (replayStart l)

/-- "`r` is an Update record of key `k`" as a proposition. -/
def updOn (r : LogRecord) (k : Key) : Prop :=
  r.type = .Update ∧ r.key = k

/-- The Checkpoint record appended at shutdown over WAL
`wal`: the model's `checkpointRecord` shape, with
`checkpointLsn` the current log end. Canonical and
`WellFormed` by construction (see the corollary's use). -/
def ckptRecordOf (wal : List LogRecord) : LogRecord :=
  { type := .Checkpoint, txId := 0, prevLsn := 0,
    checkpointLsn := (walByteLength wal).toUInt64 }

/-- One abstract write-back-system state (see the module
header): volatile content, appended WAL, flush watermark
in records, durable content. The initial content is the
reachability relation's parameter, not part of the state. -/
structure WbState where
  content : Content
  wal : List LogRecord
  flushed : Nat
  dcontent : Content
  deriving Inhabited

/-- Reachability in the abstract write-back system, built
one step at a time from the initial state (volatile and
durable content both `init`, empty WAL, watermark 0). The
four step constructors are the module header's steps. -/
inductive WbReach (init : Content) : WbState → Prop where
  | refl : WbReach init ⟨init, [], 0, init⟩
  | write {s : WbState} (h : WbReach init s) {r : LogRecord}
      (hty : r.type = .Update)
      (hbefore : r.before = contentLookup s.content r.key)
      (hwf : WellFormed r) (hcan : Canonical r) :
      WbReach init
        { s with
          content := contentApplyImage s.content r.key r.after
          wal := s.wal ++ [r] }
  | flushTo {s : WbState} (h : WbReach init s) {n : Nat}
      (hge : s.flushed ≤ n) (hle : n ≤ s.wal.length) :
      WbReach init { s with flushed := n }
  | writeBackKey {s : WbState} (h : WbReach init s) {k : Key}
      (hcond : ∀ pre r suf, s.wal = pre ++ r :: suf →
        r.type = .Update → r.key = k → pre.length < s.flushed) :
      WbReach init
        { s with
          dcontent := contentApplyImage s.dcontent k
            (contentLookup s.content k) }
  | checkpoint {s : WbState} (h : WbReach init s)
      (hquiesc : ∀ k, contentLookup s.content k =
        contentLookup (committedStateFrom init s.wal) k)
      (hfull : ∀ k, contentLookup s.dcontent k =
        contentLookup s.content k) :
      WbReach init
        { s with
          wal := s.wal ++ [ckptRecordOf s.wal]
          flushed := s.wal.length + 1 }


-- ------------------------------------------------------------------
-- Section 1: `replayStart` helpers.
-- ------------------------------------------------------------------

/-- Appending records that are not Checkpoints does not move
the replay start. -/
theorem replayStart_append_no_ckpt (l t : List LogRecord)
    (h : ∀ r ∈ t, r.type ≠ .Checkpoint) :
    replayStart (l ++ t) = replayStart l := by
  induction t using JomoDB.Proofs.WalEvolution.snoc_induction
    generalizing l with
  | h0 => simp
  | hs t x ih =>
    have hax : l ++ (t ++ [x]) = (l ++ t) ++ [x] := by
      rw [List.append_assoc]
    rw [hax, JomoDB.Proofs.AnalysisScan.replayStart_snoc]
    have hx : ¬ ((x.type == .Checkpoint) = true) := by
      intro hc
      exact h x (by simp) (beq_iff_eq.mp hc)
    rw [ite_eq_right hx]
    exact ih l (fun r hr => h r (List.mem_append.mpr (Or.inl hr)))

/-- The replay start of a list whose last Checkpoint is the
displayed one, followed by a Checkpoint-free suffix. -/
theorem replayStart_eq_of_split (pre : List LogRecord)
    (ck : LogRecord) (t : List LogRecord)
    (hck : ck.type = .Checkpoint)
    (ht : ∀ r ∈ t, r.type ≠ .Checkpoint) :
    replayStart (pre ++ ck :: t) = pre.length + 1 := by
  have hsplit : pre ++ ck :: t = (pre ++ [ck]) ++ t := by
    simp [List.append_assoc]
  rw [hsplit, replayStart_append_no_ckpt _ _ ht,
    JomoDB.Proofs.AnalysisScan.replayStart_snoc]
  rw [ite_eq_left (beq_iff_eq.mpr hck)]

/-- The replay start never decreases under appending. -/
theorem replayStart_append_ge (l t : List LogRecord) :
    replayStart l ≤ replayStart (l ++ t) := by
  induction t using JomoDB.Proofs.WalEvolution.snoc_induction
    generalizing l with
  | h0 => simp
  | hs t x ih =>
    have hax : l ++ (t ++ [x]) = (l ++ t) ++ [x] := by
      rw [List.append_assoc]
    rw [hax, JomoDB.Proofs.AnalysisScan.replayStart_snoc]
    by_cases hx : (x.type == .Checkpoint) = true
    · rw [ite_eq_left hx]
      exact Nat.le_trans (ih l) (Nat.le_trans (JomoDB.Proofs.AnalysisScan.replayStart_le_length _) (Nat.le_succ _))
    · rw [ite_eq_right hx]
      exact ih l

/-- The replay start of a prefix is at most the replay start
of the whole list. -/
theorem replayStart_take_le (l : List LogRecord) (n : Nat) :
    replayStart (l.take n) ≤ replayStart l := by
  have h := replayStart_append_ge (l.take n) (l.drop n)
  rwa [List.take_append_drop] at h

-- ------------------------------------------------------------------
-- Section 2: take/drop split helpers.
-- ------------------------------------------------------------------

/-- Taking a prefix that reaches past a displayed element
keeps the split shape. -/
theorem take_split : ∀ (pre : List LogRecord) (r : LogRecord)
    (suf : List LogRecord) (n : Nat), pre.length < n →
    (pre ++ r :: suf).take n =
      pre ++ r :: suf.take (n - pre.length - 1) := by
  intro pre
  induction pre with
  | nil =>
    intro r suf n h
    cases n with
    | zero => simp at h
    | succ m => rfl
  | cons a pre ih =>
    intro r suf n h
    cases n with
    | zero => simp at h
    | succ m =>
      have hlt : pre.length < m := by
        simp only [List.length_cons] at h
        omega
      have h1 : ((a :: pre) ++ r :: suf).take (m + 1) =
          a :: (pre ++ r :: suf).take m := rfl
      have h2 : (a :: pre) ++ r :: suf.take (m + 1 - (pre.length + 1) - 1) =
          a :: (pre ++ r :: suf.take (m - pre.length - 1)) := by
        have harith : m + 1 - (pre.length + 1) - 1 =
            m - pre.length - 1 := by omega
        rw [harith]
        rfl
      rw [h1, ih r suf m hlt]
      exact h2.symm

/-- Dropping at or past a displayed split point lands in the
suffix. -/
theorem drop_append_ge : ∀ (pre : List LogRecord)
    (X : List LogRecord) (rs : Nat), pre.length ≤ rs →
    (pre ++ X).drop rs = X.drop (rs - pre.length) := by
  intro pre
  induction pre with
  | nil =>
    intro X rs _
    simp
  | cons a pre ih =>
    intro X rs h
    cases rs with
    | zero =>
      simp only [List.length_cons] at h
      omega
    | succ m =>
      have hle : pre.length ≤ m := by
        simp only [List.length_cons] at h
        omega
      have h1 : ((a :: pre) ++ X).drop (m + 1) =
          (pre ++ X).drop m := rfl
      have h2 : X.drop (m + 1 - (pre.length + 1)) =
          X.drop (m - pre.length) := by
        have harith : m + 1 - (pre.length + 1) =
            m - pre.length := by omega
        rw [harith]
      rw [h1, ih X m hle]
      exact h2.symm

/-- Taking a prefix that already covers the replay start
does not move the replay start. -/
theorem replayStart_take_eq (l : List LogRecord) (n : Nat)
    (h : replayStart l ≤ n) : replayStart (l.take n) = replayStart l := by
  apply Nat.le_antisymm (replayStart_take_le l n)
  cases JomoDB.Proofs.AnalysisScan.replayStart_spec l with
  | inl h0 =>
    rw [h0.1]
    exact Nat.zero_le _
  | inr hspec =>
    obtain ⟨pre, ck, suf, hl, hck, hrs, hsuf⟩ := hspec
    have hlt : pre.length < n := by
      rw [hrs] at h
      exact h
    have htake : l.take n =
        pre ++ ck :: suf.take (n - pre.length - 1) := by
      rw [hl]
      exact take_split pre ck suf n hlt
    rw [htake, replayStart_eq_of_split _ _ _ hck
      (fun r hr => hsuf r (List.mem_of_mem_take hr)), hrs]
    exact Nat.le_refl _


-- ------------------------------------------------------------------
-- Section 3: the last Update of a key, and the segment.
-- ------------------------------------------------------------------

/-- Split a WAL at the LAST Update of `k`: from the
filter/`getLast?` characterization, the last such record
splits the list, and the suffix contains no Update of `k`. -/
theorem last_update_split (wal : List LogRecord) (k : Key)
    (r : LogRecord)
    (h : (wal.filter (fun r => r.type == .Update &&
      (r.key == k))).getLast? = some r) :
    ∃ pre suf, wal = pre ++ r :: suf ∧ updOn r k ∧
      ∀ r' ∈ suf, ¬ updOn r' k := by
  induction wal using JomoDB.Proofs.WalEvolution.snoc_induction
    generalizing r with
  | h0 => simp at h
  | hs wal x ih =>
    rw [List.filter_append] at h
    by_cases hx : (x.type == .Update && (x.key == k)) = true
    · have hfx : [x].filter (fun r => r.type == .Update &&
          (r.key == k)) = [x] := by
        simp [hx]
      rw [hfx, JomoDB.Proofs.WalEvolution.getLast?_append_singleton] at h
      have hrx : r = x := (Option.some.inj h).symm
      rw [hrx]
      rw [Bool.and_eq_true] at hx
      exact ⟨wal, [], by simp,
        ⟨beq_iff_eq.mp hx.1, beq_iff_eq.mp hx.2⟩, by simp⟩
    · have hfx : [x].filter (fun r => r.type == .Update &&
          (r.key == k)) = [] := by
        have hxf : (x.type == .Update && (x.key == k)) = false :=
          JomoDB.Proofs.WalEvolution.bool_eq_false_of_not_eq_true hx
        simp [hxf]
      rw [hfx, List.append_nil] at h
      obtain ⟨pre, suf, hwal, hupd, hsuf⟩ := ih r h
      refine ⟨pre, suf ++ [x], ?_, hupd, ?_⟩
      · rw [hwal]
        simp [List.append_assoc]
      · intro r' hr'
        cases List.mem_append.mp hr' with
        | inl hr'' => exact hsuf r' hr''
        | inr hr'' =>
          rw [List.mem_singleton] at hr''
          intro hupd'
          rw [hr''] at hupd'
          have htrue : (x.type == .Update && (x.key == k)) = true := by
            rw [Bool.and_eq_true]
            exact ⟨beq_iff_eq.mpr hupd'.1, beq_iff_eq.mpr hupd'.2⟩
          exact hx htrue

/-- The last Update of `k` in the whole WAL either lies in
the post-checkpoint segment, or the segment contains no
Update of `k` at all. -/
theorem seg_last_update (wal : List LogRecord) (k : Key)
    (r : LogRecord)
    (h : (wal.filter (fun r => r.type == .Update &&
      (r.key == k))).getLast? = some r) :
    r ∈ segOf wal ∨ ∀ x ∈ segOf wal, ¬ updOn x k := by
  induction wal using JomoDB.Proofs.WalEvolution.snoc_induction
    generalizing r with
  | h0 => simp at h
  | hs wal x ih =>
    by_cases hck : x.type = .Checkpoint
    · -- Appending a Checkpoint empties the segment.
      have hrs : replayStart (wal ++ [x]) = wal.length + 1 := by
        rw [JomoDB.Proofs.AnalysisScan.replayStart_snoc,
          ite_eq_left (beq_iff_eq.mpr hck)]
      refine Or.inr ?_
      have hseg : segOf (wal ++ [x]) = [] := by
        unfold segOf
        rw [hrs]
        exact List.drop_of_length_le (by simp)
      rw [hseg]
      simp
    · have hrs : replayStart (wal ++ [x]) = replayStart wal := by
        rw [JomoDB.Proofs.AnalysisScan.replayStart_snoc,
          ite_eq_right (fun hc => hck (beq_iff_eq.mp hc))]
      have hseg : segOf (wal ++ [x]) = segOf wal ++ [x] := by
        unfold segOf
        rw [hrs]
        exact List.drop_append_of_le_length
          (JomoDB.Proofs.AnalysisScan.replayStart_le_length wal)
      rw [List.filter_append] at h
      by_cases hx : (x.type == .Update && (x.key == k)) = true
      · have hfx : [x].filter (fun r => r.type == .Update &&
            (r.key == k)) = [x] := by
          simp [hx]
        rw [hfx,
          JomoDB.Proofs.WalEvolution.getLast?_append_singleton] at h
        have hrx : r = x := (Option.some.inj h).symm
        rw [hrx]
        refine Or.inl ?_
        rw [hseg]
        exact List.mem_append.mpr (Or.inr (List.mem_singleton_self x))
      · have hfx : [x].filter (fun r => r.type == .Update &&
            (r.key == k)) = [] := by
          have hxf : (x.type == .Update && (x.key == k)) = false :=
            JomoDB.Proofs.WalEvolution.bool_eq_false_of_not_eq_true hx
          simp [hxf]
        rw [hfx, List.append_nil] at h
        cases ih r h with
        | inl hmem =>
          refine Or.inl ?_
          rw [hseg]
          exact List.mem_append.mpr (Or.inl hmem)
        | inr hnone =>
          refine Or.inr ?_
          rw [hseg]
          intro y hy
          cases List.mem_append.mp hy with
          | inl hy' => exact hnone y hy'
          | inr hy' =>
            rw [List.mem_singleton] at hy'
            intro hupd'
            rw [hy'] at hupd'
            have htrue : (x.type == .Update && (x.key == k)) = true := by
              rw [Bool.and_eq_true]
              exact ⟨beq_iff_eq.mpr hupd'.1, beq_iff_eq.mpr hupd'.2⟩
            exact hx htrue

/-- If a record list contains no Commit record, no
transaction is committed in it, and its committed state is
pointwise the base content. (The abstraction's WAL contains
only Update and Checkpoint records, so this applies to
every prefix of it.) -/
theorem committedIn_eq_false {recs : List LogRecord}
    (h : ∀ r ∈ recs, r.type ≠ .Commit) (tx : TxId) :
    committedIn recs tx = false := by
  unfold committedIn
  rw [List.any_eq_false]
  intro r hr hc
  rw [Bool.and_eq_true] at hc
  exact h r hr (beq_iff_eq.mp hc.1)

theorem committed_lookup_of_no_commit {init : Content}
    {recs : List LogRecord}
    (h : ∀ r ∈ recs, r.type ≠ .Commit) (k : Key) :
    contentLookup (committedStateFrom init recs) k =
      contentLookup init k := by
  rw [JomoDB.Proofs.WalEvolution.lookup_committedStateFrom_last]
  have hfil : recs.filter (fun r => r.type == .Update &&
      (r.key == k) && committedIn recs r.txId) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r _
    have hc : committedIn recs r.txId = false :=
      committedIn_eq_false h r.txId
    simp [hc]
  rw [hfil]
  rfl



-- ------------------------------------------------------------------
-- Section 4: the invariant package.
-- ------------------------------------------------------------------

/-- The invariant package maintained by every reachable
state (see the module header for the reading of each part):

* `A` — the volatile content is characterized by the WAL:
  each key holds the after-image of its last Update in the
  whole WAL, or its initial value.
* `B` — `DurableStateOk`'s clause 2 for the flushed prefix.
* `I` — a key no Update of the whole WAL's post-checkpoint
  segment touches still has its initial value, in both the
  volatile and the durable content.
* `R` — the durable value of a key is its initial value or
  the after-image of an Update of that key lying in the
  flushed prefix's post-checkpoint segment. Clause 1 of
  `DurableStateOk` follows from `R` directly.
* `E` — the WAL contains no Commit record (only `write`
  and `checkpoint` append, of Update and Checkpoint records
  respectively), so the committed state of any prefix is
  pointwise the initial content.
* `G` — the replay start of the whole WAL is covered by
  the flush watermark (a Checkpoint is flushed in the same
  step that appends it, and the watermark never retreats).
* `F` — the watermark is within the appended WAL. -/
structure WbInv (init : Content) (s : WbState) : Prop where
  A : ∀ k, contentLookup s.content k =
    match (s.wal.filter (fun r => r.type == .Update &&
      (r.key == k))).getLast? with
    | some r => r.after
    | none => contentLookup init k
  B : ∀ k, contentLookup s.dcontent k = contentLookup init k ∨
    ∃ r ∈ s.wal.take s.flushed, updOn r k ∧
      (contentLookup s.dcontent k = r.after ∨
        contentLookup s.dcontent k = r.before)
  I : ∀ k, (∀ r ∈ segOf s.wal, ¬ updOn r k) →
    contentLookup s.content k = contentLookup init k ∧
    contentLookup s.dcontent k = contentLookup init k
  R : ∀ k, contentLookup s.dcontent k = contentLookup init k ∨
    ∃ r ∈ segOf (s.wal.take s.flushed), updOn r k ∧
      contentLookup s.dcontent k = r.after
  E : ∀ r ∈ s.wal, r.type ≠ .Commit
  G : replayStart s.wal ≤ s.flushed
  F : s.flushed ≤ s.wal.length

/-- The Checkpoint record's type, unfolded. -/
theorem ckptRecordOf_type (wal : List LogRecord) :
    (ckptRecordOf wal).type = .Checkpoint := rfl

/-- Every reachable state satisfies the invariant package,
by induction on the reachability derivation. -/
theorem WbReach.inv {init : Content} {w : WbState}
    (h : WbReach init w) : WbInv init w := by
  induction h with
  | refl =>
    refine ⟨fun k => rfl, fun k => Or.inl rfl,
      fun k _ => ⟨rfl, rfl⟩, fun k => Or.inl rfl, ?_, ?_, ?_⟩
    · intro r hr
      simp at hr
    · exact Nat.le_refl 0
    · exact Nat.zero_le _
  | write h hty hbefore hwf hcan ih =>
    rename_i s r
    have hne : ∀ {t : LogRecordType}, t = LogRecordType.Update →
        t ≠ LogRecordType.Checkpoint := by
      intro t ht hcon
      rw [ht] at hcon
      exact LogRecordType.noConfusion hcon
    have hrs : replayStart (s.wal ++ [r]) = replayStart s.wal := by
      rw [JomoDB.Proofs.AnalysisScan.replayStart_snoc,
        ite_eq_right (fun hc => hne hty (beq_iff_eq.mp hc))]
    have htake : (s.wal ++ [r]).take s.flushed =
        s.wal.take s.flushed :=
      List.take_append_of_le_length ih.F
    have hseg : segOf (s.wal ++ [r]) = segOf s.wal ++ [r] := by
      unfold segOf
      rw [hrs]
      exact List.drop_append_of_le_length
        (JomoDB.Proofs.AnalysisScan.replayStart_le_length s.wal)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- A
      intro k
      have hfilter : (s.wal ++ [r]).filter
          (fun r => r.type == .Update && (r.key == k)) =
          s.wal.filter (fun r => r.type == .Update && (r.key == k)) ++
            [r].filter (fun r => r.type == .Update && (r.key == k)) :=
        List.filter_append _ _
      by_cases hk : r.key = k
      · subst hk
        have hp : (r.type == .Update && (r.key == r.key)) = true := by
          rw [Bool.and_eq_true]
          exact ⟨beq_iff_eq.mpr hty, beq_iff_eq.mpr rfl⟩
        have hfr : [r].filter (fun x => x.type == .Update &&
            (x.key == r.key)) = [r] := by simp [hty]
        rw [hfilter, hfr,
          JomoDB.Proofs.WalEvolution.getLast?_append_singleton]
        exact lookup_applyImage_self _ _ _
      · have hp : (r.type == .Update && (r.key == k)) = false := by
          cases he : (r.type == .Update && (r.key == k)) with
          | false => rfl
          | true =>
            rw [Bool.and_eq_true] at he
            exact absurd (beq_iff_eq.mp he.2) hk
        have hfr : [r].filter (fun r => r.type == .Update &&
            (r.key == k)) = [] := by simp [hp]
        rw [hfilter, hfr, List.append_nil,
          lookup_applyImage_of_ne _ _ _ _ (fun hh => hk hh.symm)]
        exact ih.A k
    · -- B
      intro k
      rw [htake]
      exact ih.B k
    · -- I
      intro k hkseg
      have hkseg' : ∀ x ∈ segOf s.wal, ¬ updOn x k :=
        fun x hx => hkseg x (by
          rw [hseg]
          exact List.mem_append.mpr (Or.inl hx))
      obtain ⟨hc, hd⟩ := ih.I k hkseg'
      refine ⟨?_, hd⟩
      by_cases hk : r.key = k
      · exact absurd ⟨hty, hk⟩ (hkseg r (by
          rw [hseg]
          exact List.mem_append.mpr
            (Or.inr (List.mem_singleton_self r))))
      · rw [lookup_applyImage_of_ne _ _ _ _ (fun hh => hk hh.symm)]
        exact hc
    · -- R
      intro k
      have hsegrec : segOf ((s.wal ++ [r]).take s.flushed) =
          segOf (s.wal.take s.flushed) := by
        rw [htake]
      rw [hsegrec]
      exact ih.R k
    · -- E
      intro x hx
      cases List.mem_append.mp hx with
      | inl hx' => exact ih.E x hx'
      | inr hx' =>
        rw [List.mem_singleton] at hx'
        rw [hx']
        rw [hty]
        exact fun hh => LogRecordType.noConfusion hh
    · -- G
      rw [hrs]
      exact ih.G
    · -- F
      simp only [List.length_append, List.length_singleton]
      exact Nat.le_trans ih.F (Nat.le_succ _)
  | flushTo h hge hle ih =>
    rename_i s n
    refine ⟨ih.A, ?_, ih.I, ?_, ih.E, Nat.le_trans ih.G hge, hle⟩
    · -- B
      intro k
      cases ih.B k with
      | inl hinit => exact Or.inl hinit
      | inr hex =>
        obtain ⟨r, hr, hupd, hval⟩ := hex
        refine Or.inr ⟨r, ?_, hupd, hval⟩
        have htk : s.wal.take s.flushed =
            (s.wal.take n).take s.flushed := by
          rw [List.take_take, Nat.min_eq_left hge]
        exact List.mem_of_mem_take (htk ▸ hr)
    · -- R
      intro k
      cases ih.R k with
      | inl hinit => exact Or.inl hinit
      | inr hex =>
        obtain ⟨r, hr, hupd, hval⟩ := hex
        refine Or.inr ⟨r, ?_, hupd, hval⟩
        have hrs1 : replayStart (s.wal.take s.flushed) =
            replayStart s.wal :=
          replayStart_take_eq _ _ ih.G
        have hrs2 : replayStart (s.wal.take n) =
            replayStart s.wal :=
          replayStart_take_eq _ _ (Nat.le_trans ih.G hge)
        have hr' : r ∈ (s.wal.take s.flushed).drop
            (replayStart s.wal) := hrs1 ▸ hr
        rw [List.drop_take] at hr'
        have htk : (s.wal.drop (replayStart s.wal)).take
            (s.flushed - replayStart s.wal) =
            ((s.wal.drop (replayStart s.wal)).take
              (n - replayStart s.wal)).take
                (s.flushed - replayStart s.wal) := by
          rw [List.take_take,
            Nat.min_eq_left (Nat.sub_le_sub_right hge _)]
        have hmem : r ∈ (s.wal.drop (replayStart s.wal)).take
            (n - replayStart s.wal) :=
          List.mem_of_mem_take (htk ▸ hr')
        have hgoal : r ∈ (s.wal.take n).drop
            (replayStart s.wal) := by
          rw [List.drop_take]
          exact hmem
        show r ∈ segOf (s.wal.take n)
        unfold segOf
        rw [hrs2]
        exact hgoal
  | writeBackKey h hcond ih =>
    rename_i s j
    refine ⟨ih.A, ?_, ?_, ?_, ih.E, ih.G, ih.F⟩
    · -- B
      intro k
      by_cases hkj : k = j
      · rw [hkj, lookup_applyImage_self]
        by_cases hc : contentLookup s.content j =
            contentLookup init j
        · exact Or.inl hc
        · have hAj := ih.A j
          cases hgl : (s.wal.filter (fun r => r.type == .Update &&
              (r.key == j))).getLast? with
          | none =>
            rw [hgl] at hAj
            exact absurd hAj hc
          | some r =>
            rw [hgl] at hAj
            obtain ⟨pre, suf, hwal, hupd, _hsuf⟩ :=
              last_update_split s.wal j r hgl
            have hidx := hcond pre r suf hwal hupd.1 hupd.2
            have hmem : r ∈ s.wal.take s.flushed := by
              rw [hwal, take_split pre r suf s.flushed hidx]
              exact List.mem_append.mpr
                (Or.inr (List.mem_cons_self))
            exact Or.inr ⟨r, hmem, hupd, Or.inl hAj⟩
      · rw [lookup_applyImage_of_ne _ _ _ _ hkj]
        exact ih.B k
    · -- I
      intro k hkseg
      obtain ⟨hc, hd⟩ := ih.I k hkseg
      refine ⟨hc, ?_⟩
      by_cases hkj : k = j
      · rw [hkj] at hc
        rw [hkj, lookup_applyImage_self]
        exact hc
      · rw [lookup_applyImage_of_ne _ _ _ _ hkj]
        exact hd
    · -- R
      intro k
      by_cases hkj : k = j
      · rw [hkj, lookup_applyImage_self]
        by_cases hc : contentLookup s.content j =
            contentLookup init j
        · exact Or.inl hc
        · have hAj := ih.A j
          cases hgl : (s.wal.filter (fun r => r.type == .Update &&
              (r.key == j))).getLast? with
          | none =>
            rw [hgl] at hAj
            exact absurd hAj hc
          | some r =>
            rw [hgl] at hAj
            obtain ⟨pre, suf, hwal, hupd, hsuf⟩ :=
              last_update_split s.wal j r hgl
            have hidx := hcond pre r suf hwal hupd.1 hupd.2
            have htake : s.wal.take s.flushed =
                pre ++ r :: suf.take (s.flushed - pre.length - 1) := by
              rw [hwal]
              exact take_split pre r suf s.flushed hidx
            have hrsT : replayStart (s.wal.take s.flushed) =
                replayStart s.wal :=
              replayStart_take_eq _ _ ih.G
            have hmem : r ∈ segOf (s.wal.take s.flushed) := by
              cases seg_last_update s.wal j r hgl with
              | inr hnone =>
                exact absurd (ih.I j hnone).1 hc
              | inl hmemw =>
                show r ∈ (s.wal.take s.flushed).drop
                  (replayStart (s.wal.take s.flushed))
                rw [hrsT, htake]
                by_cases hrs : replayStart s.wal ≤ pre.length
                · rw [List.drop_append_of_le_length hrs]
                  exact List.mem_append.mpr
                    (Or.inr (List.mem_cons_self))
                · exfalso
                  have hlt : pre.length < replayStart s.wal :=
                    Nat.lt_of_not_ge hrs
                  have hsegwal : segOf s.wal =
                      suf.drop (replayStart s.wal - pre.length - 1) := by
                    have hrs_eq : replayStart s.wal =
                        replayStart (pre ++ r :: suf) := by
                      rw [hwal]
                    have hle : pre.length ≤
                        replayStart (pre ++ r :: suf) := by
                      rw [← hrs_eq]
                      exact Nat.le_of_lt hlt
                    unfold segOf
                    rw [hwal, drop_append_ge pre (r :: suf) _ hle,
                      ← hrs_eq]
                    obtain ⟨m', hm'⟩ :=
                      Nat.exists_eq_succ_of_ne_zero
                        (show replayStart s.wal - pre.length ≠ 0
                          by omega)
                    rw [hm']
                    show List.drop m' suf =
                      List.drop (m' + 1 - 1) suf
                    have harith : m' + 1 - 1 = m' := by omega
                    rw [harith]
                  exact hsuf r
                    (List.mem_of_mem_drop (hsegwal ▸ hmemw)) hupd
            exact Or.inr ⟨r, hmem, hupd, hAj⟩
      · rw [lookup_applyImage_of_ne _ _ _ _ hkj]
        exact ih.R k
  | checkpoint h hquiesc hfull ih =>
    rename_i s
    have hdinit : ∀ k, contentLookup s.dcontent k =
        contentLookup init k := by
      intro k
      rw [hfull k, hquiesc k]
      exact committed_lookup_of_no_commit ih.E k
    have hrs : replayStart (s.wal ++ [ckptRecordOf s.wal]) =
        s.wal.length + 1 := by
      rw [JomoDB.Proofs.AnalysisScan.replayStart_snoc,
        ite_eq_left (beq_iff_eq.mpr (ckptRecordOf_type s.wal))]
    refine ⟨?_, fun k => Or.inl (hdinit k), ?_,
      fun k => Or.inl (hdinit k), ?_, ?_, ?_⟩
    · -- A
      intro k
      have hckf : [ckptRecordOf s.wal].filter
          (fun r => r.type == .Update && (r.key == k)) = [] := by
        have hp : ((ckptRecordOf s.wal).type == .Update &&
            ((ckptRecordOf s.wal).key == k)) = false := by
          rw [ckptRecordOf_type]
          rfl
        simp [hp]
      rw [List.filter_append, hckf, List.append_nil]
      exact ih.A k
    · -- I
      intro k _
      refine ⟨?_, hdinit k⟩
      rw [hquiesc k]
      exact committed_lookup_of_no_commit ih.E k
    · -- E
      intro x hx
      cases List.mem_append.mp hx with
      | inl hx' => exact ih.E x hx'
      | inr hx' =>
        rw [List.mem_singleton] at hx'
        rw [hx', ckptRecordOf_type]
        exact fun hh => LogRecordType.noConfusion hh
    · -- G
      rw [hrs]
      exact Nat.le_refl _
    · -- F
      rw [List.length_append, List.length_singleton]
      exact Nat.le_refl _



-- ------------------------------------------------------------------
-- Section 5: the headline theorem.
-- ------------------------------------------------------------------

/-- HEADLINE (Stage 6 item 6, adoption obligation (a)):
every crash state of the abstract write-back system
satisfies `Model.DurableStateOk` for the flushed prefix of
its WAL — the implementation-side derivation that Round 7
showed cannot come from the model's own executions.

Clause 2 is invariant `B` verbatim. Clause 1: invariant
`R` says the durable value of `k` is the initial value or
the after-image of an Update of `k` in the flushed
prefix's post-checkpoint segment; under the clause's
hypothesis (no such Update exists) the value is the
initial one, and the committed state of the flushed
prefix is pointwise the initial content by invariant `E`
(no Commit records) via `committed_lookup_of_no_commit`. -/
theorem durableStateOk_of_writeBack {init : Content}
    {w : WbState} (h : WbReach init w) :
    DurableStateOk init (w.wal.take w.flushed) w.dcontent := by
  have inv := h.inv
  refine ⟨?_, ?_⟩
  · -- Clause 1: the checkpoint certificate.
    intro k hkseg
    have hcomm : contentLookup
        (committedStateFrom init (w.wal.take w.flushed)) k =
        contentLookup init k :=
      committed_lookup_of_no_commit
        (fun r hr => inv.E r (List.mem_of_mem_take hr)) k
    rw [hcomm]
    cases inv.R k with
    | inl hinit => exact hinit
    | inr hex =>
      obtain ⟨r, hr, hupd, _hval⟩ := hex
      exact absurd ⟨hupd.1, hupd.2⟩ (hkseg r hr)
  · -- Clause 2: provenance (invariant `B` verbatim).
    intro k
    cases inv.B k with
    | inl hinit => exact Or.inl hinit
    | inr hex =>
      obtain ⟨r, hr, hupd, hval⟩ := hex
      exact Or.inr ⟨r, hr, hupd.1, hupd.2, hval⟩

/-- The same result over the decodable valid prefix of the
serialized flushed WAL — Theorem B's exact antecedent
form — under the per-record `WellFormed`/`Canonical` side
conditions (discharged for real WALs by the sibling
WellFormed package and by construction of the appended
record literals), via `decodeValidPrefix_walBytesOf_eq`. -/
theorem durableStateOk_of_writeBack_decoded {init : Content}
    {w : WbState} (h : WbReach init w)
    (hwf : ∀ r ∈ w.wal, WellFormed r ∧ Canonical r) :
    DurableStateOk init
      (decodeValidPrefix (walBytesOf (w.wal.take w.flushed)))
      w.dcontent := by
  rw [JomoDB.Proofs.DecodePrefix.decodeValidPrefix_walBytesOf_eq _
    (fun r hr => ⟨(hwf r (List.mem_of_mem_take hr)).2,
      (hwf r (List.mem_of_mem_take hr)).1⟩)]
  exact durableStateOk_of_writeBack h

end JomoDB.Proofs.DurableStateOkDerivation

namespace JomoDB.Proofs.DurableStateOkDerivation

open JomoDB
open JomoDB.Proofs.Model
open JomoDB.Proofs.RecoveryFacts
open JomoDB.Proofs.WalEvolution


/- ----------------------------------------------------------------
Section 6 (addendum, Round 8 extension): the transactional
write-back system.

PURPOSE. The system of Sections 1–5 has no Commit or Abort
step: its WAL contains only Update and Checkpoint records
(invariant `E`), so `committedStateFrom` of every prefix is
pointwise the initial content and clause 1 of
`DurableStateOk` is proved there only for degenerate
committed histories — a key that was written, committed,
written back and then checkpointed (the central case the
checkpoint certificate exists for) is unreachable. This
section extends the abstraction with transaction dynamics
(`WbState2` / `WbReach2`): writes carry a transaction id and
push before-images onto a per-transaction pending list;
commit and abort steps append the corresponding records
(abort only when the pending list is nonempty, mirroring
`Model.abortState`, and undoes the pending writes in
reverse); the checkpoint step additionally requires every
pending list to be empty (no transaction spans the
checkpoint — `DbInner.shutdown` force-aborts active
transactions first, Tx.lean:518–525, as cited in the module
header) and has the shutdown effects (durable content :=
volatile content, Checkpoint appended, WAL flushed past it).

CLAUSE 1 IS NOW PROVED IN ITS REAL FORM: for every state
reachable in the extended system, `DurableStateOk init
(w.wal.take w.flushed) w.dcontent`
(`durableStateOk_of_writeBack2`), with clause 1 certifying
keys untouched by the post-checkpoint segment against a
committed state that genuinely includes committed
transactions' writes (the checkpoint anchor is
`committedStateFrom init (wal.take (replayStart wal))`, and
at a checkpoint step the volatile content is required to be
exactly the committed state of the whole WAL). Clause 2
holds in the extended system as well, in the same
after-image-only form as before. The decoded corollary
(`durableStateOk_of_writeBack2_decoded`) restates the
result over `decodeValidPrefix (walBytesOf (wal.take
flushed))` under the same per-record side conditions as
before.

The volatile content is characterized through Round 7's
WAL-evolution bridge (`Proofs/WalEvolution.lean`): the
invariant package carries `content = evolveContent init
wal` at lookup level and `pending = (evolveWal init
wal).2`, together with the bridge's three disciplines —
`TxBlocked` (no record of a transaction after its end
record; enforced by requiring `endedIn wal tx = false` for
every write/commit/abort step), `KeyBlocked` (between two
same-key Updates of different transactions the first ends;
enforced by the write step's side condition that every
earlier different-transaction writer of the key has ended —
the abstract shadow of the exclusive key lock, which the
code holds until the transaction ends) and `Honest`
(before-images are the `effFold` values of the prefix;
the write step's honest-before-image precondition plus the
bridge at the previous state). Transaction ids are
required nonzero (real ids are allocated from 1), so the
Checkpoint record's `txId = 0` never collides with a
transaction's end record in `TxBlocked`.

RESIDUAL GAP (updated; the module header's list, restated
for the extended system). (1) The refinement tie itself:
that real executions of the IO code follow the abstract
step relation — now including the transaction steps and
the lock discipline behind the write step's `KeyBlocked`
side condition — is prose (the module header's audit),
not a theorem. (2) The page-LSN bound across splits and
page reuse, as in the header. (3) Torn page writes at the
byte level are out of scope, as in the header. (4) I/O
failures are modelled by successful steps only, as in the
header.
---------------------------------------------------------------- -/

/-- The Commit record appended for `tx` (fields the format
does not carry for Commit records at their defaults). -/
def commitRecOf (tx : TxId) : LogRecord :=
  { type := .Commit, txId := tx }

/-- The Abort record appended for `tx`. -/
def abortRecOf (tx : TxId) : LogRecord :=
  { type := .Abort, txId := tx }

theorem commitRecOf_type (tx : TxId) :
    (commitRecOf tx).type = .Commit := rfl

theorem abortRecOf_type (tx : TxId) :
    (abortRecOf tx).type = .Abort := rfl

/-- One state of the extended write-back system: as
`WbState`, plus the per-transaction pending before-images
(the write set, in operation order) used for abort undo. -/
structure WbState2 where
  content : Content
  wal : List LogRecord
  flushed : Nat
  dcontent : Content
  pending : TxId → List (Key × Option Value)
  deriving Inhabited

/-- Reachability in the extended write-back system. The
`write` step is `WbReach.write` plus: the transaction has
not ended in the WAL (`endedIn` false — a fresh or live
transaction), its id is nonzero, and every earlier Update
of the same key by a different transaction belongs to an
ended transaction (the lock discipline). The `commit` step
appends the Commit record and clears the pending list. The
`abort` step requires a nonempty pending list, appends the
Abort record, undoes the pending writes in reverse through
their before-images, and clears the list. `flushTo` and
`writeBackKey` are as in `WbReach` (the write-back side
condition quantifies over the whole WAL, split form). The
`checkpoint` step requires every pending list empty and
the volatile content pointwise the committed state of the
whole WAL, and has the shutdown effects. -/
inductive WbReach2 (init : Content) : WbState2 → Prop where
  | refl : WbReach2 init ⟨init, [], 0, init, fun _ => []⟩
  | write {s : WbState2} (h : WbReach2 init s) {r : LogRecord}
      (hty : r.type = .Update)
      (hbefore : r.before = contentLookup s.content r.key)
      (hwf : WellFormed r) (hcan : Canonical r)
      (hne : endedIn s.wal r.txId = false) (htx0 : r.txId ≠ 0)
      (hblock : ∀ u ∈ s.wal, u.type = .Update → u.key = r.key →
        u.txId ≠ r.txId → endedIn s.wal u.txId = true) :
      WbReach2 init
        { s with
          content := contentApplyImage s.content r.key r.after
          wal := s.wal ++ [r]
          pending := fun tx => if tx == r.txId then
            s.pending tx ++ [(r.key, r.before)] else s.pending tx }
  | commit {s : WbState2} (h : WbReach2 init s) {tx : TxId}
      (hne : endedIn s.wal tx = false) (htx0 : tx ≠ 0) :
      WbReach2 init
        { s with
          wal := s.wal ++ [commitRecOf tx]
          pending := fun t => if t == tx then [] else s.pending t }
  | abort {s : WbState2} (h : WbReach2 init s) {tx : TxId}
      (hne : s.pending tx ≠ []) (htx0 : tx ≠ 0) :
      WbReach2 init
        { s with
          content := (s.pending tx).reverse.foldl
            (fun c e => contentApplyImage c e.1 e.2) s.content
          wal := s.wal ++ [abortRecOf tx]
          pending := fun t => if t == tx then [] else s.pending t }
  | flushTo {s : WbState2} (h : WbReach2 init s) {n : Nat}
      (hge : s.flushed ≤ n) (hle : n ≤ s.wal.length) :
      WbReach2 init { s with flushed := n }
  | writeBackKey {s : WbState2} (h : WbReach2 init s) {k : Key}
      (hcond : ∀ pre r suf, s.wal = pre ++ r :: suf →
        r.type = .Update → r.key = k → pre.length < s.flushed) :
      WbReach2 init
        { s with
          dcontent := contentApplyImage s.dcontent k
            (contentLookup s.content k) }
  | checkpoint {s : WbState2} (h : WbReach2 init s)
      (hpend : ∀ tx, s.pending tx = [])
      (hquiesc : ∀ k, contentLookup s.content k =
        contentLookup (committedStateFrom init s.wal) k) :
      WbReach2 init
        { s with
          dcontent := s.content
          wal := s.wal ++ [ckptRecordOf s.wal]
          flushed := s.wal.length + 1 }

-- ------------------------------------------------------------------
-- Section 7: snoc decomposition helpers for the blockedness
-- and honesty disciplines.
-- ------------------------------------------------------------------

/-- Decomposing a snoc list at a displayed element: either
the element is the appended one (and the prefix is the
whole list), or the decomposition already lives in the
list, with the appended element at the end of the suffix. -/
theorem snoc_decomp {α : Type} : ∀ (w pre : List α) (x s : α)
    (post : List α),
    w ++ [x] = pre ++ s :: post →
    (pre = w ∧ s = x ∧ post = []) ∨
    ∃ post', w = pre ++ s :: post' ∧ post = post' ++ [x] := by
  intro w pre
  induction pre generalizing w with
  | nil =>
    intro x s post h
    cases w with
    | nil =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨rfl, rfl, rfl⟩
    | cons a w' =>
      simp only [List.nil_append, List.cons_append] at h
      have hs : a = s := (List.cons.inj h).1
      have hp : w' ++ [x] = post := (List.cons.inj h).2
      exact Or.inr ⟨w', by simp [hs], hp.symm⟩
  | cons a pre' ih =>
    intro x s post h
    cases w with
    | nil => simp at h
    | cons b w' =>
      simp only [List.cons_append] at h
      have hab : b = a := (List.cons.inj h).1
      have h' : w' ++ [x] = pre' ++ s :: post := (List.cons.inj h).2
      cases ih w' x s post h' with
      | inl hcase =>
        obtain ⟨h1, h2, h3⟩ := hcase
        refine Or.inl ⟨?_, h2, h3⟩
        rw [hab, h1]
      | inr hcase =>
        obtain ⟨post', h1, h2⟩ := hcase
        refine Or.inr ⟨post', ?_, h2⟩
        rw [hab, h1]
        simp

/-- `committedIn` is monotone under taking sublists
(membership-wise). -/
theorem committedIn_mono_of_mem {l₁ l₂ : List LogRecord}
    (h : ∀ r ∈ l₁, r ∈ l₂) (tx : TxId)
    (hc : committedIn l₁ tx = true) : committedIn l₂ tx = true := by
  obtain ⟨r, hr, hrc⟩ := List.any_eq_true.mp hc
  rw [Bool.and_eq_true] at hrc
  exact committedIn_of_mem (h r hr) (beq_iff_eq.mp hrc.1) tx
    (beq_iff_eq.mp hrc.2)

/-- `endedIn` is monotone under taking sublists
(membership-wise). -/
theorem endedIn_mono_of_mem {l₁ l₂ : List LogRecord}
    (h : ∀ r ∈ l₁, r ∈ l₂) (tx : TxId)
    (hc : endedIn l₁ tx = true) : endedIn l₂ tx = true := by
  obtain ⟨r, hr, hrc⟩ := List.any_eq_true.mp hc
  rw [Bool.and_eq_true, Bool.or_eq_true] at hrc
  have hty : r.type = .Commit ∨ r.type = .Abort := by
    cases hrc.1 with
    | inl hh => exact Or.inl (beq_iff_eq.mp hh)
    | inr hh => exact Or.inr (beq_iff_eq.mp hh)
  exact endedIn_of_mem (h r hr) hty tx (beq_iff_eq.mp hrc.2)

/-- `TxBlocked` is preserved by appending a record whose
transaction has not ended in the list. -/
theorem TxBlocked_snoc {w : List LogRecord} {x : LogRecord}
    (hTx : TxBlocked w) (hne : endedIn w x.txId = false) :
    TxBlocked (w ++ [x]) := by
  intro pre e post h hend r' hr'
  cases snoc_decomp w pre x e post h with
  | inl hcase =>
    rw [hcase.2.2] at hr'
    simp at hr'
  | inr hcase =>
    obtain ⟨post', hw, hpost⟩ := hcase
    rw [hpost] at hr'
    cases List.mem_append.mp hr' with
    | inl hr'' => exact hTx pre e post' hw hend r' hr''
    | inr hr'' =>
      rw [List.mem_singleton] at hr''
      intro hcon
      have hew : e ∈ w := hw ▸ List.mem_append.mpr
        (Or.inr List.mem_cons_self)
      have hendw : endedIn w x.txId = true :=
        endedIn_of_mem hew hend x.txId (by
          rw [hr''] at hcon
          exact hcon.symm)
      rw [hne] at hendw
      simp at hendw

/-- `KeyBlocked` is preserved by appending a record `x`,
provided an Update `x` finds every earlier
different-transaction writer of its key already ended
(the write step's lock-discipline side condition). -/
theorem KeyBlocked_snoc {w : List LogRecord} {x : LogRecord}
    (hTx : TxBlocked w) (hKey : KeyBlocked w)
    (hblock : x.type = .Update →
      ∀ u ∈ w, u.type = .Update → u.key = x.key →
        u.txId ≠ x.txId → endedIn w u.txId = true) :
    KeyBlocked (w ++ [x]) := by
  intro pre u₁ mid u₂ post h h1 h2 hk hne
  have h' : w ++ [x] = pre ++ u₁ :: (mid ++ u₂ :: post) := by
    rw [h]
    simp [List.append_assoc]
  cases snoc_decomp w pre x u₁ (mid ++ u₂ :: post) h' with
  | inl hcase =>
    simp at hcase
  | inr hcase =>
    obtain ⟨rest', hw, hrest⟩ := hcase
    cases snoc_decomp rest' mid x u₂ post hrest.symm with
    | inl hcase2 =>
      obtain ⟨hmid, hu₂, hpost⟩ := hcase2
      -- The new pair: u₂ = x is the appended record.
      have hu₁w : u₁ ∈ w := hw ▸ List.mem_append.mpr
        (Or.inr List.mem_cons_self)
      have hendw : endedIn w u₁.txId = true :=
        hblock (hu₂ ▸ h2) u₁ hu₁w h1 (hu₂ ▸ hk) (hu₂ ▸ hne)
      obtain ⟨e, hew, hec⟩ := List.any_eq_true.mp hendw
      rw [Bool.and_eq_true, Bool.or_eq_true] at hec
      have hetx : e.txId = u₁.txId := beq_iff_eq.mp hec.2
      have hendty : e.type = .Commit ∨ e.type = .Abort := by
        cases hec.1 with
        | inl hh => exact Or.inl (beq_iff_eq.mp hh)
        | inr hh => exact Or.inr (beq_iff_eq.mp hh)
      refine ⟨e, ?_, hendty, hetx⟩
      rw [hmid]
      have hew' : e ∈ pre ++ u₁ :: rest' := hw ▸ hew
      cases List.mem_append.mp hew' with
      | inl hepre =>
        obtain ⟨p₁, p₂, hp⟩ := List.append_of_mem hepre
        exfalso
        have hw2 : w = p₁ ++ e :: (p₂ ++ u₁ :: rest') := by
          rw [hw, hp]
          simp [List.append_assoc]
        have hne' := hTx p₁ e (p₂ ++ u₁ :: rest') hw2 hendty u₁
          (List.mem_append.mpr (Or.inr List.mem_cons_self))
        rw [hetx] at hne'
        exact hne' rfl
      | inr hecons =>
        cases List.mem_cons.mp hecons with
        | inl heq =>
          rw [heq] at hendty
          cases hendty with
          | inl hh => rw [h1] at hh; exact LogRecordType.noConfusion hh
          | inr hh => rw [h1] at hh; exact LogRecordType.noConfusion hh
        | inr hmem => exact hmem
    | inr hcase2 =>
      obtain ⟨post', hrest', hpost⟩ := hcase2
      have hw2 : w = pre ++ u₁ :: mid ++ u₂ :: post' := by
        rw [hw, hrest']
        simp [List.append_assoc]
      exact hKey pre u₁ mid u₂ post' hw2 h1 h2 hk hne

/-- `Honest` is preserved by appending a record that is
either not an Update or carries the `effFold` before-image
of the whole prefix. -/
theorem Honest_snoc {init : Content} {w : List LogRecord}
    {x : LogRecord} (hHon : Honest init w)
    (hx : x.type = .Update →
      x.before = contentLookup (effFold init w) x.key) :
    Honest init (w ++ [x]) := by
  intro pre s post h hty
  cases snoc_decomp w pre x s post h with
  | inl hcase =>
    obtain ⟨hpre, hs, hpost⟩ := hcase
    subst hs
    rw [hpre]
    exact hx hty
  | inr hcase =>
    obtain ⟨post', hw, hpost⟩ := hcase
    exact hHon pre s post' hw hty

-- ------------------------------------------------------------------
-- Section 8: last-filter splits, settled committedness, and
-- the checkpoint anchor lemmas.
-- ------------------------------------------------------------------

/-- Split a list at the LAST element satisfying a Bool
predicate (the `filter`/`getLast?` characterization). -/
theorem last_filter_split {P : LogRecord → Bool}
    (l : List LogRecord) (r : LogRecord)
    (h : (l.filter P).getLast? = some r) :
    ∃ pre suf, l = pre ++ r :: suf ∧ P r = true ∧
      ∀ r' ∈ suf, P r' = false := by
  induction l using JomoDB.Proofs.WalEvolution.snoc_induction
    generalizing r with
  | h0 => simp at h
  | hs l x ih =>
    rw [List.filter_append] at h
    by_cases hx : P x = true
    · have hfx : [x].filter P = [x] := by simp [hx]
      rw [hfx, JomoDB.Proofs.WalEvolution.getLast?_append_singleton] at h
      have hrx : r = x := (Option.some.inj h).symm
      rw [hrx]
      exact ⟨l, [], by simp, hx, by simp⟩
    · have hxf : P x = false :=
        JomoDB.Proofs.WalEvolution.bool_eq_false_of_not_eq_true hx
      have hfx : [x].filter P = [] := by simp [hxf]
      rw [hfx, List.append_nil] at h
      obtain ⟨pre, suf, hl, hP, hsuf⟩ := ih r h
      refine ⟨pre, suf ++ [x], ?_, hP, ?_⟩
      · rw [hl]
        simp [List.append_assoc]
      · intro r' hr'
        cases List.mem_append.mp hr' with
        | inl hr'' => exact hsuf r' hr''
        | inr hr'' =>
          rw [List.mem_singleton] at hr''
          rw [hr'']
          exact hxf

/-- Converse: a split at an element satisfying `P`, with no
`P`-element after it, makes it the last `P`-element. -/
theorem filter_getLast_of_split {P : LogRecord → Bool}
    {l pre suf : List LogRecord} {r : LogRecord}
    (h : l = pre ++ r :: suf) (hP : P r = true)
    (hsuf : ∀ r' ∈ suf, P r' = false) :
    (l.filter P).getLast? = some r := by
  have hfs : suf.filter P = [] :=
    List.filter_eq_nil_iff.mpr (fun r' hr' => by simp [hsuf r' hr'])
  have hfr : (r :: suf).filter P = [r] := by
    simp [hP, hfs]
  rw [h, List.filter_append, hfr]
  exact JomoDB.Proofs.WalEvolution.getLast?_append_singleton _ _

/-- Settled committedness: an Update in the pre-checkpoint
part of the WAL (up to the replay start) has its
committedness already decided within that part — its
transaction ended there (invariant `S1`), so no later
Commit record of it can exist (`TxBlocked`). -/
theorem settled_committedIn {wal : List LogRecord}
    (hTx : TxBlocked wal)
    (hS1 : ∀ u ∈ wal.take (replayStart wal), u.type = .Update →
      endedIn (wal.take (replayStart wal)) u.txId = true)
    {u : LogRecord} (hu : u ∈ wal.take (replayStart wal))
    (hty : u.type = .Update) :
    committedIn wal u.txId =
      committedIn (wal.take (replayStart wal)) u.txId := by
  by_cases hc : committedIn (wal.take (replayStart wal)) u.txId = true
  · have hw : committedIn wal u.txId = true :=
      committedIn_mono_of_mem (fun r hr => List.mem_of_mem_take hr)
        u.txId hc
    rw [hw, hc]
  · have hcf : committedIn (wal.take (replayStart wal)) u.txId = false :=
      JomoDB.Proofs.WalEvolution.bool_eq_false_of_not_eq_true hc
    have hw : committedIn wal u.txId = false := by
      by_cases hct : committedIn wal u.txId = true
      · exfalso
        obtain ⟨c, hcm, hcc⟩ := List.any_eq_true.mp hct
        rw [Bool.and_eq_true] at hcc
        have hcty : c.type = .Commit := beq_iff_eq.mp hcc.1
        have hctx : c.txId = u.txId := beq_iff_eq.mp hcc.2
        have hcnot : c ∉ wal.take (replayStart wal) :=
          fun hm => hc (committedIn_of_mem hm hcty _ hctx)
        have hcdrop : c ∈ wal.drop (replayStart wal) := by
          have htd := List.take_append_drop (replayStart wal) wal
          rw [← htd] at hcm
          cases List.mem_append.mp hcm with
          | inl hm => exact absurd hm hcnot
          | inr hm => exact hm
        have hend : endedIn (wal.take (replayStart wal)) u.txId = true :=
          hS1 u hu hty
        obtain ⟨e, hem, hec⟩ := List.any_eq_true.mp hend
        rw [Bool.and_eq_true, Bool.or_eq_true] at hec
        have hetx : e.txId = u.txId := beq_iff_eq.mp hec.2
        have hety : e.type = .Commit ∨ e.type = .Abort := by
          cases hec.1 with
          | inl hh => exact Or.inl (beq_iff_eq.mp hh)
          | inr hh => exact Or.inr (beq_iff_eq.mp hh)
        obtain ⟨p₁, p₂, hp⟩ := List.append_of_mem hem
        have hwal2 : wal = p₁ ++ e :: (p₂ ++ wal.drop (replayStart wal)) := by
          have h3 : wal = wal.take (replayStart wal) ++
              wal.drop (replayStart wal) :=
            (List.take_append_drop _ _).symm
          rw [hp] at h3
          simp only [List.append_assoc, List.cons_append] at h3
          exact h3
        have hne' := hTx p₁ e (p₂ ++ wal.drop (replayStart wal))
          hwal2 hety c (List.mem_append.mpr (Or.inr hcdrop))
        rw [hctx, hetx] at hne'
        exact hne' rfl
      · exact JomoDB.Proofs.WalEvolution.bool_eq_false_of_not_eq_true hct
    rw [hw, hcf]

/-- Appending a record that changes no transaction's
committedness and is not an Update does not change the
committed state. -/
theorem committedStateFrom_append_of_not_commit
    {init : Content} {wal : List LogRecord} {x : LogRecord}
    (hσ : ∀ tx, committedIn (wal ++ [x]) tx = committedIn wal tx)
    (hx : x.type ≠ .Update) :
    committedStateFrom init (wal ++ [x]) =
      committedStateFrom init wal := by
  have hstep : ∀ (c : Content) (r : LogRecord), r ∈ wal →
      applyCommitted (wal ++ [x]) c r = applyCommitted wal c r := by
    intro c r _
    unfold applyCommitted
    rw [hσ r.txId]
  have h1 : (wal ++ [x]).foldl (applyCommitted (wal ++ [x])) init =
      wal.foldl (applyCommitted wal) init := by
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [JomoDB.Proofs.WalEvolution.foldl_congr_mem wal
      (applyCommitted (wal ++ [x])) (applyCommitted wal) init hstep]
    simp [applyCommitted, beq_false_of_ne hx]
  exact h1

/-- Committedness is unchanged by appending a Checkpoint
record. -/
theorem committedIn_append_ckpt (wal : List LogRecord) (tx : TxId) :
    committedIn (wal ++ [ckptRecordOf wal]) tx =
      committedIn wal tx := by
  rw [JomoDB.Proofs.WalEvolution.committedIn_append]
  simp [ckptRecordOf_type]

/-- The committed state is unchanged by appending a
Checkpoint record. -/
theorem committedStateFrom_append_ckpt {init : Content}
    (wal : List LogRecord) :
    committedStateFrom init (wal ++ [ckptRecordOf wal]) =
      committedStateFrom init wal :=
  committedStateFrom_append_of_not_commit
    (fun tx => committedIn_append_ckpt wal tx)
    (by rw [ckptRecordOf_type]; exact fun hh =>
      LogRecordType.noConfusion hh)

/-- Appending a non-Checkpoint record does not move the
replay start. -/
theorem replayStart_append_singleton_of_ne_ckpt
    {wal : List LogRecord} {x : LogRecord}
    (hx : x.type ≠ .Checkpoint) :
    replayStart (wal ++ [x]) = replayStart wal :=
  replayStart_append_no_ckpt wal [x] (fun r hr => by
    rw [List.mem_singleton] at hr
    rw [hr]
    exact hx)

/-- The replay-start prefix is unchanged by appending a
non-Checkpoint record. -/
theorem take_replayStart_append {wal : List LogRecord}
    {x : LogRecord} (hx : x.type ≠ .Checkpoint) :
    (wal ++ [x]).take (replayStart (wal ++ [x])) =
      wal.take (replayStart wal) := by
  rw [replayStart_append_singleton_of_ne_ckpt hx,
    List.take_append_of_le_length
      (JomoDB.Proofs.AnalysisScan.replayStart_le_length wal)]

/-- Dropping past a displayed element lands in its suffix. -/
theorem drop_append_gt (pre : List LogRecord) (r : LogRecord)
    (suf : List LogRecord) (n : Nat) (h : pre.length < n) :
    (pre ++ r :: suf).drop n = suf.drop (n - pre.length - 1) := by
  rw [drop_append_ge pre (r :: suf) n (Nat.le_of_lt h)]
  obtain ⟨m, hm⟩ : ∃ m, n - pre.length = m + 1 :=
    ⟨n - pre.length - 1, by omega⟩
  rw [hm]
  rfl

/-- ANCHOR LEMMA (last effective image): if the last
effective (committed-or-pending) Update of `k` in the
whole WAL lies before the replay start, its after-image
is the checkpoint anchor value — the committed state of
the pre-checkpoint prefix at `k`. The post-checkpoint
segment contains no effective Update of `k` (the split's
suffix is effective-free, and the segment is inside it),
so the `effFold` of the prefix equals that of the whole
WAL; on the prefix every writer has ended (`S1`), so
`effFold` there is the committed state (Round 7's
quiescence bridge), with committedness settled by
`settled_committedIn`. -/
theorem anchor_eq_of_last_eff {init : Content}
    {wal : List LogRecord}
    (hTx : TxBlocked wal)
    (hS1 : ∀ u ∈ wal.take (replayStart wal), u.type = .Update →
      endedIn (wal.take (replayStart wal)) u.txId = true)
    {k : Key} {r : LogRecord} {pre suf : List LogRecord}
    (hsplit : wal = pre ++ r :: suf)
    (hP : (r.type == .Update && (r.key == k) &&
      (committedIn wal r.txId || !endedIn wal r.txId)) = true)
    (hsuf : ∀ r' ∈ suf, (r'.type == .Update && (r'.key == k) &&
      (committedIn wal r'.txId || !endedIn wal r'.txId)) = false)
    (hlt : pre.length < replayStart wal) :
    contentLookup (committedStateFrom init
      (wal.take (replayStart wal))) k = r.after := by
  have hRS : replayStart (pre ++ r :: suf) = replayStart wal := by
    rw [← hsplit]
  have hdrop : wal.drop (replayStart wal) =
      suf.drop (replayStart wal - pre.length - 1) := by
    have h1 := drop_append_gt pre r suf
      (replayStart (pre ++ r :: suf)) (by rwa [hRS])
    rw [hsplit]
    exact h1
  have hfil_drop : (wal.drop (replayStart wal)).filter
      (fun r => r.type == .Update && (r.key == k) &&
        (committedIn wal r.txId || !endedIn wal r.txId)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro s hs
    rw [hdrop] at hs
    simp [hsuf s (List.mem_of_mem_drop hs)]
  have hfil_take : (wal.take (replayStart wal)).filter
      (fun r => r.type == .Update && (r.key == k) &&
        (committedIn wal r.txId || !endedIn wal r.txId)) =
      wal.filter (fun r => r.type == .Update && (r.key == k) &&
        (committedIn wal r.txId || !endedIn wal r.txId)) := by
    have hthis : (wal.take (replayStart wal)).filter
        (fun r => r.type == .Update && (r.key == k) &&
          (committedIn wal r.txId || !endedIn wal r.txId)) =
        ((wal.take (replayStart wal)) ++
          (wal.drop (replayStart wal))).filter
          (fun r => r.type == .Update && (r.key == k) &&
            (committedIn wal r.txId || !endedIn wal r.txId)) := by
      rw [List.filter_append, hfil_drop, List.append_nil]
    rw [List.take_append_drop] at hthis
    exact hthis
  have hget : (wal.filter (fun r => r.type == .Update &&
      (r.key == k) && (committedIn wal r.txId ||
        !endedIn wal r.txId))).getLast? = some r :=
    filter_getLast_of_split hsplit hP hsuf
  have hσeq : (wal.take (replayStart wal)).filter
      (fun r => r.type == .Update && (r.key == k) &&
        (committedIn (wal.take (replayStart wal)) r.txId ||
          !endedIn (wal.take (replayStart wal)) r.txId)) =
      (wal.take (replayStart wal)).filter
        (fun r => r.type == .Update && (r.key == k) &&
          (committedIn wal r.txId || !endedIn wal r.txId)) := by
    apply List.filter_congr
    intro s hs
    by_cases h1 : (s.type == .Update) = true
    · by_cases h2 : (s.key == k) = true
      · have hty : s.type = .Update := beq_iff_eq.mp h1
        have hcomm : committedIn (wal.take (replayStart wal)) s.txId =
            committedIn wal s.txId :=
          (settled_committedIn hTx hS1 hs hty).symm
        have hend1 : endedIn (wal.take (replayStart wal)) s.txId =
            true := hS1 s hs hty
        have hend2 : endedIn wal s.txId = true :=
          endedIn_mono_of_mem (fun r hr => List.mem_of_mem_take hr)
            s.txId hend1
        simp [h1, h2, hcomm, hend1, hend2]
      · have h2f : (s.key == k) = false :=
          JomoDB.Proofs.WalEvolution.bool_eq_false_of_not_eq_true h2
        simp [h2f]
    · have h1f : (s.type == .Update) = false :=
        JomoDB.Proofs.WalEvolution.bool_eq_false_of_not_eq_true h1
      simp [h1f]
  have heff : contentLookup (effFold init
      (wal.take (replayStart wal))) k = r.after := by
    rw [JomoDB.Proofs.WalEvolution.effFold_lookup_last, hσeq,
      hfil_take, hget]
  have hq : ∀ tx, (∃ r ∈ wal.take (replayStart wal),
      r.type = .Update ∧ r.txId = tx) →
      endedIn (wal.take (replayStart wal)) tx = true := by
    intro tx htx
    obtain ⟨r, hr, hty, htxid⟩ := htx
    rw [← htxid]
    exact hS1 r hr hty
  exact (JomoDB.Proofs.WalEvolution.effFold_lookup_eq_committed_of_quiescent
    init (wal.take (replayStart wal)) hq k).symm.trans heff

/-- ANCHOR LEMMA (headline form): the checkpoint anchor —
the committed state of the pre-checkpoint prefix — agrees
at `k` with the committed state of the whole flushed
prefix, provided the flushed prefix's post-checkpoint
segment never updates `k`. Records of the segment are
excluded by the hypothesis; committedness of
pre-checkpoint records is settled inside the prefix
(`settled_committedIn`). -/
theorem committed_anchor_eq {init : Content}
    {wal : List LogRecord} {flushed : Nat}
    (hTx : TxBlocked wal)
    (hS1 : ∀ u ∈ wal.take (replayStart wal), u.type = .Update →
      endedIn (wal.take (replayStart wal)) u.txId = true)
    (hG : replayStart wal ≤ flushed)
    {k : Key}
    (hkseg : ∀ r ∈ segOf (wal.take flushed), ¬ updOn r k) :
    contentLookup (committedStateFrom init
        (wal.take (replayStart wal))) k =
      contentLookup (committedStateFrom init
        (wal.take flushed)) k := by
  rw [JomoDB.Proofs.WalEvolution.lookup_committedStateFrom_last,
    JomoDB.Proofs.WalEvolution.lookup_committedStateFrom_last]
  have hRSP : replayStart (wal.take flushed) = replayStart wal :=
    replayStart_take_eq _ _ hG
  have hseg : segOf (wal.take flushed) =
      (wal.take flushed).drop (replayStart wal) := by
    unfold segOf
    rw [hRSP]
  have hPeq : wal.take flushed =
      wal.take (replayStart wal) ++ segOf (wal.take flushed) := by
    have h1 : wal.take flushed =
        (wal.take flushed).take (replayStart wal) ++
          (wal.take flushed).drop (replayStart wal) :=
      (List.take_append_drop _ _).symm
    have htake : (wal.take flushed).take (replayStart wal) =
        wal.take (replayStart wal) := by
      rw [List.take_take, Nat.min_eq_left hG]
    rw [htake, ← hseg] at h1
    exact h1
  have hfil : (wal.take flushed).filter
      (fun r => r.type == .Update && (r.key == k) &&
        committedIn (wal.take flushed) r.txId) =
      (wal.take (replayStart wal)).filter
        (fun r => r.type == .Update && (r.key == k) &&
          committedIn (wal.take (replayStart wal)) r.txId) := by
    have hsegfil : (segOf (wal.take flushed)).filter
        (fun r => r.type == .Update && (r.key == k) &&
          committedIn (wal.take flushed) r.txId) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s hs
      by_cases hp : (s.type == .Update && (s.key == k) &&
          committedIn (wal.take flushed) s.txId) = true
      · exfalso
        rw [Bool.and_eq_true, Bool.and_eq_true] at hp
        exact hkseg s hs ⟨beq_iff_eq.mp hp.1.1, beq_iff_eq.mp hp.1.2⟩
      · exact hp
    have hfa : (wal.take flushed).filter
        (fun r => r.type == .Update && (r.key == k) &&
          committedIn (wal.take flushed) r.txId) =
        (wal.take (replayStart wal)).filter
          (fun r => r.type == .Update && (r.key == k) &&
            committedIn (wal.take flushed) r.txId) ++
        (segOf (wal.take flushed)).filter
          (fun r => r.type == .Update && (r.key == k) &&
            committedIn (wal.take flushed) r.txId) := by
      have h2 := congrArg
        (List.filter (fun r => r.type == .Update && (r.key == k) &&
          committedIn (wal.take flushed) r.txId)) hPeq
      rw [List.filter_append] at h2
      exact h2
    rw [hfa, hsegfil, List.append_nil]
    apply List.filter_congr
    intro s hs
    by_cases h1 : (s.type == .Update) = true
    · by_cases h2 : (s.key == k) = true
      · have hty : s.type = .Update := beq_iff_eq.mp h1
        have hcomm2 : committedIn wal s.txId =
            committedIn (wal.take (replayStart wal)) s.txId :=
          settled_committedIn hTx hS1 hs hty
        have htake : wal.take (replayStart wal) =
            (wal.take flushed).take (replayStart wal) := by
          rw [List.take_take, Nat.min_eq_left hG]
        have hcomm1 : committedIn (wal.take flushed) s.txId =
            committedIn wal s.txId := by
          by_cases hc : committedIn (wal.take (replayStart wal))
              s.txId = true
          · have hcw : committedIn wal s.txId = true := by
              rw [hcomm2]
              exact hc
            have hcp : committedIn (wal.take flushed) s.txId = true :=
              committedIn_mono_of_mem
                (fun r hr => List.mem_of_mem_take (htake ▸ hr))
                s.txId hc
            rw [hcp, hcw]
          · have hcf : committedIn (wal.take (replayStart wal))
                s.txId = false :=
              JomoDB.Proofs.WalEvolution.bool_eq_false_of_not_eq_true hc
            have hcw : committedIn wal s.txId = false :=
              hcomm2.trans hcf
            have hcp : committedIn (wal.take flushed) s.txId =
                false := by
              by_cases ht : committedIn (wal.take flushed) s.txId = true
              · exfalso
                have hw2 := committedIn_mono_of_mem
                  (fun r hr => List.mem_of_mem_take hr) s.txId ht
                rw [hcw] at hw2
                simp at hw2
              · exact JomoDB.Proofs.WalEvolution.bool_eq_false_of_not_eq_true ht
            rw [hcp, hcw]
        simp [h1, h2, hcomm1, hcomm2]
      · have h2f : (s.key == k) = false :=
          JomoDB.Proofs.WalEvolution.bool_eq_false_of_not_eq_true h2
        simp [h2f]
    · have h1f : (s.type == .Update) = false :=
        JomoDB.Proofs.WalEvolution.bool_eq_false_of_not_eq_true h1
      simp [h1f]
  rw [hfil]

-- ------------------------------------------------------------------
-- Section 9: the invariant package for the extended system.
-- ------------------------------------------------------------------

/-- The invariant package maintained by every state
reachable in the extended system:

* `C` — the volatile content is the runtime evolution of
  the WAL (`evolveContent`), at lookup level.
* `P` — the pending lists are the write sets of the
  runtime evolution.
* `TxB`, `KeyB`, `Hon` — the three disciplines of Round
  7's WAL-evolution bridge (no record after its
  transaction's end record; same-key writers of different
  transactions separated by the first writer's end;
  honest before-images).
* `Z0` — transaction 0 (the Checkpoint record's id) has
  no end record in the WAL, so appending a Checkpoint
  record preserves `TxB`.
* `S1` — settledness: every Update in the pre-checkpoint
  part of the WAL (up to the replay start) belongs to a
  transaction that ended within that part.
* `B` — `DurableStateOk`'s clause 2 for the flushed
  prefix (after-images only).
* `R` — the durable value of a key is the checkpoint
  anchor value (`committedStateFrom` of the
  pre-checkpoint prefix) or the after-image of an Update
  of that key in the flushed prefix's post-checkpoint
  segment. Clause 1 follows from `R` plus
  `committed_anchor_eq`.
* `G`, `F` — as in `WbInv`. -/
structure WbInv2 (init : Content) (s : WbState2) : Prop where
  C : ∀ k, contentLookup s.content k =
    contentLookup (evolveContent init s.wal) k
  P : ∀ tx, s.pending tx = (evolveWal init s.wal).2 tx
  TxB : TxBlocked s.wal
  KeyB : KeyBlocked s.wal
  Hon : Honest init s.wal
  Z0 : endedIn s.wal 0 = false
  S1 : ∀ u ∈ s.wal.take (replayStart s.wal), u.type = .Update →
    endedIn (s.wal.take (replayStart s.wal)) u.txId = true
  B : ∀ k, contentLookup s.dcontent k = contentLookup init k ∨
    ∃ r ∈ s.wal.take s.flushed, updOn r k ∧
      contentLookup s.dcontent k = r.after
  R : ∀ k, contentLookup s.dcontent k =
      contentLookup (committedStateFrom init
        (s.wal.take (replayStart s.wal))) k ∨
    ∃ r ∈ segOf (s.wal.take s.flushed), updOn r k ∧
      contentLookup s.dcontent k = r.after
  G : replayStart s.wal ≤ s.flushed
  F : s.flushed ≤ s.wal.length

/-- The content characterization through the bridge:
every reachable state's volatile content is the
`effFold` of its WAL, per key. -/
theorem WbInv2.effChar {init : Content} {s : WbState2}
    (inv : WbInv2 init s) (k : Key) :
    contentLookup s.content k =
      contentLookup (effFold init s.wal) k :=
  (inv.C k).trans (evolveContent_lookup_eq_effFold init s.wal
    inv.TxB inv.KeyB inv.Hon k)

/-- Every reachable state of the extended system satisfies
the invariant package, by induction on the reachability
derivation. -/
theorem WbReach2.inv {init : Content} {w : WbState2}
    (h : WbReach2 init w) : WbInv2 init w := by
  induction h with
  | refl =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      rfl
    · intro tx
      rfl
    · intro pre r post h
      cases pre <;> simp at h
    · intro pre u₁ mid u₂ post h
      cases pre <;> simp at h
    · intro pre r post h
      cases pre <;> simp at h
    · rfl
    · intro u hu
      have hu' : u ∈ ([] : List LogRecord) :=
        List.mem_of_mem_take hu
      simp at hu'
    · intro k
      exact Or.inl rfl
    · intro k
      exact Or.inl rfl
    · exact Nat.le_refl 0
    · exact Nat.zero_le _
  | write h hty hbefore hwf hcan hne htx0 hblock ih =>
    rename_i s r
    have hxckpt : r.type ≠ .Checkpoint := by
      intro hh
      rw [hty] at hh
      exact LogRecordType.noConfusion hh
    have htakeRS : (s.wal ++ [r]).take
        (replayStart (s.wal ++ [r])) =
        s.wal.take (replayStart s.wal) :=
      take_replayStart_append hxckpt
    have htakeF : (s.wal ++ [r]).take s.flushed =
        s.wal.take s.flushed :=
      List.take_append_of_le_length ih.F
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have hEW : evolveContent init (s.wal ++ [r]) =
          (evolveStep (evolveWal init s.wal) r).1 := by
        unfold evolveContent
        rw [evolveWal_snoc]
      have hstep : (evolveStep (evolveWal init s.wal) r).1 =
          contentApplyImage (evolveWal init s.wal).1
            r.key r.after := by
        simp only [evolveStep, hty]
      rw [hEW, hstep]
      by_cases hk : r.key = k
      · subst hk
        rw [lookup_applyImage_self, lookup_applyImage_self]
      · rw [lookup_applyImage_of_ne _ _ _ _
          (fun hh => hk hh.symm),
          lookup_applyImage_of_ne _ _ _ _
            (fun hh => hk hh.symm)]
        exact ih.C k
    · intro tx
      have hstep : (evolveStep (evolveWal init s.wal) r).2 =
          fun t => if t == r.txId then
            (evolveWal init s.wal).2 t ++ [(r.key, r.before)]
          else (evolveWal init s.wal).2 t := by
        simp only [evolveStep, hty]
      rw [evolveWal_snoc, hstep]
      show (if tx == r.txId then
          s.pending tx ++ [(r.key, r.before)]
        else s.pending tx) =
        (if tx == r.txId then
          (evolveWal init s.wal).2 tx ++ [(r.key, r.before)]
        else (evolveWal init s.wal).2 tx)
      by_cases htx : (tx == r.txId) = true
      · rw [ite_eq_left htx, ite_eq_left htx, ih.P tx]
      · have hnc : ¬ ((tx == r.txId) = true) := fun hh => by
          have hff : (tx == r.txId) = false :=
            bool_eq_false_of_not_eq_true htx
          rw [hff] at hh
          simp at hh
        rw [ite_eq_right hnc, ite_eq_right hnc, ih.P tx]
    · exact TxBlocked_snoc ih.TxB hne
    · exact KeyBlocked_snoc ih.TxB ih.KeyB
        (fun _ u hu huty hukey hune =>
          hblock u hu huty hukey hune)
    · exact Honest_snoc ih.Hon
        (fun _ => hbefore.trans ((ih.C r.key).trans
          (evolveContent_lookup_eq_effFold init s.wal
            ih.TxB ih.KeyB ih.Hon r.key)))
    · have h2 : ((r.type == .Commit || r.type == .Abort) &&
          r.txId == 0) = false := by
        rw [hty]
        rfl
      simp [endedIn_append, ih.Z0, h2]
    · intro u hu htyu
      have hres := ih.S1 u (htakeRS ▸ hu) htyu
      have h2 : endedIn ((s.wal ++ [r]).take
          (replayStart (s.wal ++ [r]))) u.txId = true := by
        rw [htakeRS]
        exact hres
      exact h2
    · intro k
      rw [htakeF]
      exact ih.B k
    · intro k
      rw [htakeRS, htakeF]
      exact ih.R k
    · rw [replayStart_append_singleton_of_ne_ckpt hxckpt]
      exact ih.G
    · simp only [List.length_append, List.length_singleton]
      have hF := ih.F
      omega
  | commit h hne htx0 ih =>
    rename_i s tx
    have hxckpt : (commitRecOf tx).type ≠ .Checkpoint := by
      intro hh
      rw [commitRecOf_type] at hh
      exact LogRecordType.noConfusion hh
    have hxU : (commitRecOf tx).type ≠ .Update := by
      intro hh
      rw [commitRecOf_type] at hh
      exact LogRecordType.noConfusion hh
    have htakeRS : (s.wal ++ [commitRecOf tx]).take
        (replayStart (s.wal ++ [commitRecOf tx])) =
        s.wal.take (replayStart s.wal) :=
      take_replayStart_append hxckpt
    have htakeF : (s.wal ++ [commitRecOf tx]).take s.flushed =
        s.wal.take s.flushed :=
      List.take_append_of_le_length ih.F
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have h1 : (evolveStep (evolveWal init s.wal)
          (commitRecOf tx)).1 = (evolveWal init s.wal).1 := rfl
      have hEC : evolveContent init (s.wal ++ [commitRecOf tx]) =
          evolveContent init s.wal := by
        unfold evolveContent
        rw [evolveWal_snoc, h1]
      rw [hEC]
      exact ih.C k
    · intro t
      have h1 : (evolveStep (evolveWal init s.wal)
          (commitRecOf tx)).2 =
          fun u => if u == tx then []
          else (evolveWal init s.wal).2 u := rfl
      rw [evolveWal_snoc, h1]
      show (if t == tx then [] else s.pending t) =
        (if t == tx then [] else (evolveWal init s.wal).2 t)
      by_cases htx : (t == tx) = true
      · rw [ite_eq_left htx, ite_eq_left htx]
      · have hnc : ¬ ((t == tx) = true) := fun hh => by
          have hff : (t == tx) = false :=
            bool_eq_false_of_not_eq_true htx
          rw [hff] at hh
          simp at hh
        rw [ite_eq_right hnc, ite_eq_right hnc, ih.P t]
    · exact TxBlocked_snoc ih.TxB hne
    · exact KeyBlocked_snoc ih.TxB ih.KeyB (fun hh => absurd hh hxU)
    · exact Honest_snoc ih.Hon (fun hh => absurd hh hxU)
    · have h2 : (((commitRecOf tx).type == .Commit ||
          (commitRecOf tx).type == .Abort) &&
          (commitRecOf tx).txId == 0) = false := by
        simp only [commitRecOf, beq_false_of_ne htx0, Bool.and_false]
      simp [endedIn_append, ih.Z0, h2]
    · intro u hu htyu
      have hres := ih.S1 u (htakeRS ▸ hu) htyu
      have h2 : endedIn ((s.wal ++ [commitRecOf tx]).take
          (replayStart (s.wal ++ [commitRecOf tx]))) u.txId =
          true := by
        rw [htakeRS]
        exact hres
      exact h2
    · intro k
      rw [htakeF]
      exact ih.B k
    · intro k
      rw [htakeRS, htakeF]
      exact ih.R k
    · rw [replayStart_append_singleton_of_ne_ckpt hxckpt]
      exact ih.G
    · simp only [List.length_append, List.length_singleton]
      have hF := ih.F
      omega
  | abort h hne htx0 ih =>
    rename_i s tx
    have hxckpt : (abortRecOf tx).type ≠ .Checkpoint := by
      intro hh
      rw [abortRecOf_type] at hh
      exact LogRecordType.noConfusion hh
    have hxU : (abortRecOf tx).type ≠ .Update := by
      intro hh
      rw [abortRecOf_type] at hh
      exact LogRecordType.noConfusion hh
    have hneEnd : endedIn s.wal tx = false := by
      by_cases he : endedIn s.wal tx = true
      · exfalso
        have hpend : s.pending tx = [] := by
          simp [ih.P tx, evolveWrites_eq init s.wal ih.TxB tx, he]
        exact hne hpend
      · exact bool_eq_false_of_not_eq_true he
    have htakeRS : (s.wal ++ [abortRecOf tx]).take
        (replayStart (s.wal ++ [abortRecOf tx])) =
        s.wal.take (replayStart s.wal) :=
      take_replayStart_append hxckpt
    have htakeF : (s.wal ++ [abortRecOf tx]).take s.flushed =
        s.wal.take s.flushed :=
      List.take_append_of_le_length ih.F
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have h1 : (evolveStep (evolveWal init s.wal)
          (abortRecOf tx)).1 =
          ((evolveWal init s.wal).2 tx).reverse.foldl
            (fun c e => contentApplyImage c e.1 e.2)
            (evolveWal init s.wal).1 := rfl
      have h2 : evolveContent init (s.wal ++ [abortRecOf tx]) =
          (evolveStep (evolveWal init s.wal) (abortRecOf tx)).1 := by
        unfold evolveContent
        rw [evolveWal_snoc]
      have hEC : contentLookup
          (evolveContent init (s.wal ++ [abortRecOf tx])) k =
          match (s.pending tx).find? (fun e => e.1 == k) with
          | some e => e.2
          | none => contentLookup (evolveContent init s.wal) k := by
        rw [h2, h1, ← ih.P tx]
        exact lookup_undoFold_first _ _ _
      rw [hEC, lookup_undoFold_first]
      cases hfind : (s.pending tx).find? (fun e => e.1 == k) with
      | none => exact ih.C k
      | some e => rfl
    · intro t
      have h1 : (evolveStep (evolveWal init s.wal)
          (abortRecOf tx)).2 =
          fun u => if u == tx then []
          else (evolveWal init s.wal).2 u := rfl
      rw [evolveWal_snoc, h1]
      show (if t == tx then [] else s.pending t) =
        (if t == tx then [] else (evolveWal init s.wal).2 t)
      by_cases htx : (t == tx) = true
      · rw [ite_eq_left htx, ite_eq_left htx]
      · have hnc : ¬ ((t == tx) = true) := fun hh => by
          have hff : (t == tx) = false :=
            bool_eq_false_of_not_eq_true htx
          rw [hff] at hh
          simp at hh
        rw [ite_eq_right hnc, ite_eq_right hnc, ih.P t]
    · exact TxBlocked_snoc ih.TxB hneEnd
    · exact KeyBlocked_snoc ih.TxB ih.KeyB (fun hh => absurd hh hxU)
    · exact Honest_snoc ih.Hon (fun hh => absurd hh hxU)
    · have h2 : (((abortRecOf tx).type == .Commit ||
          (abortRecOf tx).type == .Abort) &&
          (abortRecOf tx).txId == 0) = false := by
        simp only [abortRecOf, beq_false_of_ne htx0, Bool.and_false]
      simp [endedIn_append, ih.Z0, h2]
    · intro u hu htyu
      have hres := ih.S1 u (htakeRS ▸ hu) htyu
      have h2 : endedIn ((s.wal ++ [abortRecOf tx]).take
          (replayStart (s.wal ++ [abortRecOf tx]))) u.txId =
          true := by
        rw [htakeRS]
        exact hres
      exact h2
    · intro k
      rw [htakeF]
      exact ih.B k
    · intro k
      rw [htakeRS, htakeF]
      exact ih.R k
    · rw [replayStart_append_singleton_of_ne_ckpt hxckpt]
      exact ih.G
    · simp only [List.length_append, List.length_singleton]
      have hF := ih.F
      omega
  | flushTo h hge hle ih =>
    rename_i s n
    refine ⟨ih.C, ih.P, ih.TxB, ih.KeyB, ih.Hon, ih.Z0, ih.S1,
      ?_, ?_, Nat.le_trans ih.G hge, hle⟩
    · intro k
      cases ih.B k with
      | inl hinit => exact Or.inl hinit
      | inr hex =>
        obtain ⟨r, hr, hupd, hval⟩ := hex
        refine Or.inr ⟨r, ?_, hupd, hval⟩
        have htk : s.wal.take s.flushed =
            (s.wal.take n).take s.flushed := by
          rw [List.take_take, Nat.min_eq_left hge]
        exact List.mem_of_mem_take (htk ▸ hr)
    · intro k
      cases ih.R k with
      | inl hinit => exact Or.inl hinit
      | inr hex =>
        obtain ⟨r, hr, hupd, hval⟩ := hex
        refine Or.inr ⟨r, ?_, hupd, hval⟩
        have hrs1 : replayStart (s.wal.take s.flushed) =
            replayStart s.wal :=
          replayStart_take_eq _ _ ih.G
        have hrs2 : replayStart (s.wal.take n) =
            replayStart s.wal :=
          replayStart_take_eq _ _ (Nat.le_trans ih.G hge)
        have hr' : r ∈ (s.wal.take s.flushed).drop
            (replayStart s.wal) := hrs1 ▸ hr
        rw [List.drop_take] at hr'
        have htk : (s.wal.drop (replayStart s.wal)).take
            (s.flushed - replayStart s.wal) =
            ((s.wal.drop (replayStart s.wal)).take
              (n - replayStart s.wal)).take
                (s.flushed - replayStart s.wal) := by
          rw [List.take_take,
            Nat.min_eq_left (Nat.sub_le_sub_right hge _)]
        have hmem : r ∈ (s.wal.drop (replayStart s.wal)).take
            (n - replayStart s.wal) :=
          List.mem_of_mem_take (htk ▸ hr')
        have hgoal : r ∈ (s.wal.take n).drop
            (replayStart s.wal) := by
          rw [List.drop_take]
          exact hmem
        show r ∈ segOf (s.wal.take n)
        unfold segOf
        rw [hrs2]
        exact hgoal
  | writeBackKey h hcond ih =>
    rename_i s j
    refine ⟨ih.C, ih.P, ih.TxB, ih.KeyB, ih.Hon, ih.Z0, ih.S1,
      ?_, ?_, ih.G, ih.F⟩
    · intro k
      by_cases hkj : k = j
      · rw [hkj, lookup_applyImage_self]
        have hA2 : contentLookup s.content j =
            contentLookup (effFold init s.wal) j := ih.effChar j
        rw [JomoDB.Proofs.WalEvolution.effFold_lookup_last] at hA2
        cases hgl : (s.wal.filter (fun r => r.type == .Update &&
            (r.key == j) && (committedIn s.wal r.txId ||
              !endedIn s.wal r.txId))).getLast? with
        | none =>
          rw [hgl] at hA2
          exact Or.inl hA2
        | some r =>
          rw [hgl] at hA2
          obtain ⟨pre, suf, hwal, hP, hsuf⟩ :=
            last_filter_split s.wal r hgl
          rw [Bool.and_eq_true, Bool.and_eq_true] at hP
          have hupd : updOn r j :=
            ⟨beq_iff_eq.mp hP.1.1, beq_iff_eq.mp hP.1.2⟩
          have hidx := hcond pre r suf hwal hupd.1 hupd.2
          have hmem : r ∈ s.wal.take s.flushed := by
            rw [hwal, take_split pre r suf s.flushed hidx]
            exact List.mem_append.mpr (Or.inr List.mem_cons_self)
          exact Or.inr ⟨r, hmem, hupd, hA2⟩
      · rw [lookup_applyImage_of_ne _ _ _ _ hkj]
        exact ih.B k
    · intro k
      by_cases hkj : k = j
      · rw [hkj, lookup_applyImage_self]
        have hA2 : contentLookup s.content j =
            contentLookup (effFold init s.wal) j := ih.effChar j
        rw [JomoDB.Proofs.WalEvolution.effFold_lookup_last] at hA2
        cases hgl : (s.wal.filter (fun r => r.type == .Update &&
            (r.key == j) && (committedIn s.wal r.txId ||
              !endedIn s.wal r.txId))).getLast? with
        | none =>
          rw [hgl] at hA2
          have hanch : contentLookup (committedStateFrom init
              (s.wal.take (replayStart s.wal))) j =
              contentLookup init j := by
            rw [JomoDB.Proofs.WalEvolution.lookup_committedStateFrom_last]
            have hfil : (s.wal.take (replayStart s.wal)).filter
                (fun r => r.type == .Update && (r.key == j) &&
                  committedIn (s.wal.take (replayStart s.wal))
                    r.txId) = [] := by
              rw [List.filter_eq_nil_iff]
              intro s' hs'
              by_cases hp : (s'.type == .Update &&
                  (s'.key == j) && committedIn
                    (s.wal.take (replayStart s.wal)) s'.txId) = true
              · exfalso
                rw [Bool.and_eq_true, Bool.and_eq_true] at hp
                have hcw : committedIn s.wal s'.txId = true :=
                  committedIn_mono_of_mem
                    (fun r hr => List.mem_of_mem_take hr) s'.txId
                    (beq_iff_eq.mp hp.2)
                have hσ : (s'.type == .Update && (s'.key == j) &&
                    (committedIn s.wal s'.txId ||
                      !endedIn s.wal s'.txId)) = true := by
                  rw [Bool.and_eq_true, Bool.and_eq_true]
                  exact ⟨⟨hp.1.1, hp.1.2⟩, by rw [hcw]; rfl⟩
                have hmem : s' ∈ s.wal.filter
                    (fun r => r.type == .Update && (r.key == j) &&
                      (committedIn s.wal r.txId ||
                        !endedIn s.wal r.txId)) :=
                  List.mem_filter.mpr
                    ⟨List.mem_of_mem_take hs', hσ⟩
                have hempty : s.wal.filter
                    (fun r => r.type == .Update && (r.key == j) &&
                      (committedIn s.wal r.txId ||
                        !endedIn s.wal r.txId)) = [] :=
                  List.getLast?_eq_none_iff.mp hgl
                rw [hempty] at hmem
                simp at hmem
              · exact hp
            rw [hfil]
            rfl
          exact Or.inl (hA2.trans hanch.symm)
        | some r =>
          rw [hgl] at hA2
          obtain ⟨pre, suf, hwal, hP, hsuf⟩ :=
            last_filter_split s.wal r hgl
          have hupd : updOn r j := by
            rw [Bool.and_eq_true, Bool.and_eq_true] at hP
            exact ⟨beq_iff_eq.mp hP.1.1, beq_iff_eq.mp hP.1.2⟩
          have hidx := hcond pre r suf hwal hupd.1 hupd.2
          by_cases hpos : pre.length < replayStart s.wal
          · have hanch := anchor_eq_of_last_eff (init := init)
              ih.TxB ih.S1 hwal hP hsuf hpos
            exact Or.inl (hA2.trans hanch.symm)
          · have hge : replayStart s.wal ≤ pre.length := by omega
            refine Or.inr ⟨r, ?_, hupd, hA2⟩
            have hRSP : replayStart (s.wal.take s.flushed) =
                replayStart s.wal :=
              replayStart_take_eq _ _ ih.G
            show r ∈ segOf (s.wal.take s.flushed)
            unfold segOf
            rw [hRSP, List.drop_take]
            have hdrop : s.wal.drop (replayStart s.wal) =
                (pre.drop (replayStart s.wal)) ++ r :: suf := by
              rw [hwal]
              exact List.drop_append_of_le_length
                (by rw [← hwal]; exact hge)
            rw [hdrop]
            have hlen : (pre.drop (replayStart s.wal)).length =
                pre.length - replayStart s.wal := List.length_drop
            have hlt2 : (pre.drop (replayStart s.wal)).length <
                s.flushed - replayStart s.wal := by
              rw [hlen]
              omega
            rw [take_split (pre.drop (replayStart s.wal)) r suf
              (s.flushed - replayStart s.wal) hlt2]
            exact List.mem_append.mpr (Or.inr List.mem_cons_self)
      · rw [lookup_applyImage_of_ne _ _ _ _ hkj]
        exact ih.R k
  | checkpoint h hpend hquiesc ih =>
    rename_i s
    have hrs : replayStart (s.wal ++ [ckptRecordOf s.wal]) =
        s.wal.length + 1 := by
      rw [JomoDB.Proofs.AnalysisScan.replayStart_snoc,
        ite_eq_left (beq_iff_eq.mpr (ckptRecordOf_type s.wal))]
    have hxU : (ckptRecordOf s.wal).type ≠ .Update := by
      intro hh
      rw [ckptRecordOf_type] at hh
      exact LogRecordType.noConfusion hh
    have htake : (s.wal ++ [ckptRecordOf s.wal]).take
        (replayStart (s.wal ++ [ckptRecordOf s.wal])) =
        s.wal ++ [ckptRecordOf s.wal] := by
      rw [hrs]
      exact List.take_of_length_le (by simp)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have h1 : (evolveStep (evolveWal init s.wal)
          (ckptRecordOf s.wal)).1 = (evolveWal init s.wal).1 := rfl
      have hEC : evolveContent init
          (s.wal ++ [ckptRecordOf s.wal]) =
          evolveContent init s.wal := by
        unfold evolveContent
        rw [evolveWal_snoc, h1]
      rw [hEC]
      exact ih.C k
    · intro tx
      have h1 : (evolveStep (evolveWal init s.wal)
          (ckptRecordOf s.wal)).2 = (evolveWal init s.wal).2 := rfl
      rw [evolveWal_snoc, h1]
      exact ih.P tx
    · exact TxBlocked_snoc ih.TxB ih.Z0
    · exact KeyBlocked_snoc ih.TxB ih.KeyB (fun hh => absurd hh hxU)
    · exact Honest_snoc ih.Hon (fun hh => absurd hh hxU)
    · have h2 : (((ckptRecordOf s.wal).type == .Commit ||
          (ckptRecordOf s.wal).type == .Abort) &&
          (ckptRecordOf s.wal).txId == 0) = false := by
        rw [ckptRecordOf_type]
        rfl
      simp [endedIn_append, ih.Z0, h2]
    · intro u hu htyu
      have hu2 : u ∈ (s.wal ++ [ckptRecordOf s.wal]).take
          (replayStart (s.wal ++ [ckptRecordOf s.wal])) := hu
      rw [htake] at hu2
      have hu' : u ∈ s.wal := by
        cases List.mem_append.mp hu2 with
        | inl hm => exact hm
        | inr hm =>
          rw [List.mem_singleton] at hm
          rw [hm] at htyu
          rw [ckptRecordOf_type] at htyu
          exact LogRecordType.noConfusion htyu
      have hgoal : endedIn (s.wal ++ [ckptRecordOf s.wal])
          u.txId = true := by
        by_cases he : endedIn s.wal u.txId = true
        · exact endedIn_mono_of_mem
            (fun r hr => List.mem_append.mpr (Or.inl hr)) u.txId he
        · exfalso
          have he' : endedIn s.wal u.txId = false :=
            bool_eq_false_of_not_eq_true he
          have hw := evolveWrites_eq init s.wal ih.TxB u.txId
          rw [he'] at hw
          have hpend' : s.pending u.txId =
              (s.wal.filter (fun r => r.type == .Update &&
                r.txId == u.txId)).map
                (fun r => (r.key, r.before)) :=
            (ih.P u.txId).trans hw
          have hmem : (u.key, u.before) ∈
              (s.wal.filter (fun r => r.type == .Update &&
                r.txId == u.txId)).map
                (fun r => (r.key, r.before)) :=
            List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu', by
              rw [Bool.and_eq_true]
              exact ⟨beq_iff_eq.mpr htyu,
                beq_iff_eq.mpr rfl⟩⟩, rfl⟩
          have hne : (s.wal.filter (fun r => r.type == .Update &&
              r.txId == u.txId)).map
              (fun r => (r.key, r.before)) ≠ [] :=
            fun hcon => by
              rw [hcon] at hmem
              simp at hmem
          have hcontra := hpend u.txId
          rw [hpend'] at hcontra
          exact hne hcontra
      have hgoal2 : endedIn
          ((s.wal ++ [ckptRecordOf s.wal]).take
            (replayStart (s.wal ++ [ckptRecordOf s.wal])))
          u.txId = true := by
        rw [htake]
        exact hgoal
      exact hgoal2
    · intro k
      have htakeB : (s.wal ++ [ckptRecordOf s.wal]).take
          (s.wal.length + 1) = s.wal ++ [ckptRecordOf s.wal] :=
        List.take_of_length_le (by simp)
      show contentLookup s.content k = contentLookup init k ∨
        ∃ r ∈ (s.wal ++ [ckptRecordOf s.wal]).take
          (s.wal.length + 1), updOn r k ∧
          contentLookup s.content k = r.after
      rw [htakeB]
      rw [hquiesc k,
        JomoDB.Proofs.WalEvolution.lookup_committedStateFrom_last]
      cases hgl : (s.wal.filter (fun r => r.type == .Update &&
          (r.key == k) && committedIn s.wal r.txId)).getLast? with
      | none =>
        exact Or.inl rfl
      | some r =>
        obtain ⟨pre, suf, hwal, hP, hsuf⟩ :=
          last_filter_split s.wal r hgl
        rw [Bool.and_eq_true, Bool.and_eq_true] at hP
        have hupd : updOn r k :=
          ⟨beq_iff_eq.mp hP.1.1, beq_iff_eq.mp hP.1.2⟩
        have hmem : r ∈ s.wal ++ [ckptRecordOf s.wal] :=
          List.mem_append.mpr (Or.inl (hwal ▸
            List.mem_append.mpr (Or.inr List.mem_cons_self)))
        exact Or.inr ⟨r, hmem, hupd, rfl⟩
    · intro k
      refine Or.inl ?_
      rw [htake, committedStateFrom_append_ckpt]
      exact hquiesc k
    · rw [hrs]
      exact Nat.le_refl _
    · have hlen : (s.wal ++ [ckptRecordOf s.wal]).length =
          s.wal.length + 1 := by simp
      rw [hlen]
      exact Nat.le_refl _

-- ------------------------------------------------------------------
-- Section 10: the headline theorems for the extended system.
-- ------------------------------------------------------------------

/-- HEADLINE (extended system): every crash state of the
transactional write-back system satisfies
`Model.DurableStateOk` for the flushed prefix of its WAL —
with clause 1 now certifying against genuinely committed
histories: the committed state of the flushed prefix
includes every transaction that committed within it, and
the checkpoint anchor (`R`, via `committed_anchor_eq`)
identifies it, on keys the post-checkpoint segment never
updates, with the durable content. Clause 2 is invariant
`B` verbatim (after-images only, as in the first system). -/
theorem durableStateOk_of_writeBack2 {init : Content}
    {w : WbState2} (h : WbReach2 init w) :
    DurableStateOk init (w.wal.take w.flushed) w.dcontent := by
  have inv := h.inv
  refine ⟨?_, ?_⟩
  · intro k hkseg
    have hanch : contentLookup (committedStateFrom init
        (w.wal.take (replayStart w.wal))) k =
        contentLookup (committedStateFrom init
          (w.wal.take w.flushed)) k :=
      committed_anchor_eq inv.TxB inv.S1 inv.G
        (fun r hr hupd => hkseg r hr hupd)
    cases inv.R k with
    | inl hinit => exact hinit.trans hanch
    | inr hex =>
      obtain ⟨r, hr, hupd, _hval⟩ := hex
      exact absurd hupd (hkseg r hr)
  · intro k
    cases inv.B k with
    | inl hinit => exact Or.inl hinit
    | inr hex =>
      obtain ⟨r, hr, hupd, hval⟩ := hex
      exact Or.inr ⟨r, hr, hupd.1, hupd.2, Or.inl hval⟩

/-- The same result over the decodable valid prefix of the
serialized flushed WAL — Theorem B's exact antecedent
form — under the per-record `WellFormed`/`Canonical` side
conditions, via `decodeValidPrefix_walBytesOf_eq`. -/
theorem durableStateOk_of_writeBack2_decoded {init : Content}
    {w : WbState2} (h : WbReach2 init w)
    (hwf : ∀ r ∈ w.wal, WellFormed r ∧ Canonical r) :
    DurableStateOk init
      (decodeValidPrefix (walBytesOf (w.wal.take w.flushed)))
      w.dcontent := by
  rw [JomoDB.Proofs.DecodePrefix.decodeValidPrefix_walBytesOf_eq _
    (fun r hr => ⟨(hwf r (List.mem_of_mem_take hr)).2,
      (hwf r (List.mem_of_mem_take hr)).1⟩)]
  exact durableStateOk_of_writeBack2 h

end JomoDB.Proofs.DurableStateOkDerivation

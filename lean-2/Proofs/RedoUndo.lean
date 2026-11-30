/-
Stage 5, items 2–4 (and the reachable part of item 5) — Theorem B
assembly over the Stage 0 model.

SCOPE. This is the assembly layer. It does NOT redefine
`Content`, `committedStateFrom`, or `recover`: every statement is
about `Proofs/Model.lean`'s definitions, using the already proved
facts of `Proofs/RecoveryFacts.lean` and the valid-prefix
characterization of `Proofs/WalAnalysis.lean`.

WHAT IS PROVED, AND AT WHAT LEVEL. Everything here is at the
`Content` level: `contentLookup` equality, i.e. the logical finite-map
content recovery produces. Literal `List (Key × Value)` equality is
NOT claimed: the model's `Content` list representation is not
canonical (initial content may contain duplicates or arbitrary order,
and `DurableStateOk` constrains only lookups). The exact
`Model.TheoremB` conjunction is in fact FALSE as written — the
counterexample `theoremB_not_holds` below kills its D8(b) rebuild
conjunct — so the lookup-level statements are the strongest true
restatements available without canonicalizing `Content`.

ITEM 2 — REDO. `recover` performs `redoSeg recs seg d.dbContent` with
`seg = recs.drop (replayStart recs)`, where `recs` is
`decodeValidPrefix d.walBytes`. `redoSeg_lookup_of_segment_committed_replayStart`
proves the code's own claim (`Recovery.redoPass`, comment at
Recovery.lean:114–117): every key a committed transaction wrote at or
after the replay start holds its final committed value after redo.
This uses only `lookup_foldl_applyCommitted_last` (the last-image
corollary of absolute after-images); no `SegConsistent` and no
`DurableStateOk` are needed.

`redoSeg_lookup_of_untouched` handles the other keys redo is
responsible for: keys the segment never writes. There the redo fold is
a no-op and `DurableStateOk`'s first conjunct (the D18 certificate
restricted to the durable DB file) says the durable value already
equals the prefix's committed value. This is exactly how the
checkpoint start replaces the replay base: pre-checkpoint effects are
already in `d.dbContent`, so redo need not (and does not) revisit
them.

`redoSeg_lookup_eq_committedStateFrom` combines those two cases. A key
written ONLY by losers in the segment is deliberately NOT in that
statement: redo leaves the durable (possibly loser-after-image) value
there, and item 3's undo — not redo — restores the segment-start
value. This is the precise content of "restricted to the segment".

ITEM 3 — UNDO. `undoSeg_redoSeg_lookup_eq_committedStateFrom` reuses
`RecoveryFacts.undoSeg_redoSeg_cases` and proves that redo-then-undo
equals the committed state at every key, at lookup level. It has two
non-derived hypotheses, neither hidden:

  * `SegConsistent S seg` — the segment's Update records carry the
    before-images the all-images evolution from the segment-start
    content `S` actually held (the `Tx.put`/`delete_` read-under-lock
    discipline). This is the Stage 5/6 obligation already recorded in
    `RecoveryFacts`; `firstBefore_not_segStart_without_consistency`
    shows it cannot be dropped.

  * `CheckpointStartOk init recs S` — the D18 checkpoint certificate
    at the content level that `DurableStateOk` does NOT supply: on
    every key the post-checkpoint segment does not COMMIT, the
    checkpoint-synced content `S` already holds the prefix's final
    committed value. This is what the code guarantees by syncing the
    DB file and aborting all transactions before appending the
    Checkpoint (so no transaction spans it), combined with the fact
    that on such a key the final committed value is the
    checkpoint-time value. It is not derivable from `DurableStateOk`:
    that predicate constrains `d.dbContent`, whereas `S` is the DB
    file as of the checkpoint, and for a loser-only key the segment
    overwrites `d.dbContent` while `SegConsistent` permits an arbitrary
    checkpoint-time value. The hypothesis is stated explicitly and
    named as the D18 certificate rather than assumed silently.

ITEM 4 — D8(b) REBUILD. `recoverRebuild d` is definitionally
`committedStateFrom [] (decodeValidPrefix d.walBytes)` (full committed
replay from offset 0 into empty content). The general lookup form
`recoverRebuild_lookup_eq_committedStateFrom` needs
`RebuildCoversInit`: every initial key whose value the empty-base
replay does not reproduce is rewritten by a committed Update in the
prefix. That is the honest condition under which the rebuild (which
starts from empty content, like `rebuildFromLog`'s fresh tree)
reproduces a nonempty `init`. It is automatic for `init = []` — the
code's actual setting, since a database is created empty and the WAL
holds its history — and then the rebuild equals the target EXACTLY as
a `Content` (not just lookup-wise), by `rfl`.

ITEM 5 / FALSIFICATION. `theoremB_not_holds` is an executable
counterexample to `Model.TheoremB` as literally stated (list
equality): with nonempty `init` and an empty WAL, `DurableStateOk`
holds, `recover` returns `init`, but `recoverRebuild` returns `[]`,
while the target is `init`. The strongest true restatements are the
lookup-level assembly `theoremB_lookup` (general `init`, with
`RebuildCoversInit`) and `theoremB_lookup_nil` (the code's
`init = []` rebuild setting). The exact list-equality statement cannot
be recovered without canonicalizing `Content` (uniqueness/order), which
is outside this file's remit. `DurableStateOk` alone also does not
imply `CheckpointStartOk` nor `SegConsistent`; both remain Stage 5/6
refinement obligations, as do the IO-transfer of `decodeValidPrefix`
and the WAL-rule argument behind `DurableStateOk`.
-/
import Proofs.Model
import Proofs.RecoveryFacts
import Proofs.WalAnalysis

namespace JomoDB.Proofs

open JomoDB
open JomoDB.Proofs.Model
open JomoDB.Proofs.RecoveryFacts

/-- Split a record list at a drop position. -/
theorem split_at_drop (recs : List LogRecord) (n : Nat) :
    recs = recs.take n ++ recs.drop n :=
  (List.take_append_drop n recs).symm

-- ------------------------------------------------------------------
-- Item 2 — redo correctness.
-- ------------------------------------------------------------------

/-- The last-image lookup fact for an arbitrary decomposition of the
record list. Stated in this form so that `committedStateFrom` is never
unfolded under a rewritten list (the committedness context stays the
original `recs`). -/
theorem committedStateFrom_lookup_eq_of_last
    (base : Content) (recs : List LogRecord) (k : Key)
    (pre suf : List LogRecord) (r : LogRecord)
    (h : recs = pre ++ r :: suf)
    (hr : committedUpdateFor recs r k)
    (hsuf : ∀ r' ∈ suf, ¬ committedUpdateFor recs r' k) :
    contentLookup (committedStateFrom base recs) k = r.after := by
  subst recs
  unfold committedStateFrom
  exact lookup_foldl_applyCommitted_last _ k pre suf r base hr hsuf

/-- Redo reaches the committed state on keys the segment's committed
transactions wrote: the key's final committed value is the after-image
of the LAST committed Update for it in the segment, and because the
segment is a suffix of the prefix, that is also the last committed
Update in the whole prefix. -/
theorem redoSeg_lookup_of_segment_committed
    (init : Content) (recs seg : List LogRecord) (base : Content) {k : Key}
    (hseg : ∃ n, seg = recs.drop n)
    (h : ∃ r ∈ seg, committedUpdateFor recs r k) :
    contentLookup (redoSeg recs seg base) k =
      contentLookup (committedStateFrom init recs) k := by
  obtain ⟨pre, r, suf, hdec, hc, hsuf, hlookup⟩ :=
    redoSeg_lookup_of_committed recs seg base h
  obtain ⟨n, hn⟩ := hseg
  have hrec : recs = recs.take n ++ (pre ++ r :: suf) := by
    calc recs = recs.take n ++ recs.drop n := split_at_drop recs n
      _ = recs.take n ++ (pre ++ r :: suf) := by rw [← hn, hdec]
  have hrec' : recs = (recs.take n ++ pre) ++ r :: suf :=
    hrec.trans (List.append_assoc (recs.take n) pre (r :: suf)).symm
  rw [hlookup,
    committedStateFrom_lookup_eq_of_last init recs k
      (recs.take n ++ pre) suf r hrec' hc hsuf]

/-- Item 2 headline: after redo from the D18 replay start, every key a
committed transaction wrote in the segment holds its final committed
value. -/
theorem redoSeg_lookup_of_segment_committed_replayStart
    (init : Content) (recs : List LogRecord) (base : Content) {k : Key}
    (h : ∃ r ∈ recs.drop (replayStart recs), committedUpdateFor recs r k) :
    contentLookup (redoSeg recs (recs.drop (replayStart recs)) base) k =
      contentLookup (committedStateFrom init recs) k :=
  redoSeg_lookup_of_segment_committed init recs
    (recs.drop (replayStart recs)) base ⟨replayStart recs, rfl⟩ h

/-- Keys the segment never writes: redo is the identity and
`DurableStateOk`'s first conjunct (the D18 certificate on the durable DB
file) already identifies the durable value with the committed state. -/
theorem redoSeg_lookup_of_untouched
    (init : Content) (recs : List LogRecord) (base : Content) {k : Key}
    (hok : DurableStateOk init recs base)
    (hno : ∀ r ∈ recs.drop (replayStart recs),
      ¬ (r.type = .Update ∧ r.key = k)) :
    contentLookup (redoSeg recs (recs.drop (replayStart recs)) base) k =
      contentLookup (committedStateFrom init recs) k := by
  have hnone : ∀ r ∈ recs.drop (replayStart recs),
      ¬ committedUpdateFor recs r k := by
    intro r hr hcuf
    exact hno r hr ⟨hcuf.1, hcuf.2.2⟩
  rw [redoSeg, lookup_foldl_applyCommitted_of_none recs k
    (recs.drop (replayStart recs)) base hnone]
  exact hok.1 k hno

/-- Item 2, combined reach: redo from the replay start equals the
committed state on every key that is either committed-written in the
segment or not written by the segment at all. Keys written only by
losers are deliberately absent: their durable value can be a loser
after-image, and undo (item 3), not redo, restores the segment-start
value. -/
theorem redoSeg_lookup_eq_committedStateFrom
    (init : Content) (recs : List LogRecord) (base : Content) {k : Key}
    (hok : DurableStateOk init recs base)
    (h : (∃ r ∈ recs.drop (replayStart recs), committedUpdateFor recs r k) ∨
      (∀ r ∈ recs.drop (replayStart recs),
        ¬ (r.type = .Update ∧ r.key = k))) :
    contentLookup (redoSeg recs (recs.drop (replayStart recs)) base) k =
      contentLookup (committedStateFrom init recs) k := by
  cases h with
  | inl hc => exact redoSeg_lookup_of_segment_committed_replayStart init recs base hc
  | inr hu => exact redoSeg_lookup_of_untouched init recs base hok hu

-- ------------------------------------------------------------------
-- Item 3 — undo correctness.
-- ------------------------------------------------------------------

/-- The D18 checkpoint-start certificate at the content level: on every
key the post-checkpoint segment does not rewrite with a committed
after-image, the checkpoint-synced content `S` already holds the
prefix's final committed value. The code guarantees this by aborting
all transactions and syncing the DB file through the record's own LSN
before appending the Checkpoint (so no transaction spans it); on such
a key the final committed value is the checkpoint-time value. It is
explicitly a hypothesis here because `DurableStateOk` constrains
`d.dbContent`, not the checkpoint-time content `S`. -/
def CheckpointStartOk (init : Content) (recs : List LogRecord)
    (S : Content) : Prop :=
  ∀ k, (∀ r ∈ recs.drop (replayStart recs),
      ¬ committedUpdateFor recs r k) →
    contentLookup S k = contentLookup (committedStateFrom init recs) k

/-- Segment-level undo correctness: redo then per-key undo equals the
committed state at every key, at lookup level, under the D18
checkpoint certificate and the `SegConsistent` generation discipline. -/
theorem undoSeg_redoSeg_lookup_eq_committedStateFrom
    (init : Content) (recs seg : List LogRecord) (S base : Content)
    (hseg : seg = recs.drop (replayStart recs))
    (hok : DurableStateOk init recs base)
    (hcons : SegConsistent S seg)
    (hck : CheckpointStartOk init recs S)
    (k : Key) :
    contentLookup (undoSeg recs seg (redoSeg recs seg base)) k =
      contentLookup (committedStateFrom init recs) k := by
  have hcases := undoSeg_redoSeg_cases recs seg base S hcons k
  by_cases hkC : k ∈ segCommittedKeys recs seg
  · rw [lookup_undoSeg_of_committedKey recs seg (redoSeg recs seg base) hkC]
    exact redoSeg_lookup_of_segment_committed init recs seg base
      ⟨replayStart recs, hseg⟩
      ((mem_segCommittedKeys recs seg k).mp hkC)
  · by_cases hb : ∃ b, (k, b) ∈ firstBefores recs seg
    · obtain ⟨b, hbmem⟩ := hb
      rw [hcases.2.1 ⟨b, hbmem⟩ hkC]
      exact hck k (fun r hr hcuf =>
        hkC ((mem_segCommittedKeys recs seg k).mpr
          ⟨r, hseg.symm ▸ hr, hcuf⟩))
    · have hno : ∀ r ∈ seg, ¬ (r.type = .Update ∧ r.key = k) := by
        intro r hr hupd
        obtain ⟨ht, hk⟩ := hupd
        cases hcomm : committedIn recs r.txId with
        | true =>
          exact hkC ((mem_segCommittedKeys recs seg k).mpr
            ⟨r, hr, ⟨ht, hcomm, hk⟩⟩)
        | false =>
          have hmem : k ∈ (firstBefores recs seg).map Prod.fst :=
            (mem_firstBefores_keys recs seg k).mpr ⟨r, hr, ht, hcomm, hk⟩
          obtain ⟨e, he, hfst⟩ := List.mem_map.mp hmem
          exact hb ⟨e.2, by rw [← hfst]; exact he⟩
      rw [hcases.2.2 hkC (fun b hbmem => hb ⟨b, hbmem⟩)]
      exact hok.1 k (fun r hr => hno r (hseg.symm ▸ hr))

/-- Item 3 headline at `Model.recover` itself: normal recovery yields the
committed state of the valid prefix at every key, under `DurableStateOk`,
`SegConsistent`, and the explicit D18 checkpoint certificate. -/
theorem recover_lookup_eq_committedStateFrom
    (d : DurableState) (init S : Content)
    (hok : DurableStateOk init (decodeValidPrefix d.walBytes) d.dbContent)
    (hcons : SegConsistent S
      ((decodeValidPrefix d.walBytes).drop
        (replayStart (decodeValidPrefix d.walBytes))))
    (hck : CheckpointStartOk init (decodeValidPrefix d.walBytes) S)
    (k : Key) :
    contentLookup (recover d) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix d.walBytes)) k := by
  rw [recover_eq_undoSeg_redoSeg]
  exact undoSeg_redoSeg_lookup_eq_committedStateFrom init
    (decodeValidPrefix d.walBytes)
    ((decodeValidPrefix d.walBytes).drop
      (replayStart (decodeValidPrefix d.walBytes)))
    S d.dbContent rfl hok hcons hck k

-- ------------------------------------------------------------------
-- Item 4 — D8(b) rebuild.
-- ------------------------------------------------------------------

/-- The rebuild's honest precondition: every initial key whose value the
WAL-only fold does not reproduce is rewritten by a committed Update in
the prefix. (`rebuildFromLog` starts from a fresh empty tree, so it can
match a nonempty `init` only when the WAL covers that initial content.) -/
def RebuildCoversInit (init : Content) (recs : List LogRecord) : Prop :=
  ∀ k, contentLookup init k ≠ contentLookup (committedStateFrom [] recs) k →
    ∃ r ∈ recs, committedUpdateFor recs r k

/-- A committed fold in which no record fires for `k` leaves `k` at the
base value. -/
theorem committedStateFrom_lookup_of_no_committed
    (base : Content) (recs : List LogRecord) {k : Key}
    (h : ∀ r ∈ recs, ¬ committedUpdateFor recs r k) :
    contentLookup (committedStateFrom base recs) k = contentLookup base k := by
  unfold committedStateFrom
  exact lookup_foldl_applyCommitted_of_none recs k recs base h

/-- Item 4, lookup form: under `RebuildCoversInit`, the D8(b) rebuild
reaches the committed state of the valid prefix. -/
theorem recoverRebuild_lookup_eq_committedStateFrom
    (d : DurableState) (init : Content)
    (hcov : RebuildCoversInit init (decodeValidPrefix d.walBytes))
    (k : Key) :
    contentLookup (recoverRebuild d) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix d.walBytes)) k := by
  let recs := decodeValidPrefix d.walBytes
  by_cases hc : ∃ r ∈ recs, committedUpdateFor recs r k
  · obtain ⟨pre, r, suf, hdec, hcuf, hsuf⟩ :=
      exists_last_committedUpdateFor recs k recs hc
    have h1 := committedStateFrom_lookup_eq_of_last init recs k
      pre suf r hdec hcuf hsuf
    have h2 := committedStateFrom_lookup_eq_of_last ([] : Content) recs k
      pre suf r hdec hcuf hsuf
    unfold recoverRebuild
    show contentLookup (committedStateFrom [] recs) k =
      contentLookup (committedStateFrom init recs) k
    rw [h1, h2]
  · have hnone : ∀ r ∈ recs, ¬ committedUpdateFor recs r k :=
      fun r hr hcu => hc ⟨r, hr, hcu⟩
    have hbase : contentLookup (committedStateFrom [] recs) k = none := by
      rw [committedStateFrom_lookup_of_no_committed [] recs hnone]
      rfl
    have hinit : contentLookup init k = none := by
      by_cases heq : contentLookup init k =
          contentLookup (committedStateFrom [] recs) k
      · rw [heq, hbase]
      · exact absurd (hcov k heq) hc
    unfold recoverRebuild
    show contentLookup (committedStateFrom [] recs) k =
      contentLookup (committedStateFrom init recs) k
    rw [committedStateFrom_lookup_of_no_committed [] recs hnone,
      committedStateFrom_lookup_of_no_committed init recs hnone, hinit]
    rfl

/-- `RebuildCoversInit` is automatic for the code's empty initial content:
the WAL-only fold needs no help from `init`. -/
theorem rebuildCoversInit_nil (recs : List LogRecord) :
    RebuildCoversInit [] recs := by
  intro k hne
  by_cases hc : ∃ r ∈ recs, committedUpdateFor recs r k
  · exact hc
  · have hnone : ∀ r ∈ recs, ¬ committedUpdateFor recs r k :=
      fun r hr hcu => hc ⟨r, hr, hcu⟩
    have hbase : contentLookup (committedStateFrom [] recs) k = none := by
      rw [committedStateFrom_lookup_of_no_committed [] recs hnone]
      rfl
    exact absurd (by rw [hbase]; rfl : contentLookup ([] : Content) k =
      contentLookup (committedStateFrom [] recs) k) hne

/-- Item 4 headline (definitional form): the D8(b) rebuild is the full
committed replay from offset 0 into empty content. -/
theorem recoverRebuild_eq_committedStateFrom_empty (d : DurableState) :
    recoverRebuild d = committedStateFrom [] (decodeValidPrefix d.walBytes) :=
  rfl

/-- Item 4, lookup form with empty initial content (the code's rebuild
assumption: the WAL holds the database's whole history). -/
theorem recoverRebuild_lookup_eq_committedStateFrom_nil
    (d : DurableState) (k : Key) :
    contentLookup (recoverRebuild d) k =
      contentLookup (committedStateFrom []
        (decodeValidPrefix d.walBytes)) k :=
  recoverRebuild_lookup_eq_committedStateFrom d [] (rebuildCoversInit_nil _) k

/-- Item 4, exact form when `init = []`. -/
theorem recoverRebuild_eq_committedStateFrom_of_init_empty
    (d : DurableState) (init : Content) (hinit : init = []) :
    recoverRebuild d = committedStateFrom init (decodeValidPrefix d.walBytes) := by
  subst init
  rfl

-- ------------------------------------------------------------------
-- Item 5 — Theorem B assembly (lookup level).
-- ------------------------------------------------------------------

/-- Theorem B at lookup level, both conjuncts, with the honest hypothesis
set: `DurableStateOk`, `SegConsistent`, the D18 checkpoint certificate,
and `RebuildCoversInit` for the general (possibly nonempty) `init`. -/
theorem theoremB_lookup
    (init : Content) (tr : List Label) (s : State)
    (_hexec : Execution (initialState init) tr s)
    (S : Content)
    (hok : DurableStateOk init
      (decodeValidPrefix (durableOf s).walBytes)
      (durableOf s).dbContent)
    (hcons : SegConsistent S
      ((decodeValidPrefix (durableOf s).walBytes).drop
        (replayStart (decodeValidPrefix (durableOf s).walBytes))))
    (hck : CheckpointStartOk init
      (decodeValidPrefix (durableOf s).walBytes) S)
    (hcov : RebuildCoversInit init
      (decodeValidPrefix (durableOf s).walBytes)) :
    (∀ k, contentLookup (recover (durableOf s)) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix (durableOf s).walBytes)) k) ∧
    (∀ k, contentLookup (recoverRebuild (durableOf s)) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix (durableOf s).walBytes)) k) := by
  refine ⟨fun k => recover_lookup_eq_committedStateFrom
      (durableOf s) init S hok hcons hck k,
    fun k => recoverRebuild_lookup_eq_committedStateFrom
      (durableOf s) init hcov k⟩

/-- Theorem B at lookup level for the code's rebuild setting (`init = []`):
both the normal recovery and the D8(b) rebuild reach the committed state. -/
theorem theoremB_lookup_nil
    (tr : List Label) (s : State)
    (_hexec : Execution (initialState []) tr s)
    (S : Content)
    (hok : DurableStateOk [] (decodeValidPrefix (durableOf s).walBytes)
      (durableOf s).dbContent)
    (hcons : SegConsistent S
      ((decodeValidPrefix (durableOf s).walBytes).drop
        (replayStart (decodeValidPrefix (durableOf s).walBytes))))
    (hck : CheckpointStartOk []
      (decodeValidPrefix (durableOf s).walBytes) S) :
    (∀ k, contentLookup (recover (durableOf s)) k =
      contentLookup (committedStateFrom []
        (decodeValidPrefix (durableOf s).walBytes)) k) ∧
    (∀ k, contentLookup (recoverRebuild (durableOf s)) k =
      contentLookup (committedStateFrom []
        (decodeValidPrefix (durableOf s).walBytes)) k) :=
  theoremB_lookup [] tr s _hexec S hok hcons hck
    (rebuildCoversInit_nil _)

-- ------------------------------------------------------------------
-- Falsification: `Model.TheoremB`'s literal list equality is false.
-- ------------------------------------------------------------------

/-- A concrete nonempty initial content. -/
def cKey : Key := ⟨#[1]⟩
def cVal : Value := ⟨#[2]⟩
def cInit : Content := [(cKey, cVal)]

/-- The empty byte string has no decodable record. -/
theorem decodeValidPrefix_empty : decodeValidPrefix ByteArray.empty = [] := rfl

/-- FALSIFICATION (per the project protocol): `Model.TheoremB` as stated
with `Content` list equality is FALSE. With an empty WAL and a nonempty
`init`, `DurableStateOk` holds and normal recovery returns `init`, but
the D8(b) rebuild from empty content returns `[]` while the target is
`init`. The true statements are the lookup-level assembly above; the
exact list equality would require canonicalizing `Content`
(uniqueness/order), which the model deliberately does not build in. -/
theorem theoremB_not_holds : ¬ Model.TheoremB := by
  intro hB
  have hexec : Execution (initialState cInit) [] (initialState cInit) :=
    Execution.nil
  have hok : DurableStateOk cInit
      (decodeValidPrefix (durableOf (initialState cInit)).walBytes)
      (durableOf (initialState cInit)).dbContent := by
    simp [DurableStateOk, committedStateFrom, durableOf, initialState,
      walBytesOf, decodeValidPrefix_empty]
  have hconj := hB cInit [] (initialState cInit) hexec hok
  have hrebuild := hconj.2
  simp [recoverRebuild, committedStateFrom, durableOf, initialState,
    walBytesOf, decodeValidPrefix_empty, cInit] at hrebuild

/-! ## The adopted form of Theorem B (Ryo, 2026-11-30)

`Model.TheoremB`'s literal `Content` list equality is false
(`theoremB_not_holds`). Ryo adopted the lookup-level restatement as
Theorem B: for every execution and crash point, under the durable
state discipline and the two named certificates, both recovery paths
agree with the committed prefix state at every key. The four
hypotheses are the honest boundary: `DurableStateOk` and
`SegConsistent` are the model/discipline facts owed to the Stage 5/6
refinement, `CheckpointStartOk` is the D18 checkpoint certificate, and
`RebuildCoversInit` is the rebuild-coverage condition (automatic when
the DB was created empty, `init = []`). -/

/-- **Theorem B, adopted form** (Ryo, 2026-11-30): recovery (from the
last checkpoint) and D8(b) rebuild (from offset 0) both agree with the
committed prefix state at every key, under the named hypotheses. -/
def TheoremBAdopted : Prop :=
  ∀ (init : Content) (tr : List Label) (s : State) (S : Content),
    Execution (initialState init) tr s →
    ∀ (_hok : DurableStateOk init
        (decodeValidPrefix (durableOf s).walBytes)
        (durableOf s).dbContent),
    ∀ (_hcons : SegConsistent S
        ((decodeValidPrefix (durableOf s).walBytes).drop
          (replayStart (decodeValidPrefix (durableOf s).walBytes)))),
    ∀ (_hck : CheckpointStartOk init
        (decodeValidPrefix (durableOf s).walBytes) S),
    ∀ (_hcov : RebuildCoversInit init
        (decodeValidPrefix (durableOf s).walBytes)),
    (∀ k, contentLookup (recover (durableOf s)) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix (durableOf s).walBytes)) k) ∧
    (∀ k, contentLookup (recoverRebuild (durableOf s)) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix (durableOf s).walBytes)) k)

/-- **Theorem B holds in its adopted form** — the assembly is
`theoremB_lookup`, with the hypotheses taken exactly as the adopted
statement passes them. No hypothesis is discharged here; the four are
the Stage 5/6 obligations named in the module header. -/
theorem theoremB_adopted : TheoremBAdopted := by
  intro init tr s S hexec hok hcons hck hcov
  exact theoremB_lookup init tr s hexec S hok hcons hck hcov

end JomoDB.Proofs

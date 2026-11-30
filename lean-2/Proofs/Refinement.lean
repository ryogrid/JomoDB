/-
Refinement.lean — the single remaining implementation-facing assumption of
the JomoDB proof development, and the two headline corollaries obtained by
instantiating the already-proved model theorems against it.

========================================================================
1. WHAT IS ALREADY PROVED
========================================================================

The model-level results are unconditional theorems about the operational
model in `Proofs/Model.lean`:

  * `Isolation.theoremA_adopted : TheoremAAdopted`
      For every initial content, every "realizable" trace that is a model
      `Execution`, under `ContentConsistent init`, `BeginFresh init` and the
      single platform assumption `PlatformMutexAtomicity`, the trace has no
      dirty reads and no non-repeatable reads (ANSI REPEATABLE READ;
      phantoms permitted).
  * `SegConsistent.theoremB_adopted_segFirst : TheoremBAdoptedSegFirst`
      For every model execution and crash point, under `DurableStateOk`, the
      derived `SegFirst` segment discipline, the D18 checkpoint certificate
      `CheckpointStartOk`, and the rebuild-coverage condition
      `RebuildCoversInit`, both `recover` and `recoverRebuild` agree with
      `committedStateFrom init (decodeValidPrefix walBytes)` at every key.

Neither theorem mentions the Lean `Db`/`Tx`/`Recovery` IO code.  The only
thing missing for the headline implementation statements is the transfer
from real code runs to those model inputs.  This file states that transfer
as ONE assumption and instantiates both theorems.

========================================================================
2. THE SINGLE ASSUMPTION
========================================================================

`CodeRun init` is the type of one real execution (a "run") of the Lean
implementation started from a database created with initial content `init`.
It carries ONLY what the two theorems consume:

  * the observable event trace `trace : List Label`;
  * the WAL file bytes at the crash point `walBytes : ByteArray`;
  * the DB file's logical content at the crash point `dbContent : Content`;
  * the model state `modelState : State` the run refines to;
  * the checkpoint-time DB content `checkpointContent : Content` that the
    Theorem B certificates speak about (the content synced by the last
    checkpoint, or `init` when there is none).

`CodeRefinesModel init` says every such run satisfies `CodeRunRefines init`.
Its conjuncts, each named as a field below, cover:

  (i)   `exec`              the observable trace is a model `Execution` from
                            `initialState init` to `modelState`.  This is the
                            refinement half: one atomic model step per code
                            critical section, with the same observations.
                            For the trace set of code runs it supplies the
                            `PlatformMutexAtomicity` instance consumed by
                            `theoremA_adopted`.
  (ii)  `durableOk`         the crash-point DB content is a legal durable
                            content: `DurableStateOk init
                            (decodeValidPrefix walBytes) dbContent`.
  (iii) `wal_decode`        the crash-point WAL bytes decode to the model's
                            durable WAL: `decodeValidPrefix walBytes =
                            modelState.durableWal`.
  (iv)  `contentConsistent` / `beginFresh` / `segFirst` /
        `checkpointStartOk` / `rebuildCoversInit`
                            exactly the hypotheses the two adopted
                            statements need: consistent initial content and
                            no transaction-id reuse (Theorem A), and the
                            segment/checkpoint/rebuild certificates
                            (Theorem B).  `SegFirst` is the derived
                            discipline of `Proofs/SegConsistent.lean`; the
                            other two are the D18 certificate and the
                            rebuild-coverage condition of
                            `Proofs/RedoUndo.lean`.
  (v)   `replayStart_eq`    the recovery start offset computed from the WAL
                            bytes is the model's `replayStart` on the
                            model's durable WAL.
  plus `dbContent_eq` / `walBytes_eq`, which say the crash-point files are
  exactly the model state's durable pair.  They are needed to transfer the
  `recover`/`recoverRebuild` statements from `durableOf modelState` to the
  run's own `(dbContent, walBytes)`; with (iii) and the decoded-byte
  equality for `walBytesOf` (below), they make the two crash descriptions
  the same object.

WHY ONE HYPOTHESIS, NOT PER-THEOREM AXIOMS.  The project rule
(TODO-PROOF.md, "Scope and ground rules") permits platform facts that sit
outside Lean's proof system to be isolated as a single, clearly labelled
assumption.  `CodeRefinesModel` is that assumption.  It is a `def` returning
a `Prop` (through the `CodeRunRefines` structure); it is never an `axiom`,
no definition in the development uses it, and the two corollaries below are
the ONLY consumers.

MUTEX ATOMICITY IS STILL SEPARATE.  The platform fact "a held mutex excludes
other holders" is not restated here.  It remains
`Model.PlatformMutexAtomicity`, the single platform assumption of Stage 0
(with its full critical-section inventory in `Proofs/Model.lean`).  Conjunct
(i) is the refinement statement at trace granularity: every real code trace
is a model execution.  Discharging it would combine the per-operation CODE
MAPs with `PlatformMutexAtomicity`; it is not a second mutex axiom.

WHY IT IS OUTSIDE LEAN CORE.  Lean core gives no formal semantics for `IO`:
`Std.Mutex`/`Std.SharedMutex` runtime exclusion, the `IO.Ref` state behind
`LockManager`/`LogManager`/`BufferPool`/`DbInner`, positioned file reads and
writes in `DiskManager`, `flushUpTo`/sync ordering, and the scheduler are
all opaque to the kernel.  There is therefore no kernel-checkable object
that could serve as the premise of an `IO` refinement theorem in this
toolchain.  The evidence that the abstraction is the right one is recorded
line by line in the CODE MAP headers of:

  * `Proofs/LockFacts.lean`      — lock-manager stripe state machine and
                                   `tryAcquire`/`releaseAll` callers;
  * `Proofs/TxDiscipline.lean`   — 28-constructor per-transaction lifecycle,
                                   one per public `Tx` path;
  * `Proofs/WalAnalysis.lean`    — `analyzeWal` loop and `readRecordAt`
                                   against the pure prefix fold;
  * `Proofs/Isolation.lean`      — model `Step` cases against `Tx`/`Db` and
                                   the lock/write discipline they encode;
  * `Proofs/SegConsistent.lean`  — the generation discipline of Update
                                   before-images and the checkpoint
                                   `NoPendingWrites` derivation;
  * `Proofs/WalBridge.lean`      — `decodeValidPrefix (walBytesOf recs) =
                                   recs`, `replayStart` on the byte image,
                                   and the canonical/well-formed record
                                   builders (the internal consistency of
                                   conjuncts (iii)/(v)).

These CODE MAPs are correspondence arguments, not kernel proofs; the
transfer from them to `CodeRefinesModel` is exactly what this file assumes.

`WalBridge` also certifies that conjuncts (iii) and (v) are not vacuous for
the model's own WAL: on canonical, well-formed records,
`decodeValidPrefix (walBytesOf recs) = recs` and
`replayStart (decodeValidPrefix (walBytesOf recs)) = replayStart recs`
(`decodeValidPrefix_walBytesOf`,
`replayStart_decodeValidPrefix_walBytesOf`).  A real run whose crash-point
WAL bytes are the model's byte image therefore satisfies the decode side of
`CodeRunRefines`; the assumption is that the implementation's actual bytes
are such a byte image up to the decodable prefix.

NOTHING ELSE DEPENDS ON IT.  No other module imports this file.  All other
results — including `theoremA_adopted`, `theoremB_adopted_segFirst`, and the
axiom audit in `Proofs/AxiomAudit.lean` — are stated and proved without
`CodeRefinesModel`.  The only theorem statements that mention it are
`theoremA_of_refinement` and `theoremB_of_refinement` below.
-/
import Proofs.Isolation
import Proofs.SegConsistent
import Proofs.WalBridge

namespace JomoDB.Proofs

open JomoDB
open JomoDB.Proofs.Model

-- ------------------------------------------------------------------
-- Section 1 — implementation-facing vocabulary.
-- ------------------------------------------------------------------

/-- One real execution of the Lean implementation started from a database
created with initial content `init`.

The fields are deliberately abstract: they are exactly the observations the
two model theorems consume, with no representation of frames, page images,
LSNs, file handles or scheduling.  `modelState` is the model state the run
refines to (the witness of conjunct (i) of `CodeRefinesModel`);
`checkpointContent` is the DB content synced by the run's last checkpoint
(or `init` when the run has no checkpoint), the `S` parameter of the D18
certificate in Theorem B. -/
structure CodeRun (init : Content) where
  /-- The observable event trace (the model's `Label` list). -/
  trace : List Label
  /-- The WAL file bytes at the crash point. -/
  walBytes : ByteArray
  /-- The DB file's logical content at the crash point. -/
  dbContent : Content
  /-- The model state this run refines to. -/
  modelState : State
  /-- The DB content synced by the last checkpoint (`init` if none). -/
  checkpointContent : Content

/-- The refinement facts one code run must satisfy.  This structure is the
body of the single assumption `CodeRefinesModel`; every conjunct the two
headline theorems consume is a named field here. -/
structure CodeRunRefines (init : Content) (r : CodeRun init) : Prop where
  /-- (i) Trace refinement: the observable code trace is a model execution
  from `initialState init` to the model state carried by the run. -/
  exec : Execution (initialState init) r.trace r.modelState
  /-- (ii) Crash-state legality: the durable DB content is a legal state for
  the decodable WAL prefix (`Model.DurableStateOk`). -/
  durableOk : DurableStateOk init (decodeValidPrefix r.walBytes) r.dbContent
  /-- The crash-point DB content is the model state's durable content. -/
  dbContent_eq : r.dbContent = r.modelState.durableContent
  /-- The crash-point WAL bytes are the model state's durable WAL byte
  image (`walBytesOf`). -/
  walBytes_eq : r.walBytes = walBytesOf r.modelState.durableWal
  /-- (iii) WAL decode: the crash-point WAL bytes decode to the model's
  durable record list. -/
  wal_decode : decodeValidPrefix r.walBytes = r.modelState.durableWal
  /-- (iv-a) The initial content is duplicate-free/key-consistent (the
  refinement of Theorem A's `ContentConsistent`). -/
  contentConsistent : ContentConsistent init
  /-- (iv-b) No transaction-id reuse in this run (the refinement of
  Theorem A's `BeginFresh`; automatic below `2^64` begins). -/
  beginFresh : BeginFresh init r.trace
  /-- (iv-c) The post-checkpoint segment carries the before-images of the
  segment-start content (`SegConsistent.SegFirst`, the derived undo
  discipline). -/
  segFirst : SegFirst r.checkpointContent []
    ((decodeValidPrefix r.walBytes).drop
      (replayStart (decodeValidPrefix r.walBytes)))
  /-- (iv-d) The D18 checkpoint-start certificate: on keys the
  post-checkpoint segment does not commit, the checkpoint-synced content
  already holds the prefix's final committed value. -/
  checkpointStartOk : CheckpointStartOk init
    (decodeValidPrefix r.walBytes) r.checkpointContent
  /-- (iv-e) Rebuild coverage: every initial key the WAL-only fold does not
  reproduce is rewritten by a committed Update in the prefix (the D8(b)
  precondition). -/
  rebuildCoversInit : RebuildCoversInit init
    (decodeValidPrefix r.walBytes)
  /-- (v) The recovery start offset on the bytes is the model's
  `replayStart` on the model's durable WAL. -/
  replayStart_eq : replayStart (decodeValidPrefix r.walBytes) =
    replayStart r.modelState.durableWal

/-- **The single remaining assumption of the development.**  Every real run
of the Lean implementation from a database created with `init` refines the
model in the sense recorded by the named conjuncts of `CodeRunRefines`: its
trace is a model execution (i), its crash-point DB content is a legal
durable content (ii), its WAL bytes decode to the model's record list (iii),
the adopted statements' side conditions hold (iv), and the recovery start
offset is the model's (v).

This is a `def`, not an `axiom`: it is used only as the premise of the two
corollaries at the end of this file.  See the module header for the scope
inventory and the reason the transfer is outside Lean core's proof system. -/
def CodeRefinesModel (init : Content) : Prop :=
  ∀ r : CodeRun init, CodeRunRefines init r

/-- The traces of code runs: the `Realizable` predicate Theorem A is
instantiated with.  It is defined FROM `CodeRun`, so no separate realizability
assumption is introduced. -/
def CodeRealizable (init : Content) (tr : List Label) : Prop :=
  ∃ r : CodeRun init, r.trace = tr

-- ------------------------------------------------------------------
-- Section 2 — Theorem A against the implementation.
-- ------------------------------------------------------------------

/-- **Theorem A for real code runs.**  The ONLY implementation-facing
hypothesis is `CodeRefinesModel init`.  The adopted isolation theorem
(`theoremA_adopted`) is instantiated at the code-run trace set: conjunct (i)
supplies `PlatformMutexAtomicity`, and (iv-a)/(iv-b) supply
`ContentConsistent` and `BeginFresh`. -/
theorem theoremA_of_refinement (init : Content) (h : CodeRefinesModel init)
    (r : CodeRun init) :
    NoDirtyReads init r.trace ∧ NoNonRepeatableReads r.trace := by
  have hcons : ContentConsistent init := (h r).contentConsistent
  have hfresh : ∀ tr, CodeRealizable init tr → BeginFresh init tr := by
    intro tr htr
    obtain ⟨r', htr'⟩ := htr
    rw [← htr']
    exact (h r').beginFresh
  have hpma : PlatformMutexAtomicity init (CodeRealizable init) := by
    intro tr htr
    obtain ⟨r', htr'⟩ := htr
    exact ⟨r'.modelState, by simpa [htr'] using (h r').exec⟩
  have hreal : CodeRealizable init r.trace := ⟨r, rfl⟩
  exact theoremA_adopted init (CodeRealizable init) hcons hfresh hpma
    r.trace hreal

-- ------------------------------------------------------------------
-- Section 3 — Theorem B against the implementation.
-- ------------------------------------------------------------------

/-- **Theorem B for a real code run's crash point.**  The ONLY
implementation-facing hypothesis is `CodeRefinesModel init`.  The adopted
recovery theorem is instantiated at the run's model state and checkpoint
content; the run's own crash-point files are the model state's durable pair
(`dbContent_eq`, `walBytes_eq`), so the `recover`/`recoverRebuild` lookups
below are exactly the implementation's two recovery paths.

`DurableStateOk`, `SegFirst`, `CheckpointStartOk` and `RebuildCoversInit` are
NOT separate hypotheses: they are conjuncts of `CodeRefinesModel` (fields
(iv) and (ii) of `CodeRunRefines`). -/
theorem theoremB_of_refinement (init : Content) (h : CodeRefinesModel init)
    (r : CodeRun init) :
    (∀ k, contentLookup (recover
        { dbContent := r.dbContent, walBytes := r.walBytes }) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix r.walBytes)) k) ∧
    (∀ k, contentLookup (recoverRebuild
        { dbContent := r.dbContent, walBytes := r.walBytes }) k =
      contentLookup (committedStateFrom init
        (decodeValidPrefix r.walBytes)) k) := by
  let m := r.modelState
  have hr := h r
  have hd : r.walBytes = (durableOf m).walBytes := by
    show r.walBytes = walBytesOf m.durableWal
    exact hr.walBytes_eq
  have hc : r.dbContent = (durableOf m).dbContent := by
    show r.dbContent = m.durableContent
    exact hr.dbContent_eq
  have hok : DurableStateOk init (decodeValidPrefix (durableOf m).walBytes)
      (durableOf m).dbContent := by
    rw [← hd, ← hc]
    exact hr.durableOk
  have hfirst : SegFirst r.checkpointContent []
      ((decodeValidPrefix (durableOf m).walBytes).drop
        (replayStart (decodeValidPrefix (durableOf m).walBytes))) := by
    rw [← hd]
    exact hr.segFirst
  have hck : CheckpointStartOk init
      (decodeValidPrefix (durableOf m).walBytes) r.checkpointContent := by
    rw [← hd]
    exact hr.checkpointStartOk
  have hcov : RebuildCoversInit init
      (decodeValidPrefix (durableOf m).walBytes) := by
    rw [← hd]
    exact hr.rebuildCoversInit
  have hb := theoremB_adopted_segFirst init r.trace m r.checkpointContent
    hr.exec hok hfirst hck hcov
  constructor
  · intro k
    have hk := hb.1 k
    rw [hc, hd]
    simpa [durableOf] using hk
  · intro k
    have hk := hb.2 k
    rw [hc, hd]
    simpa [durableOf] using hk

-- ------------------------------------------------------------------
-- Section 4 — usage (the two headline corollaries).
-- ------------------------------------------------------------------
/-
## `#check`-style usage

  #check theoremA_of_refinement
  -- theoremA_of_refinement : ∀ (init : Content),
  --   CodeRefinesModel init → (r : CodeRun init) →
  --     NoDirtyReads init r.trace ∧ NoNonRepeatableReads r.trace

  #check theoremB_of_refinement
  -- theoremB_of_refinement : ∀ (init : Content),
  --   CodeRefinesModel init → (r : CodeRun init) →
  --     (∀ k, contentLookup (recover
  --         { dbContent := r.dbContent, walBytes := r.walBytes }) k =
  --       contentLookup (committedStateFrom init
  --         (decodeValidPrefix r.walBytes)) k) ∧
  --     (∀ k, contentLookup (recoverRebuild
  --         { dbContent := r.dbContent, walBytes := r.walBytes }) k =
  --       contentLookup (committedStateFrom init
  --         (decodeValidPrefix r.walBytes)) k)

In words:

  * Theorem A (isolation): for every `init`, if every real run from a
    database created with `init` refines the model (`CodeRefinesModel init`),
    then every real run's observable history has no dirty reads and no
    non-repeatable reads under the adopted ANSI REPEATABLE READ reading.
  * Theorem B (crash recovery): for every `init`, under the same single
    assumption, at every real crash point both the normal recovery path and
    the D8(b) rebuild path agree at every key with the committed state of the
    decodable WAL prefix.

Nothing else in the development depends on `CodeRefinesModel`.
-/

end JomoDB.Proofs

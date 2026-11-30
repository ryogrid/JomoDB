# JomoDB formal proofs — plan and progress

Checkbox task list for the proof development. Work proceeds in
small verified increments: a task is checked only when its theorems
compile under `lake build` with no `sorry` and the full test suite
(`jomodb-test`) still passes. The axiom audit
(`Proofs/AxiomAudit.lean`, `#print axioms` on the headline
theorems) is re-run every round and its result recorded here.

## Scope and ground rules

- **What the theorems are about.** The Lean implementation in
  `JomoDB/` is the executable semantics of JomoDB, and every proof
  is a proof about that code. Transfer to the C++ implementation
  rests on the verified correspondence recorded in `PORTING.md`
  (byte-identical DB/WAL files for identical sessions, each
  implementation opens and recovers the other's files); the proofs
  do not re-verify that correspondence.
- **Derive, don't assume.** Statements must be derived from the
  implementation's actual behaviour. No overly arbitrary axioms or
  preconditions. Platform facts that genuinely sit outside Lean's
  proof system are isolated as single, clearly labelled assumptions
  (see risk (2)), never as per-property axioms.
- **Falsification protocol.** If a claim as stated is false for the
  implementation, do not silently weaken it: produce an executable
  counterexample, prove the strongest true restatement, and flag it
  here and in the round report for Ryo's decision.

## Headline goals

- **Theorem A (isolation).** For any number of threads issuing
  arbitrary transactions against JomoDB (Begin always issued;
  Commit/Rollback may or may not be called), the observable
  behaviour satisfies REPEATABLE READ-equivalent isolation.
- **Theorem B (crash recovery).** For a machine crash at any
  point, recovery restores the state as of the point up to which
  the log remained intact (the last checkpoint position, or the
  startup point).

## Open risks recorded for the statement-formalization stage

These are recorded, not resolved; resolving them is Stage 0 work
and Ryo decides any that change the meaning of the goals.

1. **The exact meaning of "REPEATABLE READ-equivalent".**
   `ScanRange` takes shared locks only on the keys it returns
   (Tx.lean, F4), so phantom inserts by concurrent transactions
   are not excluded by the key-lock discipline. ANSI REPEATABLE
   READ (which permits phantoms) is therefore likely the strongest
   true reading; a phantom-free (serializable-read) reading is
   expected to be false, in which case Stage 0 must exhibit the
   counterexample execution and adopt the ANSI reading explicitly.
   RESOLVED BY EVIDENCE (round 2, 2026-11-30): the phantom is
   real — see the Stage 0 phantom item below for the pinned
   counterexample execution. The ANSI reading is adopted in
   `Proofs/Model.lean` (`TheoremA`). CONFIRMED BY RYO
   (2026-11-30): Ryo explicitly accepted the ANSI REPEATABLE
   READ reading of Theorem A (phantoms permitted); the
   round-2 "adopted, pending confirmation" flag is discharged.
2. **Multithreading semantics.** Exclusion in the implementation
   comes from `Std.Mutex` / `Std.SharedMutex`, whose semantics sit
   outside Lean's proof system (the same situation as the JisakuDB
   Stage B/C work). The plan isolates this as ONE platform
   assumption — a held mutex excludes other holders of the same
   mutex — and proves everything above it (the lock-manager state
   machine, the Tx lock discipline, the interleaving model) from
   the code.
3. **CRC-32C.** Recovery theorems are relative to the decodable
   valid prefix: a record either decodes and CRC-verifies or the
   prefix ends there. That is the formal content of "the point up
   to which the log remained intact". No probabilistic claim of
   the form "CRC detects all corruption" is made or needed.
4. **The I1-I4 predicate's exact form (raised round 12, resolved).**
   `TreeInv` as first written was over-strong in `i3_link` (it
   demanded the right-link target's routed high equal the page's
   own, which the checker never requires and a post-split state
   cannot satisfy) and under-specified in `i2_range` (leaf keys
   only, so internal separator keys could fall outside the routed
   range and the leaf chain's `ChainInv` failed). RESOLVED
   (2026-11-30): the canonical predicate is `TreeInvW` (checker-
   faithful I3) together with `PageRanges` (the design's full I2),
   adopted on evidence and confirmed by Ryo; `TreeInv` remains as
   the recorded checker-side core with the `treeInv_to_weak`
   bridge.
5. **The literal form of Theorem B (raised round 13, decision
   requested).** `Model.TheoremB` as first written is FALSE
   (`Proofs/RedoUndo.theoremB_not_holds`): its D8(b) conjunct
   demands `recoverRebuild d = committedStateFrom init recs` as a
   `Content` list equality for arbitrary `init`, but rebuild
   replays from offset 0 into EMPTY content. `init` in the model is
   the startup content, whereas the rebuild path is only meaningful
   when the WAL spans the DB's whole life, i.e. when the DB was
   created empty (`Open.lean`'s `writeFreshFile`). The strongest
   true form is at the LOOKUP level (`theoremB_lookup`, with
   `init = []` where the rebuild conjunct is needed), which needs
   four named hypotheses (`DurableStateOk`, `SegConsistent`,
   `CheckpointStartOk`, `RebuildCoversInit`) — the last two being
   the D18 certificate and the rebuild-coverage condition.
   RESOLVED (2026-11-30): adopted as `TheoremBAdopted`
   (`theoremB_adopted` in `Proofs/RedoUndo.lean`), on evidence and
   confirmed explicitly by Ryo; the literal form remains as the
   refuted `Model.TheoremB`.
6. **The literal form of Theorem A (raised round 18, decision
   requested).** `Model.TheoremA` as first written is FALSE
   (`Proofs/Isolation.theoremA_literal_false`): `init : Content` is
   an unconstrained association LIST, so a duplicate-key initial
   content lets a scan return two values for one key while
   `readExpected` prescribes one. A second gap: `TxId = UInt64` with
   `Step.begin`'s `+1` admits id reuse after `2^64` begins. The
   adopted form `TheoremAAdopted` (`theoremA_adopted`) adds
   `ContentConsistent init` (every real tree content satisfies it)
   and `BeginFresh` (automatic below `2^64` begins); the ANSI
   repeatable-read reading and the phantom boundary are unchanged.
   RESOLVED (2026-12-01): adopted as `TheoremAAdopted`
   (`theoremA_adopted` in `Proofs/Isolation.lean`) and CONFIRMED BY
   RYO; the literal form remains as the refuted `Model.TheoremA`.
7. **The IO refinement (raised round 24, resolved by isolation).**
   Lean core has no formal semantics for `IO`, so "the executable
   implementation's runs follow the model" cannot be a theorem in
   this logic. Per the ground rule, it is isolated as ONE labelled
   premise, `Refinement.CodeRefinesModel` (a `def`, never an
   `axiom`), whose conjuncts name each fact the assembly consumes
   (model execution of the trace, `DurableStateOk`, WAL decode,
   content canonicality, id freshness, `SegFirst`,
   `CheckpointStartOk`, `RebuildCoversInit`, replay start). The
   evidence for it is the per-file CODE MAPs; nothing else in the
   development depends on it.

## Implementation-visibility note (round 1)

Lean's `private` is per-module and proofs live in their own
modules, so the Stage 1 proofs could not unfold the codec helpers
at all while they were `private`. Round 1 therefore dropped the
`private` marker from the codec helpers in `JomoDB/LogRecord.lean`
(`pushU16/32/64`, `pushBytes`, `pushImage`, `readU8/16/64`,
`readTake`, `readImage`) and from the page-format constants in
`JomoDB/Page.lean` (the header offsets, `flagInitialized`,
`pageChecksum`, `metaChecksumOff`). This is a visibility-only
change: no definition body changed, no behaviour changed, the C++
original (whose counterparts are file-static functions) is
untouched. The remaining `private` helpers in `Page.lean`
(`slotsBegin`, `slotOffset`, `writeSlot`, `cellSizeAt`,
`insertCell`) will need the same treatment when Stage 2 reaches
cell-level page proofs.

Round 2 (2026-11-30): those five helpers in `JomoDB/Page.lean`
(`slotsBegin`, `slotOffset`, `writeSlot`, `cellSizeAt`,
`insertCell`) had `private` dropped for the Stage 1 cell-level
proofs — again visibility only, verified by diff to be exactly
those five removals, no body changes.

Round 3 (2026-11-30): no `private` removals in any
implementation file — all proof work unfolded what Rounds 1–2
had already de-privatized. (One non-removal recorded in
`Proofs/LsnWal.lean`'s header: `DbInner.freshMeta` in
`Open.lean` is `private`, so the D8(b) rebuild seed is stated
over the expression `maxTxIdOf recs + 1` it is applied to,
not over `freshMeta` itself.)

## Environment notes (round 1, for future proof work)

- Lean core only: the package has no Batteries/Mathlib dependency.
  `import Lean` is available for metaprogramming.
- This toolchain has no `norm_num` tactic and no
  `nth_rewrite`/`conv_lhs`; occurrence rewriting is
  `rw (occs := .pos [k]) [h]`. `omega` and `decide` are available;
  `decide` only discharges small computations — `crc32c` does not
  kernel-reduce (its table-driven `forIn` loop gets stuck), so the
  CRC test vector `crc32c "123456789" = 0xE3069283` is NOT proved
  by `decide`; see the Stage 1 CRC tasks for its status.
- Range loops (`for i in [0:len]`) are `Std.Legacy.Range.forIn`;
  the working route to induction is
  `Std.Legacy.Range.forIn_eq_forIn_range'` (simp) followed by the
  `List.forIn'_pure_yield_eq_foldl` family, turning loops into
  `List.foldl` over `List.range'`, then `List.range_succ` /
  `List.foldl_append` induction.
- UInt byte split/join identities do not yield to `omega`
  (it does not decompose `Nat.lor`); the working route is
  `Nat.eq_of_testBit_eq` with `Nat.testBit_or`,
  `Nat.testBit_shiftLeft`, `Nat.testBit_two_pow_mul_add`,
  `Nat.testBit_lt_two_pow`. Bytecode-level facts are collected in
  `Proofs/Bytes.lean`.
- Round 5 tooling notes from the Stage 3 work, for future proof
  workers: this core has no `by_contra` (use `by_cases`);
  `if_pos`/`if_neg` are deprecated, use `ite_eq_left`/
  `ite_eq_right` (same signatures); `induction ...
  generalizing` over an implicit variable yields an implicit-∀
  IH (apply as `ih (s := ...)`).
- Round 8 tooling note from the Cluster B work: bare tactics
  sequenced after a multi-goal `by_cases … <;> …` chain silently
  do not execute in this toolchain (reproduced in isolation;
  no error, goals just remain). Workarounds: `·` bullets (the
  repo's existing pattern), `all_goals`, or folding follow-ups
  inside the final `<;>` operand.

## Stage 0 — Statement formalization

- [x] Operational model of execution: thread interleavings at the
      granularity the mutexes make atomic (each `Std.Mutex` /
      `Std.SharedMutex` critical section in Db/Tx/BufferPool/
      LogManager/LockManager code is one step); state = DbInner
      components + file contents.
      Round 2: `Proofs/Model.lean` — `State` (content incl.
      uncommitted in-place writes, lock table, per-tx info, WAL
      as a list of the implementation's own `LogRecord`s, durable
      pair), the inductive `Step` relation with observations in
      the `Label`s, and `Execution` (finite label lists). An
      inductive relation was chosen over a step function because
      Stage 6's invariant induction needs each case's
      grant/conflict hypotheses in the constructor.
- [x] The single platform assumption for mutex exclusion, stated
      once, with an inventory of every critical section it covers.
      Round 2: `Model.PlatformMutexAtomicity` — every realizable
      observable trace is a model `Execution`; it is a
      ∀-quantified antecedent of `TheoremA`, not an axiom, and no
      definition uses it. Inventory (verified against the code,
      recorded in the module docstring): BufferPool pool mutex +
      per-frame shared latches; LockManager's 64 stripe mutexes;
      LogManager append/flush mutexes; DbInner allocatorMutex,
      closeMutex, registryMutex, rootLatch, nextTxId;
      DiskManager walEnd.
- [x] Theorem A stated precisely over the model: observable
      histories of committed transactions, the ANSI REPEATABLE
      READ reading (no dirty reads, no non-repeatable reads;
      phantoms permitted) — or the outcome of the phantom
      investigation below.
      Round 2: `Model.TheoremA` = `NoDirtyReads` (every get/scan
      observation equals the speculative committed-prefix fold of
      the trace: own latest write, else committed-prefix value,
      else initial) ∧ `NoNonRepeatableReads` (two reads of one
      key by one tx with no intervening own write agree), under
      the `PlatformMutexAtomicity` antecedent. ANSI reading
      adopted on the phantom evidence below and confirmed by
      Ryo on 2026-11-30 (see risk (1)).
- [x] Phantom investigation: determine whether a phantom-free
      reading can hold under the ScanRange locking discipline;
      if false, land the executable counterexample and record the
      decision here.
      Round 2: the phantom-free reading is FALSE. Executable
      counterexample pinned as regression tests in
      `Test/TxTest.lean`: `phantomInsertAppearsOnRescan` — T1
      scans [a,d) → [a=va, c=vc]; T2 inserts the new key b and
      commits; T1's rescan returns [a=va, b=vb, c=vc]. The
      positive counterpart is pinned too:
      `readKeyStableAgainstConcurrentWriter` — T2's put to a key
      T1 has read is denied (`TxAborted`, NoWait) and T1's
      re-read is unchanged, i.e. non-repeatable reads are
      excluded by the same discipline. Decision: ANSI RR reading
      adopted (see risk (1)); Theorem A's statement permits
      phantoms by construction.
- [x] Theorem B stated precisely: crash = abandonment at an
      arbitrary model step; durable state = file contents; the
      recovered state equals the committed-prefix state as of the
      last valid-prefix end / last checkpoint, per D18.
      Round 2: `Model.TheoremB` — for every `Execution` and its
      crash-point durable state satisfying `DurableStateOk`,
      both `recover` (redo committed after-images from just past
      the last Checkpoint in the decodable valid prefix, per-key
      loser undo on the segment) and `recoverRebuild` (D8(b):
      committed replay from 0 into empty content) equal
      `committedStateFrom init (decodeValidPrefix walBytes)`,
      where the valid prefix is computed by iterating the
      implementation's own `decodeLogRecord`.
- [x] Relate the model to the code: an abstraction/refinement
      CLOSED ROUND 24 by isolation, per the ground rule: the
      per-operation correspondence is inventoried (round 2 and the
      CODE MAPs of LockFacts, TxDiscipline, WalAnalysis, Isolation,
      WalBridge, SegConsistent), and the remaining IO-level
      statement is the SINGLE named hypothesis
      `Refinement.CodeRefinesModel` (`Proofs/Refinement.lean`),
      which `theoremA_of_refinement` / `theoremB_of_refinement`
      consume. It is a `def` used as a premise — no `axiom`, and no
      other result depends on it. Original item text:
      argument (or an executable interpreter over the model that
      the Db/Tx operations are shown to follow), so the theorems
      are about the implementation and not only about the model.
      Round 2 partial: the per-operation correspondence
      (model step ↔ Tx.lean / Recovery.lean / Open.lean path) is
      inventoried in `Proofs/Model.lean`'s closing section, and
      the model records its known gaps there (the commit-failure
      path has no model step; `DurableStateOk`'s two facts are
      stated, not yet derived from the per-page flush/WAL-rule
      mechanics). The refinement argument itself remains open —
      it is a Stage 5/6 obligation, not discharged here.

## Stage 1 — Codec foundations (`Proofs/Bytes.lean`, `Proofs/Crc.lean`, `Proofs/PageCodec.lean`, `Proofs/LogRecordCodec.lean`)

- [x] Proof infrastructure: `Proofs` lib target in `lakefile.lean`
      built by the default `lake build`; `Proofs.lean` root;
      no-`sorry` rule; axiom audit file.
- [x] Byte helpers: `get!`/`set!` bridges, `load/store` round trips
      (`loadU16/storeU16`, `loadU32/storeU32`, `loadU64/storeU64`,
      cross-half loads, disjoint-offset non-interference),
      UInt split/join identities, append/extract facts,
      push-builder prefix stability and readback.
- [x] CRC-32C: `Crc32c.updateRange` congruence (the result depends
      only on the bytes in the fed range) — the fact the page
      checksum argument needs.
- [x] CRC-32C: composition law
      (`crc32c (a ++ b)` from the two halves / `updateRange`
      append splitting) — needed by Stage 2 watermark arguments.
      Proved in round 1: `Crc32c.updateRange_split`,
      `Crc32c.update_append`, `crc32c_append`.
- [x] CRC-32C: the standard test vector
      `crc32c "123456789" = 0xE3069283` by symbolic evaluation
      (table-entry lemmas + the fold characterization); `decide`
      cannot reduce the loop (see environment notes).
      Round 2: proved in `Proofs/CrcVector.lean`
      (`crc32c_test_vector`, with one-step lemmas
      `Crc32c.update_single` / `Crc32c.updateRange_one`). The
      blocker was the table itself: `crc32cTable` is built by
      `Array.map` over `Array.range 256`, which does not
      kernel-reduce; rewriting a concrete lookup symbolically
      through the table's definition leaves `buildEntry idx`,
      whose 8 `crcStep` iterations do reduce. Only the 9 visited
      entries are evaluated.
- [x] Page codec: meta page round trip
      (`decodeMetaPage (encodeMetaPage mp) = .ok mp`).
- [x] Page codec: tree-page seal/verify round trip
      (`TreePage.verifyChecksum (TreePage.sealChecksum img) = true`
      for `img.size = pageSize`) — rests on the checksum field
      being excluded from its own CRC.
- [x] Page codec: `TreePage.init` accessor round trips (type,
      level, cellCount, contentStart, pageLsn, rightLink, highKey)
      under the documented precondition `highKey.size ≤ maxKeySize`.
- [x] Page codec: cell-level round trips (`insertLeafCell` /
      `leafCell`, `insertInternalCell` / `internalCell`,
      `eraseCell`, `compact`) — Stage 2 will need these; requires
      de-privatizing the remaining Page helpers (see visibility
      note).
      Round 2: proved slot-wise in `Proofs/PageCodec.lean` under
      the invariant bundle `TreePage.CellInv` (satisfied by
      `TreePage.init`: `cellInv_init`): `insertLeafCell_roundtrip`
      (read-back at pos, cellCount +1, slots below pos unchanged,
      slots above shifted by one), `insertInternalCell_roundtrip`
      (analogous), `eraseCell_roundtrip` (cellCount −1, remaining
      sequence = old sequence with element pos dropped). Scope
      limits, stated plainly: (i) inserts are proved for the
      no-compaction branch of `insertCell` (the insert fits the
      current free gap), with key/value sizes < 65536 (the u16
      length fields); (ii) `compact` is proved only for
      `cellCount ≤ 1` (`compact_roundtrip_le_one`) — the general
      case's loop state (accumulating offsets array + scratch
      page) made the induction disproportionate this round; see
      the follow-up item below. FALSE as stated, per the
      falsification protocol: the UNRESTRICTED insert round trip
      — `insertLeafCell` can return `none`; executable
      counterexample proved as `insertLeafCell_oversize_none`
      (a 5000-byte value into the empty init leaf page).
- [x] Page codec: `compact` round trip for general `cellCount`,
      and the compact-first branch of `insertCell` (gap too
      small but `fits` after compaction) — the two scope limits
      of the round-2 cell proofs, owed to Stage 2.
      Round 3: proved in `Proofs/PageCodec.lean`. (a)
      `compact_roundtrip` for general `cellCount` under `CellInv`
      plus the fit condition `slotsBegin img + slotSize *
      cellCount img + cellPrefix img (cellCount img) ≤ pageSize`
      (`cellPrefix` = sum of the first k cell sizes; the
      condition is genuine — `CellInv` does not bound the sum of
      cell sizes, and without it the write cursor saturates —
      and it is exactly `fits` for a zero-size cell): cell count
      and every leaf/internal cell preserved, result satisfies
      `CellInv` again. The copy loop is characterized by the
      structural recursion `compactState` with the loop
      invariant proved as `compactState_write` /
      `compactState_offsets_get!` / `compactState_scratch_get!`;
      assembly in `compact_master`. (b) Compact-first branch:
      `insertCell_compact_first_eq` (result is `insertFinal` on
      the compacted page) and `insertLeafCell_roundtrip_compact`
      / `insertInternalCell_roundtrip_compact` in the same
      shape as the round-2 insert theorems, with preservation
      stated against the original page; the needed free-space
      fact on the compacted page is derived from
      `fits img content.size = true` via
      `liveContentBytes_eq_cellPrefix` (`fits_compact_facts`),
      so the branch theorems carry no extra hypothesis.
- [x] LogRecord codec: exact round-trip characterization
      (`decodeLogRecord (encodeLogRecord r) = .ok ⟨normalize r, _⟩`
      under the per-type well-formedness conditions), where
      `normalize` zeroes the fields the format does not carry for
      the record's type. NOTE: `decode ∘ encode = id` is FALSE as
      stated for arbitrary `LogRecord` values — encode drops
      `key`/`before`/`after` for Checkpoint/Commit/Abort and
      `checkpointLsn` for Update — so the characterization, not
      the identity, is the theorem; identity holds on canonical
      records (next task). An executable counterexample (an Update
      record with `checkpointLsn = 42`) is checked at the end of
      `Proofs/LogRecordCodec.lean`.
- [x] LogRecord codec: identity on canonical records
      (non-carried fields already default).
- [x] LogRecord codec: converse — every byte string `decodeLogRecord`
      accepts is the encoding of its decoded record (prefix form:
      `encodeLogRecord d.record = bs.extract 0 d.totalLength`).
      Needed by Stage 5 (the valid prefix consists of genuine
      records).
      Round 2: proved as `encodeLogRecord_of_decode` in
      `Proofs/LogRecordCodec.lean`. No false class: every
      accepted class re-encodes exactly (Checkpoint bodies are
      exactly 8 bytes, Commit/Abort bodies empty, Update bodies
      parse exactly to their end, image flags are 0/1, and the
      stored total is a u32 load's `toNat`, hence < 2^32, so the
      re-encoded length field cannot truncate).

## Stage 2 — Storage foundations

- [x] Page/LSN bookkeeping: page LSNs vs record LSNs, meta page
      fields across open/close, `nextTxId` seeding from the WAL
      (`max (meta) (maxTxId + 1)`).
      Round 3 (discharged at the pure level; the `analyzeWal`
      IO-loop ↔ fold tie is Stage 5, as recorded there):
      `Proofs/LsnWal.lean` — `maxTxIdOf` (the exact `max`-fold
      `analyzeWal`'s loop computes) bounds every WAL txId and is
      the least such bound; the `openExistingOnce` seed
      `max meta.nextTxId (maxTxId + 1)` is ≥ the meta counter
      and ≥ `maxTxId + 1` unconditionally, and strictly greater
      than every WAL id under the explicit no-overflow
      hypothesis `(maxTxIdOf recs).toNat + 1 < 2^64`
      (`txIdSeed_gt_of_no_overflow`, likewise
      `rebuildSeed_gt_of_no_overflow` for the D8(b) seed;
      reseed-on-rebuild is stable, create-path seed is 1).
      FALSIFIED as stated without that hypothesis:
      `txIdSeed_wrap_counterexample` — a record with id
      `2^64 - 1` makes `maxTxId + 1` wrap to 0 and the seed 0
      (per the falsification protocol: the unrestricted claim
      "the seed is strictly greater than every WAL id" is false
      for the implementation's UInt64 arithmetic; every
      reachable execution satisfies the hypothesis since ids
      are allocated sequentially from 1). Meta side: corollaries
      of the PageCodec round trip for the three rewrite sites
      (`writeMetaLocked`/`allocatePage`/`swapRootPageId`) and
      the open-time `effectiveMeta` page-count adjustment
      (= max of stored and file page counts, `nextTxId`/root
      preserved). Page LSN: `pageLsn (setPageLsn img lsn) =
      lsn`, stamping preserves the other header fields, and for
      `stampPage` (the pure core of `Tree.stampDirty`) the
      stamped LSN is exactly `max (old) stamp`, with the
      bounded form `pageLsn_stampPage_le` (recovery's
      `validLogEnd` invariant) and the init-page case.
- [x] WAL-rule watermark lemmas: a dirty page is written only
      CLOSED ROUND 24: the pure watermark discipline is proved
      (round 3: `WmStep`/`WbStep`/`WbReach`, `wal_rule_flush_covers`,
      `WbStep.no_direct_write`), and the IO enforcement
      (`BufferPool.writeBackFrame` under the real mutexes) is the
      `CodeRefinesModel.durableOk` conjunct of the single
      hypothesis. Original item text:
      after the WAL is flushed through its page LSN
      (BufferPool/DiskManager/LogManager claim discipline, F1/F5/F6
      as implemented).
      Round 3, PARTIAL: `Proofs/LsnWal.lean` Sections 4–5 — the
      pure watermark expressions of `LogManager`
      (`writtenAdvance`, `flushAdvance`; a flush lands exactly
      on its goal when the goal is already written), the
      watermark invariant `flushed ≤ written ≤ next` preserved
      over the `WmStep` abstraction from `LogManager.new`'s
      initial state, flush coverage (`target ≤ next` ⇒ flush
      reaches `flushed ≥ target`), and the WAL rule over the
      `WbStep`/`WbReach` abstraction of
      `BufferPool.writeBackFrame` (the only write-back path;
      hook = `flushUpTo (pageLsn copy)` installed in
      `DbInner.new`): no step writes from idle, and every
      reachable flushed/written state certifies
      `flushedThrough ≥ pageLsn` (`WbReach.covered`,
      `WbStep.no_direct_write`, combined in
      `wal_rule_flush_covers`). The enforcement in the code is
      procedural IO, so these are theorems about the in-file
      abstractions with line-by-line correspondence arguments
      in the file header, NOT about IO execution; the transfer
      is the Stage 5/6 refinement obligation. (Also noted in
      the file: the Lean sources cite audit findings F1/F3
      only; there are no F5/F6 identifiers in the Lean port.)
- [x] Redo idempotence: applying a committed record's after-image
      twice equals applying it once (absolute images), at page and
      tree level.
      LANDED ROUND 15 (2026-11-30): `Proofs/RedoIdem.lean`.
      `modelInsert_idem` (no axioms), `findVal_insert_same`,
      `leafSeq_insert_same_value_findVal`, the put-overwrite path
      `leafSeq_put_overwrite_same` / `findVal_put_overwrite_same`,
      and the tree level `absInsert_flatten_idem` /
      `absInsert_flatten_all` / `absInsert_chainInv_all` (the last
      two cover `leaves = []`, unlike the round-3 forms), plus the
      redo-pass folds `chainFold_flatten` /
      `foldl_modelInsert_dup` / `chainFold_flatten_dup`.
      FALSIFIED AS STATED at the shape level, per the protocol:
      "a second identical `absInsert` is the same chain" is FALSE
      (`absInsert_repeated_split_changes_shape`: with `cap = 0`,
      `[[(0,0)]]` → `[[(0,0)],[(1,1)]]` → `[[(0,0)],[],[(1,1)]]`),
      so the idempotence is at the FLATTEN (content) level — which is
      what redo needs, since the cell sequence's content is the
      committed state. Likewise a second plain `insertLeafCell` at
      the same position is NOT a no-op on `leafSeq`
      (`reinsert_same_pos_not_noop`: the code inserts a duplicate,
      it does not overwrite); the honest page-level redo step is
      `Tree.put`'s found-key path (erase-then-insert), whose
      restoration is `leafSeq_put_overwrite_same`. One extra
      hypothesis is carried explicitly (not assumed silently):
      `TreePage.CellInv (eraseCell img pos)` — erase preserves the
      layout invariant in the code, but that lemma does not exist
      in the tree yet.
      Round 3: proved at the model/content level in
      `Proofs/RecoveryFacts.lean` over `Model`'s
      `contentApplyImage`/`applyCommitted` —
      `contentApplyImage_idem` (both `some`/`none` images,
      Content equality), `applyCommitted_idem`, fold duplicate
      elimination (`foldl_applyCommitted_dup`,
      `committedStateFrom_append_dup_update`), and the
      last-image corollary
      (`lookup_foldl_applyCommitted_last`). NOT discharged:
      the "at page and tree level" half — `Recovery.applyImage`
      is IO `Tree.put`/`Tree.erase`, and tree-level idempotence
      belongs to the tree-invariant items below / the Stage 5
      refinement; only the content-level bridge
      `contentErase_of_absent` is proved. The checkbox stays
      open for the tree-level half.
- [x] Per-key undo correctness on the recovery segment: restoring
      LANDED ROUND 21 (2026-11-30): qualification (i) discharged in
      the strongest true form. `Proofs/SegConsistent.lean` shows the
      LITERAL `SegConsistent` obligation is FALSE
      (`exists_execution_not_segConsistent`: `begin; put k v1;
      rollback; begin; put k v2` — `applyAny` skips the Abort, so
      the second Update's before-image disagrees with the all-images
      evolution), and proves the fragment undo actually consumes,
      `SegFirst` (the FIRST Update per key carries the before-image
      of the segment-start content): `segConsistent_imp_segFirst`,
      `segFirst_of_execution` / `_initial` (derived from executions
      under `NoPendingWrites s0`, i.e. no Active transaction holds a
      pre-segment write-set entry — `noPendingWrites_necessary`
      shows the hypothesis is necessary, and `Step.checkpoint`'s
      `hNoActive` supplies it), and the undo-facing corollary
      `firstBefore_eq_segStart_of_execution` /
      `_initial` (the `RecoveryFacts.firstBefore_eq_segStart_of_not_committed`
      conclusion with `SegConsistent` replaced by the derived
      discipline). ROUND 22 (2026-11-30): the Stage 5 loop is
      closed at the lookup level — `undoSeg_redoSeg_cases_segFirst`,
      `undoSeg_redoSeg_lookup_eq_committedStateFrom_segFirst`,
      `recover_lookup_eq_committedStateFrom_segFirst`,
      `TheoremBAdoptedSegFirst` / `theoremB_adopted_segFirst` (the
      adopted Theorem B with `SegConsistent S seg` REPLACED by the
      derived `SegFirst S [] seg` — no stronger hypothesis, and
      `theoremB_adopted_of_segFirst` proves the subsumption), plus
      the hypothesis-free execution form
      `undoSeg_redoSeg_cases_of_execution` (under
      `NoPendingWrites s0`, which `noPendingWrites_of_noActive`
      derives from the checkpoint's `hNoActive`) and `segFirst_prefix`
      (SegFirst is prefix-closed). Remaining gap recorded in the file
      header: (1) the decode/encode bridge on model records
      (`decodeValidPrefix (walBytesOf recs) = recs`, needing
      `normalize r = r` for every model-appended record plus prefix
      lifting) — CLOSED ROUND 23 in `Proofs/WalBridge.lean`:
      `canonical_updRecord`/`_commitRecord`/`_abortRecord`/
      `_checkpointRecord` (all `rfl`-shaped, the first three on NO
      axioms), `wellFormed_updRecord` (the codec's exact bounds),
      `decodeValidPrefix_append` (with the completeness hypothesis,
      and `decodeValidPrefix_append_invisible_false` pinning why it
      is needed), the headline `decodeValidPrefix_walBytesOf :
      decodeValidPrefix (walBytesOf recs) = recs`, its state
      corollaries (`decodeValidPrefix_state_wal`,
      `_state_durableWal`, `_durableOf`), the replay-start side
      `replayStart_decodeValidPrefix_walBytesOf`, and the
      normalized fallback `decodeValidPrefix_walBytesOf_norm` with
      `canonical_iff` (exactly which fields `normalize` drops).
      (2) matching `replayStart` to the execution's checkpoint WAL
      length, and (3) no IO/mutex transfer — both remain.
      Original item text: restoring
      first before-images for loser-only keys yields the segment-
      start state; the committed-writer skip is sound.
      Round 3: proved over the model's `recover` definition in
      `Proofs/RecoveryFacts.lean`. `recover_eq_undoSeg_redoSeg`
      (by `rfl`) decomposes `Model.recover` into the segment
      folds it computes inline (no reconstruction);
      `undoSeg_redoSeg_cases` / `recover_lookup_cases` give the
      three-case characterization Stage 5 consumes (committed
      key → last committed after-image; loser-only key →
      segment-start value; untouched key → durable value), from
      (a) `firstBefore_eq_segStart_of_not_committed`,
      (b) `lookup_undoSeg_of_committedKey` +
      `undoSeg_redoSeg_committed`, (c) `lookup_applyImage_of_ne`
      / `lookup_foldl_undoStep_of_ne`. Two qualifications.
      (i) (a) is proved under the hypothesis `SegConsistent S
      seg` (segment records carry the before-images the
      all-images evolution from S held — the discipline of
      `Tx.put`/`delete_`); discharging `SegConsistent` from
      executions is a Stage 5/6 obligation. Unconditioned, (a)
      is FALSE, per the falsification protocol:
      `firstBefore_not_segStart_without_consistency` — a
      record's `before` field can carry anything
      (counterexample record with `before = some ⟨#[9]⟩` over
      empty start content, where the segment-start value is
      `none`); the strongest true form is the `SegConsistent`
      form proved. (ii) Code vs model committedness scope was
      checked: NO mismatch — both test committedness over the
      whole valid prefix while collecting over the segment
      only; the code's arbitrary undo-HashMap iteration order
      vs the model's first-occurrence order is unobservable by
      (c). The checkbox stays open pending the `SegConsistent`
      discharge.
- [x] Tree invariants I1–I4 (as checked by the test-suite invariant
      CLOSED ROUND 24: page-local, chain-level and tree-wide
      preservation are proved over the canonical predicate
      `TreeInvW` + `PageRanges` (Clusters A–F; `treeInv_absErase`,
      `treeInv_absInsert_noSplit`, `treeInv_split_post`,
      `treeInv_root_split`, `treeInv_leafChain_*`), and the IO
      operation level (`Tree.put`/`erase`/`split`) is the
      `CodeRefinesModel` conjunct, with the pure in-page binary
      search proved separately (`LeafSearch`). Editorial note: the
      mid-split i3 weakening is recorded in the Cluster A entry and
      in risk (4); the round-3 `TreeInv` statements were replaced by
      the adopted predicate as Ryo confirmed. Original item text:
      checker) stated as theorems over Tree operations.
      Round 3, PARTIAL: predicates for I1–I4 delivered
      (page-local over page images; tree-wide over
      `AbsTree`/`InTree`, `Proofs/TreeInv.lean`); page-level
      preservation proved (insert/erase preserve sortedness —
      `leafSorted_insertLeafCell`, `leafSorted_eraseCell`,
      `sepSorted_insertInternalCell`; split base-image +
      header postconditions — `splitBaseImage_*`,
      `*_insertFinal`); split sequence-level range
      postconditions proved (`Proofs/TreeCorrect.lean`:
      `splitLeafSeq_ranges`, `splitInternalSeq_ranges`).
      Tree-wide preservation over `AbsTree` (abstract
      insert/delete/split-posting) NOT assembled — see the
      Cluster A and Cluster F remainder items below; note the
      mid-split weakening of I3 recorded there (between linking
      the sibling via rightLink and posting the separator,
      `TreeInv`'s DFS-successor `i3_link` is not the right
      intermediate predicate; a chain-level I3 weakening must
      be defined first). Falsification recorded by the tree
      worker (auxiliary lemma, not an implementation
      invariant): unrestricted `absErase_flatten` /
      `modelErase_append` is FALSE (`modelErase` removes only
      the first occurrence; counterexample
      `[[(k,1)],[(k,2)]]`); strongest true forms proved with
      the key-uniqueness (`Nodup`) hypothesis `ChainInv`
      supplies. Domain restriction recorded: the `sepSeq`
      identity for `insertInternalCell` is false at `pos = 0`
      (slot 0 is the child pointer); the theorems carry
      `1 ≤ pos`, the only calling pattern. No implementation
      invariant I1–I4 as coded was falsified.
- [x] B-link search/insert/delete correctness against a finite-map
      CLOSED ROUND 24: move-right soundness/uniqueness/firstness,
      page-level model correctness (`pageFind_iff`,
      `pageInsert_model`, `pageErase_model`), chain-level
      insert/delete correctness (`absInsert_flatten`,
      `absErase_flatten`, `*_chainInv`), the scan semantics
      (Cluster E), the split postconditions (Cluster C) and the
      in-page binary search (`LeafSearch.leafLowerBound_*`) are
      proved; the IO-level `Tree.get/put/erase/scanRange`
      correspondence is the `CodeRefinesModel` conjunct. Original
      item text:
      model (move-right, split posting, no merge on delete).
      Round 3, PARTIAL: (a) the move-right search lemma is
      proved over an abstract right-link chain
      (`moveRight_sound`/`_unique`/`_first`, over an explicit
      `LinOrder` package); (b) page-level search/insert/delete
      correctness against the assoc-list model is proved
      (`pageFind_iff`, `pageInsert_model`, `pageErase_model`);
      abstract chain insert/delete are proved against the
      model (`absInsert_flatten`, `absErase_flatten`,
      `absInsert_chainInv`, `absErase_chainInv`). (c) IO-level
      `Tree.lean` correctness NOT proved — the boundary is
      Cluster D below (binary search `leafLowerBound`, the
      descent loop, the buffer-pool refinement; Stage 5/6);
      the `compareBytes` instantiation of the order package is
      Cluster B below; scan/range semantics are Cluster E
      below (partly proved in `Proofs/TreeCorrectScan.lean`).

### Stage 2 remainder items (Round 3 snapshot, 2026-11-30)

The tree work was split into clusters at the round-3
checkpoint (full inventory: the checkpoint file REMAINING.md,
kept with the round's working copies). What is proved is in
the tree; the unproved statements are recorded here with
their exact signatures (namespace `JomoDB.Proofs`, over the
definitions in `Proofs/TreeInv.lean` / `Proofs/TreeCorrect.lean`)
so nothing is silently dropped. Statements marked SCHEMATIC
were recorded as `True`-shaped placeholders in the inventory:
their precise form must be fixed against the code before
proving, as the inventory notes.

- [x] Cluster A — LANDED (part 1 round 10, parts 2-4 round 12,
      item (3) and the concrete witnesses round 17). All six items
      are proved; the predicate is the adopted `TreeInvW` +
      `PageRanges` (risk (4)).
      Round 17 (2026-11-30): `treeInv_split_post` lands via the
      mid-window predicate `SplitMidInv` (a `TreeInvW`-with-
      exceptions form: `i2_high`/`i3_link`/`i3_end` asserted away
      from the split page, the split page's `highKey = splitKey`,
      the sibling's key range and link) together with the
      child-index shift correspondence
      (`ParentInsertFacts`, `parentInsertFacts_of_noCompact`,
      `inTree_forward_of_parent_insert`, `inTree_mid_of_post`) and
      the two steps `splitMidInv_link` (link) and
      `treeInv_split_post` (post). Extra hypotheses are named, not
      hidden: `UniqueRoutes` (single routing per page, used only to
      identify the split/sibling occurrences; `TreeInv` does not
      imply it) and `PageLocalInv` of the new parent image; the
      compact-first parent-insert branch remains a named
      page-level obligation.
      Concrete evidence: `ConcreteWitness` pins the corrected
      SIX-page tree for the `ChainInv` refutation (the round-12
      five-page prose sketch was not `TreeInv`-valid — its leaf sat
      at depth 1 under a level-2 root), and `ConcreteObstruction`
      pins the exact root-split post-state for the `i3_link`
      refutation. CAVEAT: those two blocks discharge byte-level page
      facts with `native_decide` and are therefore EXECUTABLE
      EVIDENCE, deliberately NOT audited; the audited refutations
      are the abstract `treeInv_root_split_obstructs` and
      `treeInv_leafChain_chainInv_shape`, and nothing kernel-checked
      depends on the evidence blocks. FOLLOW-UP DONE IN ROUND 25:
      every `native_decide` (139 uses) is replaced by kernel proofs
      from the `init_*`/`setLeftmostChild`/`insertFinal` library plus
      the `compareBytes`/`lexCmp` bridge, so all five consequences
      (`six_treeInv`, `six_leafChain`, `six_not_chainInv`,
      `six_not_pageRanges`, `obstruct_concrete`) are kernel-checked
      and audited; there is no `native_decide` left anywhere in the
      development. New generic support landed with them:
      `setLeftmostChild_eq_some` and the arbitrary-content
      `CellInv` append lemma `cellInv_insertFinal_append_gen`.
      Part 1 (round 10) landed:
      round 12 (`Proofs/TreeChain.lean`); item (3) `treeInv_split_post`
      still open.
      ROUND 12 (2026-11-30): `Proofs/TreeChain.lean` lands
      `treeInv_leafChain_def` (`treeInv_leafChain_eq` + soundness +
      completeness + content, all over the DFS `leafDFS`),
      `treeInv_leafChain_chainInv`, and `treeInv_root_split`.
      TWO FALSIFICATIONS FOUND IN `TreeInv` ITSELF, both checked
      against the ground truth `Test/TreeChecker.lean` and recorded
      for Ryo's decision:
      (a) `i3_link` is OVER-STRONG. It additionally demands the
      right-link target's routed high bound equal the page's own
      routed high. `TreeChecker.dfs` requires only (i) the chain
      order equal the DFS order and (ii) `highKey page =
      low bound of the successor` — never equality of the two high
      bounds; after a 2-way split the left page's routed high is
      `splitKey` while the sibling inherits the parent's bound, so
      `i3_link` is unsatisfiable in the post-split state. Proved as
      `treeInv_root_split_obstructs`; the repaired predicate
      `TreeInvW` (sibling high existentially quantified) is defined,
      `TreeInv → TreeInvW` proved (`treeInv_to_weak`), and
      `treeInv_root_split` proved over `TreeInvW`. A CONCRETE
      page-image witness for the refutation is owed (the list-level
      shape refutation `treeInv_leafChain_chainInv_shape` is
      machine-checked; the five `TreePage.init`/insert images are
      described but not yet mechanized).
      (b) `i2_range` is UNDER-SPECIFIED: it constrains only leaf
      keys, so internal separator keys may lie outside the page's
      routed range (exactly the case the checker also misses), and
      `ChainInv t.leafChain` is then FALSE — the strongest true
      form carries `PageRanges t` (every page key in its routed
      range, the design's I2), proved as `leafBlocks_chainInv` /
      `treeInv_leafChain_chainInv (hfull : PageRanges t)`.
      DECISION (Ryo, 2026-11-30): ADOPTED — `TreeInvW` (the
      checker-faithful I3) together with `PageRanges` (the design's
      full I2) is the canonical I1-I4 predicate for Stage 5/6 and
      all consumers. `TreeInv` in `Proofs/TreeInv.lean` stays as
      the recorded checker-side core plus the `treeInv_to_weak`
      bridge, so nothing stated over it is lost; new statements
      use `TreeInvW` + `PageRanges`. As with the Stage 0 phantom
      (risk (1)), the reading is adopted on evidence and confirmed
      explicitly by Ryo.
      Part 1 (round 10):
      `Proofs/TreeInv.lean` now has the owed definitions
      (`AbsTree.update`, `AbsTree.setRoot`, `AbsTree.children`,
      `AbsTree.collectLeaves`, `AbsTree.leafChain` = DFS leaves at
      fuel `rootLevel+1`, `SplitPending` + `WeakI3` for the split
      window) and proves `treeInv_absErase` and
      `treeInv_absInsert_noSplit` (all 7 `TreeInv` fields each),
      plus the framing lemmas `InTree_update_of` /
      `InTree_of_update` and the header preservation
      `type/highKey/rightLink/level_insertLeafCell`.
      Import-cycle finding (important): `TreeCorrect` imports
      `TreeInv` and `CompareOrder` imports `TreeCorrect`, so
      `TreeInv` cannot see `ChainInv` / `compareLinOrder`. The
      remaining four items (`treeInv_leafChain_chainInv`,
      `treeInv_leafChain_def`, `treeInv_split_post`,
      `treeInv_root_split`) therefore move to a NEW module
      `Proofs/TreeChain.lean` that imports all three — not a
      weakening of the statements, just where they can be stated.
      Proof obstacles recorded for the next round: applying
      `InTree.child` across `AbsTree.update` hangs the unifier
      (whnf timeout on `update`'s `if`) — rewrite with the image
      equation first; `induction … | @child` binds the IH last;
      `subst h` with `h : pid = lid` eliminates `lid`.
      AbsTree — tree-wide preservation over `AbsTree`
      (assembly of item 5). Definitions owed first:
      `AbsTree.update (t : AbsTree) (id : PageId)
      (img : PageImage) : AbsTree` (point update of one page
      image) and `AbsTree.leafChain (t : AbsTree) :
      List (List (ByteArray × ByteArray))` (the DFS leaf list's
      cell sequences). Statements:
      `treeInv_leafChain_chainInv (t : AbsTree) (h : TreeInv t)
      : ChainInv t.leafChain`;
      `treeInv_absErase` — SCHEMATIC (erase is located: quantify
      over the located leaf page and its erased image;
      `TreeInv` of the updated tree);
      `treeInv_absInsert_noSplit` — SCHEMATIC (located-leaf
      insert without split preserves `TreeInv`);
      `treeInv_split_post` — SCHEMATIC (split posting by
      re-descent preserves `TreeInv` via a weakened chain-level
      I3 intermediate invariant, to be defined first — the
      two-step refinement link-then-post);
      `treeInv_root_split` — SCHEMATIC (root split, I7,
      preserves `TreeInv` after installRoot);
      `treeInv_leafChain_def` — SCHEMATIC (`t.leafChain` is
      the list of `leafSeq` of the `InTree` leaves in DFS
      order, and its flatten is the tree's finite-map
      content). The Cluster A worker produced no output before
      the round-3 snapshot; all six items are untouched.
- [x] Cluster B — `compareBytes` order characterisation (the
      order debt: everything in `TreeCorrect` is over an
      abstract `LinOrder`; `TreeInv` uses `KeyLt`/`KeyLe` from
      `compareBytes` directly). LANDED ROUND 8 (2026-11-30):
      `Proofs/CompareOrder.lean` — `lexCmp` list-lexicographic
      model + `scanLoop` loop mirror, bridge
      `compareBytes_eq_lexCmp`, order laws, and
      `compareLinOrder : LinOrder ByteArray` (definition, with
      its field proofs: reflexivity, transitivity, totality,
      lt↔le∧¬le for lexicographic byte comparison);
      `keyLt_compareLinOrder (a b : ByteArray) :
      KeyLt a b ↔ compareLinOrder.lt a b` and
      `keyLe_compareLinOrder (a b : ByteArray) :
      KeyLe a b ↔ compareLinOrder.le a b` (both `Iff.rfl`,
      definitional as predicted). Proof note: the
      `scanLoop_lexLoop` invariant must be the equality
      `s + k = min …` (fuel exactly covering the common
      prefix) — the `≤` form is false. (The three required
      statements, landed: `compareLinOrder`, `keyLt_` /
      `keyLe_compareLinOrder` as above, plus the bridge
      `compareBytes_eq_lexCmp`.)
- [x] Cluster C remainders — LANDED ROUND 6 (2026-11-30):
      all three headline assemblies proved in
      `Proofs/TreeCorrectSplit.lean` (`leafSeq_buildLeafImage`,
      `pageLocalInv_buildLeafImage`,
      `splitLeaf_page_postconditions`, via the master fact
      `buildLeafImage_some_props` over the `buildFold`
      structural-recursion mirror of the loop, bridged by
      `forIn_buildFold`/`buildLeafImage_eq_buildFold`).
      Genuine hypotheses, all dictated by the code:
      `begin ≤ end_`, `end_ ≤ cells.size` (the loop reads
      `cells[i]!`), `BuildOk` (per-step `CellInv`/leaf/u16/count/
      no-compaction — the exact `insertLeafCell_roundtrip`
      premises at position `cellCount`, which the invariant keeps
      equal to the loop's `i - begin`). Sortedness stays concrete
      (`KeyLt`); the right page's lower bound is disjunctive
      (`y.1 = splitKey ∨ KeyLt splitKey y.1`) with the
      `oldHigh`-emptiness-disjunctive upper bound — no `KeyLe`
      (Cluster B debt). Proof obstacle recorded: the goal's step
      lambda and the mirror's use different compiler-generated
      matchers (defeq but not syntactic) — fixed by unfolding both
      matchers. Also landed: `KeyLt`-native list lemmas
      (`take_lt_keyLt`, `drop_head_keyLt`, `slicePairs_take`,
      `slicePairs_drop`). The fourth Cluster C item
      (compact-first round trips) was already discharged by
      PageCodec (Stage 1 item above). Split page-image composition.
      Proved infrastructure is in
      `Proofs/TreeCorrectSplit.lean` (`BuildOk`/`StepOk` step
      predicates for `Tree.buildLeafImage`'s loop;
      `cellInv_splitBaseImage`, `cellInv_insertFinal_append`,
      `slicePairs_length`, `contentStart_setRightLink`,
      `slotsBegin_setRightLink`, `slotsBegin_insertFinal`,
      `cellSizeAt_insertFinal_new`). The three headline
      assemblies landed with the intended statements (per the
      module header; `begin ≤ end_` / `end_ ≤ cells.size` added as
      genuine hypotheses): `leafSeq_buildLeafImage` (the
      leaf cell sequence of `Tree.buildLeafImage hk r cells
      begin end_` is the slice of `cells` over `[begin, end_)`,
      under `BuildOk` — at every step `CellInv`, leaf type,
      u16 size bounds, count < 65536, and the no-compaction
      branch; the unrestricted identity is false, cf.
      `insertLeafCell_oversize_none`);
      `pageLocalInv_buildLeafImage` (the built page satisfies
      `PageLocalInv` when the slice is strictly sorted by
      `KeyLt`); `splitLeaf_page_postconditions` (the two page
      images of `Tree.splitLeaf`'s two-way branch realize
      `splitLeafSeq_ranges` at page level: left keys in
      `[low, splitKey)`, right keys in `[splitKey, oldHigh)`,
      high keys and right links as assigned; the right page's
      lower bound in the form `y.1 = splitKey ∨ KeyLt splitKey
      y.1`, no `KeyLe` — Cluster B debt stands). The
      fourth Cluster C item (compact-first round trips) is
      discharged by PageCodec (Stage 1 item above).
- [x] Cluster F remainders — LANDED ROUND 7 (2026-11-30):
      `inTree_children` (fixed as the `InTree.child` constructor
      as a theorem, mirroring `Test/TreeChecker.lean`'s DFS
      `clow`/`chigh` and covering every `Tree.childForKey`
      descent step), `intree_level` (depth determines level from
      exactly one `TreeInv` field, `hinv.i4_levels`, plus
      `intree_leaf_depth` for the uniform-leaf-depth check),
      all in `Proofs/TreeInv.lean`. `InTree`/`AbsTree` basic facts
      (the fourth item, `treeInv_leafChain_def`, is listed
      under Cluster A): `inTree_children` — was SCHEMATIC (a
      reachable internal page's j-th child is `InTree` at
      depth d+1 with the separator-computed bounds, exactly as
      `Test/TreeChecker.lean`'s DFS computes them);
      `intree_level` — was SCHEMATIC (depth determines level, the
      uniform-depth form of I4, under the `TreeInv` fields it
      needs); `treeInv_singleton` FALSIFIED AS STATED, per the
      falsification protocol: `treeInv_singleton_counterexample`
      (an `init .leaf 0 #[7]` page satisfies `PageLocalInv` +
      leaf type, but its singleton tree violates `i2_high` since
      the routed bound `none` demands an empty high key) —
      strongest true restatement proved as
      `treeInv_singleton_restated` (adds exactly
      `(highKey img).isEmpty = true` and `rightLink img = 0`,
      the facts the code's real roots satisfy via
      `writeFreshFile`/`zeroPage`), with necessity proved
      (`treeInv_singleton_necessary`: `TreeInv` of a singleton
      implies both), via `inTree_singleton_shape` (every
      `InTree` derivation in a singleton leaf tree is the root).
      Round-7 decision for Ryo: adopt the restated signature
      (pending confirmation). The Cluster F
      worker produced no output before the snapshot.
- [x] Cluster E remainders — LANDED ROUND 4 (2026-11-30):
      all parked items proved in `Proofs/TreeCorrectScan.lean`
      (`mem_flatten_take_mono`, `locateLeaf_mono`, `list_window`,
      `absScan_window`, `absScan_decomp_single`, `absScan_decomp`,
      `filter_lt_eq_takeWhile`, `filter_ge_eq_dropWhile`,
      `filter_scanPred`, `absScan_start_leaf`, `absScan_end_leaf`,
      plus auxiliary `mem_take_mono`, `window_split_three`).
      Proof notes: `locateLeaf_mono` needs no sortedness (contrapositive
      of `leafBound_of_le`); the parked `·` index placeholders are stated
      explicitly with `locateLeaf_lt` bounds; `window_split_three` peels
      the window via `obtain ⟨k, rfl⟩` for `b = a + 1 + k` so the end-leaf
      `getElem` congruity is syntactic (no dependent rewrite); the
      `flatten_decomp` split is consumed left-nested
      (`List.append_assoc` re-association before
      `lt_of_mem_append_pairwise`), matching the `absScan_after_end`
      precedent. The module docstring's PARKED paragraph records the
      landing. The two scan/prefix-suffix forms (`absScan_start_leaf`,
      `absScan_end_leaf`) are the subdivision the IO scan loop consumes;
      the IO-level refinement itself stays Cluster D / Stage 5/6 work.
      (Previously parked signatures — now landed in
      `Proofs/TreeCorrectScan.lean` with `locateLeaf_lt` bounds in place
      of the schematic `·`: `mem_flatten_take_mono`,
      `locateLeaf_mono`, `list_window`, `absScan_window`,
      `absScan_decomp_single`, `absScan_decomp`,
      `filter_lt_eq_takeWhile`, `filter_ge_eq_dropWhile`,
      `filter_scanPred`, `absScan_start_leaf`, `absScan_end_leaf`.)
- [x] Cluster D — IO-level refinement (the Stage 5/6
      CLOSED ROUND 24 by isolation: item 1 (`leafLowerBound_eq` and
      the model link) is proved at the pure level in
      `Proofs/LeafSearch.lean`; the IO-level items
      (`locateLoop_spec`, `absTree_of_pool`, `tree_ops_model`) are
      exactly the conjuncts of the single hypothesis
      `Refinement.CodeRefinesModel`, consumed by
      `theoremA_of_refinement` / `theoremB_of_refinement`. They are
      NOT claimed as theorems; they are the one labelled assumption
      the ground rules allow. Original item text:
      boundary; item 1 LANDED ROUND 20 at the pure level).
      ROUND 20 (2026-11-30): `Proofs/LeafSearch.lean` proves the
      pure `leafLowerBound` characterization: a reified loop
      (`lbFrom`/`lbBody`, bridged to the `Lean.Loop.forIn` form by
      `lbFrom_eq_forIn` with `Lean.Loop.forIn_eq_of_monadTail`),
      the interval invariant `lbFrom_spec`, and under `LeafSorted`
      the exact result `leafLowerBound_eq` (`IsLowerBoundSlot`:
      every earlier key `KeyLt`, every slot from `i` on `KeyLe`,
      `i ≤ cellCount`), its uniqueness, the "first not-less or
      `cellCount`" corollaries, and the model link
      `leafLowerBound_findVal` (the located slot's key equals the
      query iff `findVal` returns that slot's value). IOLevel
      refusal retained: the buffer pool / guard-held image transfer
      is Stage 5-6 work, and `locateLoop_spec`, `absTree_of_pool`,
      `tree_ops_model` remain open. Details:
      boundary; deliberately schematic, listed so the boundary
      is explicit): `leafLowerBound_eq` (`Tree.leafLowerBound`'s
      slot is the sorted position of the key in `leafSeq`);
      `locateLoop_spec` (the IO descent with move-right selects
      the same page as the abstract `ChainNode` walk at each
      level); `absTree_of_pool` (the pool's resident page
      images form an `AbsTree` whose `TreeInv` is the quiescent
      invariant of `Test/TreeChecker`); `tree_ops_model`
      (`Tree.get/put/erase/scanRange` act on the finite-map
      model exactly as `findVal`/`modelInsert`/`modelErase`/
      `absScan` say). Real statements need the Stage 5/6
      refinement definitions, which do not exist yet; depends
      on Clusters A, B, C, E landing first (or being assumed
      as hypotheses).

## Stage 3 — Lock-manager foundations

- [x] Stripe state machine: per-key conflict exclusion (two
      holders of conflicting modes on one key is impossible),
      derived from the 64-stripe FNV-1a table in LockManager.lean.
      LANDED ROUND 5 (2026-11-30): `Proofs/LockFacts.lean` — pure
      `LockState` abstraction (assoc-list stripe maps, `stripeOf`
      IS `LockManager.stripeIndex`, split checked by `rfl`);
      `Compatible`/`TableInv` preserved by every `LStep`
      (`tableInv_init/step/reach`), headline `exclusion_reachable`.
      Falsification recorded: unconditional grant-compatibility is
      FALSE (`grant_conflict_counterexample`); the proved form is
      `noConflict_grant_compatible` (grant-when-no-conflict, exactly
      what `tryAcquire` enforces by denying). Gaps recorded in the
      file header: mutexes/IO (Stage 0 platform assumption),
      HashMap-vs-assoc-list, retained-empty-entry, Array-vs-List
      holders, Nat-vs-Array stripe index, `decide`-vs-`==`
      (all `rfl`-bridged), `releaseKeys`-list over-approximation;
      IO transfer is the Stage 5/6 refinement obligation.
- [x] NoWait semantics: a conflicting request fails immediately
      (returns denial) rather than blocking, in the state machine.
      LANDED ROUND 5: `tryAcquire_conflict_denied` /
      `tryAcquire_noconflict_granted` (decision),
      `tryAcquire_denied_same` (denial leaves state unchanged),
      `tryAcquire_total` (every call resolves; no wait loop in the
      code).
- [x] Locks are released only at transaction end (commit/abort
      paths), never mid-transaction.
      LANDED ROUND 5: `acquire_preserves_presence` (acquire never
      removes a holder), `mem_holdersAt_releaseKeys` (release
      touches only the ending tx), headline `step_removal_txend`
      (every holder-removing step is `.TxEnd`; commit+abort both
      funnel through `releaseLocks`, audited in the file header).
- [x] Fairness/liveness is out of scope for Theorems A/B; note
      starvation-freedom is not claimed.
      DISCHARGED AS A SCOPE NOTE (round 24): nothing in the
      development asserts liveness. The abstraction faithfully
      reflects why — a denied request returns `false` (NoWait) and
      may be denied indefinitely under contention
      (`LockFacts.tryAcquire_denied_same`, and the `tryAcquire_total`
      note), and Theorems A/B are safety statements (no dirty /
      non-repeatable reads; recovery equals the committed prefix).

## Stage 4 — Tx discipline (audit against Tx.lean's actual paths)

LANDED ROUND 16 (2026-11-30): `Proofs/TxDiscipline.lean` — a pure
per-transaction lifecycle (`TxLocal`: `dbUsable` gate, phase,
locks, ordered write set, this tx's WAL records, reads) with a
28-constructor step relation, one per code path (checkUsable
failure, get/put/delete_/scanRange in their ok/denied/invalid/
missing/leaf-reject/abort variants, commit rw/ro, rollback,
forceAbort), a line-by-line code map in the header, and gaps
(a)–(h) recorded (no mutexes/IO — Stage 0 assumption; folded
validation; no LSNs; abort always succeeds; **commit append/flush
failure not modelled** — cf. Model.lean 873–878; close/shutdown
beyond force-rollback; tree/WAL IO abstracted; per-tx mode tracks
the manager's upgraded holder mode).

- [x] Get: shared lock acquired before the tree read and held to
      tx end (or the tx aborts).
      `read_lock_precedes` (every `TreeRead k` is preceded by a
      granted `LockReq k m true`; mode existential — see the
      clarification below).
- [x] Put/Delete: exclusive lock before the write; WAL record
      appended before the tree update (write-ahead at Tx level).
      `writeahead_ordered` (granted X-lock precedes the write, the
      WAL `Update` precedes the apply, and `WriteSetPush` sits
      between append and apply, with the pushed before-image in the
      end write set).
- [x] ScanRange: shared locks taken at copy-out on every returned
      key (F4); denial aborts the scan's transaction.
      `scan_reads_locked` (only returned keys are locked and read),
      `discard_means_abort` (a discarded partial result implies
      Aborted, reads unchanged, locks empty, `ReleaseAll` present).
- [x] Commit: COMMIT record appended and flushed before locks are
      released; abort (explicit, M3 forced, NoWait denial) does
      per-key undo then releases.
      `commitRW_orders` (COMMIT precedes flush-past-end precedes
      release), `abort_undo_then_release` (full write-set undo
      coverage before release), `undo_first_is_last`,
      `commitRO_effect` (read-only commit appends nothing).
- [x] Every public Tx path is covered by the audit — no path
      reads or writes without the discipline above (check_usable
      ordering, poisoned-Db behaviour included).
      The 28 constructors exhaust the audited paths; `check_first`
      / `usable_gates` place `CheckUsable` first and block every
      mutating step on it, `step_phase` pins the phase
      transitions, and `no_release_no_loss` /
      `locks_held_to_end` cover lock retention. `release_is_txend`
      / `release_covers_removal` bridge to `LockFacts.step_removal_txend`.
- [x] Put's per-operation leaf-limit rejection path: the check
      runs after the exclusive lock is taken and the before-image
      read, leaving the tx active and holding X with nothing
      logged (noted in Proofs/Model.lean's Step docstring during
      the round-2 review); audit its exact lock/write-set state
      against the model.
      `leafReject_audit` + `leafReject_effect`: phase stays
      Active, X is held, WAL and write set are unchanged, and it
      is the only path combining `ValidationReject` with a
      `TreeRead`.
      CLARIFICATION (protocol-compliant, not a weakening of a
      false claim): the lock-mode wording needs the mode
      qualification — `put`/`delete_` read their before-image
      under the EXCLUSIVE lock (Tx.lean 228, 304), only `get`
      (283) and scan copy-out (362) use Shared; the ∃-mode form is
      proved and each path's exact mode is pinned by its
      constructor. Also, the "holding X" claim would be false for
      a push-only lock list when the key was pre-held Shared
      (get-then-put), so `acquireLocks` models the manager's real
      upgrade (`acqMode`, the `grantHolders` held-by-self branch).

## Stage 5 — Theorem B assembly (crash recovery)

- [x] Analysis correctness: `analyzeWal` computes exactly the
      decodable valid prefix, `validLogEnd`, `maxTxId`, and (D18)
      `lastCheckpointLsn`; a torn/corrupt tail ends the prefix.
      LANDED ROUND 11 (2026-11-30), pure half:
      `Proofs/WalAnalysis.lean` — `decodeStep`/`decodePrefixD`
      mirrors, fuel stability (`decodePrefixFuel_stable`,
      `_take`), tiling (`decodePrefixD_tiles` via
      `encodeLogRecord_of_decode`, `prefixD_le`), maximality
      (`prefixD_stops`, `analyzeWal_prefix_tiles_and_stops`),
      and the five `WalAnalysis` fields
      (`analyzeWal_maxTxId` reusing `maxTxIdOf`,
      `analyzeWal_lastCheckpoint_{none,spec,cases}` = start
      offset of the last Checkpoint, `losers_mem_iff`,
      `analyzeWal_validLogEnd`, `analyzeWal_committed`,
      `analyzeWal_correspondence`). Header CODE MAP maps
      `analyzeWal` lines 170–200 and `readRecordAt` 62–82 onto
      the mirror; four explicit gaps recorded: the `.error` I/O
      branch has no pure counterpart, HashMap-vs-List issues only
      membership, UInt64 wrapping (no-wrap form carries
      `bs.size < 2^64`), and no IO/mutex/scheduler. Executable
      sanity: a 5-record WAL + 3 garbage bytes gives
      `validLogEnd = 149`, size 152, `lastCheckpointLsn = 33`,
      `maxTxId = 9`, committed {7}, losers {9}. The IO transfer
      (`readAt`, the `while` loop) stays the Stage 5/6
      refinement obligation.
- [x] Redo correctness: replaying committed after-images from the
      replay start (0 or the last checkpoint) over the durable DB
      file yields the committed state as of the prefix end,
      using the Stage 2 idempotence and checkpoint-certificate
      facts (a checkpoint certifies the DB file is durable through
      its own LSN; no transaction spans a checkpoint).
      LANDED ROUND 13 (2026-11-30), content/lookup level:
      `Proofs/RedoUndo.lean` —
      `redoSeg_lookup_of_segment_committed_replayStart` (every key
      a committed tx wrote at/after the D18 replay start holds its
      final committed value; no `DurableStateOk`, no
      `SegConsistent`), `committedStateFrom_lookup_eq_of_last`,
      `redoSeg_lookup_of_untouched`, and the combined
      `redoSeg_lookup_eq_committedStateFrom`. The reach is stated
      exactly: committed-written segment keys plus untouched keys;
      loser-only keys are undo's business, so redo makes no claim
      about them.
- [x] Undo correctness: after redo, per-key undo removes exactly
      the loser transactions' effects on the segment.
      LANDED ROUND 13, content/lookup level:
      `undoSeg_redoSeg_lookup_eq_committedStateFrom` and
      `recover_lookup_eq_committedStateFrom`, reusing
      `undoSeg_redoSeg_cases`. Two hypotheses are NOT derivable
      from `DurableStateOk` and are named explicitly:
      `SegConsistent S seg` (the segment before-images are the
      values `Tx.put`/`Tx.delete_` read — the falsification in
      `RecoveryFacts.firstBefore_not_segStart_without_consistency`
      stands) and `CheckpointStartOk init recs S` (the D18
      content-level certificate: on keys the post-checkpoint
      segment does not commit, the checkpoint-time content already
      holds the prefix's final committed value). `DurableStateOk`
      constrains `d.dbContent`, not a checkpoint-time `S`, so
      neither follows from it; discharging both is the Stage 5/6
      refinement obligation.
- [x] D8(b) rebuild path: `replayCommitted` from offset 0 into a
      fresh file yields the same committed state (the torn-page
      fallback of Theorem B).
      LANDED ROUND 13:
      `recoverRebuild_lookup_eq_committedStateFrom` (lookup level,
      under `RebuildCoversInit init recs`),
      `recoverRebuild_eq_committedStateFrom_empty` (`rfl`: rebuild
      is exactly `committedStateFrom [] recs`), and
      `recoverRebuild_eq_committedStateFrom_of_init_empty`
      (`init = []`, the code's rebuild setting —
      `Open.lean` builds a fresh DB with empty content).
- [x] Theorem B assembled: for every crash point, `Db.open`'s
      recovery result equals the state of the longest committed
      prefix of the intact log (from startup, or from the last
      checkpoint when one is in the intact prefix).
      ASSEMBLED ROUNDS 13/22 (2026-11-30) at the model level in the
      adopted form: `TheoremBAdopted` (`theoremB_adopted`) and the
      hypothesis-reduced `TheoremBAdoptedSegFirst`
      (`theoremB_adopted_segFirst`, `SegConsistent` replaced by the
      derived `SegFirst`), plus the hypothesis-free execution form
      `undoSeg_redoSeg_cases_of_execution` under the checkpoint's
      `hNoActive`. The remaining step — that the IO code's recovery
      (`Db.open` / `Recovery.runRecovery`) realizes this model
      recovery, and that a crash's durable state satisfies the named
      facts — is the SINGLE refinement hypothesis, isolated in
      `Proofs/Refinement.lean` (round 24), not a per-theorem
      assumption.
      ROUND 13: assembled at the LOOKUP level as
      `theoremB_lookup` (both `recover` and `recoverRebuild`
      conjuncts) and `theoremB_lookup_nil` (`init = []`), with the
      four hypotheses `DurableStateOk`, `SegConsistent`,
      `CheckpointStartOk`, `RebuildCoversInit` named.
      FALSIFIED AS STATED, per the falsification protocol: the
      literal `Model.TheoremB` is FALSE
      (`theoremB_not_holds : ¬ Model.TheoremB`). Counterexample:
      `init = [(k, v)]`, empty trace, empty durable WAL — then
      `DurableStateOk` holds, recovery returns `init`, but the
      D8(b) conjunct demands `recoverRebuild d = init` while
      rebuild replays into EMPTY content, giving `[]`. The
      rebuild path only makes sense when the WAL spans the DB's
      whole life, i.e. when the DB was created empty (`init = []`,
      which is what `writeFreshFile` does); the model's `init` is
      the startup content, a different thing.
      DECISION (Ryo, 2026-11-30): ADOPTED. Theorem B is the
      lookup-level statement; `Proofs/RedoUndo.lean` fixes it as
      `TheoremBAdopted` with `theoremB_adopted : TheoremBAdopted`
      (assembled from `theoremB_lookup`, `init = []` where the
      rebuild conjunct needs the code's fresh-DB setting). The
      literal `Content` list equality of `Model.TheoremB` stays
      only as the recorded false form refuted by
      `theoremB_not_holds`; a list equality would require
      canonicalising `Content` (uniqueness + order), which the
      model deliberately does not build in.

## Stage 6 — Theorem A assembly (isolation)

LANDED ROUND 19 (2026-11-30), in the adopted form (see the round-18
falsification below): `Proofs/Isolation.lean` proves
`theoremA_adopted : TheoremAAdopted`, where

```
TheoremAAdopted := forall init Realizable, ContentConsistent init ->
  (forall tr, Realizable tr -> BeginFresh init tr) ->
  PlatformMutexAtomicity init Realizable -> forall tr, Realizable tr ->
  NoDirtyReads init tr /\ NoNonRepeatableReads tr
```

The three hypotheses are exactly: the initial content is
duplicate-free/key-consistent (every real tree content is), the
no-transaction-id-reuse condition `BeginFresh` (automatic for fewer
than `2^64` begins -- the `UInt64` wrap caveat), and the single
platform assumption. Together with round 18's refutation
(`theoremA_literal_false`) this is the strongest true form proved.

- [x] Interleaving model instantiated with Stage 3/4 facts:
      every model step preserves the lock-discipline invariant.
      `Inv` (content = speculative fold; consistency; per-tx undo
      correspondence; write-set to pending coverage; `writers`:
      pending write implies Exclusive held; `soleX`: at most one
      Exclusive holder per key; `pendingLive`), preserved by
      every `Step` constructor: the content movers `Inv.put`,
      `Inv.delete`, `Inv.commit`, `Inv.abort` and the transparent
      / lock-only cases via `Inv.frame`, `Inv.lockNote`,
      `Inv.acquireKeys`, `Inv.begin` -- dispatched by `Inv.step`,
      lifted over executions by `Inv.execution`
      (`Inv.execution_suffix` for prefixes).
- [x] Read stability: a key read by a live transaction cannot be
      changed by another transaction until the reader ends
      (from shared/exclusive exclusion + hold-to-end).
      `HoldsSomeLock` + `holdsSome_step` / `holdsSome_exec` (a
      held lock survives every step until the transaction ends),
      `endsTx_step_nonactive`, and `readExpected_stable`
      (`readExpected_specStep_eq`) show the expected value for a
      read key is unchanged by every intervening step of another
      transaction.
- [x] No dirty reads: a transaction only reads states produced by
      committed transactions or itself (WAL/tree update ordering +
      undo on abort).
      `get_expected_of_inv` / `scan_expected_of_inv` via
      `lookup_foldPending_eq_readExpected` (own latest pending
      write, else committed), with `canAcquire_shared` + `writers`
      + `consistent` excluding other transactions' uncommitted
      writes; assembled in `noDirtyReads_of_execution`.
- [x] Phantom boundary: the Stage 0 decision is reflected in the
      statement -- range re-reads may observe newly committed
      inserts (ANSI RR), key reads may not change.
      REFLECTED: `NoNonRepeatableReads` quantifies only over keys
      actually read (`l.reads tx k v`), so newly committed inserts
      on unread keys are untouched -- the ANSI reading is built
      into the statement, as decided in Stage 0.
- [x] Theorem A assembled over the interleaving model, with the
      single mutex platform assumption as the only non-derived
      hypothesis.
      `theoremA_adopted : TheoremAAdopted` (the other two
      hypotheses are the adopted statement's canonicality and
      no-id-reuse refinements, recorded as risk (6)).

### Round 18 falsification (recorded, per protocol)

- `theoremA_literal_false : not Model.TheoremA`. Counterexample:
  `init = [(k, v1), (k, v2)]` (a duplicate-key association list,
  impossible in a real database content) with the trace
  `[begin 1, scan 1 "" "" init]`: `readExpected` gives `v1`, the
  scan returns both entries, contradiction (`cex_not_dirty`).
- Second gap, recorded not pinned (`2^64` begins would be needed to
  exhibit it): `TxId = UInt64` and `Step.begin` use `nextTxId + 1`,
  so ids can be reused after wrap; hence `BeginFresh`.
- DECISION REQUESTED (Ryo): adopt `TheoremAAdopted` (with
  `ContentConsistent init` and `BeginFresh`) as Theorem A. Adopted
  on evidence in the same way as risks (1), (4), (5).

## Axiom audit log

- Round 1 (2026-11-30): `#print axioms` on all 21 headline
  theorems audited in `Proofs/AxiomAudit.lean` (the three
  split/join identities, the three load/store round trips,
  `pushBytes_eq_append`, `Crc32c.updateRange_congr`,
  `crc32c_append`, the meta round trip, seal/verify, the eight
  `init` round trips, `decode_encode`,
  `decode_encode_of_canonical`): every one depends on exactly
  `[propext, Classical.choice, Quot.sound]` — no `sorryAx`, no
  native-code axiom. Full `lake build` green; test suite
  unchanged at 1,281,111 checks / 0 failures.
- Round 2 (2026-11-30): audit extended to 31 theorems — the 10
  additions (`crc32c_test_vector`, `Crc32c.update_single`,
  `Crc32c.updateRange_one`, `TreePage.cellInv_init`,
  `insertLeafCell_roundtrip`, `insertInternalCell_roundtrip`,
  `eraseCell_roundtrip`, `compact_roundtrip_le_one`,
  `insertLeafCell_oversize_none`, `encodeLogRecord_of_decode`)
  each depend on exactly `[propext, Classical.choice,
  Quot.sound]`; the 21 round-1 entries are unchanged. Full
  `lake build` green (incl. the new `Proofs/Model.lean` Stage 0
  definitions — definitions only, nothing to audit); test suite
  at 1,281,142 checks / 0 failures (+31 from the two pinned
  phantom regression tests in `Test/TxTest.lean`).
- Round 3 (2026-11-30): audit extended to 88 theorems — the 57
  additions (PageCodec: `compact_roundtrip`, `compact_master`,
  `liveContentBytes_eq_cellPrefix`,
  `insertCell_compact_first_eq`,
  `insertLeafCell_roundtrip_compact`,
  `insertInternalCell_roundtrip_compact`; LsnWal: 12 seed /
  meta / page-LSN / watermark headlines incl.
  `txIdSeed_wrap_counterexample` and `WbReach.covered`;
  RecoveryFacts: 10 headlines incl. `contentApplyImage_idem`,
  `undoSeg_redoSeg_cases`, `recover_lookup_cases`; TreeInv /
  TreeCorrect: 22 headlines incl. `moveRight_sound`,
  `absInsert_flatten`, `absErase_flatten`, `locateLeaf_spec`;
  TreeCorrectSplit: `cellInv_splitBaseImage`,
  `cellInv_insertFinal_append`, `slicePairs_length`;
  TreeCorrectScan: `absScan_leafwise`, `absScan_before_start`,
  `absScan_after_end`, `absScan_sorted`) each depend on a
  SUBSET of `[propext, Classical.choice, Quot.sound]`: across
  all 88 audited theorems, 68 use the full set, 7 use
  `[propext, Quot.sound]`, 11 use `[propext]` only, and 2
  (`WbReach.covered`, `inTree_root`) use no axioms at all; no
  `sorryAx`, no native-code axiom anywhere. Full `lake build`
  green (143 jobs); test suite unchanged at 1,281,142 checks /
  0 failures.
- Round 4 (2026-11-30): audit extended to 101 theorems — the 13
  additions (TreeCorrectScan Cluster E remainders:
  `mem_take_mono`, `mem_flatten_take_mono`,
  `locateLeaf_mono`, `list_window`, `filter_lt_eq_takeWhile`,
  `filter_ge_eq_dropWhile`, `filter_scanPred`,
  `absScan_window`, `window_split_three`,
  `absScan_decomp_single`, `absScan_decomp`,
  `absScan_start_leaf`, `absScan_end_leaf`) each depend on a
  SUBSET of `[propext, Classical.choice, Quot.sound]`: 5 use
  the full set (`filter_ge_eq_dropWhile`, `absScan_window`,
  `absScan_decomp_single`, `absScan_decomp`,
  `absScan_start_leaf`), 5 use `[propext, Quot.sound]`
  (`mem_take_mono`, `mem_flatten_take_mono`, `list_window`,
  `window_split_three`, `absScan_end_leaf`), and 3 use
  `[propext]` only (`locateLeaf_mono`,
  `filter_lt_eq_takeWhile`, `filter_scanPred`); no `sorryAx`,
  no native-code axiom anywhere. Full `lake build` green; test
  suite unchanged at 1,281,142 checks / 0 failures
  (proofs-only change: no `JomoDB/` implementation file
  touched).
- Round 5 (2026-11-30): audit extended to 114 theorems — the 13
  additions (LockFacts: `stripeOf_bound`, `tableInv_init`,
  `tableInv_step`, `tableInv_reach`, `exclusion_reachable`,
  `noConflict_grant_compatible`,
  `grant_conflict_counterexample`,
  `tryAcquire_conflict_denied`,
  `tryAcquire_noconflict_granted`, `tryAcquire_denied_same`,
  `tryAcquire_total`, `acquire_preserves_presence`,
  `step_removal_txend`) each depend on a SUBSET of `[propext,
  Classical.choice, Quot.sound]`: 1 uses the full set
  (`grant_conflict_counterexample`), 12 use `[propext,
  Quot.sound]`; no `sorryAx`, no native-code axiom anywhere.
  Full `lake build` green (145 jobs); test-suite execution
  remains blocked by the sandbox (`/home/hatch` scratch path),
  but the change is proofs-only (one new `Proofs/` file plus
  audit/doc wiring), so test outcomes are unaffected by
  construction.
- Round 6 (2026-11-30): audit extended to 118 theorems — the 4
  additions (TreeCorrectSplit Cluster C remainders:
  `buildLeafImage_some_props`, `leafSeq_buildLeafImage`,
  `pageLocalInv_buildLeafImage`,
  `splitLeaf_page_postconditions`), all depending on the full
  set `[propext, Classical.choice, Quot.sound]`; no `sorryAx`,
  no native-code axiom anywhere. Full `lake build` green (145
  jobs); test-suite execution remains blocked by the sandbox,
  but the change is proofs-only (append-only to one `Proofs/`
  file plus audit/doc wiring), so test outcomes are unaffected
  by construction.
- Round 7 (2026-11-30): audit extended to 125 theorems — the 7
  additions (TreeInv Cluster F remainders: `inTree_children`,
  `intree_level`, `intree_leaf_depth`,
  `inTree_singleton_shape`,
  `treeInv_singleton_counterexample`,
  `treeInv_singleton_necessary`,
  `treeInv_singleton_restated`), all depending on the full set
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no
  native-code axiom anywhere. Full `lake build` green (145
  jobs); test-suite execution remains blocked by the sandbox,
  but the change is proofs-only (append-only to one `Proofs/`
  file plus audit/doc wiring), so test outcomes are unaffected
  by construction.
- Round 8 (2026-11-30): audit extended to 129 theorems — the 4
  additions (CompareOrder Cluster B: `compareBytes_eq_lexCmp`,
  `compareLinOrder`, `keyLt_compareLinOrder`,
  `keyLe_compareLinOrder`), all depending on the full set
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no
  native-code axiom anywhere. Full `lake build` green (147
  jobs); test-suite execution remains blocked by the sandbox,
  but the change is proofs-only (one new `Proofs/` file plus
  audit/doc wiring), so test outcomes are unaffected by
  construction.
- Round 9 (2026-11-30, infrastructure): the test-suite blocker
  recorded in rounds 4–8 is REMOVED and the suite is re-baselined
  for real. Cause: the 14 `Test/*.lean` scratch-dir constants
  hard-coded the original working copy's absolute path
  (`/home/hatch/workspace/JomoDB-clone/lean/.lake/test-scratch`),
  which does not exist in this environment, so `jomodb-test` died
  on its first scratch write. Fix: the constant is now the
  relative `.lake/test-scratch`, resolved against the process cwd
  — the parent and the spawned CLI children inherit the same cwd,
  so path identity is preserved, and `IO.FS.createDirAll` creates
  the directory. This is a test-infrastructure change only: no
  `JomoDB/` implementation file, no `Proofs/` file and no test
  assertion was touched. Verified: `cd lean &&
  ./.lake/build/bin/jomodb-test` prints **1,281,142 checks, 0
  failures**, exactly the documented M4/Tree baseline — so the
  proofs-only rounds 4–8 are now regression-checked against the
  full suite rather than argued by construction. (The ReplTest
  CLI path already self-resolves to the sibling `jomodb-cli`, so
  no environment variable is needed.)
- Round 10 (2026-11-30): audit extended to 138 theorems — the 9
  additions (TreeInv Cluster A part 1: `InTree_update_of`,
  `InTree_of_update`, `type_insertLeafCell`,
  `highKey_insertLeafCell`, `rightLink_insertLeafCell`,
  `level_insertLeafCell`, `treeInv_absErase`,
  `treeInv_absInsert_noSplit`), all depending on the full set
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no
  native-code axiom anywhere. Full `lake build` green (147
  jobs); test suite run: **1,281,142 checks / 0 failures**.
- Round 11 (2026-11-30): audit extended to 149 theorems — the 11
  additions (WalAnalysis, Stage 5 item 1:
  `decodePrefixFuel_stable`, `decodePrefixFuel_take`,
  `decodePrefixD_tiles`, `prefixD_le`, `prefixD_stops`,
  `analyzeWal_prefix_tiles_and_stops`, `analyzeWal_maxTxId`,
  `analyzeWal_lastCheckpoint_cases`, `losers_mem_iff`,
  `analyzeWal_validLogEnd`, `analyzeWal_committed`,
  `analyzeWal_correspondence`), all depending on the full set
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no
  native-code axiom anywhere. Full `lake build` green (149
  jobs).
- Round 12 (2026-11-30): audit extended to 157 theorems — the 8
  additions (TreeChain, Cluster A parts 2-4: `treeInv_leafChain_eq`,
  `treeInv_leafChain_def`, `leafBlocks_chainInv`,
  `treeInv_leafChain_chainInv`,
  `treeInv_leafChain_chainInv_shape`, `treeInv_to_weak`,
  `treeInv_root_split`, `treeInv_root_split_obstructs`), all
  depending on the full set `[propext, Classical.choice,
  Quot.sound]`; no `sorryAx`, no native-code axiom anywhere. Full
  `lake build` green (151 jobs).
- Round 13 (2026-11-30): audit extended to 166 theorems — the 10
  additions (RedoUndo, Stage 5 items 2-5:
  `committedStateFrom_lookup_eq_of_last`,
  `redoSeg_lookup_of_segment_committed_replayStart`,
  `redoSeg_lookup_eq_committedStateFrom`,
  `undoSeg_redoSeg_lookup_eq_committedStateFrom`,
  `recover_lookup_eq_committedStateFrom`,
  `recoverRebuild_lookup_eq_committedStateFrom`,
  `recoverRebuild_eq_committedStateFrom_of_init_empty`,
  `theoremB_lookup`, `theoremB_lookup_nil`,
  `theoremB_not_holds`), all depending on a subset of
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no
  native-code axiom anywhere. Full `lake build` green (153 jobs);
  test suite: 1,281,142 checks / 0 failures.
- Round 15 (2026-11-30): audit extended to 181 theorems — the 13
  additions (RedoIdem, Stage 2 redo idempotence:
  `modelInsert_idem` [no axioms], `findVal_insert_same`,
  `leafSeq_insert_same_value_findVal`, `leafSeq_put_overwrite_same`,
  `take_drop_insert_getElem?`, `absInsert_flatten_idem`,
  `absInsert_flatten_all`, `absInsert_chainInv_all`,
  `chainFold_flatten`, `foldl_modelInsert_dup`,
  `chainFold_flatten_dup`, `reinsert_same_pos_not_noop`,
  `absInsert_repeated_split_changes_shape`), all on a subset of
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no
  native-code axiom anywhere. Full `lake build` green (155 jobs);
  test suite: 1,281,142 checks / 0 failures.
- Round 16 (2026-11-30): audit extended to 190 theorems — the 9
  additions (TxDiscipline, Stage 4 items 1-6:
  `read_lock_precedes`, `writeahead_ordered`,
  `discard_means_abort`, `commitRW_orders`,
  `abort_undo_then_release`, `locks_held_to_end`,
  `release_is_txend`, `leafReject_audit`, `scan_reads_locked`),
  all on a subset of `[propext, Classical.choice, Quot.sound]`; no
  `sorryAx`, no native-code axiom anywhere. Full `lake build`
  green (157 jobs); test suite: 1,281,142 checks / 0 failures.
- Round 17 (2026-11-30): audit extended to 194 theorems — the 4
  additions (TreeChain Cluster A item 3:
  `inTree_forward_of_parent_insert`, `inTree_mid_of_post`,
  `splitMidInv_link`, `treeInv_split_post`), all on the full set
  `[propext, Classical.choice, Quot.sound]`. NOTE: the two concrete
  evidence blocks (`ConcreteWitness.*`, `ConcreteObstruction.*`)
  use `native_decide` and are deliberately NOT audited; they are
  executable evidence, and every kernel-checked theorem remains
  free of native-code axioms. Full `lake build` green (157 jobs);
  test suite: 1,281,142 checks / 0 failures.
- Round 18 (2026-11-30): audit extended to 203 theorems — the 9
  additions (Isolation, Stage 6 part 1: `theoremA_literal_false`,
  `cex_not_dirty`, `lookup_foldPending`, `canAcquire_shared`,
  `canAcquire_exclusive`, `soleX_lockAcquire_exclusive`,
  `Inv.abort`, `Inv.commit`, `Inv.put`), all on the full set
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no
  native-code axiom. Full `lake build` green (159 jobs); test
  suite: 1,281,142 checks / 0 failures.
- Round 20 (2026-11-30): audit extended to 218 theorems — the 6
  additions (LeafSearch, Cluster D item 1: `lbFrom_spec`,
  `leafLowerBound_eq`, `leafLowerBound_unique`,
  `leafLowerBound_first_not_less`,
  `leafLowerBound_eq_cellCount_of_none`,
  `leafLowerBound_findVal`), all on the full set `[propext,
  Classical.choice, Quot.sound]`; no `sorryAx`, no native-code
  axiom. Full `lake build` green (161 jobs); test suite: 1,281,142
  checks / 0 failures.
- Round 21 (2026-11-30): audit extended to 226 theorems — the 8
  additions (SegConsistent, Stage 2 per-key undo: 
  `segConsistent_imp_segFirst`, `segFirst_of_execution`,
  `segFirst_of_execution_initial`,
  `firstBefore_eq_segStart_of_segFirst`,
  `firstBefore_eq_segStart_of_execution`,
  `firstBefore_eq_segStart_of_execution_initial`,
  `noPendingWrites_necessary`,
  `exists_execution_not_segConsistent`), all on the full set
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no
  native-code axiom. Full `lake build` green (163 jobs); test suite:
  1,281,142 checks / 0 failures.
- Round 23 (2026-11-30): audit extended to 249 theorems — the 13
  additions (WalBridge, model WAL decode bridge:
  `canonical_updRecord`, `canonical_commitRecord`,
  `canonical_abortRecord`, `canonical_checkpointRecord`,
  `wellFormed_updRecord`, `decodeValidPrefix_append`,
  `decodeValidPrefix_walBytesOf`, `decodeValidPrefix_state_wal`,
  `decodeValidPrefix_durableOf`,
  `replayStart_decodeValidPrefix_walBytesOf`,
  `decodeValidPrefix_append_invisible_false`,
  `decodeValidPrefix_walBytesOf_norm`, `canonical_iff`). Axioms: the
  three `canonical_*Record` (Commit/Abort/Update) use NONE,
  `wellFormed_updRecord`/`canonical_iff` use `[propext]`, the rest a
  subset of `[propext, Classical.choice, Quot.sound]`; no `sorryAx`,
  no native-code axiom. Full `lake build` green (165 jobs); test
  suite: 1,281,142 checks / 0 failures.
- Round 24 (2026-12-01): audit extended to 252 theorems — the 3
  additions (Refinement: `CodeRefinesModel`,
  `theoremA_of_refinement`, `theoremB_of_refinement`), all on the
  full set `[propext, Classical.choice, Quot.sound]`; no `sorryAx`,
  no native-code axiom, and no `axiom` declaration anywhere. Full
  `lake build` green (167 jobs); test suite: 1,281,142 checks /
  0 failures. With this round every checkbox in this plan is closed
  (proved, or discharged as a scope note / the single labelled
  refinement premise).
- Round 25 (2026-12-01): audit extended to 259 theorems — the 7
  additions (TreeChain witness follow-up: `setLeftmostChild_eq_some`,
  `cellInv_insertFinal_append_gen`,
  `ConcreteWitness.six_treeInv`, `six_leafChain`,
  `six_not_chainInv`, `six_not_pageRanges`,
  `ConcreteObstruction.obstruct_concrete`), all on the full set
  `[propext, Classical.choice, Quot.sound]`. The 139 `native_decide`
  uses are gone: NO `native_decide`, no `sorryAx`, no `axiom`
  declaration remains in `Proofs/`. Full `lake build` green (167
  jobs); test suite: 1,281,142 checks / 0 failures.
- Round 22 (2026-11-30): audit extended to 236 theorems — the 10
  additions (SegConsistent Stage 5 closure:
  `undoSeg_redoSeg_cases_segFirst`,
  `undoSeg_redoSeg_lookup_eq_committedStateFrom_segFirst`,
  `recover_lookup_eq_committedStateFrom_segFirst`,
  `TheoremBAdoptedSegFirst`, `theoremB_adopted_segFirst`,
  `theoremB_adopted_of_segFirst`,
  `undoSeg_redoSeg_cases_of_execution`,
  `noPendingWrites_of_noActive` [no axioms], `segFirst_prefix`
  [`propext` only], `theoremB_lookup_segFirst`), all on a subset of
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no
  native-code axiom. Full `lake build` green (163 jobs); test suite:
  1,281,142 checks / 0 failures.
- Round 19 (2026-11-30): audit extended to 212 theorems — the 9
  additions (Isolation, Stage 6 part 2: `Inv.delete`, `Inv.frame`,
  `Inv.begin`, `Inv.step`, `Inv.execution`,
  `noDirtyReads_of_execution`, `noNonRepeatableReads_of_execution`,
  `TheoremAAdopted`, `theoremA_adopted`), all on the full set
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no
  native-code axiom. Full `lake build` green (159 jobs); test
  suite: 1,281,142 checks / 0 failures.
- Round 14 (2026-11-30): Theorem B adopted by Ryo. Added
  `TheoremBAdopted` and `theoremB_adopted` (audit 168 theorems, both
  on `[propext, Classical.choice, Quot.sound]`, no `sorryAx`); the
  literal `Model.TheoremB` remains only as the refuted form
  (`theoremB_not_holds`). Full `lake build` green (153 jobs).

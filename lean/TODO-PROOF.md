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

Round 4 (2026-11-30): no `private` removals in any
implementation file — verified by diffing every worker copy
against the pre-round tree: the only changed files are the
six proof modules listed in the audit log below.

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
- [ ] Relate the model to the code: an abstraction/refinement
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
      Round 7 (2026-11-30): Stage 5 discharged the
      model-level content of Theorem B (strongest true
      form) and the pure/byte-level analysis
      correspondence; the refinement argument itself
      remains open and is now Stage 6's, together with
      showing the implementation's crash states satisfy
      `DurableStateOk` (which Round 7 showed is not
      derivable inside the model).
      Round 8 (2026-12-01): Stage 6 discharged the
      component ties at the abstract/audit level — the
      crash-state `DurableStateOk` derivation and the
      `WellFormed` derivation (the two Stage 5 adoption
      obligations), the scan completion-point ordering,
      and the `analyzeWal` fold tie — each with its
      residual named in its Stage 6 / Stage 5 note. The
      refinement argument ITSELF (real IO executions
      follow the model's steps) remains open: it is the
      same single residual that appears as the prose IO
      tie in those packages and, for Tree operations, as
      Cluster D's named missing piece. The checkbox stays
      open for that argument; nothing in Rounds 7–8
      silently closes it.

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
      Round 7 (2026-11-30): the transfer remains open and
      is RE-DEFERRED to Stage 6 — Stage 5 completed
      Theorem B at the model level with `DurableStateOk`
      as a hypothesis (its derivation from model
      executions is refuted; see the Stage 5 notes), so
      this item's refinement content now sits entirely on
      the implementation side of the Stage 6 refinement.
      Round 8 (2026-12-01): DISCHARGED — the transfer is
      exactly the DurableStateOk derivation of Stage 6's
      adoption obligation (a): in
      `Proofs/DurableStateOkDerivation.lean`, the
      write-back step of both abstract systems carries
      this item's watermark discipline as its side
      condition (a key's value may be copied to the
      durable content only when every Update record on
      that key lies within the flushed prefix — the
      per-key shadow of flushed-through-page-LSN), and
      `DurableStateOk` is derived for every reachable
      crash state. The residual is the prose IO tie named
      in that module (real IO executions follow the
      abstract steps).
- [x] Redo idempotence: applying a committed record's after-image
      twice equals applying it once (absolute images), at page and
      tree level.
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
      Round 7 (2026-11-30): RE-DEFERRED to Stage 6 —
      Stage 5 consumed only the content-level half (redo
      correctness in `theoremB_recover_lookup`); the
      tree-level half is downstream of Cluster D's
      `tree_ops_model` refinement.
      Round 8 (2026-12-01): DISCHARGED in strongest true
      form in `Proofs/TreeIdem.lean` — at the pure level,
      `modelInsert_idem` is unconditional, while
      `modelErase_idem` unconditional is FALSE
      (`modelErase_idem_unconditional_false`, by `rfl`:
      with duplicate keys, erase removes only the first
      occurrence, so a second application differs); the
      strongest true form `modelErase_idem_of_nodup` is
      proved, and chain-level idempotence at
      `compareLinOrder` is proved
      (`absInsert_flatten_idem`, `absErase_flatten_idem`,
      and the `ByteArray` instantiations
      `absInsert_flatten_idem_bytes` /
      `absErase_flatten_idem_bytes`). The one remaining
      identification — IO `Tree.put`/`Tree.erase` act as
      the model operations — is Cluster D's
      `tree_ops_model`, which stays open there on its
      single named missing piece (see Cluster D's Round 8
      note); this item's own claim is discharged at every
      level it can be stated without that refinement.
- [x] Per-key undo correctness on the recovery segment: restoring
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
      Round 7 (2026-11-30): the discharge resolves
      NEGATIVELY for the literal predicate — `SegConsistent`
      is FALSE for execution segments
      (`Proofs/TheoremBCounterexamples.lean`'s
      `segConsistent_false_for_execution_segment`: its
      all-images evolution ignores runtime abort-undo) —
      and the undo correctness this item states is PROVED
      without it in Stage 5 (see the Stage 5 Undo item):
      the first-before-image fact is derived from execution
      invariants (`WalInvariants`' `Honest` +
      `WalEvolution.evolveContent_lookup_eq_effFold` +
      `SegmentFacts.firstBefores_first_update`). The
      conditional form (a) above remains true as stated.
      Item DISCHARGED by replacement.
- [x] Tree invariants I1–I4 (as checked by the test-suite invariant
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
      Round 4 (2026-11-30): Cluster F's basic facts proved
      (`Proofs/TreeFacts.lean`: `inTree_children` forward +
      inversion, `intree_level`, and `treeInv_singleton` in
      corrected form — see the Cluster F remainder item for
      its falsification). Cluster A is PARTIALLY assembled in
      `Proofs/TreePreserve.lean`: the owed definitions
      (`AbsTree.update`, fuelled `AbsTree.dfsLeaves`,
      `AbsTree.leafChain`), `treeInv_leafChain_def`,
      `treeInv_absErase` and `treeInv_absInsert_noSplit`
      (located erase / no-split insert preserve `TreeInv`),
      the split-link step `treeInv_split_link` into the
      weakened intermediate invariant `TreeInvMid`, the
      page-level posting component
      `pageLocalInv_insertInternalCell`, and the root split
      `treeInv_root_split` — the last in `TreeInvWeak` form
      (leaf-root case), for the reason flagged next. Still
      open: `treeInv_leafChain_chainInv` (FALSIFIED over
      `TreeInv` as defined — see the Cluster A remainder
      item) and `treeInv_split_post` step (ii) (exact
      signature fixed there, targeting `TreeInvWeak`).
      DEFINITION ISSUE FLAGGED FOR RYO: `TreeInv.i3_link`
      (Round 3, `Proofs/TreeInv.lean`) demands the right-link
      target be `InTree` at the source's routed HIGH bound,
      but the checker (`Test/TreeChecker.lean`) verifies only
      successor LOW = source highKey plus chain = DFS order —
      and indeed the strong clause already fails for an
      ordinary two-leaf tree (the target's own routed high
      is `none`, not the source's high — the next-separator
      case needs ≥ 3 leaves on the level), and is
      falsified by proof for the root-split case
      (`treeInv_root_split_not_strong`). The checker-faithful
      clause is the existential form used by `TreeInvWeak`
      (`∃ high₂, InTree t id₂ (some (highKey …)) high₂ depth
      ∧ level eq`). Round 4 did NOT edit `TreeInv.lean`:
      whether to redefine `TreeInv.i3_link` to the
      checker-faithful form (and re-prove the preservation
      items against the corrected predicate) is Ryo's
      decision.
      Round 5 (2026-11-30): BOTH definition decisions were
      made by Ryo and applied. (1) `TreeInv.i3_link` is
      redefined to the checker-faithful existential form in
      `Proofs/TreeInv.lean`; the preservation suite is
      re-proved against the corrected predicate
      (`treeInv_absErase`, `treeInv_absInsert_noSplit`,
      `treeInv_leafChain_def`, `treeInv_split_link`,
      `treeInv_root_split` — the last now concluding
      `TreeInv` itself, leaf-root case); `TreeInvWeak` is
      now equal in strength to `TreeInv`
      (`treeInv_weak_iff`), and
      `treeInv_root_split_not_strong` is REMOVED — the
      falsification is resolved: the old strong clause was
      the defect, not the implementation's trees. (2) The
      internal-I2 field `i2_sep_range` (every separator key
      of a reachable internal page lies in the page's own
      routed range) is added to `TreeInv` (mirrored in
      `TreeInvWeak`; `TreeInvMid` gains `i2_sep_range`,
      `src_key_range`, and `sib_link_end`); with it,
      `treeInv_leafChain_chainInv` is PROVED
      (`Proofs/TreeChainInv.lean`, at the concrete
      `compareLinOrder` instance) — the Round 4
      counterexample (Q sep [3], P sep [95], R sep [10])
      now fails `TreeInv` at P, since [95] ∉ [none, [3]).
      `treeInv_split_post` step (ii) is also PROVED
      (`Proofs/TreeSplitPost.lean`; `hsrcpar` in the
      unique-parent factorisation form — the bounds-only
      phrasing was shown insufficient, see the Cluster A
      note). The checkbox stays open for the internal-root
      case of the root split, which remains unassembled.
      Round 8 (2026-12-01): the internal-root case is
      PROVED (`treeInv_root_split_internal`, see the
      Cluster A note), completing the tree-wide
      preservation assembly this item owed. The item is
      discharged: I1–I4 are stated over Tree operations
      (page-local and tree-wide forms) and preservation is
      proved at page level and over `AbsTree` for erase,
      no-split insert, split link, split posting, and both
      root-split cases, against the corrected (Round 5)
      predicate.
- [ ] B-link search/insert/delete correctness against a finite-map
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
      Round 4 (2026-11-30): the (b)-level debts are now
      discharged — Cluster B landed (`Proofs/KeyOrder.lean`:
      `compareBytes` IS the lexicographic linear order;
      `compareLinOrder` instantiates the `LinOrder` package
      at `ByteArray`, so § MoveRight / § ChainOps now apply
      to real keys), Cluster C's page-image assemblies landed
      (see its remainder item), and Cluster E is complete in
      full (see its remainder item). What remains of this
      item is exactly (c): the IO-level refinement, Cluster D
      below, whose items carry per-item justifications. The
      checkbox stays open for (c).
      Round 8 (2026-12-01): (c) narrowed but not closed —
      its binary-search component is PROVED
      (`leafLowerBound_eq`, Cluster D sub-item 1, in
      `Proofs/TreeRefine.lean`); the descent loop and the
      buffer-pool refinement remain, and are exactly
      Cluster D's single named missing piece (no IO
      refinement relation for Tree operations). The
      checkbox stays open with Cluster D.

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

- [x] Cluster A — tree-wide preservation over `AbsTree`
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
      Round 4 (2026-11-30), in `Proofs/TreePreserve.lean`
      (2,491 lines) — per sub-item:
      * Definitions: DONE — `AbsTree.update` as specified;
        `AbsTree.dfsLeaves` (fuelled DFS; fuel = root level
        suffices by `i4_levels`) and `AbsTree.leafChain` over
        it; also `AbsTree.installRootTree`.
      * `treeInv_leafChain_def`: PROVED (both membership
        directions against `InTree` at leaf type, plus the
        flatten characterisation), via a relativized
        `SubTree` reachability with `dfsLeaves_sound` /
        `subTree_dfsLeaves`.
      * `treeInv_absErase`: PROVED in the fixed located form
        (located leaf + valid position; no further side
        conditions).
      * `treeInv_absInsert_noSplit`: PROVED in the fixed
        located form (PageCodec roundtrip hypotheses,
        neighbour-key conditions, the inserted key in the
        leaf's routed range for every derivation, and the key
        absent from every `InTree` leaf).
      * `treeInv_leafChain_chainInv`: FALSIFIED over
        `TreeInv` as defined, per the falsification protocol.
        `i2_range` constrains leaf keys only against routed
        bounds; nothing constrains a separator against its
        page's own routed range when the neighbouring subtree
        is keyless, so a `TreeInv` tree can have leaf chain
        `[[90], [], [5], []]` (counterexample shape documented
        in `TreePreserve.lean`'s header: root `Q` internal
        level 2 with internal children `P`, `R` at level 1;
        `P`'s leaves `{90}`, `{}` under separator `[95]`,
        `R`'s leaves `{5}`, `{}` under separator `[10]`, and
        `Q`'s separator `[3]`; hand-checked against every
        `TreeInv` field; not machine-built). Strongest
        true components PROVED: `leafChain_leaf_sorted`
        (every leaf of the chain is internally `KeyLt`-sorted)
        and `keyLt_of_rightLink_step` (keys strictly increase
        along one right-link step, under explicit
        LinOrder-agreement hypotheses). The full claim needs
        an invariant `TreeInv` does not state — separator keys
        within the page's routed range (the "internal form"
        of I2) — plus Cluster B's transitivity to assemble
        the steps; whether to add that field to `TreeInv` is
        Ryo's decision (see the item-5 flag). NOT checked.
        Round 5 (2026-11-30): Ryo decided to add the field
        (`i2_sep_range`), and the statement is now PROVED as
        `treeInv_leafChain_chainInv` in
        `Proofs/TreeChainInv.lean`, in the concrete form
        `@ChainInv ByteArray ByteArray compareLinOrder
        t.leafChain` (no global `LinOrder ByteArray`
        instance exists in the development; at
        `compareLinOrder`, `<ₒ` is `KeyLt` definitionally).
        Assembled by induction over the fuelled DFS from the
        proved components (`leafChain_leaf_sorted`,
        range containment using `i2_sep_range` at internal
        nodes, Cluster B's order theory). DISCHARGED.
      * `treeInv_split_post`: step (i) PROVED —
        `treeInv_split_link` into the weakened intermediate
        invariant `TreeInvMid` (defined there: `TreeInv` with
        `i2_high`/`i3_end` exempting the split source,
        `i3_link` for the source replaced by the explicit
        (src, sib) facts, the sibling's fields carried
        explicitly; the sibling range's lower bound in the
        honest disjunction form). The split's page-image
        postconditions are hypotheses (Cluster C's
        `splitLeaf_page_postconditions` supplies them).
        Step (ii) NOT proved: its strong form is FALSE for
        the same `i3_link` reason as `treeInv_root_split`
        below; the page-level component is PROVED
        (`pageLocalInv_insertInternalCell`, full `PageLocalInv`
        preservation for a no-compaction `insertInternalCell`
        at slot ≥ 1). The remaining theorem's exact signature
        is FIXED (statement settled, proof not assembled;
        conclusion `TreeInvWeak (t₂.update par parImg')`,
        hypotheses: `TreeInvMid t₂ src sib splitKey`, the
        located parent at slot with
        `(internalCell (t₂.imgOf par) (slot-1)).child = src`,
        the `insertInternalCell` roundtrip hypotheses,
        separator-neighbour conditions, and the unique-parent
        factorisation `hsrcpar`); the two remaining
        obligations are a decomposition lemma for derivations
        in the updated tree and its forward mirror for `i3`
        targets. The fixed signature is recorded here, in
        this Cluster A note. NOT checked.
        Round 5 (2026-11-30): PROVED as
        `treeInv_split_post` in `Proofs/TreeSplitPost.lean`,
        conclusion `TreeInv` (the corrected predicate). The
        two obligations landed as `inTree_post_decomp` and
        `inTree_post_fwd`. Two phrasing points, both
        flagged in the module header: (i) `hsrcpar` is used
        in the unique-parent factorisation form (every
        child-edge derivation of `src` has parent `par` at
        slot `slot - 1`, with the bounds above) — the
        bounds-only phrasing is insufficient over abstract
        `AbsTree`: it admits a second parent pointing at
        `src` with matching bounds, whose stale derivation
        breaks `i2_high` after posting, and it does not
        imply `slot - 1 < cellCount`; the bounds form is
        recovered as the proved lemma
        `src_bounds_of_factorisation`. (ii) The assembly
        first closed modulo one extra hypothesis `hsibEnd`
        (`i3_end` at `sib` does not follow from Round 4's
        `TreeInvMid` — countermodel shape in
        TreeSplitPost.lean's header); it was discharged by
        adding the field `sib_link_end` to `TreeInvMid`
        (proved in `treeInv_split_link`), and the headline
        theorem `treeInv_split_post` carries no extra
        hypothesis beyond the shared section context,
        which includes `hfreshSib : ∀ l hh d,
        ¬ InTree t₂ sib l hh d` — the split sibling's
        freshness, flagged here as it is in the module
        header (item (3)): it is not part of the fixed
        signature's hypothesis list and does not follow
        from `TreeInvMid` (`sib_absent` forces only that
        a derivable `sib` would be keyless); it is the
        same fact `treeInv_root_split` carries explicitly,
        and it is true of the real split, where `sib` is
        a freshly allocated page. DISCHARGED with that
        disclosure.
      * `treeInv_root_split`: the strong form is FALSIFIED BY
        PROOF — `treeInv_root_split_not_strong` (after
        installRoot, the sibling's only derivation has routed
        high `none`, while `i3_link` for the source demands
        it at `some splitKey`). PROVED in the strongest true
        form: `treeInv_root_split` into `TreeInvWeak`
        (leaf-root case; `TreeInvWeak` = `TreeInv` with
        `i3_link` weakened to the checker-faithful
        `∃ high₂` form; `treeInv_to_weak` proved). The
        internal-root case was not attempted. NOT checked as
        originally sketched (the sketch named `TreeInv`).
        Round 5 (2026-11-30): after the `i3_link`
        redefinition, `treeInv_root_split` is restated and
        proved with conclusion `TreeInv` itself (leaf-root
        case) — the originally sketched form — and
        `treeInv_root_split_not_strong` is removed (the
        falsification is resolved by the redefinition).
        The internal-root case remains unattempted: the one
        open Cluster A sub-item.
      The Cluster A checkbox stays open: two sub-items are
      falsified as sketched (with strongest true forms
      proved), one step remains unproved with its exact
      signature fixed.
      Round 5 (2026-11-30): the checkbox now stays open for
      exactly one sub-item — the internal-root case of
      `treeInv_root_split`. All other sub-items are
      discharged: definitions DONE; `treeInv_leafChain_def`,
      `treeInv_absErase`, `treeInv_absInsert_noSplit`
      PROVED (re-proved against the corrected predicate);
      `treeInv_split_post` steps (i) + (ii) PROVED;
      `treeInv_leafChain_chainInv` PROVED (after
      `i2_sep_range` was added); `treeInv_root_split`
      PROVED into `TreeInv` (leaf-root case).
      Round 8 (2026-12-01): DONE — the last sub-item, the
      internal-root case, is PROVED as
      `treeInv_root_split_internal` in
      `Proofs/TreePreserve.lean`, via the relativisation
      `InSplitSubtree` / `TreeInvMidInternal` (append-only
      addition; the previously proved prefix is unchanged).
      Disclosures: the sibling-freshness hypothesis appears
      as `hfreshr` (new-root freshness); there is no
      internal analogue of `treeInv_split_link` yet —
      `TreeInvMidInternal` is taken as hypotheses, as
      `TreeInvMid` is for the leaf assemblies. Cluster A is
      complete: every sub-item is discharged.
- [x] Cluster B — `compareBytes` order characterisation (the
      order debt: everything in `TreeCorrect` is over an
      abstract `LinOrder`; `TreeInv` uses `KeyLt`/`KeyLe` from
      `compareBytes` directly). Statements:
      `compareLinOrder : LinOrder ByteArray` (definition, with
      its field proofs: reflexivity, transitivity, totality,
      lt↔le∧¬le for lexicographic byte comparison);
      `keyLt_compareLinOrder (a b : ByteArray) :
      KeyLt a b ↔ compareLinOrder.lt a b`;
      `keyLe_compareLinOrder (a b : ByteArray) :
      KeyLe a b ↔ compareLinOrder.le a b`.
      The Cluster B worker produced no output before the
      snapshot; all three items are untouched.
      Round 4 (2026-11-30): DONE in `Proofs/KeyOrder.lean`.
      Route: the loop is characterised by an early-exit scan
      state (`scanRes`), bridged to a list lexicographic
      comparison (`compareBytes_eq_lexCmp :
      compareBytes a b = lexCmp a.data.toList b.data.toList`),
      and the order theory is proved on `lexCmp` and
      transported (`compareBytes_self`, `compareBytes_neg`,
      `compareBytes_eq_zero_iff`, `compareBytes_le_trans`).
      `compareLinOrder` carries all field proofs; the two iff
      lemmas are `Iff.rfl` by construction. No false claim
      encountered: `compareBytes` as implemented is a linear
      order. The order debt is discharged — § MoveRight /
      § ChainOps of `TreeCorrect` now instantiate at
      `ByteArray`.
- [x] Cluster C remainders — split page-image composition.
      Proved infrastructure is in
      `Proofs/TreeCorrectSplit.lean` (`BuildOk`/`StepOk` step
      predicates for `Tree.buildLeafImage`'s loop;
      `cellInv_splitBaseImage`, `cellInv_insertFinal_append`,
      `slicePairs_length`, `contentStart_setRightLink`,
      `slotsBegin_setRightLink`, `slotsBegin_insertFinal`,
      `cellSizeAt_insertFinal_new`). The three headline
      assemblies remain, with the precise statements intended
      (per the module header): `leafSeq_buildLeafImage` (the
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
      y.1` until Cluster B supplies `KeyLe` reflexivity). The
      fourth Cluster C item (compact-first round trips) is
      discharged by PageCodec (Stage 1 item above).
      Round 4 (2026-11-30): DONE — all three assemblies are
      proved in `Proofs/TreeCorrectSplit.lean`:
      `buildLeafImage_eq_buildFinal` (the implementation's
      loop equals the deterministic `buildFinal` iterate
      under `BuildOk`; the bridge is a proved `forIn`
      congruence, since the two step functions elaborate to
      different auxiliaries) and `leafSeq_buildLeafImage`;
      `pageLocalInv_buildLeafImage` (plus the `some`-form
      `pageLocalInv_buildLeafImage_some`);
      `splitLeaf_page_postconditions` (a 14-way conjunction
      over exactly `splitLeaf`'s two `buildLeafImage` calls:
      both sequence identities, high keys and right links as
      assigned, range facts on both sides, `PageLocalInv`
      for both pages; the right page's lower bound kept in
      the disjunction form — with Cluster B now landed, the
      `KeyLe` strengthening is available as future cleanup,
      not needed by any consumer yet). No falsifications.
- [x] Cluster F remainders — `InTree`/`AbsTree` basic facts
      (the fourth item, `treeInv_leafChain_def`, is listed
      under Cluster A): `inTree_children` — SCHEMATIC (a
      reachable internal page's j-th child is `InTree` at
      depth d+1 with the separator-computed bounds, exactly as
      `Test/TreeChecker.lean`'s DFS computes them);
      `intree_level` — SCHEMATIC (depth determines level, the
      uniform-depth form of I4, under the `TreeInv` fields it
      needs); `treeInv_singleton (img : PageImage)
      (h : PageLocalInv img) (ht : TreePage.type img =
      PageType.leaf) : TreeInv { imgOf := fun _ => img,
      root := 0 }` (sanity/witness fact; check the signature
      is not too strong — a root leaf's highKey must be empty,
      which `PageLocalInv` alone may not give). The Cluster F
      worker produced no output before the snapshot.
      Round 4 (2026-11-30): DONE in `Proofs/TreeFacts.lean`.
      `inTree_children` proved in forward and inversion forms
      (plus `inTree_succ_iff`); `intree_level` proved from
      the bare `i4_levels` hypothesis (plus the `TreeInv`
      wrapper and the child corollary `intree_level_child`).
      `treeInv_singleton`: the frozen signature is FALSE as
      stated, per the falsification protocol —
      `PageLocalInv` gives neither missing fact, and the
      counterexample is machine-checked:
      `singletonCounterexample_localInv` /
      `singletonCounterexample_type` (the image
      `TreePage.init .leaf 0 ⟨#[0]⟩` satisfies the frozen
      hypotheses) with `singletonCounterexample_not_treeInv`
      (its stored high key `⟨#[0]⟩` violates `i2_high` at the
      root). Strongest true form PROVED as
      `treeInv_singleton` with the two added hypotheses
      `(TreePage.highKey img).isEmpty = true` (witnessed
      necessary by the counterexample) and
      `TreePage.rightLink img = 0` (exactly what `i3_end`
      demands).
- [x] Cluster E remainders — scan/range semantics.
      Proved in `Proofs/TreeCorrectScan.lean`: `absScan`
      (definition), `absScan_eq`, `absScan_leafwise`,
      `absScan_append`, `absScan_singleton`,
      `absScan_before_start`, `absScan_after_end`,
      `absScan_sorted`, `pairwise_getElem_of_chainInv`,
      `leafBound_of_le`, `take_one_drop_eq`. Parked with
      incomplete proofs at the snapshot (exact signatures;
      all over `[o : LinOrder α]`, `ChainInv` hypotheses as
      stated): `mem_flatten_take_mono {L : List (List
      (α × β))} {i j : Nat} (hij : i ≤ j) {e : α × β}
      (h : e ∈ (L.take i).flatten) : e ∈ (L.take j).flatten`;
      `locateLeaf_mono : ∀ (leaves : List (List (α × β)))
      (lo hi : α), lo ≤ₒ hi → locateLeaf leaves lo ≤
      locateLeaf leaves hi`; `list_window (L : List (List
      (α × β))) {i j : Nat} (hij : i ≤ j) (hj : j < L.length) :
      L = L.take i ++ (L.drop i).take (j + 1 - i) ++
      L.drop (j + 1)`; `absScan_window (hInv : ChainInv leaves)
      (hne : leaves ≠ []) {lo hi : α} (hle : lo ≤ₒ hi) :
      absScan leaves lo hi = absScan ((leaves.drop
      (locateLeaf leaves lo)).take (locateLeaf leaves hi + 1 -
      locateLeaf leaves lo)) lo hi`;
      `absScan_decomp_single (hInv) (hne) (hle)
      (hsame : locateLeaf leaves lo = locateLeaf leaves hi) :
      absScan leaves lo hi = (leaves[locateLeaf leaves lo] ·
      ).filter (fun e => o.leB lo e.1 && o.ltB e.1 hi)`;
      `absScan_decomp (hInv) (hne) (hle)
      (hlt : locateLeaf leaves lo < locateLeaf leaves hi) :
      absScan leaves lo hi = (start leaf).filter p ++
      absScan ((leaves.drop (locateLeaf leaves lo + 1)).take
      (locateLeaf leaves hi - (locateLeaf leaves lo + 1)))
      lo hi ++ (end leaf).filter p`;
      `filter_lt_eq_takeWhile : ∀ (leaf : List (α × β)),
      leaf.Pairwise (fun a b => a.1 <ₒ b.1) → ∀ (hi : α),
      leaf.filter (fun e => o.ltB e.1 hi) =
      leaf.takeWhile (fun e => o.ltB e.1 hi)`;
      `filter_ge_eq_dropWhile : ∀ (leaf : List (α × β)),
      leaf.Pairwise (fun a b => a.1 <ₒ b.1) → ∀ (lo : α),
      leaf.filter (fun e => o.leB lo e.1) =
      leaf.dropWhile (fun e => o.ltB e.1 lo)`;
      `filter_scanPred (leaf : List (α × β)) (lo hi : α) :
      leaf.filter (fun e => o.leB lo e.1 && o.ltB e.1 hi) =
      (leaf.filter (fun e => o.leB lo e.1)).filter
      (fun e => o.ltB e.1 hi)`; `absScan_start_leaf (hInv)
      (hne) (lo hi : α) : (start leaf).filter p =
      ((start leaf).dropWhile (fun e => o.ltB e.1 lo)).filter
      (fun e => o.ltB e.1 hi)`; `absScan_end_leaf (hInv) (hne)
      (hlt : locateLeaf leaves lo < locateLeaf leaves hi) :
      (end leaf).filter p = (end leaf).takeWhile
      (fun e => o.ltB e.1 hi)` (with `p` and the located-leaf
      getElem terms as in the parked draft, recorded in full
      in the round-3 working copy's original file).
      Round 4 (2026-11-30): DONE — all eleven statements are
      proved in `Proofs/TreeCorrectScan.lean` with the exact
      frozen signatures above (no hypothesis changes, no
      falsifications), mined from the round-3 draft with its
      defects fixed (the two `conv_lhs` uses replaced;
      `if_pos`/`if_neg` applied to the condition proofs
      directly; `List.filter_filter`'s predicate order
      handled by `filter_congr` + `Bool.and_comm`; the
      window assembly's association corrected). Cluster E is
      complete in full.
- [ ] Cluster D — IO-level refinement (the Stage 5/6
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
      Round 4 (2026-11-30): NOT attempted — left unchecked
      for Stage 5/6, with per-item justification now that
      Clusters A, B, C, E have landed:
      `leafLowerBound_eq` — the function is pure, but the
      statement's content (the sorted position in `leafSeq`)
      only becomes a theorem about the implementation when
      composed with the descent that consumes it, and its
      binary-search invariant needs Cluster B's order theory
      (landed this round) composed with `locateLoop`'s
      latch-coupled IO — that composition is the refinement,
      not a page-level fact; `locateLoop_spec` —
      `Tree.locateLoop` is a `partial def` over IO with latch
      coupling, so its statement needs the execution/refinement
      relation Stage 5/6 builds; `absTree_of_pool` — needs a
      definition of pool-state abstraction (resident frames
      ↔ `AbsTree`) that does not exist yet; `tree_ops_model`
      — the composition of all of the above with the IO
      operations, definitionally downstream of the other
      three.
      Round 7 (2026-11-30): RE-DEFERRED to Stage 6 —
      Stage 5's Theorem B work was completed entirely at
      the model/content level and created none of the
      refinement definitions; the four items stand as
      recorded.
      Round 8 (2026-12-01): FINAL STATE, recorded in
      `Proofs/TreeRefine.lean`; the checkbox stays
      UNCHECKED. `leafLowerBound_eq` is PROVED — the
      Round 4 deferral reason was too strong: the pure
      binary search is characterised directly
      (`leafLowerBound_eq_lbSearch`: the implementation's
      `lbSearch` computes `Tree.leafLowerBound`'s slot),
      giving `leafLowerBound_eq` and the corollary
      `leafLowerBound_eq_of_mem`. `absTree_of_pool` is
      DEFINED, with its adequacy lemmas stated
      (preservation not proved). `locateLoop_spec` and
      `tree_ops_model` are STATED and remain unproved,
      blocked on the single named missing piece: no IO
      execution/refinement relation for Tree operations
      exists in the project, and `Tree.locateLoop` is a
      `partial def`, which yields no equation lemmas to
      reason from. (One further pure gap was found and is
      recorded in the module: a `childForKey`
      specification, Tree.lean:159–171, dischargeable by
      the same lbSearch method.) Three of the four
      sub-items therefore stand open on that one missing
      piece; discharging them is future work beyond
      Stage 6, not a silent deferral — the statements and
      the obstruction are now explicit.

## Stage 3 — Lock-manager foundations

- [x] Stripe state machine: per-key conflict exclusion (two
      holders of conflicting modes on one key is impossible),
      derived from the 64-stripe FNV-1a table in LockManager.lean.
      Round 4 (2026-11-30): DONE in `Proofs/LockManager.lean`.
      `acquireCore`/`acquireTable` are the branch-for-branch
      pure core of `LockManager.tryAcquire` over the model's
      `LockTable` (Proofs/Model.lean); `ConflictFree` (no two
      distinct-tx holders of one key with a conflicting mode
      pair) holds of the empty table and is preserved by
      `lockAcquire`/`lockReleaseAll`, hence of every state
      reachable under the `LockStep` step system
      (`reachable_conflictFree`). Striping side:
      `stripeIndex_lt` (every key lands in one of the 64
      stripes; the hash value is never inspected) and
      `acquireTable_point_update` (an acquire touches only
      its own key's holder list); the header records the
      correspondence — all operations on one key go through
      the single stripe `stripeIndex k`, whose mutex is the
      serialisation the platform assumption covers.
- [x] NoWait semantics: a conflicting request fails immediately
      (returns denial) rather than blocking, in the state machine.
      Round 4: DONE — `acquireTable_granted_iff` (granted iff
      `Model.canAcquire` passes: the state machine has no
      third outcome), `acquireTable_eq_lockAcquire` (success
      is exactly the model's acquire, in-place S→X upgrade
      and no-downgrade included) and `acquireTable_denied`
      (denial returns the table UNCHANGED). The pure core is
      a total function — there is no blocking outcome to
      model. This also upgrades Round 2's reviewed
      correspondence between `canAcquire`/`lockAcquire` and
      the code to a proved one; no discrepancy was found in
      any corner.
- [x] Locks are released only at transaction end (commit/abort
      paths), never mid-transaction.
      Round 4: DONE — `holder_persists` over
      `LockReachNoRelease tx` traces (acquires by anyone,
      releaseAll only by other transactions): a transaction's
      holder entries are never removed except by its own
      releaseAll; `lockReleaseAll_other` (another tx's
      release leaves tx's entries membership-identical) and
      `lockReleaseAll_self` (after its own releaseAll the tx
      holds nothing). The header records the call-site
      correspondence: the code's `releaseAll` takes an
      explicit key list and `Tx` calls it (from the
      commit/abort release path only) with `st.lockKeys`,
      which tracks every successful first acquisition — so
      code-release-all is model-release-all at the call
      sites.
- [x] Fairness/liveness is out of scope for Theorems A/B; note
      starvation-freedom is not claimed.
      Round 4: recorded in `Proofs/LockManager.lean`'s header
      in substance: NoWait has no fairness guarantee, none is
      needed for Theorems A/B, and none is claimed — Stage 3
      proves safety properties only.

## Stage 4 — Tx discipline (audit against Tx.lean's actual paths)

Round 6 (2026-11-30): all six items discharged. Model-level
facts are PROVED in four new modules (`Proofs/TxReadWrite.lean`,
`Proofs/TxScan.lean`, `Proofs/TxCommit.lean`,
`Proofs/TxCoverage.lean`; 20 theorems added to the axiom
audit); the IO sequencing inside one model step is AUDITED by
code inspection with the file:line evidence recorded per item
below. No implementation file changed, and `Proofs/Model.lean`
is unchanged: the audit found no place where the model
misstates the code (the two known unmodelled paths — commit
append/flush failure and the item-6 limit rejection — are
dispositioned under items 4 and 6).

- [x] Get: shared lock acquired before the tree read and held to
      tx end (or the tx aborts).
      Round 6: PROVED at model level — `getOk_holds` (after a
      granted get step the reader holds the key, Shared or a
      pre-existing Exclusive) and `holder_persists_execution`
      (over any `Execution` whose labels never end the holder,
      a holding persists, up to the holder's own S→X upgrade;
      built on Stage 3's `lockReleaseAll_other` /
      `holder_persists` machinery). AUDITED (code inspection):
      `Tx.get` (JomoDB/Tx.lean:270-289) — `checkUsable` first
      (:273), `acquireLock .Shared` (:279) BEFORE `tree.get`
      (:283); denial runs `abortTransaction` (:280) and returns
      `TxAborted`; a `NotFound` result returns the error with
      NO abort (the tx continues, still holding the S lock —
      the `Step.getOk` label with result `none`); any other
      tree error aborts (:287). `Tx.acquireLock` (:87-95)
      records the key in `lockKeys` on success only, first
      acquisition only — exactly `Model.noteLock`; a failed
      `tryAcquire` changes no lock state (Stage 3,
      `acquireTable_denied`).
- [x] Put/Delete: exclusive lock before the write; WAL record
      appended before the tree update (write-ahead at Tx level).
      Round 6: PROVED at model level — `putOk_post` /
      `deleteOk_post` (the granted write steps' exact
      post-states: the appended Update record's before-image
      is the PRE-state `contentLookup`, i.e. read under the
      lock before the append; WAL extended before/atomically
      with the content update), `putOk_holds_x`,
      `denied_post` (every denial step's post-state is exactly
      `abortState`), `deleteMissing_post` (absent-key delete =
      the lock-only step: content, WAL and write set
      unchanged, tx continues). AUDITED: `Tx.put`
      (Tx.lean:213-265) — X lock at :228 before anything is
      logged (denial → abort :229), before-image via
      `tree.lookup` under the lock (:232), `appendRecord` of
      the Update record (:247-250) BEFORE `tree.put` (:261),
      write-set push between append and apply (:255-258),
      tree error → `abortTransaction` (:263, the M3 rule),
      append failure → abort (:252). `Tx.delete_`
      (Tx.lean:294-335) — same shape: lock :304, lookup :307,
      absent key returns `NotFound` at :317 with the lock
      held and nothing logged, append :322, push :327-330,
      `tree.erase` :331, errors → abort. `Tx.appendRecord`
      (:108-120) chains `prevLsn` from `lastLsn` and advances
      the chain head only on success. Two validation nuances,
      both already recorded in Model.lean: put's absolute size
      check runs BEFORE the lock (:224-225); the per-leaf
      limit runs after lock + before-image (item 6 below).
- [x] ScanRange: shared locks taken at copy-out on every returned
      key (F4); denial aborts the scan's transaction.
      Round 6: PROVED at model level — `mem_scanEntries`
      (result characterization), `scanOk_locks_all_returned`
      (every returned key is held by the scanner after the
      step), `scanOk_locks_only_returned` (a key not among the
      returned keys has an unchanged holder list — in
      particular keys absent from the content are locked by
      nobody: the phantom boundary at the lock level),
      `scanDenied_post` (proved as the general denied-label
      inversion: any `Step s (.denied tx) s'` has
      `s' = abortState s tx info`). AUDITED: `Tx.scanRange`
      (Tx.lean:343-375) — `checkUsable` first (:347),
      `validateKeyArg` on both bounds with allowEmpty (:350,
      :353; errors leave the tx active and untouched); the
      empty-range fast path (:356-357) returns `[]` before any
      lock or tree access, consistent with the model
      (`scanEntries = []`, vacuous lock condition);
      `Tree.scanRangeVisit` (JomoDB/Tree.lean:941-955) visits
      entries in ascending order and the Tx visitor
      (Tx.lean:361-367) acquires the S lock AT COPY-OUT — the
      entry is pushed into the result array only after the
      lock succeeds; on denial the visitor stops the scan,
      the partial result is discarded, `abortTransaction`
      runs and `TxAborted` is returned (:373-375). A tree
      error mid-scan runs `abortTransaction` and returns the
      error (:368-371): the M3-style forced abort — the model
      has no tree-error scan label; the path's state change
      is exactly the abort procedure (post-state
      `abortState`, as with `Step.forceAbort`).
- [x] Commit: COMMIT record appended and flushed before locks are
      released; abort (explicit, M3 forced, NoWait denial) does
      per-key undo then releases.
      Round 6: PROVED at model level — `commitState_facts`
      (Commit record appended iff the write set is nonempty,
      with `prevLsn` chained; `durableWal` = the whole
      post-append WAL; locks released; phase Committed;
      content untouched), `commit_flush_before_release` (in
      the commit post-state the release coexists only with a
      fully durable WAL — no model state releases the locks
      while the Commit record is not yet durable),
      `abortState_facts` (Abort record iff write set nonempty;
      content = the REVERSE-order before-image fold; locks
      released; phase Aborted; durable state untouched),
      `abort_undo_restores_single_write`. AUDITED: `Tx.commit`
      (Tx.lean:383-409) — append Commit (:393), then
      `flushUpTo` past its end (:399, the durability point),
      then `releaseLocks` (:407) and phase Committed; a
      read-only commit appends and flushes nothing.
      `Tx.abortTransaction` (Tx.lean:166-205) — Abort record
      appended BEFORE the undo, only if the write set is
      nonempty (:180-187; the undo stamps pages with the
      Abort record's end LSN, falling back to `lastRecordEnd`
      if that append failed); undo iterates
      `writeSet.reverse` (:194) through raw tree ops
      (erase-`NotFound` tolerated as already-undone);
      `releaseLocks` LAST (:201); best-effort — the first
      error is collected and release/phase happen regardless.
      `Tx.rollback` (:413-417) is `checkUsable` +
      `abortTransaction`; `forceRollbackAll` (:429-433) and
      the shutdown/close abort passes run the same procedure
      per still-Active transaction (model: `Step.forceAbort`).
      COMMIT-FAILURE DISPOSITION (the round-2 review's
      unmodelled path; no model extension, no Model.lean
      change): on append or flush error `Tx.commit` releases
      the locks and marks the tx Aborted WITHOUT runtime undo
      (Tx.lean:394-403), so its applied values stay in the
      tree. The path is outside Theorem A's scope: EVERY
      append/flush failure latches the LogManager sticky
      error (JomoDB/LogManager.lean — the latch
      `setStickyLocked` at :130-134, reached from appendLoop
      :178, :205 and flushInner :266, :287, :290; the only
      non-latching returns perform no I/O or propagate an
      already-latched error), and with it latched
      `checkUsable` fails every subsequent operation of every
      transaction and `Db.begin` refuses new ones — so the
      un-undone values can never be observed in-process. The
      transaction's outcome is decided by whatever WAL prefix
      actually became durable, i.e. it is inside Theorem B's
      durable-prefix quantification, exactly as Model.lean's
      correspondence section already records. (Relatedly,
      `abortTransaction`'s own Abort append is best-effort in
      the code while `abortState` appends unconditionally on
      a nonempty write set; that difference is likewise
      carried by Theorem B's quantification over the
      actually-durable prefix.)
- [x] Every public Tx path is covered by the audit — no path
      reads or writes without the discipline above (check_usable
      ordering, poisoned-Db behaviour included).
      Round 6: PROVED at model level — `step_content_eq_of_label`
      and `step_wal_eq_of_label` (content/WAL changes are
      confined to the put/delete steps and the abort
      procedure's undo / append steps), `step_requires_active`
      (every transaction-naming step requires the transaction
      Active in the pre-state — the model's reflection of
      `checkUsable`), `step_release_only_by_end` (a holder's
      IDENTITY is removed from a key's holder list only by
      that transaction's own commit/rollback/denied/forceAbort
      step). The pair-membership form of the last claim is
      FALSE and is recorded as falsified: a granted S→X
      upgrade (e.g. `Step.putOk` by a Shared holder) rewrites
      the holder entry in place, so `(tx, .Shared)` disappears
      without the transaction ending; the identity form above
      is the strongest true restatement and is what is proved.
      AUDITED: the complete public-path enumeration —
      `Db.begin` (Tx.lean:607; closed/closing → sticky →
      `allocateTxId` + `tryRegisterTx`'s re-check under the
      registry mutex, closing the registration race),
      `Tx.get`/`put`/`delete_`/`scanRange`/`commit`/`rollback`
      (each `checkUsable`-first), `Db.shutdown` /
      `DbInner.shutdown` (closing set first, abort pass over
      the registry snapshot, active-count verification, flush
      + sync, Checkpoint append only after a successful
      flush), `DbInner.close` (internal protocol), and
      `forceRollbackAll`. Grep evidence that no other path
      reaches the tree: the only tree-operation call sites in
      `JomoDB/` are in Tx.lean (the operations and
      `abortTransaction`'s undo) and Recovery.lean's
      `applyImage` (recovery/open run before any transaction
      exists — outside Tx discipline by design, Stage 5
      scope); `Cli/Main.lean` reaches content only through
      the Tx API; the only WAL append sites are
      `Tx.appendRecord`'s callers and the shutdown Checkpoint
      append. `checkUsable` (Tx.lean:74-82) order verified:
      closed/closing → `DbClosed`; phase ≠ Active →
      `TxNotActive`; sticky error → that error; and it is the
      first action of all six Tx operations. Poisoned-Db:
      once the sticky error latches, every Tx op fails at
      `checkUsable` and `Db.begin` fails; the only operations
      still possible are shutdown/close, whose abort passes
      still work because `abortTransaction` deliberately does
      NOT call `checkUsable`. Supporting flag readers:
      `DbInner.allocatePage` re-checks `closed` under the
      allocator mutex, and every Tree entry point refuses
      with `DbClosed` once `closed` is set (via `treeEnv`).
- [x] Put's per-operation leaf-limit rejection path: the check
      runs after the exclusive lock is taken and the before-image
      read, leaving the tx active and holding X with nothing
      logged (noted in Proofs/Model.lean's Step docstring during
      the round-2 review); audit its exact lock/write-set state
      against the model.
      Round 6: AUDITED (code inspection) — the exact state is
      pinned in `Tx.put` (JomoDB/Tx.lean): `checkUsable` :216,
      key validation :219-221, absolute-size pre-check
      :224-225 (before any lock — a different check), X lock
      acquired :228 (`acquireLock` pushes the key onto
      `lockKeys` on success, :94-95), before-image read
      `tree.lookup` :232, limit computed :242-243
      (`pageSize - headerSize - slotSize - leafCellOverhead -
      key.size - lookup.highKeyLength`), comparison and
      `Error.ValueTooLarge` return :244-245. The append
      (:250), write-set push (:256-258) and `tree.put` (:261)
      all come after the return and are unreachable on this
      path; none of put's four `abortTransaction` calls (:229,
      :234, :251, :262) is on it. End state: phase still
      Active; the X lock on the key HELD with `lockKeys`
      already updated; write set unchanged; `lastLsn` /
      `lastRecordEnd` unchanged; nothing appended; content
      unchanged; NO abort. Model correspondence: no dedicated
      model step exists (as Model.lean's Step docstring
      records) and none is needed — the end state is a
      LOCK-ONLY state (locks/`lockKeys` advanced, everything
      else untouched): for an absent key it is exactly the
      post-state of `Step.deleteMissing` (proved:
      `deleteMissing_post`); for a present key it is the
      lock-prefix of `Step.putOk` with the operation not
      performed. The two facts Stage 6 relies on hold for it:
      the lock was granted through `canAcquire`, so
      ConflictFree is preserved (PROVED:
      `limit_state_conflictFree`, by Stage 3's
      `conflictFree_lockAcquire`), and hold-to-end applies to
      the acquired lock (`holder_persists_execution`,
      `step_release_only_by_end`). Discharge mode AUDITED for
      the code path itself (IO sequencing; no pure core
      exists to theorem-prove against), with the model-side
      consequences proved as cited.

## Stage 5 — Theorem B assembly (crash recovery)

Round 7 (2026-11-30): the stage's headline outcome is a
FALSIFICATION. `Model.TheoremB` as stated is FALSE,
machine-checked (`Proofs/TheoremBCounterexamples.lean`'s
`theoremB_false`), and two of the stage's cross-cutting
obligations also resolve negatively (reachable
`DurableStateOk`; `SegConsistent` for execution segments —
see the notes after the items). The strongest true form is
PROVED as `theoremB_strongest_true` in
`Proofs/RecoveryTheorem.lean`: over model executions (with
the no-wrap trace bound `tr.length + 1 < 2^64`), if every
record of the durable WAL is `WellFormed` and the durable
content satisfies `DurableStateOk`, then for every key,
`contentLookup (recover (durableOf s)) k =
contentLookup (committedStateFrom init recs) k` with
`recs = decodeValidPrefix (durableOf s).walBytes`, and
`recoverRebuild (durableOf s) = committedStateFrom []
recs`. The work was divided among eight parallel workers
(decode theory, counterexamples, the WAL-evolution bridge,
segment facts, analysis scan, execution invariants,
assembly), one new module each in isolated copies. New
modules: `Proofs/DecodePrefix.lean`,
`Proofs/WalEvolution.lean`, `Proofs/SegmentFacts.lean`,
`Proofs/AnalysisScan.lean`, `Proofs/WalInvariants.lean`,
`Proofs/TheoremBCounterexamples.lean`,
`Proofs/TheoremBCounterexamplesPure.lean`,
`Proofs/RecoveryTheorem.lean`. `Proofs/Model.lean` changed
only in doc comments (discharge-status notes at
`decodePrefixFuel`, `Step.flushDb`, `DurableStateOk`,
`TheoremB`, and the closing section; definitions and
statements byte-identical — diff-verified). No
implementation file touched.

- [x] Analysis correctness: `analyzeWal` computes exactly the
      decodable valid prefix, `validLogEnd`, `maxTxId`, and (D18)
      `lastCheckpointLsn`; a torn/corrupt tail ends the prefix.
      Round 7: DISCHARGED at the pure and byte level. The
      prefix itself: `Proofs/DecodePrefix.lean` —
      `decodePrefixFuel_irrel` (the fuel bound Model.lean
      assigned to this stage: any two fuels above the byte
      size agree, so `bs.size + 1` suffices),
      `decodePrefixFuel_spec` (the consumed prefix
      re-encodes to exactly `walBytesOf (decodeValidPrefix
      bs)` and the remainder is the torn tail), and
      `decodeValidPrefix_walBytesOf_eq` (on canonical
      well-formed records, decoding a serialized WAL returns
      the record list itself; the prefix form
      `decodeValidPrefix_walBytesOf_prefix` holds under the
      `SmallSizes` restriction — key/image sizes < 65536 —
      outside which a u16 length field truncates and a
      non-well-formed record's encoding need not be rejected
      at the first record). The accumulators:
      `Proofs/AnalysisScan.lean` — a byte-level scan
      (`scanFuel`, mirroring `readRecordAt`'s guards over a
      byte array with an explicit offset) equals
      `decodeValidPrefix`; `replayStart_spec` (the
      last-checkpoint decomposition); `ckptOffset_eq`
      (`lastCheckpointLsn` = `walByteLength` of the prefix
      before the last Checkpoint); `foldl_max_eq_maxTxIdOf`
      (the `maxTxId` accumulator is `LsnWal.maxTxIdOf`, by
      `rfl`). The remaining tie — `analyzeWal`'s IO while-loop
      over `File.readAt` (with its `HashMap`-valued
      `WalAnalysis`) versus this byte scan — is the Stage 6
      refinement obligation, as with Stage 2 item 1's fold
      tie before it.
      Round 8 (2026-12-01): the tie is discharged at the
      fold level in `Proofs/AnalysisTie.lean` — the pure
      fold `analyzeFold` (the accumulator loop
      `analyzeWal`'s while-loop performs, over the record
      list) is PROVED componentwise equal to the Stage 5
      characterisations over `decodeValidPrefix`
      (`analyzeFold_components`: `validLogEnd`,
      `maxTxId`, `lastCheckpointLsn`, committed/loser
      sets), and `analyzeFold_spec_bytes` lifts this to
      byte strings. The remaining step — the IO while-loop
      over `File.readAt` performs exactly this fold — is a
      line-level correspondence (no machine-checked IO
      semantics exists in the project) and is recorded as
      the residual; the Stage 2 item 2 WAL-rule watermark
      was also re-verified against the current code in
      this package, with no discrepancy.
- [x] Redo correctness: replaying committed after-images from the
      replay start (0 or the last checkpoint) over the durable DB
      file yields the committed state as of the prefix end,
      using the Stage 2 idempotence and checkpoint-certificate
      facts (a checkpoint certifies the DB file is durable through
      its own LSN; no transaction spans a checkpoint).
      Round 7: PROVED at the model level as the redo half of
      `RecoveryTheorem.theoremB_recover_lookup` (via
      `RecoveryFacts.recover_eq_undoSeg_redoSeg` and the
      committed case of the lookup assembly). The
      checkpoint-certificate content is `DurableStateOk`
      clause 1, which enters as a HYPOTHESIS: its derivation
      from executions is FALSE for the model (see the
      `DurableStateOk` note below). "No transaction spans a
      checkpoint" is discharged inside the proof from the
      checkpoint pre-state's quiescence
      (`WalInvariants.quiescent_content_eq_committed` at the
      pre-state extracted by
      `RecoveryTheorem.execution_append_step_at_bounded`,
      whose step is `Step.checkpoint` by
      `step_appends_checkpoint_inv`).
- [x] Undo correctness: after redo, per-key undo removes exactly
      the loser transactions' effects on the segment.
      Round 7: PROVED at the model level as the undo half of
      `theoremB_recover_lookup` (loser-only key → the first
      before-image in the segment, which equals the
      segment-start committed value; untouched key → the
      durable value via `DurableStateOk` clause 1). The
      `SegConsistent` discharge owed by Stage 2 item 4
      resolves by REPLACEMENT, not by proof of the literal
      predicate: `SegConsistent` is FALSE for segments of
      model executions (see the note below), and the
      first-before-image fact the undo needs is proved
      hypothesis-free from execution invariants —
      `WalInvariants`' `Honest` item (every Update's
      before-image is the effective-fold lookup of its
      prefix) composed with the bridge
      `WalEvolution.evolveContent_lookup_eq_effFold` and
      `SegmentFacts.firstBefores_first_update`.
- [x] D8(b) rebuild path: `replayCommitted` from offset 0 into a
      fresh file yields the same committed state (the torn-page
      fallback of Theorem B).
      Round 7: PROVED in its true form, FALSIFIED as
      originally quantified. `RecoveryTheorem`:
      `theoremB_rebuild_eq` — `recoverRebuild (durableOf s)
      = committedStateFrom [] recs` by `rfl` (the model's
      rebuild IS the `applyCommitted` fold over all of
      `recs` from `[]`, matching `replayCommitted` =
      `redoPass` from offset 0 over a fresh file, no undo
      phase); `theoremB_rebuild_of_init_nil` — for
      `init = []` this is exactly Theorem B's rebuild
      conjunct. For nonempty `init` the conjunct is FALSE
      (the `theoremB_false` witness): the implementation
      always rebuilds from an empty file (`DbInner.create`),
      so `init = []` is the implemented case.
- [x] Theorem B assembled: for every crash point, `Db.open`'s
      recovery result equals the state of the longest committed
      prefix of the intact log (from startup, or from the last
      checkpoint when one is in the intact prefix).
      Round 7: FALSIFIED as stated; strongest true form
      PROVED. Adoption DECIDED by Ryo on 2026-12-01
      (option 3) and applied — see the RESOLVED paragraph at
      the end of this note.
      `theoremB_false`
      (`Proofs/TheoremBCounterexamples.lean`): with
      `init = [(⟨#[1]⟩, ⟨#[2]⟩)]` and the empty execution,
      `DurableStateOk` holds but the rebuild conjunct demands
      `[] = init`. Independently, the recover conjunct's LIST
      equality fails twice over:
      `recover_order_counterexample` (begin / put / rollback
      / flushDb reaches a durable content lookup-equal but
      list-different from `committedStateFrom`, because an
      abort's undo re-conses the restored key) and
      `recover_order_counterexample_init_nil`
      (`Proofs/TheoremBCounterexamplesPure.lean`; `init =
      []`, checkpoint-terminated log, durable content in
      stored order vs the fold's rebuilt order). The proved
      restatement `theoremB_strongest_true` differs from the
      original in exactly five recorded ways: (i) lookup-level
      instead of list equality for `recover`; (ii) the
      rebuild target is `committedStateFrom [] ·` (the
      implemented case); (iii) `DurableStateOk` remains a
      hypothesis (not derivable — note below); (iv) a
      `WellFormed` hypothesis on the durable WAL's records
      (the implementation validates key/value sizes in
      `Tx.put` before appending; the model's write steps do
      not, and without it a record whose key is ≥ 65536
      bytes can be mis-parsed by `decodeLogRecord` into a
      garbage record of the same byte length — byte-level
      construction recorded in the Round 7 working notes;
      the `SmallSizes` prefix theorem in `DecodePrefix`
      marks the exact boundary); (v) the no-wrap trace bound
      `tr.length + 1 < 2^64` (the same UInt64 wrap as
      Round 3's txId-seed falsification). RESOLVED
      (2026-12-01): Ryo chose option 3 — adopt differences
      (i) and (ii) as statement hygiene now (they match the
      implementation's semantics exactly); keep (iii)
      `DurableStateOk` and (iv) `WellFormed` as hypotheses,
      with their implementation-side derivations assigned to
      Stage 6 (see the two adoption obligations in the
      Stage 6 section); do NOT touch `Step.flushDb`.
      Accordingly, `Model.TheoremB` HAS been amended to
      exactly the proposition `theoremB_strongest_true`
      proves — this statement change to `Proofs/Model.lean`
      is AUTHORIZED by Ryo's decision (earlier rounds
      forbade any change to the statement), and the only
      other Model.lean change is the mechanically required
      `import Proofs.LogRecordCodec` (acyclic; it puts
      `WellFormed` in scope). `Proofs/RecoveryTheorem.lean`
      now carries `theorem theoremB : Model.TheoremB :=
      theoremB_strongest_true` — it typechecks directly, so
      the amended statement is definitionally the proved
      proposition — and the alias is in the axiom audit.
      `theoremB_false` is restated against
      `TheoremBOriginalForm`, a verbatim local copy of the
      Round 2 statement in
      `Proofs/TheoremBCounterexamples.lean`, so the
      falsification remains machine-checked against the
      statement it actually refutes.

Cross-cutting obligations resolved in Round 7:

- Reachable `DurableStateOk` (assigned by Model.lean's
  honesty note): REFUTED for the model.
  `TheoremBCounterexamples.durableStateOk_not_derivable`:
  the execution begin / put `a = ⟨#[2]⟩` / flushDb (no
  flushWal) reaches a state whose durable content
  `[(a, ⟨#[2]⟩)]` violates clause 2 — the value is neither
  the initial value nor an image of any record in the
  (empty) durable prefix. Cause: `Step.flushDb` copies the
  volatile content with no WAL-durability side condition,
  over-approximating the code's WAL-rule discipline. The
  predicate therefore stays a hypothesis (of the model
  theorem); showing the IMPLEMENTATION's crash states
  satisfy it is part of the Stage 6 refinement.
- `SegConsistent` discharge (owed by Stage 2 item 4 and
  Round 3's RecoveryFacts): REFUTED for execution segments.
  `TheoremBCounterexamples.segConsistent_false_for_execution_segment`:
  begin / put `a = ⟨#[1]⟩` / rollback / begin / put
  `a = ⟨#[2]⟩` produces the WAL `[U1, A1, U2]` whose second
  update's real before-image is `none` (the rollback
  restored it), while `SegConsistent`'s all-images
  evolution still holds `some ⟨#[1]⟩` at that point — the
  predicate's per-record condition ignores runtime
  abort-undo. (`RecoveryFacts`'
  `firstBefore_eq_segStart_of_not_committed` remains true
  as a conditional.) The replacement used by the assembly
  is recorded under Undo correctness above.
- `decodePrefixFuel` bound (assigned by Model.lean's
  docstring): DISCHARGED — see Analysis correctness.
- Stage 2 items 2–4 IO-level parts: item 4's open half was
  exactly the `SegConsistent` discharge — now resolved
  (the item is checked, with the replacement recorded
  there). Items 2 (WAL-rule watermarks) and 3 (redo
  idempotence at page/tree level) are RE-DEFERRED to
  Stage 6: Stage 5's assembly was completed entirely at
  the model/content level (the model's `Content` is the
  finite-map abstraction those items would refine), and
  neither item is on the critical path of what Stage 5
  owed; both belong with the refinement work Stage 6
  already owns.
- Cluster D (IO-level refinement): RE-DEFERRED to Stage 6,
  unchanged in content — its four items need the
  refinement definitions Stage 6 builds for Theorem A's
  transfer, and Stage 5's model-level completion did not
  create them. See the Round 7 note at Cluster D.
- Two findings inside `WalInvariants` worth recording:
  the transaction-registry invariant needs a Checkpoint
  exception (`checkpointRecord` carries `txId = 0`, which
  never begins — the literal "every WAL record's tx has an
  info" is false after any checkpoint), and the
  id-boundedness items are stated under the no-wrap trace
  bound above.

## Stage 6 — Theorem A assembly (isolation)

- [x] Interleaving model instantiated with Stage 3/4 facts:
      every model step preserves the lock-discipline invariant.
      Round 8 (2026-12-01): PROVED in
      `Proofs/IsolationContent.lean` — the invariant package
      over executions (the speculative-fold correspondence
      `invR`, preserved by every step: `invR_step`,
      `invR_execution`) yields `conflictFree_of_execution`,
      `pending_holds_exclusive`, `pending_single_writer`,
      and the bounded content correspondence
      `contentLookup_of_execution_of_length_lt`. The
      UNBOUNDED content correspondence is FALSE (UInt64
      tx-id wrap: `Step.begin` issues `s.nextTxId` with no
      side condition, so after `2^64 - 1` further begins an
      id is reused and a later incarnation's rollback
      discards both incarnations' writes in the fold; see
      the module header), so the correspondence carries the
      no-wrap antecedent `tr.length + 1 < 2^64` — the same
      bound the adopted Theorem B carries.
- [x] Read stability: a key read by a live transaction cannot be
      changed by another transaction until the reader ends
      (from shared/exclusive exclusion + hold-to-end).
      Round 8 (2026-12-01): PROVED as
      `read_stability_of_writeSetHeld` in
      `Proofs/IsolationReads.lean`, from shared/exclusive
      exclusion (`ConflictFree`) plus hold-to-end. The
      arbitrary-starting-state form is FALSE
      (`read_stability_counterexample`: a writeSet entry
      without the corresponding lock lets one rollback
      change the value); the invariant the proof needs is
      `WriteSetHeld` — vacuous at `initialState` and
      preserved by every step (`writeSetHeld_of_execution`).
- [x] No dirty reads: a transaction only reads states produced by
      committed transactions or itself (WAL/tree update ordering +
      undo on abort).
      Round 8 (2026-12-01): PROVED as
      `no_dirty_reads_of_execution` in
      `Proofs/IsolationReads.lean` (via the bounded content
      correspondence: every get/scan observation equals
      `readExpected` of the committed-prefix fold). FALSE
      as originally stated, for two independent reasons:
      the tx-id wrap (item 1 above) and duplicate-key
      initial content (`no_dirty_reads_counterexample`:
      init `[(⟨#[1]⟩, ⟨#[5]⟩), (⟨#[1]⟩, ⟨#[9]⟩)]`, a
      two-step scan execution observes `⟨#[9]⟩` where the
      fold prescribes `⟨#[5]⟩`). The proved form carries
      the two by-construction antecedents: the no-wrap
      bound and `NodupKeys init`.
- [x] Phantom boundary: the Stage 0 decision is reflected in the
      statement — range re-reads may observe newly committed
      inserts (ANSI RR), key reads may not change.
      Round 8 (2026-12-01): VERIFIED — `NoDirtyReads`
      constrains only returned values and
      `NoNonRepeatableReads` only keys actually read; scan
      membership is unconstrained, so `Model.TheoremA`'s
      form reflects the ANSI RR decision (phantoms
      permitted, Ryo-confirmed 2026-11-30) exactly, and
      the assembly below preserves that reading unchanged.
- [x] Theorem A assembled over the interleaving model, with the
      single mutex platform assumption as the only non-derived
      hypothesis.
      Round 8 (2026-12-01): DISCHARGED in the option-2
      form — Ryo's decision (2026-12-01): `Model.TheoremA`'s
      statement is kept UNCHANGED, and
      `Proofs/IsolationTheorem.lean` carries
      `theoremA_strongest_true` (PlatformMutexAtomicity +
      `NodupKeys init` + the no-wrap trace bound imply both
      conjuncts; the platform assumption is the only
      non-derived hypothesis, and the two antecedents hold
      by construction for real executions — ids allocated
      sequentially from 1; a created DB is empty and tree
      keys are unique) alongside the formal falsification
      `theoremA_false : ¬ Model.TheoremA` (composed from
      the duplicate-key counterexample; the wrap
      falsification sits at the content-correspondence
      level, since exhibiting it would need a trace of
      length at least `2^64`).
- [x] (Adoption obligation from Stage 5, Ryo 2026-12-01)
      Derive `DurableStateOk` for the implementation's real
      crash states: as part of the refinement, show that the
      durable content a real crash can leave — per-page
      write-back under the WAL rule and page LSNs — satisfies
      `DurableStateOk` for the decodable prefix extracted from
      the durable WAL. The model's `Step.flushDb` is unchanged
      and its over-approximation is recorded
      (`durableStateOk_not_derivable`), so this derivation
      must come from the implementation side, not the model.
      Round 8 (2026-12-01): DISCHARGED at the abstract
      level in `Proofs/DurableStateOkDerivation.lean` —
      `DurableStateOk` is derived for every crash state of
      two abstract implementation-level write-back systems:
      `WbReach` (per-key write-back under the WAL rule:
      `writeBackKey` may copy a key's volatile value only
      when every Update on that key lies within the flushed
      prefix) and the tx-carrying extension `WbReach2`
      (honest before-images, `WellFormed` + `Canonical`
      records, key-lock discipline as a step side
      condition, commit/abort with reverse before-image
      undo, checkpoint under quiescence). The headlines
      `durableStateOk_of_writeBack2` and
      `durableStateOk_of_writeBack2_decoded` prove clause 1
      in its real, non-degenerate form (the checkpoint
      anchor is the committed state of the pre-checkpoint
      prefix). Four residuals, named in the module's
      Section 6: (1) the prose refinement tie that real IO
      executions follow the abstract steps, now including
      the tx steps and the key-lock discipline; (2) the
      page-LSN bound across splits and page reuse; (3) torn
      pages are out of scope (covered instead by the D8(b)
      rebuild conjunct of Theorem B); (4) I/O failures are
      modelled by successful steps only.
- [x] (Adoption obligation from Stage 5, Ryo 2026-12-01)
      Derive `WellFormed` for real executions' durable WALs
      from `Tx.appendRecord`'s validation (key/value sizes
      checked before any record is appended), discharging
      hypothesis (iv) of the adopted `TheoremB` at the
      implementation level.
      Round 8 (2026-12-01): DISCHARGED in
      `Proofs/WellFormedDerivation.lean` — the formal core
      is proved: `wellFormed_updRecord` (every Update
      record constructed from validated arguments is
      `WellFormed`) and `wellFormed_all_append` (every
      record appended at any site — put/delete_ Updates,
      Abort, Commit, and Checkpoint literals — is
      `WellFormed`), composed with the exhaustive
      append-site audit (sole entry `Tx.appendRecord`,
      Tx.lean:108–120, via `LogManager.append`,
      LogManager.lean:215–220; key/value validation at
      Tx.lean:221–225 and 300–302; `maxKeySize = 1024`,
      `absoluteMaxValueSize = 4025 < 65536`). Named
      residual: the cross-session before-image size
      induction and the append-only/prefix argument (a
      durable WAL is a prefix of the appended records)
      remain at audit level, pending an IO-execution
      refinement.

Round 8 closing note (2026-12-01) — two further Stage 6
obligations discharged here: (i) the scan completion-point
ordering argument owed by `Model.Step.scanOk`'s docstring
is PROVED in `Proofs/ScanOrdering.lean`
(`scanOk_no_other_writer`, `scanOk_persists_no_other_writer`:
at the model's atomic scan step, no other transaction holds
or later acquires a conflicting lock on a returned key
before the scanner ends, so the atomic step is licensed;
the code-level half — per-key S lock at copy-out,
Tx.lean:361–367, denial discarding the partial result and
aborting, latch held during copy — is line-audited in the
module header, with latch coupling itself a code-level
discipline fact under `PlatformMutexAtomicity`, not a
theorem); (ii) the `analyzeWal` IO tie owed by Stage 5
item 1 is discharged at the fold level in
`Proofs/AnalysisTie.lean` (see the Round 8 note there);
the IO while-loop ↔ fold step itself remains a line-level
correspondence, since no machine-checked IO semantics
exists in the project.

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
- Round 4 (2026-11-30): audit extended to 142 theorems — the
  54 additions (KeyOrder: `compareLinOrder`,
  `compareBytes_eq_lexCmp`, `compareBytes_self`,
  `compareBytes_neg`, `compareBytes_eq_zero_iff`,
  `compareBytes_le_trans`, `keyLt_compareLinOrder`,
  `keyLe_compareLinOrder`; TreeFacts: `inTree_children`,
  `inTree_child_inv`, `inTree_succ_iff`, `intree_level`,
  `intree_level_of_treeInv`, `intree_level_child`,
  `singletonCounterexample_not_treeInv`, `treeInv_singleton`;
  TreeCorrectSplit: `buildLeafImage_eq_buildFinal`,
  `leafSeq_buildLeafImage`, `pageLocalInv_buildLeafImage`,
  `pageLocalInv_buildLeafImage_some`,
  `splitLeaf_page_postconditions`; TreeCorrectScan: the 11
  window/decomposition forms; TreePreserve:
  `treeInv_leafChain_def`, `leafChain_leaf_sorted`,
  `keyLt_of_rightLink_step`, `treeInv_absErase`,
  `treeInv_absInsert_noSplit`, `treeInv_split_link`,
  `treeInv_to_weak`, `treeInv_root_split`,
  `treeInv_root_split_not_strong`,
  `pageLocalInv_insertInternalCell`; LockManager:
  `acquireTable_granted_iff`, `acquireTable_eq_lockAcquire`,
  `acquireTable_denied`, `acquireTable_point_update`,
  `stripeIndex_lt`, `conflictFree_empty`,
  `conflictFree_lockAcquire`, `conflictFree_lockReleaseAll`,
  `reachable_conflictFree`, `lockReleaseAll_other`,
  `lockReleaseAll_self`, `holder_persists`) each depend on a
  SUBSET of `[propext, Classical.choice, Quot.sound]`: across
  all 142 audited theorems, 115 use the full set, 10 use
  `[propext, Quot.sound]`, 15 use `[propext]` only, and 2 use
  no axioms at all; no `sorryAx`, no native-code axiom
  anywhere. Full `lake build` green (151 jobs); test suite
  unchanged at 1,281,142 checks / 0 failures. The round's
  work was divided among six parallel workers from the
  start (Clusters A, B, C, E, F and Stage 3, one module file
  each in isolated copies); Cluster D was assessed and left
  to Stage 5/6 with per-item justifications. Falsifications
  recorded this round: `treeInv_singleton`'s frozen
  signature (Cluster F; corrected form proved),
  `treeInv_leafChain_chainInv` over `TreeInv` as defined
  (Cluster A; strongest components proved), and the strong
  form of `treeInv_root_split` (Cluster A; falsified by
  proof, `TreeInvWeak` form proved) — the last two trace to
  the `TreeInv.i3_link` definition issue flagged for Ryo in
  the Stage 2 item-5 note.
- Round 5 (2026-11-30): audit at 148 theorems — one removal
  (`treeInv_root_split_not_strong`, obsolete after the
  `i3_link` redefinition) and seven additions
  (`treeInv_of_weak`, `treeInv_weak_iff`,
  `treeInv_leafChain_chainInv`, `inTree_post_decomp`,
  `inTree_post_fwd`,
  `treeInv_split_post_with_sib_link_end`,
  `treeInv_split_post`), each depending on a SUBSET of
  `[propext, Classical.choice, Quot.sound]`: across all 148
  audited theorems, 121 use the full set, 10 use
  `[propext, Quot.sound]`, 15 use `[propext]` only, and 2
  use no axioms at all; no `sorryAx`, no native-code axiom
  anywhere. Full `lake build` green (155 jobs); test suite
  unchanged at 1,281,142 checks / 0 failures. The round
  applied Ryo's two definition decisions as a shared-base
  revision first (the `TreeInv.i3_link` redefinition to the
  checker-faithful existential form, and the new
  `TreeInv.i2_sep_range` field), then re-proved the
  preservation suite against the corrected predicate in
  parallel worker waves (TreePreserve, TreeFacts, then
  TreeChainInv and TreeSplitPost as new modules). The
  split-post worker was stopped once and restarted when the
  second decision landed mid-round (its base went stale);
  the restart cost was one partial module draft, and the
  restarted worker completed both recorded obligations.
  Net effect on the two Round 4 falsifications:
  `treeInv_root_split`'s strong form is now simply
  `treeInv_root_split` (the falsification is resolved —
  the old clause was the defect), and
  `treeInv_leafChain_chainInv` is proved (the new field
  excludes the Round 4 counterexample at P: [95] ∉
  [none, [3])). `treeInv_root_split`'s hypothesis list is
  unchanged from Round 4; only its conclusion strengthened
  (`TreeInvWeak` → `TreeInv`). Cluster A remains open only
  for the internal-root case of the root split. No
  implementation file was touched; no `private` removals.
- Round 6 (2026-11-30): audit extended to 168 theorems — the
  20 additions are Stage 4's model-level discharges
  (TxReadWrite: `holder_persists_execution`, `putOk_post`,
  `deleteOk_post`, `denied_post`, `deleteMissing_post`,
  `getOk_holds`, `putOk_holds_x`; TxScan: `mem_scanEntries`,
  `scanOk_locks_all_returned`, `scanOk_locks_only_returned`,
  `scanDenied_post`; TxCommit: `commitState_facts`,
  `commit_flush_before_release`, `abortState_facts`,
  `abort_undo_restores_single_write`; TxCoverage:
  `step_content_eq_of_label`, `step_wal_eq_of_label`,
  `step_requires_active`, `step_release_only_by_end`,
  `limit_state_conflictFree`), each depending on a SUBSET of
  `[propext, Classical.choice, Quot.sound]`: across all 168
  audited theorems, 140 use the full set, 11 use
  `[propext, Quot.sound]`, 15 use `[propext]` only, and 2
  use no axioms at all; no `sorryAx`, no native-code axiom
  anywhere. Full `lake build` green (163 jobs); test suite
  unchanged at 1,281,142 checks / 0 failures. Stage 4 is
  complete: every item is discharged PROVED at model level
  for its state-transition content and AUDITED by code
  inspection (file:line evidence in the Stage 4 section) for
  the IO sequencing inside a step, which has no pure core to
  prove against. The round's work was divided among four
  parallel workers (read/write paths, scan, commit/abort,
  coverage + limit path), one new module each in isolated
  copies. One falsification recorded: the pair-membership
  form of the release-classification claim is FALSE (a
  granted S→X upgrade rewrites the holder entry in place, so
  `(tx, .Shared)` can disappear without the transaction
  ending); the strongest true form — holder IDENTITY removed
  only by the holder's own ending step — is proved as
  `step_release_only_by_end`. The round-2 review's
  unmodelled commit-failure path is dispositioned in the
  Stage 4 item-4 note (no model extension: the sticky-error
  latch makes the failed commit's values unobservable
  in-process, and its outcome falls under Theorem B's
  durable-prefix quantification); `Proofs/Model.lean` is
  unchanged, as is every implementation file.
- Round 7 (2026-11-30): audit extended to 190 theorems —
  the 22 additions (DecodePrefix: `decodePrefixFuel_irrel`,
  `decodeValidPrefix_walBytesOf_eq`,
  `decodePrefixFuel_spec`; WalEvolution:
  `evolveContent_lookup_eq_effFold`,
  `effFold_lookup_eq_committed_of_quiescent`,
  `effFold_lookup_last`; SegmentFacts:
  `committedStateFrom_lookup_last`,
  `firstBefores_first_update`; AnalysisScan:
  `replayStart_spec`, `ckptOffset_eq`,
  `scanFuel_eq_decodeValidPrefix`; WalInvariants:
  `walInv_of_execution`, `quiescent_content_eq_committed`,
  `execution_append_step_at`; TheoremBCounterexamples:
  `theoremB_false`, `recover_order_counterexample`,
  `durableStateOk_not_derivable`,
  `segConsistent_false_for_execution_segment`;
  TheoremBCounterexamplesPure:
  `recover_order_counterexample_init_nil`; RecoveryTheorem:
  `theoremB_recover_lookup`, `theoremB_rebuild_of_init_nil`,
  `theoremB_strongest_true`) each depend on a SUBSET of
  `[propext, Classical.choice, Quot.sound]`: across all 190
  audited theorems, 161 use the full set, 12 use
  `[propext, Quot.sound]`, 15 use `[propext]` only, and 2
  use no axioms at all; no `sorryAx`, no native-code axiom
  anywhere. Full `lake build` green (179 jobs); test suite
  unchanged at 1,281,142 checks / 0 failures. Stage 5's
  headline outcome is a falsification: `Model.TheoremB` as
  stated is FALSE (rebuild conjunct for nonempty `init`;
  list-level recover conjunct even at `init = []`),
  reachable `DurableStateOk` is refuted for the model
  (`Step.flushDb` has no WAL-rule side condition), and
  `SegConsistent` is refuted for execution segments; the
  strongest true restatement is proved as
  `RecoveryTheorem.theoremB_strongest_true` (lookup-level
  recover equality; rebuild against
  `committedStateFrom []`; `DurableStateOk` as hypothesis;
  `WellFormed` and no-wrap side conditions) — adoption is
  a decision point for Ryo, recorded in the Stage 5
  section. The round's work was divided among eight
  parallel workers plus one fix worker (three
  `WalInvariants` call sites adjusted to the landed
  `WalEvolution` signatures), one new module each in
  isolated copies; `Proofs/Model.lean` changed only in doc
  comments (diff-verified: definitions and statements
  byte-identical); no implementation file was touched.
- Round 7 adoption (2026-12-01): Ryo adopted the strongest
  true form as Theorem B (option 3: differences (i) and (ii)
  as statement hygiene; (iii) `DurableStateOk` and (iv)
  `WellFormed` kept as hypotheses, their implementation-side
  derivations assigned to Stage 6 as the two adoption
  obligations recorded in the Stage 6 section; `Step.flushDb`
  untouched). `Model.TheoremB` was amended to exactly
  `theoremB_strongest_true`'s proposition — the statement
  change is AUTHORIZED by this decision — plus the
  mechanically required `import Proofs.LogRecordCodec` in
  Model.lean, and `theoremB_false` was restated against the
  verbatim original form (`TheoremBOriginalForm`) in
  `Proofs/TheoremBCounterexamples.lean`. Audit extended to
  191 theorems — the one addition
  (`RecoveryTheorem.theoremB : Model.TheoremB`, which
  typechecks directly against
  `theoremB_strongest_true`) depends on `[propext,
  Classical.choice, Quot.sound]`: across all 191 audited
  theorems, 162 use the full set, 12 use `[propext,
  Quot.sound]`, 15 use `[propext]` only, and 2 use no axioms
  at all; no `sorryAx`, no native-code axiom anywhere. Full
  `lake build` green (179 jobs); test suite unchanged at
  1,281,142 checks / 0 failures. No implementation file was
  touched.
- Round 8 (2026-12-01): `#print axioms` extended to 222
  theorems — 31 additions (Cluster A's
  `treeInv_root_split_internal`; `IsolationContent`'s
  bounded content correspondence and three lock
  corollaries; `IsolationReads`' read stability, the two
  read properties over executions, and their three
  counterexamples; `ScanOrdering`'s two completion-point
  theorems; `WellFormedDerivation`'s three core lemmas;
  `AnalysisTie`'s three fold-tie headlines; `TreeIdem`'s
  five idempotence results, including the
  `modelErase_idem` falsification; `TreeRefine`'s
  `leafLowerBound_eq`; `DurableStateOkDerivation`'s four
  write-back headlines; `IsolationTheorem`'s
  `theoremA_strongest_true` and `theoremA_false`), each
  depending on a subset of `[propext, Classical.choice,
  Quot.sound]`: across all 222 audited theorems, 188 use
  the full set, 14 use `[propext, Quot.sound]`, 18 use
  `[propext]` only, and 2 use no axioms at all; no
  `sorryAx`, no native-code axiom anywhere. Full
  `lake build` green (197 jobs); test suite unchanged at
  1,281,142 checks / 0 failures. The round's headline
  outcome is a FALSIFICATION with a decision:
  `Model.TheoremA` as stated is FALSE (two independent
  reasons — duplicate-key initial content, formalized as
  `theoremA_false`; and the UInt64 tx-id wrap, falsified
  at the content-correspondence level), and per Ryo's
  option-2 decision (2026-12-01) the statement is kept
  unchanged with the strongest true form
  (`theoremA_strongest_true`: platform atomicity +
  `NodupKeys init` + the no-wrap trace bound) carried
  alongside it. Both Stage 5 adoption obligations are
  discharged at the abstract/audit level with their
  residuals named (Stage 6 notes); Cluster A is complete;
  Cluster D stands with one sub-item proved
  (`leafLowerBound_eq`) and the remaining three blocked on
  the single named missing piece (no IO refinement
  relation for Tree operations), its checkbox left
  unchecked with the final state recorded. The work was
  divided among ten parallel workers in isolated copies
  plus this completion pass; `Proofs/Model.lean` and every
  implementation file are byte-identical to eebf1f21
  (blob-verified against the remote: exactly 9 new proof
  modules and, besides this TODO, 3 modified proof-side
  files under `lean/`).

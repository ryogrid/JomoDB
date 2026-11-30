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
   `Proofs/Model.lean` (`TheoremA`), flagged there and here as
   **adopted, pending Ryo's confirmation**.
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
      adopted on the phantom evidence below — **pending Ryo's
      confirmation**.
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
- [ ] Page codec: `compact` round trip for general `cellCount`,
      and the compact-first branch of `insertCell` (gap too
      small but `fits` after compaction) — the two scope limits
      of the round-2 cell proofs, owed to Stage 2.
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

- [ ] Page/LSN bookkeeping: page LSNs vs record LSNs, meta page
      fields across open/close, `nextTxId` seeding from the WAL
      (`max (meta) (maxTxId + 1)`).
- [ ] WAL-rule watermark lemmas: a dirty page is written only
      after the WAL is flushed through its page LSN
      (BufferPool/DiskManager/LogManager claim discipline, F1/F5/F6
      as implemented).
- [ ] Redo idempotence: applying a committed record's after-image
      twice equals applying it once (absolute images), at page and
      tree level.
- [ ] Per-key undo correctness on the recovery segment: restoring
      first before-images for loser-only keys yields the segment-
      start state; the committed-writer skip is sound.
- [ ] Tree invariants I1–I4 (as checked by the test-suite invariant
      checker) stated as theorems over Tree operations.
- [ ] B-link search/insert/delete correctness against a finite-map
      model (move-right, split posting, no merge on delete).

## Stage 3 — Lock-manager foundations

- [ ] Stripe state machine: per-key conflict exclusion (two
      holders of conflicting modes on one key is impossible),
      derived from the 64-stripe FNV-1a table in LockManager.lean.
- [ ] NoWait semantics: a conflicting request fails immediately
      (returns denial) rather than blocking, in the state machine.
- [ ] Locks are released only at transaction end (commit/abort
      paths), never mid-transaction.
- [ ] Fairness/liveness is out of scope for Theorems A/B; note
      starvation-freedom is not claimed.

## Stage 4 — Tx discipline (audit against Tx.lean's actual paths)

- [ ] Get: shared lock acquired before the tree read and held to
      tx end (or the tx aborts).
- [ ] Put/Delete: exclusive lock before the write; WAL record
      appended before the tree update (write-ahead at Tx level).
- [ ] ScanRange: shared locks taken at copy-out on every returned
      key (F4); denial aborts the scan's transaction.
- [ ] Commit: COMMIT record appended and flushed before locks are
      released; abort (explicit, M3 forced, NoWait denial) does
      per-key undo then releases.
- [ ] Every public Tx path is covered by the audit — no path
      reads or writes without the discipline above (check_usable
      ordering, poisoned-Db behaviour included).
- [ ] Put's per-operation leaf-limit rejection path: the check
      runs after the exclusive lock is taken and the before-image
      read, leaving the tx active and holding X with nothing
      logged (noted in Proofs/Model.lean's Step docstring during
      the round-2 review); audit its exact lock/write-set state
      against the model.

## Stage 5 — Theorem B assembly (crash recovery)

- [ ] Analysis correctness: `analyzeWal` computes exactly the
      decodable valid prefix, `validLogEnd`, `maxTxId`, and (D18)
      `lastCheckpointLsn`; a torn/corrupt tail ends the prefix.
- [ ] Redo correctness: replaying committed after-images from the
      replay start (0 or the last checkpoint) over the durable DB
      file yields the committed state as of the prefix end,
      using the Stage 2 idempotence and checkpoint-certificate
      facts (a checkpoint certifies the DB file is durable through
      its own LSN; no transaction spans a checkpoint).
- [ ] Undo correctness: after redo, per-key undo removes exactly
      the loser transactions' effects on the segment.
- [ ] D8(b) rebuild path: `replayCommitted` from offset 0 into a
      fresh file yields the same committed state (the torn-page
      fallback of Theorem B).
- [ ] Theorem B assembled: for every crash point, `Db.open`'s
      recovery result equals the state of the longest committed
      prefix of the intact log (from startup, or from the last
      checkpoint when one is in the intact prefix).

## Stage 6 — Theorem A assembly (isolation)

- [ ] Interleaving model instantiated with Stage 3/4 facts:
      every model step preserves the lock-discipline invariant.
- [ ] Read stability: a key read by a live transaction cannot be
      changed by another transaction until the reader ends
      (from shared/exclusive exclusion + hold-to-end).
- [ ] No dirty reads: a transaction only reads states produced by
      committed transactions or itself (WAL/tree update ordering +
      undo on abort).
- [ ] Phantom boundary: the Stage 0 decision is reflected in the
      statement — range re-reads may observe newly committed
      inserts (ANSI RR), key reads may not change.
- [ ] Theorem A assembled over the interleaving model, with the
      single mutex platform assumption as the only non-derived
      hypothesis.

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

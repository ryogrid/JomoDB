/-
Axiom audit — building this module prints the axiom set of the
proof development's headline theorems. Every entry must list
exactly the standard axioms [propext, Classical.choice,
Quot.sound]; anything else (in particular `sorryAx` or a
native-code axiom) fails the round's audit and is recorded in
TODO-PROOF.md. See the "Axiom audit log" there.
-/
import Proofs.Bytes
import Proofs.Crc
import Proofs.CrcVector
import Proofs.PageCodec
import Proofs.LogRecordCodec
import Proofs.TreeInv
import Proofs.TreeCorrect
import Proofs.KeyOrder
import Proofs.TreeFacts
import Proofs.TreeCorrectSplit
import Proofs.TreeCorrectScan
import Proofs.TreePreserve
import Proofs.TreeChainInv
import Proofs.TreeSplitPost
import Proofs.LsnWal
import Proofs.RecoveryFacts
import Proofs.LockManager
import Proofs.TxReadWrite
import Proofs.TxScan
import Proofs.TxCommit
import Proofs.TxCoverage
import Proofs.DecodePrefix
import Proofs.WalEvolution
import Proofs.SegmentFacts
import Proofs.AnalysisScan
import Proofs.WalInvariants
import Proofs.TheoremBCounterexamples
import Proofs.TheoremBCounterexamplesPure
import Proofs.RecoveryTheorem
import Proofs.IsolationContent
import Proofs.IsolationReads
import Proofs.ScanOrdering
import Proofs.WellFormedDerivation
import Proofs.AnalysisTie
import Proofs.TreeIdem
import Proofs.TreeRefine
import Proofs.DurableStateOkDerivation
import Proofs.IsolationTheorem

-- Bytes: split/join identities and load/store round trips.
#print axioms JomoDB.Proofs.u16_split_join
#print axioms JomoDB.Proofs.u32_split_join
#print axioms JomoDB.Proofs.u64_split_join
#print axioms JomoDB.Proofs.loadU16_storeU16
#print axioms JomoDB.Proofs.loadU32_storeU32
#print axioms JomoDB.Proofs.loadU64_storeU64
#print axioms JomoDB.Proofs.pushBytes_eq_append

-- CRC-32C: range congruence and the append composition law.
#print axioms JomoDB.Proofs.Crc32c.updateRange_congr
#print axioms JomoDB.Proofs.crc32c_append

-- Page codec: meta round trip, checksum seal/verify, init fields.
#print axioms JomoDB.Proofs.decodeMetaPage_encodeMetaPage
#print axioms JomoDB.Proofs.TreePage.verifyChecksum_sealChecksum
#print axioms JomoDB.Proofs.init_type
#print axioms JomoDB.Proofs.init_level
#print axioms JomoDB.Proofs.init_cellCount
#print axioms JomoDB.Proofs.init_contentStart
#print axioms JomoDB.Proofs.init_pageLsn
#print axioms JomoDB.Proofs.init_rightLink
#print axioms JomoDB.Proofs.init_highKeyLength
#print axioms JomoDB.Proofs.init_highKey

-- LogRecord codec: the round-trip characterization and the
-- identity on canonical records.
#print axioms JomoDB.Proofs.decode_encode
#print axioms JomoDB.Proofs.decode_encode_of_canonical

-- Round 2 additions.
-- CRC-32C: the standard test vector and its one-step lemmas.
#print axioms JomoDB.Proofs.crc32c_test_vector
#print axioms JomoDB.Proofs.Crc32c.update_single
#print axioms JomoDB.Proofs.Crc32c.updateRange_one

-- Page codec: cell-level round trips (insert/erase/compact),
-- the invariant bundle, and the oversize counterexample.
#print axioms JomoDB.Proofs.TreePage.cellInv_init
#print axioms JomoDB.Proofs.insertLeafCell_roundtrip
#print axioms JomoDB.Proofs.insertInternalCell_roundtrip
#print axioms JomoDB.Proofs.eraseCell_roundtrip
#print axioms JomoDB.Proofs.compact_roundtrip_le_one
#print axioms JomoDB.Proofs.insertLeafCell_oversize_none

-- LogRecord codec: the decode converse (every accepted byte
-- string is the encoding of its decoded record, prefix form).
#print axioms JomoDB.Proofs.encodeLogRecord_of_decode

-- Round 3 additions.
-- Page codec: the general compact round trip and the
-- compact-first insert branch (carried-over Stage 1 item).
#print axioms JomoDB.Proofs.compact_roundtrip
#print axioms JomoDB.Proofs.compact_master
#print axioms JomoDB.Proofs.liveContentBytes_eq_cellPrefix
#print axioms JomoDB.Proofs.insertCell_compact_first_eq
#print axioms JomoDB.Proofs.insertLeafCell_roundtrip_compact
#print axioms JomoDB.Proofs.insertInternalCell_roundtrip_compact

-- LSN/WAL bookkeeping and the WAL-rule watermarks (Stage 2
-- items 1-2, pure level / in-file abstractions).
#print axioms JomoDB.Proofs.mem_txId_le_maxTxIdOf
#print axioms JomoDB.Proofs.txIdSeed_ge_meta
#print axioms JomoDB.Proofs.txIdSeed_ge_succ_max
#print axioms JomoDB.Proofs.txIdSeed_gt_of_no_overflow
#print axioms JomoDB.Proofs.rebuildSeed_gt_of_no_overflow
#print axioms JomoDB.Proofs.txIdSeed_wrap_counterexample
#print axioms JomoDB.Proofs.txIdSeed_reseed_rebuild
#print axioms JomoDB.Proofs.txIdSeed_create
#print axioms JomoDB.Proofs.decode_encode_writeMeta
#print axioms JomoDB.Proofs.pageLsn_stampPage
#print axioms JomoDB.Proofs.WbReach.covered
#print axioms JomoDB.Proofs.wal_rule_flush_covers

-- Recovery facts over the model (Stage 2 items 3-4).
#print axioms JomoDB.Proofs.RecoveryFacts.contentApplyImage_idem
#print axioms JomoDB.Proofs.RecoveryFacts.applyCommitted_idem
#print axioms JomoDB.Proofs.RecoveryFacts.foldl_applyCommitted_dup
#print axioms JomoDB.Proofs.RecoveryFacts.committedStateFrom_append_dup_update
#print axioms JomoDB.Proofs.RecoveryFacts.lookup_foldl_applyCommitted_last
#print axioms JomoDB.Proofs.RecoveryFacts.recover_eq_undoSeg_redoSeg
#print axioms JomoDB.Proofs.RecoveryFacts.firstBefore_eq_segStart_of_not_committed
#print axioms JomoDB.Proofs.RecoveryFacts.firstBefore_not_segStart_without_consistency
#print axioms JomoDB.Proofs.RecoveryFacts.undoSeg_redoSeg_cases
#print axioms JomoDB.Proofs.RecoveryFacts.recover_lookup_cases

-- Tree invariants, page level and abstract chain (Stage 2
-- items 5-6, proved part).
#print axioms JomoDB.Proofs.pageLocalInv_init_leaf
#print axioms JomoDB.Proofs.pageLocalInv_init_internal
#print axioms JomoDB.Proofs.leafSeq_insertLeafCell
#print axioms JomoDB.Proofs.leafSeq_eraseCell
#print axioms JomoDB.Proofs.sepSeq_insertInternalCell
#print axioms JomoDB.Proofs.leafSorted_insertLeafCell
#print axioms JomoDB.Proofs.leafSorted_eraseCell
#print axioms JomoDB.Proofs.sepSorted_insertInternalCell
#print axioms JomoDB.Proofs.inTree_root
#print axioms JomoDB.Proofs.moveRight_sound
#print axioms JomoDB.Proofs.moveRight_unique
#print axioms JomoDB.Proofs.moveRight_first
#print axioms JomoDB.Proofs.splitLeafSeq_ranges
#print axioms JomoDB.Proofs.splitInternalSeq_ranges
#print axioms JomoDB.Proofs.pageFind_iff
#print axioms JomoDB.Proofs.pageInsert_model
#print axioms JomoDB.Proofs.pageErase_model
#print axioms JomoDB.Proofs.absInsert_flatten
#print axioms JomoDB.Proofs.absErase_flatten
#print axioms JomoDB.Proofs.absInsert_chainInv
#print axioms JomoDB.Proofs.absErase_chainInv
#print axioms JomoDB.Proofs.locateLeaf_spec

-- Split composition infrastructure (Cluster C, proved part).
#print axioms JomoDB.Proofs.cellInv_splitBaseImage
#print axioms JomoDB.Proofs.cellInv_insertFinal_append
#print axioms JomoDB.Proofs.slicePairs_length

-- Scan/range semantics over the abstract chain (Cluster E,
-- proved part).
#print axioms JomoDB.Proofs.absScan_leafwise
#print axioms JomoDB.Proofs.absScan_before_start
#print axioms JomoDB.Proofs.absScan_after_end
#print axioms JomoDB.Proofs.absScan_sorted

-- Round 4 additions.
-- compareBytes order characterisation (Cluster B): the
-- LinOrder package for ByteArray and its bridge to lexCmp.
#print axioms JomoDB.Proofs.compareLinOrder
#print axioms JomoDB.Proofs.compareBytes_eq_lexCmp
#print axioms JomoDB.Proofs.compareBytes_self
#print axioms JomoDB.Proofs.compareBytes_neg
#print axioms JomoDB.Proofs.compareBytes_eq_zero_iff
#print axioms JomoDB.Proofs.compareBytes_le_trans
#print axioms JomoDB.Proofs.keyLt_compareLinOrder
#print axioms JomoDB.Proofs.keyLe_compareLinOrder

-- InTree/AbsTree basic facts (Cluster F), including the
-- singleton falsification counterexample.
#print axioms JomoDB.Proofs.inTree_children
#print axioms JomoDB.Proofs.inTree_child_inv
#print axioms JomoDB.Proofs.inTree_succ_iff
#print axioms JomoDB.Proofs.intree_level
#print axioms JomoDB.Proofs.intree_level_of_treeInv
#print axioms JomoDB.Proofs.intree_level_child
#print axioms JomoDB.Proofs.singletonCounterexample_not_treeInv
#print axioms JomoDB.Proofs.treeInv_singleton

-- Split page-image composition assemblies (Cluster C).
#print axioms JomoDB.Proofs.buildLeafImage_eq_buildFinal
#print axioms JomoDB.Proofs.leafSeq_buildLeafImage
#print axioms JomoDB.Proofs.pageLocalInv_buildLeafImage
#print axioms JomoDB.Proofs.pageLocalInv_buildLeafImage_some
#print axioms JomoDB.Proofs.splitLeaf_page_postconditions

-- Scan window/decomposition forms (Cluster E remainders).
#print axioms JomoDB.Proofs.mem_flatten_take_mono
#print axioms JomoDB.Proofs.locateLeaf_mono
#print axioms JomoDB.Proofs.list_window
#print axioms JomoDB.Proofs.absScan_window
#print axioms JomoDB.Proofs.absScan_decomp_single
#print axioms JomoDB.Proofs.absScan_decomp
#print axioms JomoDB.Proofs.filter_lt_eq_takeWhile
#print axioms JomoDB.Proofs.filter_ge_eq_dropWhile
#print axioms JomoDB.Proofs.filter_scanPred
#print axioms JomoDB.Proofs.absScan_start_leaf
#print axioms JomoDB.Proofs.absScan_end_leaf

-- Tree-wide preservation over AbsTree (Cluster A): the
-- leafChain characterisation and its proved components, the
-- leafChain ChainInv assembly (proved in Round 5 via the new
-- i2_sep_range field), the located erase/insert preservation,
-- the split-link step to TreeInvMid, the split-posting
-- assembly (TreeSplitPost), the root split (leaf-root case;
-- conclusion is TreeInv itself since the Round 5
-- redefinition of i3_link to the checker-faithful
-- existential form), and the TreeInv/TreeInvWeak
-- equivalence.
#print axioms JomoDB.Proofs.treeInv_leafChain_def
#print axioms JomoDB.Proofs.treeInv_leafChain_chainInv
#print axioms JomoDB.Proofs.leafChain_leaf_sorted
#print axioms JomoDB.Proofs.keyLt_of_rightLink_step
#print axioms JomoDB.Proofs.treeInv_absErase
#print axioms JomoDB.Proofs.treeInv_absInsert_noSplit
#print axioms JomoDB.Proofs.treeInv_split_link
#print axioms JomoDB.Proofs.treeInv_to_weak
#print axioms JomoDB.Proofs.treeInv_of_weak
#print axioms JomoDB.Proofs.treeInv_weak_iff
#print axioms JomoDB.Proofs.treeInv_root_split
#print axioms JomoDB.Proofs.pageLocalInv_insertInternalCell
#print axioms JomoDB.Proofs.inTree_post_decomp
#print axioms JomoDB.Proofs.inTree_post_fwd
#print axioms JomoDB.Proofs.treeInv_split_post_with_sib_link_end
#print axioms JomoDB.Proofs.treeInv_split_post

-- Lock-manager foundations (Stage 3): the tryAcquire pure
-- core and its agreement with the model, conflict exclusion
-- over reachable states, hold-to-end, stripe facts.
#print axioms JomoDB.Proofs.acquireTable_granted_iff
#print axioms JomoDB.Proofs.acquireTable_eq_lockAcquire
#print axioms JomoDB.Proofs.acquireTable_denied
#print axioms JomoDB.Proofs.acquireTable_point_update
#print axioms JomoDB.Proofs.stripeIndex_lt
#print axioms JomoDB.Proofs.conflictFree_empty
#print axioms JomoDB.Proofs.conflictFree_lockAcquire
#print axioms JomoDB.Proofs.conflictFree_lockReleaseAll
#print axioms JomoDB.Proofs.reachable_conflictFree
#print axioms JomoDB.Proofs.lockReleaseAll_other
#print axioms JomoDB.Proofs.lockReleaseAll_self
#print axioms JomoDB.Proofs.holder_persists

-- Tx discipline, read/write paths (Stage 4, items 1–2):
-- hold-to-end over executions, the exact post-states of the
-- granted write steps (write-ahead: the logged before-image
-- is the pre-state lookup), denial = abortState, the
-- lock-only absent-key delete, point-of-acquisition holdings.
#print axioms JomoDB.Proofs.holder_persists_execution
#print axioms JomoDB.Proofs.putOk_post
#print axioms JomoDB.Proofs.deleteOk_post
#print axioms JomoDB.Proofs.denied_post
#print axioms JomoDB.Proofs.deleteMissing_post
#print axioms JomoDB.Proofs.getOk_holds
#print axioms JomoDB.Proofs.putOk_holds_x

-- Tx discipline, scan path (Stage 4, item 3): scan result
-- characterization, every returned key locked by the
-- scanner, no lock on any unreturned key (the phantom
-- boundary at the lock level), denial = abortState.
#print axioms JomoDB.Proofs.mem_scanEntries
#print axioms JomoDB.Proofs.scanOk_locks_all_returned
#print axioms JomoDB.Proofs.scanOk_locks_only_returned
#print axioms JomoDB.Proofs.scanDenied_post

-- Tx discipline, commit/abort (Stage 4, item 4): the full
-- commitState/abortState characterizations, flush-before-
-- release, single-write undo restoration.
#print axioms JomoDB.Proofs.commitState_facts
#print axioms JomoDB.Proofs.commit_flush_before_release
#print axioms JomoDB.Proofs.abortState_facts
#print axioms JomoDB.Proofs.abort_undo_restores_single_write

-- Tx discipline, coverage (Stage 4, items 5–6): content and
-- WAL changes confined to the disciplined steps, no step for
-- a non-active transaction, holder identity removed only by
-- an ending step of the same transaction, the leaf-limit
-- rejection state preserves ConflictFree.
#print axioms JomoDB.Proofs.step_content_eq_of_label
#print axioms JomoDB.Proofs.step_wal_eq_of_label
#print axioms JomoDB.Proofs.step_requires_active
#print axioms JomoDB.Proofs.step_release_only_by_end
#print axioms JomoDB.Proofs.limit_state_conflictFree

-- Round 7 additions (Stage 5).
-- Decode prefix theory: the fuel bound (any two fuels above
-- the byte size agree), the identity on serialized WALs of
-- canonical well-formed records, and the consumed-prefix
-- specification (the torn tail is exactly the remainder).
#print axioms JomoDB.Proofs.DecodePrefix.decodePrefixFuel_irrel
#print axioms JomoDB.Proofs.DecodePrefix.decodeValidPrefix_walBytesOf_eq
#print axioms JomoDB.Proofs.DecodePrefix.decodePrefixFuel_spec

-- WAL evolution bridge: replay content equals the effective
-- fold on blocked, honest WALs; at quiescence the effective
-- fold is the committed state.
#print axioms JomoDB.Proofs.WalEvolution.evolveContent_lookup_eq_effFold
#print axioms JomoDB.Proofs.WalEvolution.effFold_lookup_eq_committed_of_quiescent
#print axioms JomoDB.Proofs.WalEvolution.effFold_lookup_last

-- Segment facts: the committedStateFrom lookup
-- characterisation and the first-update decomposition of
-- firstBefores (the SegConsistent replacement).
#print axioms JomoDB.Proofs.SegmentFacts.committedStateFrom_lookup_last
#print axioms JomoDB.Proofs.SegmentFacts.firstBefores_first_update

-- Analysis scan: the replayStart specification, the
-- checkpoint byte-offset identity, and the byte-level scan
-- equal to decodeValidPrefix.
#print axioms JomoDB.Proofs.AnalysisScan.replayStart_spec
#print axioms JomoDB.Proofs.AnalysisScan.ckptOffset_eq
#print axioms JomoDB.Proofs.AnalysisScan.scanFuel_eq_decodeValidPrefix

-- Execution invariants: the 12-item WAL invariant package
-- over model executions, the quiescence corollary, and the
-- append-step extraction.
#print axioms JomoDB.Proofs.WalInvariants.walInv_of_execution
#print axioms JomoDB.Proofs.WalInvariants.quiescent_content_eq_committed
#print axioms JomoDB.Proofs.WalInvariants.execution_append_step_at

-- Theorem B falsifications: the statement as written is
-- false (rebuild conjunct; list-level recover conjunct,
-- twice), reachable DurableStateOk is not derivable, and
-- SegConsistent fails for execution segments.
#print axioms JomoDB.Proofs.TheoremBCounterexamples.theoremB_false
#print axioms JomoDB.Proofs.TheoremBCounterexamples.recover_order_counterexample
#print axioms JomoDB.Proofs.TheoremBCounterexamples.durableStateOk_not_derivable
#print axioms JomoDB.Proofs.TheoremBCounterexamples.segConsistent_false_for_execution_segment
#print axioms JomoDB.Proofs.TheoremBCounterexamplesPure.recover_order_counterexample_init_nil

-- Theorem B, strongest true form: lookup-level recovery
-- correctness over executions, and the rebuild conjunct at
-- the implementation's initial content.
#print axioms JomoDB.Proofs.RecoveryTheorem.theoremB_recover_lookup
#print axioms JomoDB.Proofs.RecoveryTheorem.theoremB_rebuild_of_init_nil
#print axioms JomoDB.Proofs.RecoveryTheorem.theoremB_strongest_true
#print axioms JomoDB.Proofs.RecoveryTheorem.theoremB

-- Round 8 (Stage 6): Cluster A completed — the internal-root
-- case of the root split.
#print axioms JomoDB.Proofs.treeInv_root_split_internal

-- Round 8 (Stage 6): content correspondence over executions
-- (bounded form; the unbounded form is falsified by the
-- UInt64 tx-id wrap) and the lock-discipline corollaries.
#print axioms JomoDB.Proofs.contentLookup_of_execution_of_length_lt
#print axioms JomoDB.Proofs.conflictFree_of_execution
#print axioms JomoDB.Proofs.pending_holds_exclusive
#print axioms JomoDB.Proofs.pending_single_writer

-- Round 8 (Stage 6): read stability (WriteSetHeld form; the
-- arbitrary-start form is falsified) and the two read
-- properties over executions, with their counterexamples.
#print axioms JomoDB.Proofs.read_stability_of_writeSetHeld
#print axioms JomoDB.Proofs.read_stability_counterexample
#print axioms JomoDB.Proofs.no_dirty_reads_of_execution
#print axioms JomoDB.Proofs.no_dirty_reads_counterexample
#print axioms JomoDB.Proofs.no_nonrepeatable_reads_of_execution
#print axioms JomoDB.Proofs.no_nonrepeatable_reads_counterexample

-- Round 8 (Stage 6): scan completion-point ordering.
#print axioms JomoDB.Proofs.scanOk_no_other_writer
#print axioms JomoDB.Proofs.scanOk_persists_no_other_writer

-- Round 8 (Stage 6): WellFormed derivation core — every
-- record the implementation appends is WellFormed.
#print axioms JomoDB.Proofs.wellFormed_updRecord
#print axioms JomoDB.Proofs.wellFormed_update_literal
#print axioms JomoDB.Proofs.wellFormed_all_append

-- Round 8 (Stage 6): the analyzeWal fold tie — the pure
-- fold computes exactly the Stage 5 characterisations over
-- decodeValidPrefix, at the byte level.
#print axioms JomoDB.Proofs.AnalysisTie.analyzeFold_components
#print axioms JomoDB.Proofs.AnalysisTie.analyzeFold_lastCheckpointLsn_eq
#print axioms JomoDB.Proofs.AnalysisTie.analyzeFold_spec_bytes

-- Round 8 (Stage 6): redo idempotence, strongest true
-- forms — model insert unconditional, model erase under
-- Nodup (the unconditional form is falsified by duplicate
-- keys), chain-level idempotence at compareLinOrder.
#print axioms JomoDB.Proofs.TreeIdem.modelInsert_idem
#print axioms JomoDB.Proofs.TreeIdem.modelErase_idem_of_nodup
#print axioms JomoDB.Proofs.TreeIdem.modelErase_idem_unconditional_false
#print axioms JomoDB.Proofs.TreeIdem.absInsert_flatten_idem_bytes
#print axioms JomoDB.Proofs.TreeIdem.absErase_flatten_idem_bytes

-- Round 8 (Stage 6): Cluster D sub-item 1 — the leaf
-- lower-bound search computes the abstract lbSearch.
#print axioms JomoDB.Proofs.leafLowerBound_eq

-- Round 8 (Stage 6): DurableStateOk derived for the
-- abstract implementation-level write-back systems (v1 and
-- the tx-carrying WbReach2 extension; the decoded forms are
-- Theorem B's hypothesis shape).
#print axioms JomoDB.Proofs.DurableStateOkDerivation.durableStateOk_of_writeBack
#print axioms JomoDB.Proofs.DurableStateOkDerivation.durableStateOk_of_writeBack_decoded
#print axioms JomoDB.Proofs.DurableStateOkDerivation.durableStateOk_of_writeBack2
#print axioms JomoDB.Proofs.DurableStateOkDerivation.durableStateOk_of_writeBack2_decoded

-- Round 8 (Stage 6): Theorem A — the statement as written
-- is false (theoremA_false, via the duplicate-key initial
-- content; the UInt64 tx-id wrap is the second, independent
-- falsification), and the strongest true form is carried
-- alongside it per Ryo's option-2 decision (2026-12-01).
#print axioms JomoDB.Proofs.IsolationTheorem.theoremA_strongest_true
#print axioms JomoDB.Proofs.IsolationTheorem.theoremA_false

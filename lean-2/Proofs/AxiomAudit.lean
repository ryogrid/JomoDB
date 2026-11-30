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
import Proofs.TreeCorrectSplit
import Proofs.TreeCorrectScan
import Proofs.CompareOrder
import Proofs.TreeChain
import Proofs.LsnWal
import Proofs.RecoveryFacts
import Proofs.WalAnalysis
import Proofs.RedoUndo
import Proofs.RedoIdem
import Proofs.LockFacts
import Proofs.TxDiscipline
import Proofs.Isolation
import Proofs.LeafSearch
import Proofs.SegConsistent
import Proofs.WalBridge
import Proofs.Refinement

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
-- Cluster F remainders, landed round 7 (InTree basic facts;
-- treeInv_singleton falsified as stated, restated + necessity).
#print axioms JomoDB.Proofs.inTree_children
#print axioms JomoDB.Proofs.intree_level
#print axioms JomoDB.Proofs.intree_leaf_depth
#print axioms JomoDB.Proofs.inTree_singleton_shape
#print axioms JomoDB.Proofs.treeInv_singleton_counterexample
#print axioms JomoDB.Proofs.treeInv_singleton_necessary
#print axioms JomoDB.Proofs.treeInv_singleton_restated

-- Cluster A, landed round 10 (tree-wide preservation, part 1:
-- AbsTree update/DFS definitions + the no-split insert and the
-- located erase).
#print axioms JomoDB.Proofs.InTree_update_of
#print axioms JomoDB.Proofs.InTree_of_update
#print axioms JomoDB.Proofs.type_insertLeafCell
#print axioms JomoDB.Proofs.highKey_insertLeafCell
#print axioms JomoDB.Proofs.rightLink_insertLeafCell
#print axioms JomoDB.Proofs.level_insertLeafCell
#print axioms JomoDB.Proofs.treeInv_absErase
#print axioms JomoDB.Proofs.treeInv_absInsert_noSplit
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

-- Cluster C remainders, landed round 6 (split page-image
-- composition over buildLeafImage outputs).
#print axioms JomoDB.Proofs.buildLeafImage_some_props
#print axioms JomoDB.Proofs.leafSeq_buildLeafImage
#print axioms JomoDB.Proofs.pageLocalInv_buildLeafImage
#print axioms JomoDB.Proofs.splitLeaf_page_postconditions

-- compareBytes order characterisation (Cluster B, landed round 8).
#print axioms JomoDB.Proofs.compareBytes_eq_lexCmp
#print axioms JomoDB.Proofs.compareLinOrder
#print axioms JomoDB.Proofs.keyLt_compareLinOrder
#print axioms JomoDB.Proofs.keyLe_compareLinOrder

-- Scan/range semantics over the abstract chain (Cluster E,
-- proved part).
#print axioms JomoDB.Proofs.absScan_leafwise
#print axioms JomoDB.Proofs.absScan_before_start
#print axioms JomoDB.Proofs.absScan_after_end
#print axioms JomoDB.Proofs.absScan_sorted

-- Cluster E remainders, landed round 4 (window/decomposition
-- forms of the scan and the takeWhile/dropWhile forms).
#print axioms JomoDB.Proofs.mem_take_mono
#print axioms JomoDB.Proofs.mem_flatten_take_mono
#print axioms JomoDB.Proofs.locateLeaf_mono
#print axioms JomoDB.Proofs.list_window
#print axioms JomoDB.Proofs.filter_lt_eq_takeWhile
#print axioms JomoDB.Proofs.filter_ge_eq_dropWhile
#print axioms JomoDB.Proofs.filter_scanPred
#print axioms JomoDB.Proofs.absScan_window
#print axioms JomoDB.Proofs.window_split_three
#print axioms JomoDB.Proofs.absScan_decomp_single
#print axioms JomoDB.Proofs.absScan_decomp
#print axioms JomoDB.Proofs.absScan_start_leaf
#print axioms JomoDB.Proofs.absScan_end_leaf

-- Lock-manager foundations (Stage 3 items 1-3, landed round 5).
#print axioms JomoDB.Proofs.stripeOf_bound
#print axioms JomoDB.Proofs.tableInv_init
#print axioms JomoDB.Proofs.tableInv_step
#print axioms JomoDB.Proofs.tableInv_reach
#print axioms JomoDB.Proofs.exclusion_reachable
#print axioms JomoDB.Proofs.noConflict_grant_compatible
#print axioms JomoDB.Proofs.grant_conflict_counterexample
#print axioms JomoDB.Proofs.tryAcquire_conflict_denied
#print axioms JomoDB.Proofs.tryAcquire_noconflict_granted
#print axioms JomoDB.Proofs.tryAcquire_denied_same
#print axioms JomoDB.Proofs.tryAcquire_total
#print axioms JomoDB.Proofs.acquire_preserves_presence
#print axioms JomoDB.Proofs.step_removal_txend

-- WAL analysis correctness (Stage 5 item 1, landed round 11:
-- pure characterization of analyzeWal over decodeValidPrefix).
#print axioms JomoDB.Proofs.decodePrefixFuel_stable
#print axioms JomoDB.Proofs.decodePrefixFuel_take
#print axioms JomoDB.Proofs.decodePrefixD_tiles
#print axioms JomoDB.Proofs.prefixD_le
#print axioms JomoDB.Proofs.prefixD_stops
#print axioms JomoDB.Proofs.analyzeWal_prefix_tiles_and_stops
#print axioms JomoDB.Proofs.analyzeWal_maxTxId
#print axioms JomoDB.Proofs.analyzeWal_lastCheckpoint_cases
#print axioms JomoDB.Proofs.losers_mem_iff
#print axioms JomoDB.Proofs.analyzeWal_validLogEnd
#print axioms JomoDB.Proofs.analyzeWal_committed
#print axioms JomoDB.Proofs.analyzeWal_correspondence

-- Cluster A, landed round 12 (TreeChain.lean: DFS leaf chain,
-- its definition, chain sortedness, and root-split preservation
-- over the repaired predicate TreeInvW).
#print axioms JomoDB.Proofs.treeInv_leafChain_eq
#print axioms JomoDB.Proofs.treeInv_leafChain_def
#print axioms JomoDB.Proofs.leafBlocks_chainInv
#print axioms JomoDB.Proofs.treeInv_leafChain_chainInv
#print axioms JomoDB.Proofs.treeInv_leafChain_chainInv_shape
#print axioms JomoDB.Proofs.treeInv_to_weak
#print axioms JomoDB.Proofs.treeInv_root_split
#print axioms JomoDB.Proofs.treeInv_root_split_obstructs

-- Cluster A remainder, landed round 17 (TreeChain: concrete page-image
-- witnesses for both TreeInv falsifications, and treeInv_split_post
-- through the SplitMidInv link/post window).
#print axioms JomoDB.Proofs.inTree_forward_of_parent_insert
#print axioms JomoDB.Proofs.inTree_mid_of_post
#print axioms JomoDB.Proofs.splitMidInv_link
#print axioms JomoDB.Proofs.treeInv_split_post

-- Stage 5 items 2-5, landed round 13 (RedoUndo.lean: redo,
-- undo, D8(b) rebuild, and the lookup-level Theorem B assembly;
-- plus the literal-TheoremB counterexample).
#print axioms JomoDB.Proofs.committedStateFrom_lookup_eq_of_last
#print axioms JomoDB.Proofs.redoSeg_lookup_of_segment_committed_replayStart
#print axioms JomoDB.Proofs.redoSeg_lookup_eq_committedStateFrom
#print axioms JomoDB.Proofs.undoSeg_redoSeg_lookup_eq_committedStateFrom
#print axioms JomoDB.Proofs.recover_lookup_eq_committedStateFrom
#print axioms JomoDB.Proofs.recoverRebuild_lookup_eq_committedStateFrom
#print axioms JomoDB.Proofs.recoverRebuild_eq_committedStateFrom_of_init_empty
#print axioms JomoDB.Proofs.theoremB_lookup
#print axioms JomoDB.Proofs.theoremB_lookup_nil
#print axioms JomoDB.Proofs.theoremB_not_holds
#print axioms JomoDB.Proofs.TheoremBAdopted
#print axioms JomoDB.Proofs.theoremB_adopted

-- Stage 2 redo idempotence at page/tree level (round 15).
#print axioms JomoDB.Proofs.modelInsert_idem
#print axioms JomoDB.Proofs.findVal_insert_same
#print axioms JomoDB.Proofs.leafSeq_insert_same_value_findVal
#print axioms JomoDB.Proofs.leafSeq_put_overwrite_same
#print axioms JomoDB.Proofs.take_drop_insert_getElem?
#print axioms JomoDB.Proofs.absInsert_flatten_idem
#print axioms JomoDB.Proofs.absInsert_flatten_all
#print axioms JomoDB.Proofs.absInsert_chainInv_all
#print axioms JomoDB.Proofs.chainFold_flatten
#print axioms JomoDB.Proofs.foldl_modelInsert_dup
#print axioms JomoDB.Proofs.chainFold_flatten_dup
#print axioms JomoDB.Proofs.reinsert_same_pos_not_noop
#print axioms JomoDB.Proofs.absInsert_repeated_split_changes_shape

-- Stage 4 Tx discipline audit (round 16).
#print axioms JomoDB.Proofs.read_lock_precedes
#print axioms JomoDB.Proofs.writeahead_ordered
#print axioms JomoDB.Proofs.discard_means_abort
#print axioms JomoDB.Proofs.commitRW_orders
#print axioms JomoDB.Proofs.abort_undo_then_release
#print axioms JomoDB.Proofs.locks_held_to_end
#print axioms JomoDB.Proofs.release_is_txend
#print axioms JomoDB.Proofs.leafReject_audit
#print axioms JomoDB.Proofs.scan_reads_locked

-- Stage 6 Theorem A assembly, part 1 (round 18): the literal
-- statement is refuted; the coupling/lock invariants and their
-- put/commit/abort preservation steps are proved.
#print axioms JomoDB.Proofs.theoremA_literal_false
#print axioms JomoDB.Proofs.cex_not_dirty
#print axioms JomoDB.Proofs.lookup_foldPending
#print axioms JomoDB.Proofs.canAcquire_shared
#print axioms JomoDB.Proofs.canAcquire_exclusive
#print axioms JomoDB.Proofs.soleX_lockAcquire_exclusive
#print axioms JomoDB.Proofs.Inv.abort
#print axioms JomoDB.Proofs.Inv.commit
#print axioms JomoDB.Proofs.Inv.put

-- Stage 6 Theorem A, part 2 (round 19): the full assembly under the
-- adopted hypotheses, plus the no-reuse machinery.
#print axioms JomoDB.Proofs.Inv.delete
#print axioms JomoDB.Proofs.Inv.frame
#print axioms JomoDB.Proofs.Inv.begin
#print axioms JomoDB.Proofs.Inv.step
#print axioms JomoDB.Proofs.Inv.execution
#print axioms JomoDB.Proofs.noDirtyReads_of_execution
#print axioms JomoDB.Proofs.noNonRepeatableReads_of_execution
#print axioms JomoDB.Proofs.TheoremAAdopted
#print axioms JomoDB.Proofs.theoremA_adopted

-- Cluster D part 1 (round 20): the pure leafLowerBound binary search.
#print axioms JomoDB.Proofs.lbFrom_spec
#print axioms JomoDB.Proofs.leafLowerBound_eq
#print axioms JomoDB.Proofs.leafLowerBound_unique
#print axioms JomoDB.Proofs.leafLowerBound_first_not_less
#print axioms JomoDB.Proofs.leafLowerBound_eq_cellCount_of_none
#print axioms JomoDB.Proofs.leafLowerBound_findVal

-- Stage 2 per-key undo, SegConsistent discharge (round 21): the
-- literal SegConsistent is refuted; the strongest true form SegFirst
-- is derived from executions, and it is what undo consumes.
#print axioms JomoDB.Proofs.segConsistent_imp_segFirst
#print axioms JomoDB.Proofs.segFirst_of_execution
#print axioms JomoDB.Proofs.segFirst_of_execution_initial
#print axioms JomoDB.Proofs.firstBefore_eq_segStart_of_segFirst
#print axioms JomoDB.Proofs.firstBefore_eq_segStart_of_execution
#print axioms JomoDB.Proofs.firstBefore_eq_segStart_of_execution_initial
#print axioms JomoDB.Proofs.noPendingWrites_necessary
#print axioms JomoDB.Proofs.exists_execution_not_segConsistent

-- Round 22: Theorem B with the derived SegFirst discipline (no
-- stronger hypotheses than the adopted TheoremBAdopted).
#print axioms JomoDB.Proofs.undoSeg_redoSeg_cases_segFirst
#print axioms JomoDB.Proofs.undoSeg_redoSeg_lookup_eq_committedStateFrom_segFirst
#print axioms JomoDB.Proofs.recover_lookup_eq_committedStateFrom_segFirst
#print axioms JomoDB.Proofs.TheoremBAdoptedSegFirst
#print axioms JomoDB.Proofs.theoremB_adopted_segFirst
#print axioms JomoDB.Proofs.theoremB_adopted_of_segFirst
#print axioms JomoDB.Proofs.undoSeg_redoSeg_cases_of_execution
#print axioms JomoDB.Proofs.noPendingWrites_of_noActive
#print axioms JomoDB.Proofs.segFirst_prefix
#print axioms JomoDB.Proofs.theoremB_lookup_segFirst

-- Model WAL decode bridge (round 23): the records the model appends
-- decode back to themselves, closing gap (1) of the SegFirst note.
#print axioms JomoDB.Proofs.canonical_updRecord
#print axioms JomoDB.Proofs.canonical_commitRecord
#print axioms JomoDB.Proofs.canonical_abortRecord
#print axioms JomoDB.Proofs.canonical_checkpointRecord
#print axioms JomoDB.Proofs.wellFormed_updRecord
#print axioms JomoDB.Proofs.decodeValidPrefix_append
#print axioms JomoDB.Proofs.decodeValidPrefix_walBytesOf
#print axioms JomoDB.Proofs.decodeValidPrefix_state_wal
#print axioms JomoDB.Proofs.decodeValidPrefix_durableOf
#print axioms JomoDB.Proofs.replayStart_decodeValidPrefix_walBytesOf
#print axioms JomoDB.Proofs.decodeValidPrefix_append_invisible_false
#print axioms JomoDB.Proofs.decodeValidPrefix_walBytesOf_norm
#print axioms JomoDB.Proofs.canonical_iff

-- Final assembly (round 24): the single implementation-facing
-- hypothesis CodeRefinesModel and the two headline instantiations.
#print axioms JomoDB.Proofs.CodeRefinesModel
#print axioms JomoDB.Proofs.theoremA_of_refinement
#print axioms JomoDB.Proofs.theoremB_of_refinement

-- Round 25: the concrete page-image witnesses are now kernel-checked
-- (no native_decide anywhere), so they join the audit.
#print axioms JomoDB.Proofs.setLeftmostChild_eq_some
#print axioms JomoDB.Proofs.cellInv_insertFinal_append_gen
#print axioms JomoDB.Proofs.ConcreteWitness.six_treeInv
#print axioms JomoDB.Proofs.ConcreteWitness.six_leafChain
#print axioms JomoDB.Proofs.ConcreteWitness.six_not_chainInv
#print axioms JomoDB.Proofs.ConcreteWitness.six_not_pageRanges
#print axioms JomoDB.Proofs.ConcreteObstruction.obstruct_concrete

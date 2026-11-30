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
import Proofs.LsnWal
import Proofs.RecoveryFacts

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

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
import Proofs.PageCodec
import Proofs.LogRecordCodec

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

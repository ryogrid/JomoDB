/-
Proofs about the JomoDB implementation — the formal development
tracked in TODO-PROOF.md. The headline goals are (A) REPEATABLE
READ-equivalent isolation for arbitrary concurrent transactions and
(B) crash recovery up to the point the WAL remained intact, both
proved from the behaviour of the Lean implementation in `JomoDB/`
(the executable semantics of JomoDB; see the scope note in
TODO-PROOF.md).

Every module here must compile with no `sorry`; the axiom audit in
`Proofs/AxiomAudit.lean` prints the axiom set of the headline
theorems at build time.
-/
import Proofs.Bytes
import Proofs.Crc
import Proofs.CrcVector
import Proofs.PageCodec
import Proofs.LogRecordCodec
import Proofs.Model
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
import Proofs.AxiomAudit

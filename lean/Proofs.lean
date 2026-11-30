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
import Proofs.IsolationContent
import Proofs.IsolationReads
import Proofs.ScanOrdering
import Proofs.DecodePrefix
import Proofs.WalEvolution
import Proofs.SegmentFacts
import Proofs.AnalysisScan
import Proofs.WalInvariants
import Proofs.TheoremBCounterexamples
import Proofs.TheoremBCounterexamplesPure
import Proofs.RecoveryTheorem
import Proofs.AnalysisTie
import Proofs.TreeIdem
import Proofs.WellFormedDerivation
import Proofs.TreeRefine
import Proofs.DurableStateOkDerivation
import Proofs.IsolationTheorem
import Proofs.AxiomAudit

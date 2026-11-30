/-
Stage 6 — adoption obligation (b): deriving `WellFormed` for real
executions' durable WALs (TODO-PROOF.md, Stage 6, item 7; the
second adoption obligation from Stage 5, Ryo 2026-12-01).

PURPOSE. Round 7's adopted `Model.TheoremB`
(Proofs/Model.lean lines 886–896; the antecedent is line 890)
carries the antecedent
`(∀ r ∈ s.durableWal, WellFormed r)`, where `WellFormed`
(Proofs/LogRecordCodec.lean lines 142–148) constrains only
Update records: `1 ≤ r.key.size ∧ r.key.size ≤ maxKeySize` and
every present before or after image has size `< 65536` (the bounds
that keep the format's u16 length fields from truncating; see
below). In the MODEL this is not derivable — the model's put
step takes arbitrary keys/values with no validation — so the
derivation is implementation-side: the Lean implementation
validates before it appends. This module contains

  (1) the machine-checked formal core: `WellFormed` is vacuous
      for every non-Update record, an iff characterization for
      Update records, invariance under the `txId`/`prevLsn`
      chaining `Tx.appendRecord` performs, the key bounds
      extracted from a successful `validateKeyArg`, and
      `WellFormed` for the model's `updRecord` (and for the
      implementation-shaped Update literal) under exactly the
      bounds the code checks — including the version in which
      image sizes are bounded by `absoluteMaxValueSize`; and

  (2) a line-level audit (this header, verified against the
      current code in this copy) chaining those lemmas to every
      WAL append site of the implementation.

`Tx.appendRecord` itself is IO-only: it reads the transaction
state from an `IO.Ref`, encodes, and calls the log manager
(JomoDB/Tx.lean lines 108–120). There is no pure
record-construction helper in the implementation to prove a
fact about: the Update/Commit/Abort records are structure
literals built at the call sites (lines 181, 247–249, 319–321,
393), the Checkpoint record is a literal built inside
`DbInner.shutdown` (lines 567–569), and the only pure
constructor in scope is the model's `Model.updRecord`
(Proofs/Model.lean lines 236–239), proved below.

----------------------------------------------------------------
LINE-LEVEL AUDIT — every WAL append site
----------------------------------------------------------------

A search over `JomoDB/` for `encodeLogRecord`, `appendRecord`
and `.log.append` finds exactly the following append sites.
Every record that ever enters the WAL passes through one of
them; `LogManager.append` (JomoDB/LogManager.lean lines
215–220) is the sole entry to the log manager, and the log
manager is the only WAL writer above the disk manager's
positioned-write primitive (JomoDB/LogManager.lean lines 1–6).

(A) `Tx.appendRecord` (JomoDB/Tx.lean lines 108–120): builds
    `rec' := { rec with txId := st.id, prevLsn := st.lastLsn }`
    (line 111), encodes it (line 112) and appends the bytes via
    `inner.log.append` (line 113). It changes ONLY `txId` and
    `prevLsn` — neither is inspected by `WellFormed` — which is
    the formal lemma `wellFormed_set_txId_prevLsn` below. Its
    four callers are the only uses:

    (A1) `Tx.put`'s Update record: the literal at lines
         247–249, appended at line 250. See the validation
         chain in (V) below.
    (A2) `Tx.delete_`'s Update record: the literal at lines
         319–321, appended at line 322, with `after := none`.
         See (V).
    (A3) `Tx.abortTransaction`'s Abort record:
         `appendRecord inner sref { type := .Abort }` at line
         181 (only when the write set is nonempty, line 180).
         Type ≠ Update, so `wellFormed_of_type_ne_update`
         applies. The same path serves explicit rollback,
         every forced abort, `forceRollbackAll`
         (lines 429–433, called by `DbInner.close` at line 456)
         and shutdown's abort pass — no new record shape.
    (A4) `Tx.commit`'s Commit record:
         `appendRecord inner sref { type := .Commit }` at line
         393 (only when the write set is nonempty, line 390).
         Type ≠ Update, so `wellFormed_of_type_ne_update`
         applies.

(B) `DbInner.shutdown`'s Checkpoint record (JomoDB/Tx.lean
    lines 566–578): the literal
    `{ type := .Checkpoint, txId := 0, prevLsn := 0,
       checkpointLsn := ← inner.log.nextLsn }`
    (lines 567–569) is encoded directly (line 570) and appended
    via `inner.log.append` (line 571), bypassing `appendRecord`
    (shutdown is not a transaction). Type ≠ Update, so
    `wellFormed_of_type_ne_update` applies. It is written only
    after the DB-file flush and sync succeeded (lines 545–552,
    gated at line 566).

(C) Open / recovery append NOTHING. Recovery's header states
    that phases 2–3 "write no WAL records"
    (JomoDB/Recovery.lean lines 8–11); phase 1, `analyzeWal`,
    is a read scan, and redo/undo apply images through the
    tree only (`Recovery.applyImage`; `redoPass`,
    JomoDB/Recovery.lean lines 121–123ff; `replayCommitted`,
    lines 272–274, is `redoPass` alone). The open paths call
    only `analyzeWal` (JomoDB/Open.lean line 159) and
    `runRecovery` (line 208), or, for the D8(b) rebuild,
    `replayCommitted` (line 268). The rebuild's temporary
    inner is closed via `temp.close` (lines 270, 275, 280,
    288): that runs `DbInner.close`'s force-rollback, but the
    temporary inner's registry is empty — `DbInner.new`
    initializes `registry := ← IO.mkRef #[]`
    (JomoDB/Db.lean line 89) and replay registers no
    transaction — so its abort pass appends nothing, and the
    rest of close only flushes (`flushUpTo`, JomoDB/Tx.lean
    line 467). `DbInner.create` appends nothing either: it
    writes the fresh DB file and syncs the (empty) WAL file
    (JomoDB/Open.lean lines 72–115).

----------------------------------------------------------------
(V) VALIDATION CHAIN FOR THE TWO UPDATE SITES
----------------------------------------------------------------

Key bound (both sites). `Tx.put` runs
`validateKeyArg key false` at JomoDB/Tx.lean lines 221–223 and
returns the error before any lock, read or append on failure;
`Tx.delete_` does the same at lines 300–302.
`validateKeyArg` (JomoDB/Tree.lean lines 90–98) with
`allowEmpty = false` rejects an empty key (lines 91–92) and a
key with `key.size > maxKeySize` (lines 93–94). The constant
is the very one `WellFormed` uses: `maxKeySize`
(JomoDB/Api.lean line 23) is `1024`, and
Proofs/LogRecordCodec.lean line 145 refers to the same
`JomoDB.maxKeySize`. A successful validation therefore yields
`1 ≤ key.size ∧ key.size ≤ maxKeySize` — the formal lemma
`key_bounds_of_validateKeyArg_ok` below (nonempty gives the
lower bound: an empty `ByteArray` is exactly one of size 0).

After-image bound (`put`). At JomoDB/Tx.lean lines 224–225,
BEFORE the lock (line 228), the before-image read (line 232)
and the append (line 250), `put` rejects
`value.size > absoluteMaxValueSize` with `ValueTooLarge`.
`absoluteMaxValueSize` (JomoDB/Page.lean line 33) is `4025`,
and `4025 < 65536`. A second, stricter per-leaf limit is
checked at lines 242–245, still before the append, and the
tree layer repeats the absolute check in `Tree.put`
(JomoDB/Tree.lean lines 804–805); neither is needed here —
the absolute bound already gives `value.size < 65536` for the
record's `after := some value` (line 249). This is the formal
lemma `wellFormed_updRecord_of_le_absoluteMaxValueSize`
specialized to the after-image.

After-image bound (`delete_`). The record's `after` is `none`
(JomoDB/Tx.lean line 321), so the after clause of `WellFormed`
is vacuous.

Before-image bound (both sites). The record's `before` is
`lookup.value` (lines 248 and 320), the value `Tree.lookup`
read from the tree under the key lock (put: line 232;
delete_: line 307; `Tree.lookup` is the before-image read,
JomoDB/Tree.lean lines 486–488ff). Its size bound is NOT
checked at the append site; it follows by INDUCTION ON
SESSIONS, stated explicitly:

  Claim: every value stored in the tree has size
  `≤ absoluteMaxValueSize` (hence `< 65536`).
  * Base: a created database's tree is the sealed empty root
    leaf (JomoDB/Open.lean lines 58–69, `writeFreshFile`;
    create path lines 72–115) — no values at all.
  * Runtime step: a value enters the tree only through
    `Tx.put`'s `Tree.put` application, whose argument already
    passed the `absoluteMaxValueSize` check at
    JomoDB/Tx.lean lines 224–225 (and `Tree.put` re-checks it,
    JomoDB/Tree.lean lines 804–805). Abort's undo re-applies
    only before-images of earlier writes — values already in
    the tree, or `none` (JomoDB/Tx.lean lines 137–155) — so it
    introduces no new value.
  * Recovery step: a value enters the tree at open only
    through recovery applying a WAL record's after-image
    (`Recovery.applyImage`, JomoDB/Recovery.lean line 89ff,
    driven by `redoPass`, lines 121–123ff; the D8(b)
    rebuild's `replayCommitted`,
    lines 272–274, likewise). That after-image is, by the
    induction hypothesis applied to the session that appended
    the record, a value that passed the put check when it was
    appended (or itself came from an earlier recovery, which
    is the same step iterated). Undo applies before-images of
    WAL records, which are tree values of their session by
    the same argument.
  Hence every `lookup.value` that can appear as a
  before-image satisfies the bound. (This session induction
  is a code-level audit argument, NOT a machine-checked
  theorem about IO executions — see the residual gap in the
  Stage 6 report for this package.)

No truncation inside the append path. `Tx.appendRecord`
performs no size-dependent truncation: it passes the record
unchanged apart from `txId`/`prevLsn` to `encodeLogRecord`
(lines 111–112). The encoder writes the key length and each
image length through `toUInt16` (JomoDB/LogRecord.lean line
81 for the key; `pushImage`, lines 67–70, for the images) —
a truncating conversion, which is exactly why `WellFormed`'s
bounds matter: under them nothing is truncated, and
`decode_encode` (Proofs/LogRecordCodec.lean) round-trips the
record. The decoder independently rejects a zero or
over-`maxKeySize` key length (JomoDB/LogRecord.lean line 156).

Append-only / no post-append mutation. Records are never
mutated after append: the log manager's append loop only ever
extends its buffer (`buffer := st.buffer ++ record`,
JomoDB/LogManager.lean lines 153–155) or writes the record at
its reserved `nextLsn` offset (lines 162–165ff), advancing
`nextLsn` monotonically; the WAL is never truncated (the
design fact recorded at JomoDB/Db.lean line 67 and
JomoDB/Open.lean lines 198 and 263: the WAL is
"never-truncated", and on reopen appends resume at
`validLogEnd`, overwriting only the torn tail past the valid
prefix — JomoDB/Open.lean lines 156–158). A durable WAL is
therefore a prefix of the sequence of records appended, each
of which was `WellFormed` at append time by (A)/(B)/(V), and
`WellFormed` is a property of the record value, so every
member of the durable WAL is `WellFormed`.

CONCLUSION OF THE AUDIT. Every record appended in any real
execution is `WellFormed` at append time: Commit, Abort and
Checkpoint records by `wellFormed_of_type_ne_update`; Update
records by `wellFormed_updRecord` /
`wellFormed_updRecord_of_le_absoluteMaxValueSize` fed with
(V)'s key, after-image and (inductive) before-image bounds.
Since records are never mutated after append and the durable
WAL is a prefix of the appended records, every real
execution's durable WAL satisfies
`∀ r ∈ durableWal, WellFormed r` — hypothesis (iv) of the
adopted `TheoremB`, discharged at the implementation level.

There is no `sorry`, `admit`, `axiom`, `native_decide` or
`bv_decide` in this module.
-/
import Proofs.Model

namespace JomoDB.Proofs

open JomoDB

/-- Formal core, non-Update case: a record whose type is not
`.Update` is `WellFormed`, because `WellFormed`
(Proofs/LogRecordCodec.lean) constrains only Update records.
This covers every Commit, Abort and Checkpoint record —
in particular the literals appended at JomoDB/Tx.lean lines
181 (Abort), 393 (Commit) and 567–569 (Checkpoint). -/
theorem wellFormed_of_type_ne_update {r : LogRecord}
    (h : r.type ≠ .Update) : WellFormed r := by
  unfold WellFormed
  cases ht : r.type with
  | Update => exact absurd ht h
  | Commit => trivial
  | Abort => trivial
  | Checkpoint => trivial

/-- Formal core, Update characterization: for a record of type
`.Update`, `WellFormed` is exactly the four bounds of its
definition, restated as a usable iff. -/
theorem wellFormed_update_iff {r : LogRecord}
    (h : r.type = .Update) :
    WellFormed r ↔
      1 ≤ r.key.size ∧ r.key.size ≤ maxKeySize ∧
        (∀ b, r.before = some b → b.size < 65536) ∧
        (∀ b, r.after = some b → b.size < 65536) := by
  unfold WellFormed
  rw [h]

/-- `Tx.appendRecord` (JomoDB/Tx.lean line 111) replaces only
`txId` and `prevLsn` before encoding; `WellFormed` does not
inspect either field, so well-formedness is invariant under
that chaining — in both directions. -/
theorem wellFormed_set_txId_prevLsn {r : LogRecord}
    (tx : TxId) (prev : Lsn) :
    WellFormed { r with txId := tx, prevLsn := prev } ↔
      WellFormed r := by
  by_cases h : r.type = .Update
  · rw [wellFormed_update_iff h, wellFormed_update_iff (r := { r with txId := tx, prevLsn := prev }) (by simp [h])]
  · exact ⟨fun hw => wellFormed_of_type_ne_update h,
      fun _ => wellFormed_of_type_ne_update (by simp [h])⟩

/-- The key half of the validation chain, formalized: a
successful `validateKeyArg key false` (JomoDB/Tree.lean lines
90–98, called at JomoDB/Tx.lean lines 221 and 300) yields
exactly the key bounds `WellFormed` requires. The UTF-8 clause
of the validator is irrelevant here and is discarded. -/
theorem key_bounds_of_validateKeyArg_ok {key : ByteArray}
    (h : validateKeyArg key false = .ok ()) :
    1 ≤ key.size ∧ key.size ≤ maxKeySize := by
  unfold validateKeyArg at h
  by_cases he : key.isEmpty
  · simp [he] at h
  · by_cases hs : key.size > maxKeySize
    · simp [he, hs] at h
    · have hne : key.size ≠ 0 := by
        intro hz
        apply he
        simp [ByteArray.isEmpty, hz]
      exact ⟨Nat.one_le_iff_ne_zero.mpr hne, Nat.le_of_not_gt hs⟩

/-- Formal core, the model's Update constructor: an
`updRecord` (Proofs/Model.lean lines 236–239) whose key
satisfies the validated key bounds and whose before and
after images, when present, are below the u16 limit, is
`WellFormed`. The record's `type` is `.Update` and its
`key`/`before`/`after` fields are exactly the arguments, so
this is `wellFormed_update_iff` applied to the constructor. -/
theorem wellFormed_updRecord (tx : TxId) (info : Model.TxInfo)
    (k : Model.Key) (before after : Option Model.Value)
    (hk1 : 1 ≤ k.size) (hk2 : k.size ≤ maxKeySize)
    (hb : ∀ b, before = some b → b.size < 65536)
    (ha : ∀ b, after = some b → b.size < 65536) :
    WellFormed (Model.updRecord tx info k before after) := by
  rw [wellFormed_update_iff (r := Model.updRecord tx info k before after) rfl]
  exact ⟨hk1, hk2, hb, ha⟩

/-- The same fact for the implementation-shaped Update literal
of JomoDB/Tx.lean lines 247–249 (`put`) and 319–321
(`delete_`, with `after := none`): a bare
`{ type := .Update, key := k, before := before, after := after }`
record (other fields at their defaults, as `Tx.appendRecord`
finds it before chaining `txId`/`prevLsn`) is `WellFormed`
under the same bounds. -/
theorem wellFormed_update_literal (k : ByteArray)
    (before after : Option ByteArray)
    (hk1 : 1 ≤ k.size) (hk2 : k.size ≤ maxKeySize)
    (hb : ∀ b, before = some b → b.size < 65536)
    (ha : ∀ b, after = some b → b.size < 65536) :
    WellFormed
      ({ type := .Update, key := k, before := before,
         after := after } : LogRecord) := by
  rw [wellFormed_update_iff rfl]
  exact ⟨hk1, hk2, hb, ha⟩

/-- The version of `wellFormed_updRecord` fed by the code's
actual value check: image sizes bounded by
`absoluteMaxValueSize` (`4025`, JomoDB/Page.lean line 33 —
the bound `Tx.put` enforces at JomoDB/Tx.lean lines 224–225
and `Tree.put` re-enforces at JomoDB/Tree.lean lines
804–805) are below `65536`, since `4025 < 65536`. -/
theorem wellFormed_updRecord_of_le_absoluteMaxValueSize
    (tx : TxId) (info : Model.TxInfo)
    (k : Model.Key) (before after : Option Model.Value)
    (hk1 : 1 ≤ k.size) (hk2 : k.size ≤ maxKeySize)
    (hb : ∀ b, before = some b → b.size ≤ absoluteMaxValueSize)
    (ha : ∀ b, after = some b → b.size ≤ absoluteMaxValueSize) :
    WellFormed (Model.updRecord tx info k before after) :=
  wellFormed_updRecord tx info k before after hk1 hk2
    (fun b hbb => by
      have := hb b hbb
      show b.size < 65536
      unfold absoluteMaxValueSize at this
      omega)
    (fun b hab => by
      have := ha b hab
      show b.size < 65536
      unfold absoluteMaxValueSize at this
      omega)

/-- List form, for the durable-WAL conclusion's shape:
well-formedness of every member is preserved when a
well-formed record is appended — the inductive step of
"every prefix of the appended sequence is all-`WellFormed`"
over the append-only WAL (see the header's conclusion). -/
theorem wellFormed_all_append {l : List LogRecord}
    {r : LogRecord} (hl : ∀ x ∈ l, WellFormed x)
    (hr : WellFormed r) : ∀ x ∈ l ++ [r], WellFormed x := by
  intro x hx
  rw [List.mem_append, List.mem_singleton] at hx
  cases hx with
  | inl h => exact hl x h
  | inr h => rw [h]; exact hr

end JomoDB.Proofs

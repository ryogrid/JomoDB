import JomoDB
import Proofs.Bytes
import Proofs.PageCodec

namespace JomoDB.Proofs

/-!
Stage 2, items 1 and 2 — Page/LSN bookkeeping and the WAL-rule
watermark lemmas (TODO-PROOF.md, Stage 2).

WHAT IS PROVED HERE, AND AT WHAT LEVEL. The open / recovery /
buffer-pool code paths are `IO` code built on mutexes and
references; Lean core gives no way to reason directly about the
execution of that code, and this module does not pretend
otherwise. What it proves is the pure arithmetic / pure
image-transformation content of those paths, extracted at
exactly the level the code supports, plus two small-step
abstractions (Sections 4 and 5) whose correspondence to the
`IO` code is argued line by line in comments. The remaining
step — tying `analyzeWal`'s `IO` scan to the fold of Section 1,
and the abstractions to the real executions — is the Stage 5
refinement obligation recorded in `Proofs/Model.lean`; nothing
here discharges it.

FALSIFICATION NOTE (item 1a). The unrestricted claim "the
`nextTxId` seed is strictly greater than every transaction id
in the WAL" is FALSE for the implementation's `UInt64`
arithmetic: if the largest id in the WAL were
`2^64 - 1`, then `maxTxId + 1` wraps to `0` and the seed can be
`0`. `txIdSeed_wrap_counterexample` below is the executable
counterexample. The strongest true form, proved as
`txIdSeed_gt_of_no_overflow` / `rebuildSeed_gt_of_no_overflow`,
adds the explicit no-overflow hypothesis
`(maxTxIdOf recs).toNat + 1 < 2^64` — a hypothesis every
reachable execution satisfies (ids are handed out sequentially
from 1 by `DbInner.allocateTxId`, so reaching `2^64 - 1` would
take `2^64 - 1` transactions), but a hypothesis nonetheless:
it is stated, not hidden.

CODE MAP for the correspondence arguments.

* Item 1a: `JomoDB/Open.lean`, `DbInner.openExistingOnce`:
  `let txIdSeed := max metaPg.nextTxId (analysis.maxTxId + 1)`,
  passed to `DbInner.new` as the `nextTxId` counter's initial
  value. `analysis.maxTxId` is computed by
  `JomoDB/Recovery.lean`'s `analyzeWal`, an `IO` while loop over
  the WAL file whose only update to that field is, per decoded
  record in scan order, `maxTxId := max maxTxId record.txId`,
  starting from `0`. `maxTxIdOf` below is exactly that fold,
  over the list of decoded records; the loop-to-fold tie is
  Stage 5 work. The D8(b) rebuild (`DbInner.rebuildFromLog`)
  seeds a fresh file's meta with `analysis.maxTxId + 1` alone
  (`freshMeta (analysis.maxTxId + 1)`), which is `rebuildSeed`.
* Item 1b: the meta page's persistence is
  `decodeMetaPage ∘ encodeMetaPage = id`, already proved in
  `Proofs/PageCodec.lean` (`decodeMetaPage_encodeMetaPage`) and
  NOT redone here. What is new: the corollaries for the three
  update sites that rewrite the meta page while the Db is open
  (`DbInner.writeMetaLocked`, which refreshes `nextTxId` from
  the live counter and is called by `allocatePage` and
  `swapRootPageId`), and the open-time page-count adjustment
  of `openExistingOnce` (`effectiveMeta`).
* Item 1c: pages are stamped in exactly one pure place:
  `Tree.stampDirty` (`JomoDB/Tree.lean`) reads the guard's
  image and, `if stamp > TreePage.pageLsn img`, replaces it by
  `TreePage.setPageLsn img stamp`; it then marks the frame
  dirty. Every mutating tree operation dirties pages only
  through `stampDirty`. The stamp values are record END
  offsets: runtime application stamps with
  `lsn + recordSize` (`Tx.put` / `Tx.delete_`, the end of the
  Update record just appended), the abort procedure stamps
  with the Abort record's end offset, recovery's redo stamps
  with `offset + decoded.totalLength` (`Recovery.redoPass`),
  and recovery's undo stamps with `analysis.validLogEnd`
  (`Recovery.runRecovery`). `stampPage` below is the pure
  image transformation inside `stampDirty`.
* Item 2: `BufferPool.writeBackFrame`
  (`JomoDB/BufferPool.lean`) is the ONLY write-back path
  (eviction in `getFrame` and `flushAll` both go through it).
  Under the frame's read latch it copies the image, calls
  `pool.walFlushHook (TreePage.pageLsn copy)` FIRST, and only
  on `.ok` writes the sealed page via `pool.disk.writePage`;
  on a hook error it returns the error and writes nothing.
  The hook is installed by `DbInner.new` (`JomoDB/Db.lean`) as
  `fun lsn => log.flushUpTo lsn` — "before a dirty page is
  written back, the WAL is flushed up to the page's LSN" (the
  WAL rule, 04 section 5; the Lean port's comments cite the
  Phase-4 findings F1/F3 at their sites — there are no F5/F6
  identifiers in the Lean sources). `LogManager.flushUpTo`'s
  watermark updates are the `max`/`min` expressions of
  Section 4. Section 5's step relation abstracts
  `writeBackFrame`'s control flow; Section 4's abstracts the
  log manager's watermark state.

NOTE on tooling: this toolchain's `omega` does not process
`UInt64` goals, and Lean core has no generic `le_max_left` /
`max_le` / `max_self` lemmas (those are Batteries/Mathlib
names). Section 0 therefore proves the small `UInt64` order
suite everything below uses, from the `rfl` characterizations
of `max`/`min` and the `toNat` bridges
(`UInt64.le_iff_toNat_le`, `UInt64.lt_iff_toNat_lt`, both
`.rfl` in core).
-/

-- ------------------------------------------------------------------
-- Section 0: the UInt64 order suite.
-- ------------------------------------------------------------------

theorem u64_le_refl (a : UInt64) : a ≤ a := Nat.le_refl _

theorem u64_le_trans {a b c : UInt64} (h1 : a ≤ b) (h2 : b ≤ c) :
    a ≤ c := Nat.le_trans h1 h2

theorem u64_le_of_lt {a b : UInt64} (h : a < b) : a ≤ b :=
  Nat.le_of_lt h

theorem u64_le_of_not_gt {a b : UInt64} (h : ¬ a > b) : a ≤ b :=
  Nat.le_of_not_gt h

theorem u64_not_lt_of_ge {a b : UInt64} (h : a ≤ b) : ¬ b < a := by
  intro hlt
  have h1 : b.toNat < a.toNat := hlt
  have h2 : a.toNat ≤ b.toNat := h
  omega

theorem u64_max_def (a b : UInt64) :
    max a b = if a ≤ b then b else a := rfl

theorem u64_min_def (a b : UInt64) :
    min a b = if a ≤ b then a else b := rfl

theorem u64_toNat_max (a b : UInt64) :
    (max a b).toNat = max a.toNat b.toNat := by
  rw [u64_max_def]
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    exact (Nat.max_eq_right (show a.toNat ≤ b.toNat from h)).symm
  · rw [ite_eq_right h]
    have hb : b ≤ a := by
      rcases UInt64.le_total a b with h1 | h1
      · exact absurd h1 h
      · exact h1
    exact (Nat.max_eq_left (show b.toNat ≤ a.toNat from hb)).symm

theorem u64_toNat_min (a b : UInt64) :
    (min a b).toNat = min a.toNat b.toNat := by
  rw [u64_min_def]
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    exact (Nat.min_eq_left (show a.toNat ≤ b.toNat from h)).symm
  · rw [ite_eq_right h]
    have hb : b ≤ a := by
      rcases UInt64.le_total a b with h1 | h1
      · exact absurd h1 h
      · exact h1
    exact (Nat.min_eq_right (show b.toNat ≤ a.toNat from hb)).symm

theorem u64_le_max_left (a b : UInt64) : a ≤ max a b := by
  show a.toNat ≤ (max a b).toNat
  rw [u64_toNat_max]
  exact Nat.le_max_left _ _

theorem u64_le_max_right (a b : UInt64) : b ≤ max a b := by
  show b.toNat ≤ (max a b).toNat
  rw [u64_toNat_max]
  exact Nat.le_max_right _ _

theorem u64_max_le {a b c : UInt64} (h1 : a ≤ c) (h2 : b ≤ c) :
    max a b ≤ c := by
  show (max a b).toNat ≤ c.toNat
  rw [u64_toNat_max]
  exact Nat.max_le.mpr ⟨h1, h2⟩

theorem u64_max_eq_right {a b : UInt64} (h : a ≤ b) :
    max a b = b := by
  apply UInt64.toNat_inj.mp
  rw [u64_toNat_max]
  exact Nat.max_eq_right (show a.toNat ≤ b.toNat from h)

theorem u64_max_eq_left {a b : UInt64} (h : b ≤ a) :
    max a b = a := by
  apply UInt64.toNat_inj.mp
  rw [u64_toNat_max]
  exact Nat.max_eq_left (show b.toNat ≤ a.toNat from h)

theorem u64_max_self (a : UInt64) : max a a = a :=
  u64_max_eq_left (u64_le_refl a)

theorem u64_min_le_left (a b : UInt64) : min a b ≤ a := by
  show (min a b).toNat ≤ a.toNat
  rw [u64_toNat_min]
  exact Nat.min_le_left _ _

theorem u64_min_le_right (a b : UInt64) : min a b ≤ b := by
  show (min a b).toNat ≤ b.toNat
  rw [u64_toNat_min]
  exact Nat.min_le_right _ _

theorem u64_le_min {a b c : UInt64} (h1 : a ≤ b) (h2 : a ≤ c) :
    a ≤ min b c := by
  show a.toNat ≤ (min b c).toNat
  rw [u64_toNat_min]
  exact Nat.le_min.mpr ⟨h1, h2⟩

theorem u64_min_eq_left {a b : UInt64} (h : a ≤ b) :
    min a b = a := by
  apply UInt64.toNat_inj.mp
  rw [u64_toNat_min]
  exact Nat.min_eq_left (show a.toNat ≤ b.toNat from h)

theorem u64_min_eq_right {a b : UInt64} (h : b ≤ a) :
    min a b = b := by
  apply UInt64.toNat_inj.mp
  rw [u64_toNat_min]
  exact Nat.min_eq_right (show b.toNat ≤ a.toNat from h)

theorem u64_max_le_max_left (a : UInt64) {b c : UInt64}
    (h : b ≤ c) : max a b ≤ max a c := by
  show (max a b).toNat ≤ (max a c).toNat
  rw [u64_toNat_max, u64_toNat_max]
  exact Nat.max_le.mpr
    ⟨Nat.le_max_left _ _,
     Nat.le_trans (show b.toNat ≤ c.toNat from h)
       (Nat.le_max_right _ _)⟩

theorem u64_succ_toNat (a : UInt64)
    (h : a.toNat + 1 < 18446744073709551616) :
    (a + 1).toNat = a.toNat + 1 := by
  rw [UInt64.toNat_add]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1, show (2 ^ 64 : Nat) = 18446744073709551616 from rfl]
  exact Nat.mod_eq_of_lt h

-- ------------------------------------------------------------------
-- Section 1 (item 1a): the maxTxId fold and the nextTxId seed.
-- ------------------------------------------------------------------

/-- The fold `analyzeWal`'s loop computes for `maxTxId`:
`foldl (fun acc r => max acc r.txId) 0` over the decoded
records, in scan order. -/
def foldMaxFrom (acc : UInt64) (recs : List LogRecord) : UInt64 :=
  recs.foldl (fun a r => max a r.txId) acc

def maxTxIdOf (recs : List LogRecord) : UInt64 :=
  foldMaxFrom 0 recs

theorem foldMaxFrom_nil (acc : UInt64) : foldMaxFrom acc [] = acc := rfl

theorem foldMaxFrom_cons (acc : UInt64) (r : LogRecord)
    (rs : List LogRecord) :
    foldMaxFrom acc (r :: rs) = foldMaxFrom (max acc r.txId) rs := rfl

theorem le_foldMaxFrom (acc : UInt64) (recs : List LogRecord) :
    acc ≤ foldMaxFrom acc recs := by
  induction recs generalizing acc with
  | nil => exact u64_le_refl acc
  | cons r rs ih =>
    rw [foldMaxFrom_cons]
    exact u64_le_trans (u64_le_max_left acc r.txId) (ih _)

theorem mem_le_foldMaxFrom {r : LogRecord} {recs : List LogRecord}
    (acc : UInt64) (h : r ∈ recs) :
    r.txId ≤ foldMaxFrom acc recs := by
  induction recs generalizing acc with
  | nil => simp at h
  | cons x xs ih =>
    rw [foldMaxFrom_cons]
    rcases List.mem_cons.mp h with h1 | h1
    · rw [h1]
      exact u64_le_trans (u64_le_max_right acc x.txId)
        (le_foldMaxFrom _ xs)
    · exact ih (max acc x.txId) h1

theorem foldMaxFrom_le {bound : UInt64} {recs : List LogRecord}
    (hacc : acc ≤ bound) (h : ∀ r ∈ recs, r.txId ≤ bound) :
    foldMaxFrom acc recs ≤ bound := by
  induction recs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    rw [foldMaxFrom_cons]
    exact ih (u64_max_le hacc (h x (by simp)))
      (fun r hr => h r (List.mem_cons_of_mem x hr))

/-- Every transaction id appearing in the analyzed WAL is at
most `maxTxIdOf` of the record list. -/
theorem mem_txId_le_maxTxIdOf {r : LogRecord} {recs : List LogRecord}
    (h : r ∈ recs) : r.txId ≤ maxTxIdOf recs :=
  mem_le_foldMaxFrom 0 h

/-- `maxTxIdOf` is the least upper bound of the listed ids
(together with `0`): any bound on all ids bounds it. -/
theorem maxTxIdOf_le_of_forall {recs : List LogRecord} {bound : UInt64}
    (h : ∀ r ∈ recs, r.txId ≤ bound) : maxTxIdOf recs ≤ bound :=
  foldMaxFrom_le UInt64.zero_le h

/-- The seed expression of `openExistingOnce`, verbatim:
`max metaPg.nextTxId (analysis.maxTxId + 1)`. -/
def txIdSeed (metaNext : UInt64) (recs : List LogRecord) : UInt64 :=
  max metaNext (maxTxIdOf recs + 1)

/-- The rebuild path's seed: `analysis.maxTxId + 1` alone. -/
def rebuildSeed (recs : List LogRecord) : UInt64 :=
  maxTxIdOf recs + 1

/-- The seed is at least the meta page's stored `nextTxId`
(unconditional). -/
theorem txIdSeed_ge_meta (metaNext : UInt64) (recs : List LogRecord) :
    metaNext ≤ txIdSeed metaNext recs :=
  u64_le_max_left _ _

/-- The seed is at least one past the largest id in the WAL
(unconditional — this is a statement about the `max`
expression, not about the wrapped successor). -/
theorem txIdSeed_ge_succ_max (metaNext : UInt64)
    (recs : List LogRecord) :
    maxTxIdOf recs + 1 ≤ txIdSeed metaNext recs :=
  u64_le_max_right _ _

theorem rebuildSeed_le_txIdSeed (metaNext : UInt64)
    (recs : List LogRecord) :
    rebuildSeed recs ≤ txIdSeed metaNext recs :=
  u64_le_max_right _ _

/-- STRONGEST TRUE FORM of the freshness claim (see the header
falsification note): under the explicit no-overflow hypothesis,
the seed is STRICTLY greater than every transaction id in the
analyzed WAL, so ids handed out from the seed (which start at
the seed itself, `DbInner.allocateTxId`) never collide with a
recovered id. -/
theorem txIdSeed_gt_of_no_overflow (metaNext : UInt64)
    (recs : List LogRecord)
    (hnov : (maxTxIdOf recs).toNat + 1 < 18446744073709551616)
    {r : LogRecord} (h : r ∈ recs) :
    r.txId < txIdSeed metaNext recs := by
  apply UInt64.lt_iff_toNat_lt.mpr
  have hmem : r.txId.toNat ≤ (maxTxIdOf recs).toNat :=
    mem_txId_le_maxTxIdOf h
  have hseed : (txIdSeed metaNext recs).toNat =
      max metaNext.toNat ((maxTxIdOf recs).toNat + 1) := by
    unfold txIdSeed
    rw [u64_toNat_max, u64_succ_toNat _ hnov]
  rw [hseed]
  omega

theorem rebuildSeed_gt_of_no_overflow (recs : List LogRecord)
    (hnov : (maxTxIdOf recs).toNat + 1 < 18446744073709551616)
    {r : LogRecord} (h : r ∈ recs) :
    r.txId < rebuildSeed recs := by
  apply UInt64.lt_iff_toNat_lt.mpr
  have hmem : r.txId.toNat ≤ (maxTxIdOf recs).toNat :=
    mem_txId_le_maxTxIdOf h
  have hseed : (rebuildSeed recs).toNat = (maxTxIdOf recs).toNat + 1 := by
    unfold rebuildSeed
    exact u64_succ_toNat _ hnov
  rw [hseed]
  omega

/-- The seed also dominates the meta counter in `toNat` terms
with the successor unfolded — the form Stage 5's allocation
argument consumes. -/
theorem txIdSeed_fresh_for_meta (metaNext : UInt64)
    (recs : List LogRecord)
    (hnov : (maxTxIdOf recs).toNat + 1 < 18446744073709551616) :
    metaNext.toNat ≤ (txIdSeed metaNext recs).toNat ∧
    (maxTxIdOf recs).toNat + 1 ≤ (txIdSeed metaNext recs).toNat := by
  have hseed : (txIdSeed metaNext recs).toNat =
      max metaNext.toNat ((maxTxIdOf recs).toNat + 1) := by
    unfold txIdSeed
    rw [u64_toNat_max, u64_succ_toNat _ hnov]
  rw [hseed]
  exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

/-- Re-deriving the seed on a rebuilt file is stable: the
rebuilt meta stores `rebuildSeed recs`, and `openExistingOnce`
over the same WAL computes `max (rebuildSeed recs)
(rebuildSeed recs)`. -/
theorem txIdSeed_reseed_rebuild (recs : List LogRecord) :
    txIdSeed (rebuildSeed recs) recs = rebuildSeed recs := by
  unfold txIdSeed rebuildSeed
  exact u64_max_self _

/-- The create path on an empty WAL: `freshMeta 1` and no
records give seed `1`, the first id `Db.begin` hands out. -/
theorem txIdSeed_create : txIdSeed 1 [] = 1 := by
  have h : (0 : UInt64) + 1 = 1 := rfl
  show max 1 ((0 : UInt64) + 1) = 1
  rw [h]
  exact u64_max_self 1

/-- The record of the falsification counterexample: a Commit
record carrying the maximal `UInt64` transaction id. -/
def wrapRecord : LogRecord :=
  { type := .Commit, txId := 18446744073709551615 }

theorem maxTxIdOf_wrapRecord :
    maxTxIdOf [wrapRecord] = 18446744073709551615 := by
  show foldMaxFrom (max 0 wrapRecord.txId) [] = 18446744073709551615
  rw [foldMaxFrom_nil]
  exact u64_max_eq_right UInt64.zero_le

/-- FALSIFICATION COUNTEREXAMPLE (see the header note): with a
record carrying the maximal `UInt64` id, `maxTxId + 1` wraps
to `0` and the seed is `0` — not greater than that id. The
unrestricted freshness claim is therefore false as stated;
`txIdSeed_gt_of_no_overflow` is its strongest true form. -/
theorem txIdSeed_wrap_counterexample :
    txIdSeed 0 [wrapRecord] = 0 ∧
    ¬ (18446744073709551615 : UInt64) < txIdSeed 0 [wrapRecord] := by
  have htop : (18446744073709551615 : UInt64) + 1 = 0 := by
    apply UInt64.toNat_inj.mp
    simp
  have hseed : txIdSeed 0 [wrapRecord] = 0 := by
    unfold txIdSeed
    rw [maxTxIdOf_wrapRecord, htop]
    exact u64_max_self 0
  refine ⟨hseed, ?_⟩
  rw [hseed]
  intro hlt
  have h2 := UInt64.lt_iff_toNat_lt.mp hlt
  have e1 : (18446744073709551615 : UInt64).toNat =
      18446744073709551615 := rfl
  have e2 : (0 : UInt64).toNat = 0 := rfl
  rw [e1, e2] at h2
  omega

-- ------------------------------------------------------------------
-- Section 2 (item 1b): meta page fields across open/close.
-- The round trip itself is PageCodec's
-- `decodeMetaPage_encodeMetaPage`; these are its corollaries
-- for the actual update sites, plus the open-time adjustment.
-- ------------------------------------------------------------------

/-- `DbInner.writeMetaLocked` refreshes `nextTxId` from the
live counter and re-encodes; decoding that image returns the
updated meta exactly (all other fields preserved). -/
theorem decode_encode_writeMeta (mp : MetaPage) (n : UInt64) :
    decodeMetaPage (encodeMetaPage { mp with nextTxId := n }) =
      .ok { mp with nextTxId := n } :=
  decodeMetaPage_encodeMetaPage _

/-- `DbInner.allocatePage` bumps `pageCount` and re-encodes via
`writeMetaLocked`; the persisted image decodes to the bumped
meta exactly. -/
theorem decode_encode_allocate (mp : MetaPage) (n : UInt64) :
    decodeMetaPage (encodeMetaPage { mp with pageCount := mp.pageCount + 1, nextTxId := n }) =
      .ok { mp with pageCount := mp.pageCount + 1, nextTxId := n } :=
  decodeMetaPage_encodeMetaPage _

/-- `DbInner.swapRootPageId` installs a new root and re-encodes
via `writeMetaLocked`; the persisted image decodes exactly. -/
theorem decode_encode_swapRoot (mp : MetaPage) (root n : UInt64) :
    decodeMetaPage (encodeMetaPage { mp with rootPageId := root, nextTxId := n }) =
      .ok { mp with rootPageId := root, nextTxId := n } :=
  decodeMetaPage_encodeMetaPage _

/-- The open-time adjustment of `openExistingOnce`, verbatim:
`if filePages > metaPg.pageCount then { metaPg with
pageCount := filePages } else metaPg` ("a crash may have lost
the last meta write: the effective page count is the larger
of the two"). -/
def effectiveMeta (mp : MetaPage) (filePages : UInt64) : MetaPage :=
  if filePages > mp.pageCount then
    { mp with pageCount := filePages }
  else mp

theorem effectiveMeta_pageCount (mp : MetaPage) (filePages : UInt64) :
    (effectiveMeta mp filePages).pageCount =
      max mp.pageCount filePages := by
  unfold effectiveMeta
  by_cases h : filePages > mp.pageCount
  · rw [ite_eq_left h]
    exact (u64_max_eq_right (u64_le_of_lt h)).symm
  · rw [ite_eq_right h]
    exact (u64_max_eq_left (u64_le_of_not_gt h)).symm

theorem effectiveMeta_ge (mp : MetaPage) (filePages : UInt64) :
    mp.pageCount ≤ (effectiveMeta mp filePages).pageCount ∧
    filePages ≤ (effectiveMeta mp filePages).pageCount := by
  rw [effectiveMeta_pageCount]
  exact ⟨u64_le_max_left _ _, u64_le_max_right _ _⟩

theorem effectiveMeta_nextTxId (mp : MetaPage) (filePages : UInt64) :
    (effectiveMeta mp filePages).nextTxId = mp.nextTxId := by
  unfold effectiveMeta
  by_cases h : filePages > mp.pageCount
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

theorem effectiveMeta_rootPageId (mp : MetaPage)
    (filePages : UInt64) :
    (effectiveMeta mp filePages).rootPageId = mp.rootPageId := by
  unfold effectiveMeta
  by_cases h : filePages > mp.pageCount
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

/-- A reopen therefore seeds from a `nextTxId` the adjustment
never lowers and a page count that is the max of the two
sources — the two facts Stage 5's open argument needs about
the meta side. -/
theorem effectiveMeta_seed_ge (mp : MetaPage) (filePages : UInt64)
    (recs : List LogRecord) :
    mp.nextTxId ≤ txIdSeed (effectiveMeta mp filePages).nextTxId recs := by
  rw [effectiveMeta_nextTxId]
  exact txIdSeed_ge_meta _ _

-- ------------------------------------------------------------------
-- Section 3 (item 1c): page LSN stamping.
-- ------------------------------------------------------------------

/-- `TreePage.setPageLsn` writes exactly the given LSN at
`offPageLsn` (a full-page image, so the store is in range). -/
theorem pageLsn_setPageLsn (img : ByteArray) (lsn : Lsn)
    (h : img.size = pageSize) :
    TreePage.pageLsn (TreePage.setPageLsn img lsn) = lsn := by
  unfold TreePage.pageLsn TreePage.setPageLsn
  have hp : pageSize = 4096 := rfl
  exact loadU64_storeU64 img 8 lsn (by omega)

/-- Stamping touches only the page-LSN field: the other header
fields the tree reads are unchanged. -/
theorem setPageLsn_preserves_header (img : ByteArray) (lsn : Lsn) :
    TreePage.cellCount (TreePage.setPageLsn img lsn) =
      TreePage.cellCount img ∧
    TreePage.contentStart (TreePage.setPageLsn img lsn) =
      TreePage.contentStart img ∧
    TreePage.level (TreePage.setPageLsn img lsn) =
      TreePage.level img ∧
    TreePage.rightLink (TreePage.setPageLsn img lsn) =
      TreePage.rightLink img ∧
    TreePage.highKeyLength (TreePage.setPageLsn img lsn) =
      TreePage.highKeyLength img := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold TreePage.cellCount TreePage.setPageLsn
    exact congrArg UInt16.toNat
      (loadU16_storeU64_ne img offCellCount offPageLsn lsn (by decide))
  · unfold TreePage.contentStart TreePage.setPageLsn
    exact congrArg UInt16.toNat
      (loadU16_storeU64_ne img offContentStart offPageLsn lsn (by decide))
  · unfold TreePage.level TreePage.setPageLsn
    exact loadU16_storeU64_ne img offLevel offPageLsn lsn (by decide)
  · unfold TreePage.rightLink TreePage.setPageLsn
    exact loadU64_storeU64_ne img offRightLink offPageLsn lsn (by decide)
  · unfold TreePage.highKeyLength TreePage.setPageLsn
    exact congrArg UInt16.toNat
      (loadU16_storeU64_ne img offHighKeyLen offPageLsn lsn (by decide))

theorem size_setPageLsn (img : ByteArray) (lsn : Lsn) :
    (TreePage.setPageLsn img lsn).size = img.size :=
  size_storeU64 _ _ _

/-- The pure image transformation inside `Tree.stampDirty`:
raise the page LSN to `stamp`, never lower it. -/
def stampPage (img : PageImage) (stamp : Lsn) : PageImage :=
  if stamp > TreePage.pageLsn img then
    TreePage.setPageLsn img stamp
  else img

theorem size_stampPage (img : PageImage) (stamp : Lsn) :
    (stampPage img stamp).size = img.size := by
  unfold stampPage
  split
  · exact size_setPageLsn _ _
  · rfl

/-- The stamped page's LSN is exactly the max of the old LSN
and the stamp: a page's `pageLsn` is the LSN of the record
whose application last modified it, where "last" is by this
monotone raising (a later, smaller stamp never lowers it). -/
theorem pageLsn_stampPage (img : PageImage) (stamp : Lsn)
    (h : img.size = pageSize) :
    TreePage.pageLsn (stampPage img stamp) =
      max (TreePage.pageLsn img) stamp := by
  unfold stampPage
  by_cases hgt : stamp > TreePage.pageLsn img
  · rw [ite_eq_left hgt, pageLsn_setPageLsn _ _ h]
    exact (u64_max_eq_right (u64_le_of_lt hgt)).symm
  · rw [ite_eq_right hgt]
    exact (u64_max_eq_left (u64_le_of_not_gt hgt)).symm

theorem stampPage_eq_of_le (img : PageImage) (stamp : Lsn)
    (h : stamp ≤ TreePage.pageLsn img) : stampPage img stamp = img := by
  unfold stampPage
  rw [ite_eq_right (u64_not_lt_of_ge h)]

theorem stampPage_eq_setPageLsn_of_gt (img : PageImage) (stamp : Lsn)
    (h : stamp > TreePage.pageLsn img) :
    stampPage img stamp = TreePage.setPageLsn img stamp := by
  unfold stampPage
  rw [ite_eq_left h]

/-- Bounded stamping: if a page's LSN and the stamp are both
bounded by `bound`, so is the result. This is the invariant
recovery maintains with `bound = validLogEnd`: every stamp
recovery applies is a record end offset inside the valid
prefix, or `validLogEnd` itself. -/
theorem pageLsn_stampPage_le (img : PageImage) (stamp bound : Lsn)
    (himg : img.size = pageSize)
    (h1 : TreePage.pageLsn img ≤ bound) (h2 : stamp ≤ bound) :
    TreePage.pageLsn (stampPage img stamp) ≤ bound := by
  rw [pageLsn_stampPage _ _ himg]
  exact u64_max_le h1 h2

/-- Stamping is idempotent and monotone in the stamp. -/
theorem stampPage_idem (img : PageImage) (stamp : Lsn)
    (h : img.size = pageSize) :
    stampPage (stampPage img stamp) stamp = stampPage img stamp := by
  apply stampPage_eq_of_le
  rw [pageLsn_stampPage _ _ h]
  exact u64_le_max_right _ _

theorem pageLsn_stampPage_mono (img : PageImage) (s₁ s₂ : Lsn)
    (h : img.size = pageSize) (hle : s₁ ≤ s₂) :
    TreePage.pageLsn (stampPage img s₁) ≤
      TreePage.pageLsn (stampPage img s₂) := by
  rw [pageLsn_stampPage _ _ h, pageLsn_stampPage _ _ h]
  exact u64_max_le_max_left _ hle

/-- A freshly initialized page stamped with `stamp` carries
exactly `stamp` (`TreePage.init` leaves `pageLsn = 0`, proved
in PageCodec as `init_pageLsn`). This is the rebuilt-page case
of the D8(b) path: pages built by `buildLeafImage` /
`buildInternalImage` from `TreePage.init` and then stamped by
replay carry the applied record's end offset. -/
theorem pageLsn_stampPage_init (t : PageType) (lvl : UInt16)
    (hk : ByteArray) (hhk : hk.size ≤ maxKeySize) (stamp : Lsn) :
    TreePage.pageLsn (stampPage (TreePage.init t lvl hk) stamp) =
      stamp := by
  have hsize : (TreePage.init t lvl hk).size = pageSize :=
    (TreePage.cellInv_init t lvl hk hhk).size_eq
  rw [pageLsn_stampPage _ _ hsize, init_pageLsn t lvl hk hhk]
  exact u64_max_eq_right UInt64.zero_le

-- ------------------------------------------------------------------
-- Section 4 (item 2, log-manager side): watermark arithmetic
-- and the watermark state abstraction.
--
-- The pure expressions `LogManager.flushInner` and
-- `appendLoop` use to advance the watermarks (all updates are
-- `max`, never assignment — see the LogManager header):
--   * spill / direct-write completion:
--       writtenLsn := max writtenLsn claimEnd
--   * flush, already-written branch:
--       flushedLsn := max flushedLsn (min goal writtenLsn)
--   * flush, copy-write branch:
--       writtenLsn := max writtenLsn (copyBase + copyLen)
--       flushedLsn := max flushedLsn (min goal writtenLsn')
--     where goal = min target nextLsn and copyBase + copyLen
--     is exactly goal (copyLen = goal - bufferBaseLsn), so the
--     branch's net effect on (flushed, written) is the
--     `flushToState` step below, with goal in place of the
--     copy arithmetic.
-- ------------------------------------------------------------------

/-- `writtenLsn := max writtenLsn end` (spill/direct-write
completion in `appendLoop`). -/
def writtenAdvance (written end_ : Lsn) : Lsn := max written end_

theorem writtenAdvance_ge (written end_ : Lsn) :
    written ≤ writtenAdvance written end_ ∧
    end_ ≤ writtenAdvance written end_ :=
  ⟨u64_le_max_left _ _, u64_le_max_right _ _⟩

theorem writtenAdvance_le {written end_ bound : Lsn}
    (h1 : written ≤ bound) (h2 : end_ ≤ bound) :
    writtenAdvance written end_ ≤ bound :=
  u64_max_le h1 h2

/-- `flushedLsn := max flushedLsn (min goal writtenLsn)`
(flush completion in `flushInner`). -/
def flushAdvance (flushed goal written : Lsn) : Lsn :=
  max flushed (min goal written)

theorem flushAdvance_ge_flushed (flushed goal written : Lsn) :
    flushed ≤ flushAdvance flushed goal written :=
  u64_le_max_left _ _

theorem flushAdvance_le_written {flushed goal written : Lsn}
    (h : flushed ≤ written) :
    flushAdvance flushed goal written ≤ written :=
  u64_max_le h (u64_min_le_right _ _)

/-- When the goal is already written and not below the current
flushed watermark — precisely `flushInner`'s non-early-exit
situation `flushedLsn < goal ≤ writtenLsn` — the flush lands
exactly on the goal. -/
theorem flushAdvance_eq_goal {flushed goal written : Lsn}
    (h1 : flushed ≤ goal) (h2 : goal ≤ written) :
    flushAdvance flushed goal written = goal := by
  unfold flushAdvance
  rw [u64_min_eq_left h2]
  exact u64_max_eq_right h1

/-- The watermark triple of `LogState` that the WAL rule
quantifies over (`bufferBaseLsn` / `buffer` are append-side
bookkeeping and do not enter the rule). `LogManager.new`
initializes all three to `startLsn`. -/
structure WmState where
  flushed : Lsn
  written : Lsn
  next : Lsn
  deriving DecidableEq, Repr, Inhabited

/-- The watermark invariant: flushed ≤ written ≤ next. -/
def WmInv (s : WmState) : Prop :=
  s.flushed ≤ s.written ∧ s.written ≤ s.next

def wmInit (start : Lsn) : WmState :=
  { flushed := start, written := start, next := start }

theorem wmInit_inv (start : Lsn) : WmInv (wmInit start) :=
  ⟨u64_le_refl _, u64_le_refl _⟩

/-- One flush step's resulting state, abstracting both
`flushInner` branches (see the section header). -/
def flushToState (s : WmState) (target : Lsn) : WmState :=
  { flushed := max s.flushed (min target s.next)
    written := max s.written (min target s.next)
    next := s.next }

/-- Small-step abstraction of the log manager's watermark
transitions. Each constructor mirrors one pure update site:
`appendReserve` is `appendLoop`'s buffered branch
(`nextLsn := nextLsn + record.size`; the hypothesis is the
no-overflow side condition on that addition, which byte
offsets in any real file satisfy); `writeComplete` is the
spill/direct-write completion (`writtenAdvance`, with the
completed write's end inside the reserved range, hence
≤ next); `flushTo` is `flushInner` (goal = min target next). -/
inductive WmStep : WmState → WmState → Prop where
  | appendReserve (s : WmState) (n : Lsn) (h : s.next ≤ s.next + n) :
      WmStep s { s with next := s.next + n }
  | writeComplete (s : WmState) (e : Lsn) (he : e ≤ s.next) :
      WmStep s { s with written := writtenAdvance s.written e }
  | flushTo (s : WmState) (target : Lsn) :
      WmStep s (flushToState s target)

theorem WmStep.inv_preserved {s s' : WmState} (h : WmInv s)
    (step : WmStep s s') : WmInv s' := by
  cases step with
  | appendReserve n hn => exact ⟨h.1, u64_le_trans h.2 hn⟩
  | writeComplete e he =>
    exact ⟨u64_le_trans h.1 (writtenAdvance_ge _ _).1,
      writtenAdvance_le h.2 he⟩
  | flushTo target =>
    refine ⟨?_, ?_⟩
    · exact u64_max_le (u64_le_trans h.1 (u64_le_max_left _ _))
        (u64_le_max_right _ _)
    · exact u64_max_le h.2 (u64_min_le_right _ _)

theorem WmStep.mono {s s' : WmState} (step : WmStep s s') :
    s.flushed ≤ s'.flushed ∧ s.written ≤ s'.written ∧
    s.next ≤ s'.next := by
  cases step with
  | appendReserve n hn => exact ⟨u64_le_refl _, u64_le_refl _, hn⟩
  | writeComplete e _ =>
    exact ⟨u64_le_refl _, (writtenAdvance_ge _ _).1, u64_le_refl _⟩
  | flushTo _ =>
    exact ⟨u64_le_max_left _ _, u64_le_max_left _ _, u64_le_refl _⟩

/-- A flush step covers its goal: after `flushTo target`, the
flushed watermark is at least `min target next` — and hence
at least `target` itself whenever `target ≤ next` (the case
of the WAL rule: a page's LSN is the end of a record already
appended, so it is ≤ `nextLsn`). This is the pure content of
"`flushUpTo` succeeds ⇒ the WAL is durable through the
target". -/
theorem flushToState_covers (s : WmState) (target : Lsn) :
    min target s.next ≤ (flushToState s target).flushed :=
  u64_le_max_right _ _

theorem flushToState_covers_target (s : WmState) (target : Lsn)
    (h : target ≤ s.next) :
    target ≤ (flushToState s target).flushed := by
  have hc := flushToState_covers s target
  rwa [u64_min_eq_left h] at hc

/-- Reachability under `WmStep` (any interleaving of appends,
write completions and flushes the log manager can perform). -/
inductive WmReach : WmState → WmState → Prop where
  | refl (s : WmState) : WmReach s s
  | trans {a b c : WmState} : WmStep a b → WmReach b c → WmReach a c

theorem WmReach.inv_preserved {s s' : WmState} (h : WmInv s)
    (r : WmReach s s') : WmInv s' := by
  induction r with
  | refl _ => exact h
  | trans step _ ih => exact ih (step.inv_preserved h)

theorem WmReach.mono {s s' : WmState} (r : WmReach s s') :
    s.flushed ≤ s'.flushed ∧ s.written ≤ s'.written ∧
    s.next ≤ s'.next := by
  induction r with
  | refl _ => exact ⟨u64_le_refl _, u64_le_refl _, u64_le_refl _⟩
  | trans step _ ih =>
    have hm := step.mono
    exact ⟨u64_le_trans hm.1 ih.1, u64_le_trans hm.2.1 ih.2.1,
      u64_le_trans hm.2.2 ih.2.2⟩

/-- The invariant therefore holds at every reachable state
from a fresh log manager: `flushed ≤ written ≤ next` is a
theorem of the abstraction, for arbitrary interleavings. -/
theorem wm_reach_inv (start : Lsn) {s' : WmState}
    (r : WmReach (wmInit start) s') : WmInv s' :=
  r.inv_preserved (wmInit_inv start)

-- ------------------------------------------------------------------
-- Section 5 (item 2, buffer-pool side): the write-back
-- ordering abstraction.
--
-- `BufferPool.writeBackFrame`, line by line (the Lean port):
--   1. read the frame's pageId under the pool mutex; `none`
--      (frame not resident) returns `.ok ()` writing nothing.
--   2. take the frame's READ latch; copy the image.
--   3. `pool.walFlushHook (TreePage.pageLsn copy)`:
--        `.error e` → return `.error e` (NO page write);
--        `.ok ()`  → continue.
--   4. `pool.disk.writePage pageId (TreePage.sealChecksum
--      copy)`; on `.ok`, clear the dirty flag under the pool
--      mutex while still holding the read latch (F3).
-- The hook is `LogManager.flushUpTo` (Section 4), so step 3
-- succeeding means the WAL is durable through the page's LSN.
-- The step relation below is exactly this control flow, with
-- `flushedThrough` recording what step 3's success certified.
-- It proves a statement about the ABSTRACTION; the transfer
-- to real executions is the Stage 5/6 refinement obligation,
-- and the correspondence is the line-by-line argument above.
-- ------------------------------------------------------------------

inductive WbPhase where
  | idle
  | flushed
  | written
  | failed
  deriving DecidableEq, Repr, Inhabited

structure WbState where
  phase : WbPhase := .idle
  flushedThrough : Lsn := 0
  deriving Inhabited

/-- One write-back of a page whose LSN is `p`. `hookOk`
requires the flush to certify coverage of `p` (`p ≤ ft`, the
`flushToState_covers_target` conclusion for target `p`);
there is NO step from `idle` to `written`. -/
inductive WbStep (p : Lsn) : WbState → WbState → Prop where
  | hookOk {s : WbState} {ft : Lsn} (hph : s.phase = .idle)
      (hft : p ≤ ft) :
      WbStep p s { s with phase := .flushed, flushedThrough := ft }
  | hookErr {s : WbState} (hph : s.phase = .idle) :
      WbStep p s { s with phase := .failed }
  | writeOk {s : WbState} (hph : s.phase = .flushed) :
      WbStep p s { s with phase := .written }
  | writeErr {s : WbState} (hph : s.phase = .flushed) :
      WbStep p s { s with phase := .failed }

/-- Reachability in the write-back abstraction, built by
appending one `WbStep` at a time at the end (the constructors
are exactly `WbStep`'s four cases, plus `refl`). -/
inductive WbReach (p : Lsn) (s₀ : WbState) : WbState → Prop where
  | refl : WbReach p s₀ s₀
  | hookOk {s : WbState} {ft : Lsn} (r : WbReach p s₀ s)
      (hph : s.phase = .idle) (hft : p ≤ ft) :
      WbReach p s₀ { s with phase := .flushed, flushedThrough := ft }
  | hookErr {s : WbState} (r : WbReach p s₀ s)
      (hph : s.phase = .idle) :
      WbReach p s₀ { s with phase := .failed }
  | writeOk {s : WbState} (r : WbReach p s₀ s)
      (hph : s.phase = .flushed) :
      WbReach p s₀ { s with phase := .written }
  | writeErr {s : WbState} (r : WbReach p s₀ s)
      (hph : s.phase = .flushed) :
      WbReach p s₀ { s with phase := .failed }

/-- The WAL rule, at the strength the code enforces it: any
state reachable in a write-back that has passed the hook —
flushed or written — carries a certified flushed-through
watermark covering the page's LSN. In particular a page is
never in the `written` phase without the WAL having been
flushed through its page LSN first. -/
theorem WbReach.covered {p : Lsn} {s₀ s : WbState}
    (h₀ : s₀.phase = .idle) (r : WbReach p s₀ s) :
    s.phase = .flushed ∨ s.phase = .written →
    p ≤ s.flushedThrough := by
  induction r with
  | refl =>
    intro hph
    rw [h₀] at hph
    rcases hph with h | h <;> cases h
  | hookOk _ _ hft => intro _; exact hft
  | hookErr _ _ =>
    intro hph
    rcases hph with h | h <;> cases h
  | writeOk _ hphs ih => intro _; exact ih (Or.inl hphs)
  | writeErr _ _ =>
    intro hph
    rcases hph with h | h <;> cases h

/-- No single write-back step writes a page directly from
`idle`: the hook always comes first. -/
theorem WbStep.no_direct_write {p : Lsn} {s s' : WbState}
    (step : WbStep p s s') (h : s.phase = .idle)
    (h' : s'.phase = .written) : False := by
  cases step with
  | hookOk _ _ => simp at h'
  | hookErr _ => simp at h'
  | writeOk hw => rw [h] at hw; cases hw
  | writeErr hw => rw [h] at hw; cases hw

/-- Combined WAL-rule statement, log-manager side + pool side:
if a page with LSN `p` sits in a log-manager state reachable
from `wmInit start` with `p ≤ next` (the page's record has
been appended), then the flush the hook performs reaches a
flushed watermark ≥ `p`, and the write-back abstraction only
lets the page be written after such a flush
(`WbReach.covered`). -/
theorem wal_rule_flush_covers {start p : Lsn} {s : WmState}
    (_r : WmReach (wmInit start) s) (hp : p ≤ s.next) :
    p ≤ (flushToState s p).flushed :=
  flushToState_covers_target s p hp

end JomoDB.Proofs

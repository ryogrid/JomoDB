/-
Stage 6 — the tree-level half of Stage 2 item 3 (redo
idempotence at page and tree level).

WHAT WAS ALREADY PROVED. `Proofs/RecoveryFacts.lean` proves
redo idempotence at the model's content level:
`contentApplyImage_idem`, `applyCommitted_idem`, and fold
duplicate elimination. The open half was the tree level:
`Recovery.applyImage` is IO `Tree.put` / `Tree.erase`
(`JomoDB/Recovery.lean` lines 89–99: `some v` → `tree.put
key v stamp` at line 93; `none` → `tree.erase key stamp` at
line 95, tolerating `NotFound` at lines 96–98), and the claim
to discharge is that applying the same image twice has the
same tree content as applying it once.

WHAT THIS MODULE PROVES, AND AT WHAT LEVEL. The abstract-tree
counterpart of `Tree.put`/`Tree.erase` is
`Proofs/TreeCorrect.lean`'s § ChainOps: `absInsert cap`
(locate the leaf by the move-right discipline `locateLeaf`,
`modelInsert` into it, split at capacity) and `absErase`
(`modelErase` from every leaf), characterised by
`absInsert_flatten` / `absErase_flatten`: under `ChainInv`,
their effect on the chain's concatenation — the tree's
finite-map content — is exactly `modelInsert` / `modelErase`
on `leaves.flatten`. This module proves idempotence at that
level, in three steps:

  1. Finite-map model level (Section 1): `modelInsert` is
     idempotent UNCONDITIONALLY (`modelInsert_idem`):
     inserting `(k, v)` replaces the first `k` entry, and a
     second insertion retraces the same comparisons and
     replaces it with itself. `modelErase` is idempotent
     under key uniqueness (`modelErase_idem_of_nodup`) — and
     ONLY under it: the unconditional statement is FALSE
     (`modelErase_idem_unconditional_false`, by the concrete
     counterexample `[(k, 2), (k, 3)]` over key `k`: one
     erase leaves `[(k, 3)]`, a second leaves `[]`, because
     `modelErase` removes only the FIRST occurrence). This
     is the same uniqueness boundary `absErase_flatten`
     itself records; `ChainInv` supplies the hypothesis via
     `nodup_map_fst_of_pairwise`.
  2. Chain level (Section 2): via the two flatten
     characterisations and the preservation theorems
     (`absInsert_chainInv`, `absErase_chainInv`), applying
     `absInsert` / `absErase` twice has the same flatten —
     the same finite-map content — as applying it once
     (`absInsert_flatten_idem`, `absErase_flatten_idem`),
     under exactly `ChainInv` (+ nonemptiness for insert,
     which `absInsert_flatten` itself requires).
  3. Section 3 instantiates both at the implementation's
     key/value type `ByteArray` with `compareLinOrder`.

CORRESPONDENCE AND THE LOCATING CAVEAT. `applyImage`'s tree
action is, abstractly, `absInsert`/`absErase` composed with
locating the leaf: `absInsert` builds the location in (its
`locateLeaf` walk is the abstract form of `Tree.locate`'s
move-right descent, and `absInsert_flatten` already includes
it), while `absErase` erases from every leaf, which under
`ChainInv` equals locate-and-erase because the key lives in
at most one leaf. What this module does NOT prove is the IO
composition itself: that `Tree.put` / `Tree.erase` over the
buffer pool realise `absInsert` / `absErase` on the tree's
abstract chain — that is Cluster D's `tree_ops_model`
refinement (a sibling Stage 6 package), and this module's
results are stated so as to plug into it: once
`tree_ops_model` identifies the IO operations' content
effect with `absInsert`/`absErase`, the flatten idempotence
here is exactly "applying the same image twice = once" for
`applyImage`. Two further abstractions are inherited from
§ ChainOps and noted, not hidden: the page stamp (LSN) that
`applyImage` passes is not part of the finite-map content
(idempotence is a content statement), and `absInsert`'s
`cap` is the abstract leaf capacity — the flatten theorems
hold for every `cap`, so the choice does not matter here.
-/
import Proofs.TreeCorrect
import Proofs.KeyOrder

namespace JomoDB.Proofs.TreeIdem

open JomoDB.Proofs

-- ------------------------------------------------------------------
-- Section 1: idempotence at the finite-map model level.
-- ------------------------------------------------------------------

section ModelInsertIdem

variable {α β : Type} [DecidableEq α] [o : LinOrder α]

/-- One unfolding step of `modelInsert` on a cons (the
equation the definition pattern-matches to). -/
theorem modelInsert_step (a : α) (b : β) (l : List (α × β))
    (k : α) (v : β) :
    modelInsert ((a, b) :: l) k v =
      if o.ltB k a then (k, v) :: (a, b) :: l
      else if k = a then (k, v) :: l
      else (a, b) :: modelInsert l k v := rfl

/-- **Model insert is idempotent, unconditionally.**
Inserting `(k, v)` and then inserting it again yields the
once-inserted list, as list equality — for ANY entry list,
sorted or not, with duplicates or not: the first insertion
either replaces the first `k` entry or inserts `(k, v)` at
the first position whose key exceeds `k`; the second
insertion retraces the same comparisons over the unchanged
prefix and replaces that very entry with itself. -/
theorem modelInsert_idem (m : List (α × β)) (k : α) (v : β) :
    modelInsert (modelInsert m k v) k v = modelInsert m k v := by
  induction m with
  | nil =>
    show modelInsert [(k, v)] k v = [(k, v)]
    rw [modelInsert_step,
      ite_eq_right (o.ltB_not_true (o.lt_irrefl k)), ite_eq_left rfl]
  | cons e rest ih =>
    obtain ⟨k', v'⟩ := e
    by_cases h1 : o.lt k k'
    · have hb : o.ltB k k' = true := o.ltB_true h1
      have e1 : modelInsert ((k', v') :: rest) k v =
          (k, v) :: (k', v') :: rest := by
        rw [modelInsert_step, ite_eq_left hb]
      rw [e1, modelInsert_step,
        ite_eq_right (o.ltB_not_true (o.lt_irrefl k)), ite_eq_left rfl]
    · by_cases h2 : k = k'
      · have e1 : modelInsert ((k', v') :: rest) k v =
            (k, v) :: rest := by
          rw [modelInsert_step, ite_eq_right (o.ltB_not_true h1),
            ite_eq_left h2]
        rw [e1, modelInsert_step,
          ite_eq_right (o.ltB_not_true (o.lt_irrefl k)),
          ite_eq_left rfl]
      · have e1 : modelInsert ((k', v') :: rest) k v =
            (k', v') :: modelInsert rest k v := by
          rw [modelInsert_step, ite_eq_right (o.ltB_not_true h1),
            ite_eq_right h2]
        rw [e1, modelInsert_step, ite_eq_right (o.ltB_not_true h1),
          ite_eq_right h2, ih]

end ModelInsertIdem

section ModelEraseStep

variable {α β : Type} [DecidableEq α]

/-- One unfolding step of `modelErase` on a cons. -/
theorem modelErase_step (a : α) (b : β) (l : List (α × β))
    (k : α) :
    modelErase ((a, b) :: l) k =
      if k = a then l else (a, b) :: modelErase l k := rfl

end ModelEraseStep

section ModelEraseIdem

variable {α β : Type} [DecidableEq α] [o : LinOrder α]

/-- **Model erase is idempotent under key uniqueness.**
`modelErase` removes only the first occurrence of `k`; if
the list's keys are `Nodup`, that is the only occurrence,
and a second erase is the identity on the result (via
`modelErase_eq_self_of_not_mem` at the removed entry, and
induction elsewhere). Without uniqueness the statement is
false — see `modelErase_idem_unconditional_false` below. -/
theorem modelErase_idem_of_nodup {m : List (α × β)}
    (hnd : (m.map Prod.fst).Nodup) (k : α) :
    modelErase (modelErase m k) k = modelErase m k := by
  induction m with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨k', v'⟩ := e
    have hnd' : (rest.map Prod.fst).Nodup :=
      (List.nodup_cons.mp (by simpa using hnd)).2
    have hnot : k' ∉ rest.map Prod.fst :=
      (List.nodup_cons.mp (by simpa using hnd)).1
    by_cases h : k = k'
    · have e1 : modelErase ((k', v') :: rest) k = rest := by
        rw [modelErase_step, ite_eq_left h]
      rw [e1]
      exact modelErase_eq_self_of_not_mem (h ▸ hnot)
    · have e1 : modelErase ((k', v') :: rest) k =
          (k', v') :: modelErase rest k := by
        rw [modelErase_step, ite_eq_right h]
      rw [e1, modelErase_step, ite_eq_right h, ih hnd']

end ModelEraseIdem

/-- The two computations behind the falsification below,
by `rfl`: erasing key `⟨#[1]⟩` once from
`[(⟨#[1]⟩, ⟨#[2]⟩), (⟨#[1]⟩, ⟨#[3]⟩)]` leaves the second
entry; erasing twice leaves nothing. -/
theorem modelErase_idem_counterexample :
    modelErase (modelErase
        ([((⟨#[1]⟩ : ByteArray), (⟨#[2]⟩ : ByteArray)),
          ((⟨#[1]⟩ : ByteArray), (⟨#[3]⟩ : ByteArray))] :
          List (ByteArray × ByteArray))
        (⟨#[1]⟩ : ByteArray)) (⟨#[1]⟩ : ByteArray) = [] ∧
    modelErase
        ([((⟨#[1]⟩ : ByteArray), (⟨#[2]⟩ : ByteArray)),
          ((⟨#[1]⟩ : ByteArray), (⟨#[3]⟩ : ByteArray))] :
          List (ByteArray × ByteArray))
        (⟨#[1]⟩ : ByteArray) =
      [((⟨#[1]⟩ : ByteArray), (⟨#[3]⟩ : ByteArray))] := by
  constructor <;> rfl

/-- FALSIFICATION, per the protocol: the UNCONDITIONED
idempotence of `modelErase` is FALSE — with a duplicated
key, the second erase removes the second copy. The
strongest true form is `modelErase_idem_of_nodup` above;
at the chain level the needed uniqueness is exactly what
`ChainInv` provides, so nothing downstream is weakened. -/
theorem modelErase_idem_unconditional_false :
    ¬ ∀ (m : List (ByteArray × ByteArray)) (k : ByteArray),
      modelErase (modelErase m k) k = modelErase m k := by
  intro h
  have h1 := h
    ([((⟨#[1]⟩ : ByteArray), (⟨#[2]⟩ : ByteArray)),
      ((⟨#[1]⟩ : ByteArray), (⟨#[3]⟩ : ByteArray))] :
      List (ByteArray × ByteArray)) (⟨#[1]⟩ : ByteArray)
  rw [modelErase_idem_counterexample.1,
    modelErase_idem_counterexample.2] at h1
  cases h1

-- ------------------------------------------------------------------
-- Section 2: idempotence at the abstract-chain level.
-- ------------------------------------------------------------------

section ChainIdem

variable {α β : Type} [DecidableEq α] [o : LinOrder α]

/-- Abstract insert into a nonempty chain yields a nonempty
chain (the located leaf — or its two split halves — is
always present in the result). Needed to apply
`absInsert_flatten` to the second of two inserts. The proof
follows `absInsert_flatten_of_located`'s unfolding of
`absInsert` at the located leaf. -/
theorem absInsert_ne_nil (cap : Nat) {leaves : List (List (α × β))}
    (hne : leaves ≠ []) (k : α) (v : β) :
    absInsert cap leaves k v ≠ [] := by
  intro hcon
  have hilt : locateLeaf leaves k < leaves.length :=
    locateLeaf_lt leaves k hne
  obtain ⟨leaf_i, hleaf_i⟩ :
      ∃ x, x = leaves[locateLeaf leaves k]'hilt := ⟨_, rfl⟩
  have hget : leaves[locateLeaf leaves k]? = some leaf_i := by
    rw [hleaf_i]
    exact List.getElem?_eq_getElem hilt
  have habs : absInsert cap leaves k v =
      if (modelInsert leaf_i k v).length ≤ cap then
        leaves.take (locateLeaf leaves k) ++
          modelInsert leaf_i k v ::
          leaves.drop (locateLeaf leaves k + 1)
      else
        leaves.take (locateLeaf leaves k) ++
          (modelInsert leaf_i k v).take
            ((modelInsert leaf_i k v).length / 2) ::
          (modelInsert leaf_i k v).drop
            ((modelInsert leaf_i k v).length / 2) ::
          leaves.drop (locateLeaf leaves k + 1) := by
    unfold absInsert
    cases hleaves : leaves with
    | nil => cases hne hleaves
    | cons a leaves' =>
      rw [hleaves] at hget
      dsimp only
      rw [hget]
  rw [habs] at hcon
  by_cases hfit : (modelInsert leaf_i k v).length ≤ cap
  · rw [ite_eq_left hfit] at hcon
    have h2 := (List.append_eq_nil_iff.mp hcon).2
    cases h2
  · rw [ite_eq_right hfit] at hcon
    have h2 := (List.append_eq_nil_iff.mp hcon).2
    cases h2

/-- **Abstract insert is idempotent at the chain level.**
For a chain satisfying `ChainInv`, inserting `(k, v)` twice
has the same concatenation — the same finite-map content —
as inserting it once, for every capacity `cap`. The proof
is the flatten characterisation applied twice, with
`absInsert_chainInv` supplying the invariant for the second
application and `modelInsert_idem` closing at the model
level. -/
theorem absInsert_flatten_idem (cap : Nat)
    (leaves : List (List (α × β))) (k : α) (v : β)
    (hne : leaves ≠ []) (hInv : ChainInv leaves) :
    (absInsert cap (absInsert cap leaves k v) k v).flatten =
      (absInsert cap leaves k v).flatten := by
  have hInv2 : ChainInv (absInsert cap leaves k v) :=
    absInsert_chainInv cap leaves k v hne hInv
  have hne2 : absInsert cap leaves k v ≠ [] :=
    absInsert_ne_nil cap hne k v
  calc (absInsert cap (absInsert cap leaves k v) k v).flatten
      = modelInsert (absInsert cap leaves k v).flatten k v :=
        absInsert_flatten cap _ k v hne2 hInv2
    _ = modelInsert (modelInsert leaves.flatten k v) k v := by
        rw [absInsert_flatten cap leaves k v hne hInv]
    _ = modelInsert leaves.flatten k v :=
        modelInsert_idem _ k v
    _ = (absInsert cap leaves k v).flatten :=
        (absInsert_flatten cap leaves k v hne hInv).symm

/-- **Abstract erase is idempotent at the chain level.**
For a chain satisfying `ChainInv`, erasing `k` twice has
the same concatenation as erasing it once. The uniqueness
`modelErase_idem_of_nodup` needs is `ChainInv`'s own
content, via `nodup_map_fst_of_pairwise`, before and after
the first erase (`absErase_chainInv`). -/
theorem absErase_flatten_idem (leaves : List (List (α × β)))
    (k : α) (hInv : ChainInv leaves) :
    (absErase (absErase leaves k) k).flatten =
      (absErase leaves k).flatten := by
  have hnd : (leaves.flatten.map Prod.fst).Nodup :=
    nodup_map_fst_of_pairwise hInv
  have hInv2 : ChainInv (absErase leaves k) :=
    absErase_chainInv hInv
  have hnd2 : ((absErase leaves k).flatten.map Prod.fst).Nodup :=
    nodup_map_fst_of_pairwise hInv2
  calc (absErase (absErase leaves k) k).flatten
      = modelErase (absErase leaves k).flatten k :=
        absErase_flatten _ k hnd2
    _ = modelErase (modelErase leaves.flatten k) k := by
        rw [absErase_flatten leaves k hnd]
    _ = modelErase leaves.flatten k :=
        modelErase_idem_of_nodup hnd k
    _ = (absErase leaves k).flatten :=
        (absErase_flatten leaves k hnd).symm

end ChainIdem

-- ------------------------------------------------------------------
-- Section 3: instantiation at the implementation's types.
-- ------------------------------------------------------------------

/-- Chain-level insert idempotence at `ByteArray` keys and
values with the `compareBytes` order (`compareLinOrder`) —
the key/value types of `Recovery.applyImage`. -/
theorem absInsert_flatten_idem_bytes (cap : Nat)
    (leaves : List (List (ByteArray × ByteArray)))
    (k v : ByteArray) (hne : leaves ≠ [])
    (hInv : @ChainInv ByteArray ByteArray compareLinOrder leaves) :
    (@absInsert ByteArray ByteArray _ compareLinOrder cap
      (@absInsert ByteArray ByteArray _ compareLinOrder cap
        leaves k v) k v).flatten =
      (@absInsert ByteArray ByteArray _ compareLinOrder cap
        leaves k v).flatten :=
  @absInsert_flatten_idem ByteArray ByteArray _ compareLinOrder
    cap leaves k v hne hInv

/-- Chain-level erase idempotence at `ByteArray` keys and
values with the `compareBytes` order. -/
theorem absErase_flatten_idem_bytes
    (leaves : List (List (ByteArray × ByteArray)))
    (k : ByteArray)
    (hInv : @ChainInv ByteArray ByteArray compareLinOrder leaves) :
    (@absErase ByteArray ByteArray _
      (@absErase ByteArray ByteArray _
        leaves k) k).flatten =
      (@absErase ByteArray ByteArray _
        leaves k).flatten :=
  @absErase_flatten_idem ByteArray ByteArray _ compareLinOrder
    leaves k hInv

end JomoDB.Proofs.TreeIdem

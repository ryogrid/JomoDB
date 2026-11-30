# Proof development size report

Scope: the Lean proof modules under `lean/Proofs/` (40 files).
Metric: **code lines** = lines containing at least one non-comment,
non-whitespace character.

This is the master-line report; the sibling proof line's copy lives
in `lean-2/` with its own report at `lean-2/ProofScaleReport.md`.

## Summary

| Metric | Lines |
|---|---:|
| Total lines (raw) | 39,346 |
| **Code lines (comments and blank lines excluded)** | **29,594** |
| Comment / blank lines | 9,752 (24.8 %) |

## Method

The count is produced by a small Lean-aware scanner rather than by a
line-prefix grep, because the development's docstrings (`/-! … -/`),
nested block comments and trailing line comments would otherwise be
miscounted:

- Block comments `/- … -/` are tracked with a nesting depth (Lean
  block comments nest), so `/-! … -/` and `/-- … -/` docstrings are
  treated as comments.
- Line comments `--` run to end of line and are only recognised
  outside string literals; a `--` inside a string is left alone.
- String literals are tracked (with `\` escapes) so comment markers
  inside them are not mistaken for comments.
- A line counts as a **code line** when it contains at least one
  character outside comments and whitespace. A code line with a
  trailing comment still counts as code (it is one line of code).
- Blank lines never count.

Spot checks: `Proofs/Crc.lean` has 102 non-blank lines, of which 87
are code; `Proofs/TreeRefine.lean` has 679 non-blank lines, of which
332 are code (the rest is the module's status map and statement
headers).

## Per-file table

| File | Raw | Code | Comment / blank |
|---|---:|---:|---:|
| PageCodec.lean | 4,201 | 3,742 | 459 |
| TreePreserve.lean | 2,987 | 2,449 | 538 |
| LogRecordCodec.lean | 2,703 | 2,493 | 210 |
| WalInvariants.lean | 2,520 | 2,275 | 245 |
| DurableStateOkDerivation.lean | 2,400 | 1,836 | 564 |
| IsolationReads.lean | 2,345 | 1,876 | 469 |
| IsolationContent.lean | 1,855 | 1,454 | 401 |
| TreeCorrect.lean | 1,696 | 1,281 | 415 |
| TreeSplitPost.lean | 1,499 | 1,224 | 275 |
| WalEvolution.lean | 1,416 | 1,204 | 212 |
| RecoveryFacts.lean | 1,325 | 919 | 406 |
| TreeInv.lean | 1,171 | 823 | 348 |
| Model.lean | 975 | 364 | 611 |
| TreeCorrectSplit.lean | 939 | 693 | 246 |
| RecoveryTheorem.lean | 925 | 729 | 196 |
| LsnWal.lean | 922 | 532 | 390 |
| DecodePrefix.lean | 878 | 739 | 139 |
| Bytes.lean | 725 | 619 | 106 |
| TreeRefine.lean | 722 | 332 | 390 |
| LockManager.lean | 669 | 424 | 245 |
| TreeCorrectScan.lean | 573 | 411 | 162 |
| AnalysisScan.lean | 479 | 285 | 194 |
| TxReadWrite.lean | 469 | 277 | 192 |
| AnalysisTie.lean | 465 | 139 | 326 |
| AxiomAudit.lean | 420 | 260 | 160 |
| ScanOrdering.lean | 409 | 138 | 271 |
| WellFormedDerivation.lean | 373 | 85 | 288 |
| KeyOrder.lean | 368 | 291 | 77 |
| TheoremBCounterexamples.lean | 364 | 196 | 168 |
| TreeChainInv.lean | 364 | 225 | 139 |
| TreeIdem.lean | 364 | 198 | 166 |
| SegmentFacts.lean | 336 | 248 | 88 |
| TreeFacts.lean | 289 | 162 | 127 |
| TxScan.lean | 269 | 162 | 107 |
| TheoremBCounterexamplesPure.lean | 212 | 96 | 116 |
| TxCommit.lean | 178 | 68 | 110 |
| CrcVector.lean | 154 | 125 | 29 |
| TxCoverage.lean | 154 | 99 | 55 |
| IsolationTheorem.lean | 119 | 34 | 85 |
| Crc.lean | 114 | 87 | 27 |
| **TOTAL** | **39,346** | **29,594** | **9,752** |

## Reproducing

Save the following as a script and run it from `lean/`:

```python
import glob

def count(path):
    src = open(path, encoding='utf-8').read()
    n = len(src)
    i, depth, line_comment, in_string = 0, 0, False, False
    raw = code = 0
    has_code = False
    while i < n:
        ch = src[i]
        if ch == '\n':
            raw += 1
            if has_code:
                code += 1
            has_code, line_comment = False, False
            i += 1
            continue
        if line_comment:
            i += 1
            continue
        if depth > 0:
            if ch == '/' and i + 1 < n and src[i + 1] == '-':
                depth += 1; i += 2; continue
            if ch == '-' and i + 1 < n and src[i + 1] == '/':
                depth -= 1; i += 2; continue
            i += 1
            continue
        if in_string:
            if ch == '\\' and i + 1 < n:
                i += 2; continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '/' and i + 1 < n and src[i + 1] == '-':
            depth = 1; i += 2; continue
        if ch == '-' and i + 1 < n and src[i + 1] == '-':
            line_comment = True; i += 2; continue
        if ch == '"':
            in_string = True; has_code = True; i += 1; continue
        if not ch.isspace():
            has_code = True
        i += 1
    if has_code:
        code += 1
    return raw, code

tr = tc = 0
for f in sorted(glob.glob('Proofs/*.lean')):
    r, c = count(f)
    tr += r; tc += c
    print(f"{f:40s} {r:7d} {c:7d} {r - c:14d}")
print(f"{'TOTAL':40s} {tr:7d} {tc:7d} {tr - tc:14d}")
```

The count is a snapshot of the tree at the commit that adds this
report; it changes whenever the proof modules change.

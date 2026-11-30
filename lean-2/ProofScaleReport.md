# Proof development size report

Scope: the Lean proof modules under `lean-2/Proofs/` (25 files).
Metric: **code lines** = lines containing at least one non-comment,
non-whitespace character.

## Summary

| Metric | Lines |
|---|---:|
| Total lines (raw) | 33,129 |
| **Code lines (comments and blank lines excluded)** | **25,481** |
| Comment / blank lines | 7,648 (23.1 %) |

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
are code; `Proofs/Refinement.lean` has 332 non-blank lines, of which
96 are code (the rest is the specification header).

## Per-file table

| File | Raw | Code | Comment / blank |
|---|---:|---:|---:|
| PageCodec.lean | 4,201 | 3,742 | 459 |
| TreeChain.lean | 3,930 | 3,268 | 662 |
| Isolation.lean | 3,540 | 3,053 | 487 |
| LogRecordCodec.lean | 2,703 | 2,493 | 210 |
| TxDiscipline.lean | 2,097 | 1,660 | 437 |
| TreeInv.lean | 2,015 | 1,482 | 533 |
| TreeCorrect.lean | 1,696 | 1,281 | 415 |
| SegConsistent.lean | 1,660 | 1,193 | 467 |
| RecoveryFacts.lean | 1,325 | 919 | 406 |
| WalAnalysis.lean | 1,131 | 773 | 358 |
| WalBridge.lean | 963 | 664 | 299 |
| LsnWal.lean | 922 | 532 | 390 |
| LockFacts.lean | 914 | 556 | 358 |
| Model.lean | 913 | 360 | 553 |
| TreeCorrectSplit.lean | 742 | 586 | 156 |
| Bytes.lean | 725 | 619 | 106 |
| TreeCorrectScan.lean | 585 | 417 | 168 |
| RedoIdem.lean | 533 | 314 | 219 |
| RedoUndo.lean | 511 | 279 | 232 |
| CompareOrder.lean | 509 | 357 | 152 |
| LeafSearch.lean | 491 | 342 | 149 |
| AxiomAudit.lean | 386 | 283 | 103 |
| Refinement.lean | 369 | 96 | 273 |
| CrcVector.lean | 154 | 125 | 29 |
| Crc.lean | 114 | 87 | 27 |
| **TOTAL** | **33,129** | **25,481** | **7,648** |

## Reproducing

Save the following as a script and run it from `lean-2/`:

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

# Merge preservation audit — December 2, 2026

By Dom the Developer.

## Scope and source revisions

This audit compares the pre-integration main at `fccaaae27b2eb167d86faa7b7ea142bd54751439` with homepage restoration main `a042b28fcd2ce8420fd0fdf7667360137bb15dca`. It also checks all 23 first-parent integration merges and the 50 PRs associated with additive commit `4711c44763f77233023f98545377d66dfb9091eb`.

Complete recursive Git trees were used, with truncation flags checked. Individual commit file-list limits were not treated as complete evidence.

| Baseline comparison | Files |
| --- | ---: |
| Before integration | 3,568 |
| Audited main | 5,597 |
| Unchanged blobs | 3,532 |
| Modified existing files | 36 |
| Missing paths | 0 |
| Added paths | 2,029 |

All 110 existing LaTeX files, 198 PDFs, 33 C files and 44 C++ files retain identical Git blobs. Of 933 Python files, 932 are identical; the remaining file is the Lean replay helper. Of 597 Lean files, 583 are identical.

The 23 first-parent merges add 1,666 files, contain 74 modification events, and remove zero paths. The capped PR #316 response was checked using both complete recursive trees: 960 additions, six modified catalogue/instruction files, zero removals.

The additive orphan-history commit changes 5,234 files to 5,575: exactly 341 additions, zero modifications, zero removals. A missing path check alone is insufficient: the audit found overwritten content inside surviving files.

## Recovered content

- Four bounded-recovery summary theorems and their import in `problems/rsa/lean/RSA.lean`, retaining the generalized framework and adding Function Map imports.
- Dynamic auditing of all imported RSA declarations, replacing a fixed module list.
- Scientific descriptions, equation maps and links in the RSA, Lean, artifact and paper catalogues, including intermediate entries overwritten by later merges.
- Three cavity-lattice research sections.
- Three dropped independent-formalization records: MissingValues, SquareExclusion, and the A394543 disproof. The two newer records are retained.
- MissingValues and SquareExclusion links in both proof catalogues.
- The valid conditional geometric-sum upper bound in the graph complexity discussion. Its explicit withdrawal of unsupported universal lower-bound and combination claims is retained.

The four recovered theorem statements and bodies match their original bytes. Their 14 bounded-recovery dependency files are unchanged. Current catalogue links are retained; added local targets were checked against the complete tree. No root-homepage edit is included in this recovery.

## Orphan PR review

For 47 PRs excluding 239, 244 and 248, 275 changed-file instances at 263 distinct paths were checked. 266 match exactly. All 198 mathematical/code/document instances match. The nine exceptions are historical CI workflow or trigger settings, not mathematical source.

PR 239's 40 new payload files and PR 248's 22 new project files match exactly.
PR 244 shares newer active files with PR 239; its FunctionMap proof declarations
are all preserved, but some distinct reproduction/audit additions were skipped.
Ten exact original source blobs and two provenance documents preserve that
variant in [the Sawtooth V snapshot](../../problems/rsa/code/pq-function-map/history/sawtooth-v-pr244/README.md).
The snapshot is explicitly historical and partial; it is not a freshly tested
replacement. Existing PDFs/data and newer active source are retained.

The 50 imported PRs were:
5,17,20,21,23,36,37,38,39,40,41,58,80,81,85,103,113,116,117,118,
119,122,123,124,125,126,128,129,130,131,133,135,136,137,138,139,
140,141,143,144,145,148,150,176,177,180,229,239,244,248.

## Validation limits

This is a source-preservation audit, not a new proof of every mathematical claim.
No fresh Lean compilation or Python reproduction was performed because the
execution environment was unavailable. Historical receipts retain their original
scope. Invalid claims were not restored as theorems.

## Modified baseline paths reviewed

- `.github/copilot-instructions.md`
- `README.md`
- `index.html`
- `problems/proofs/README.md`
- `problems/proofs/index.html`
- `problems/proofs/verification.json`
- `problems/rsa/README.md`
- `problems/rsa/artifacts/README.md`
- `problems/rsa/artifacts/index.html`
- `problems/rsa/experiments/index.html`
- `problems/rsa/graph/COMPLEXITY-DERIVATION.md`
- `problems/rsa/index.html`
- `problems/rsa/lean/CATALOG.md`
- `problems/rsa/lean/FACTORING-STUDY.md`
- `problems/rsa/lean/QUESTIONS.md`
- `problems/rsa/lean/README.md`
- `problems/rsa/lean/RSA.lean`
- `problems/rsa/lean/RSA/ToothPrefix.lean`
- `problems/rsa/lean/TOOTH-FORMULAS.md`
- `problems/rsa/lean/declarations.tsv`
- `problems/rsa/lean/pascal-prediction/PascalPrediction/Arithmetic.lean`
- `problems/rsa/lean/pascal-prediction/PascalPrediction/Challenge.lean`
- `problems/rsa/lean/pascal-prediction/PascalPrediction/Coding.lean`
- `problems/rsa/lean/pascal-prediction/PascalPrediction/Connections.lean`
- `problems/rsa/lean/pascal-prediction/PascalPrediction/Finite.lean`
- `problems/rsa/lean/pascal-prediction/PascalPrediction/Interpolation.lean`
- `problems/rsa/lean/pascal-prediction/PascalPrediction/Midpoints.lean`
- `problems/rsa/lean/pascal-prediction/PascalPrediction/Paper.lean`
- `problems/rsa/lean/pascal-prediction/PascalPrediction/Threshold.lean`
- `problems/rsa/lean/pascal-prediction/PascalPrediction/Wide.lean`
- `problems/rsa/lean/pascal-prediction/PascalPrediction/Words.lean`
- `problems/rsa/lean/projects.json`
- `problems/rsa/lean/projects/prediction-checks/ExactCountBit.lean`
- `problems/rsa/lean/replay.py`
- `problems/rsa/papers/README.md`
- `problems/rsa/papers/cavity-lattice/index.html`

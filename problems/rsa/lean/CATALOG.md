# Formal source catalogue

## PN recovery

[Project and mathematical overview](projects/pn-recovery/) ·
[Claim-by-claim theorem map](projects/pn-recovery/CLAIMS.md) ·
[Declaration locations](projects/pn-recovery/declarations.tsv) ·
[Integrated verification](projects/pn-recovery/receipts/verification.json) ·
[Full axiom audit](projects/pn-recovery/receipts/axioms.txt).

This standalone Lean 4.35.0 / Mathlib project covers actual PN endpoints and
cycles, interval representations and composition, bounded residue certificates,
exact floor sums and binary strip search, affine lattice geometry, enclosure
certificates, safe tangent-width bounds, and the full concrete 63/40 parallel-width theorem. Its open propositions are separate
from its checked theorems; it asserts no general polynomial-time factorizer.

**[The Full-Period Barrier](../main/full-period-barrier/lean/FullPeriodBarrier.lean)** · [Paper](../main/full-period-barrier/paper.pdf) · [Kernel audit](../main/full-period-barrier/verification/lean-audit.txt) · [Verification record](../main/full-period-barrier/verification/verification.json). Standalone Lean 4.19.0 / Std proofs of polynomial and correction period obstructions, collision accounting, aggregate parity, and the exact aggregate periods.

[Harvey–Hittmeir full-family coverage in Lean](RSA/CoverageCore.lean) · [Kernel axiom report](receipts/coverage-core.txt)

[The balanced half-sum bound, weighted coordinates and residues modulo eight](RSA/WindowGeometry.lean)

[Boolean trade volume and the probability bounds for weighted prefix estimates](RSA/MidpointInformation.lean)

[Finite prime products and failure budgets for the 1,000-bit isolation tests](RSA/Isolation1000.lean)

[Opposite-side witnesses on 66- and 108-bit products, verified for every modulus through 251](RSA/FixedCutoffReach.lean)

[Signed reflection, midpoint parity and list-size bounds](RSA/ImplicitRank.lean)

[Modular prefix-rank carry and singleton proofs](RSA/HurwitzPrefixRank.lean)

[Hurwitz cutoff arithmetic](RSA/CutoffArithmetic.lean) · [Evaluator lemmas](RSA/CutoffEvaluator.lean) · [Axiom audit](HurwitzCutoffAudit.lean)

[Sawtooth regulator project, theorem register and kernel audit](projects/sawtooth-regulator/)

[Factor-error supplement and claim-by-claim formal register](projects/factor-error/README.md)

The historical collection counts below include private lemmas and repeated historical versions. A matched source has the same Lake hash as the input of an earlier build whose compiled object hash was also checked.

[Five freshly recompiled historical projects](receipts/fresh-historical-builds.json) · [Every declaration location](declarations.tsv) · [Project and source archive hashes](projects.json) · [Exact historical build fingerprints](receipts/matched-builds.json) · [Conjectures and open formalizations](QUESTIONS.md)

[Equal GCD and LCM families: theorem map, sharp thresholds and capacity supplements](../artifacts/gcd-sunflowers/README.md)

The table below preserves the original archive inventory and its historical build evidence. The [current source-by-source ledger](receipts/2026-12-02-audit/REPORT.md) also includes later files and separate projects.

| Project | Volumes | Lean files | Theorems and lemmas | Lake matches | Original verification |
| --- | --- | ---: | ---: | ---: | --- |
| [restoration](projects/restoration/) | 1 | 14 | 115 | 13 | — |
| [nested-restoration](projects/nested-restoration/) | 1 | 25 | 169 | 23 | — |
| [product-hulls](projects/product-hulls/) | 5 | 4 | 30 | 4 | [Record](receipts/product-hulls.txt) |
| [tip-collisions](projects/tip-collisions/) | 4 | 1 | 27 | 0 | [Record](receipts/tip-collisions.txt) |
| [midpoint-witness](projects/midpoint-witness/) | 4 | 1 | 24 | 0 | [Record](receipts/midpoint-witness.txt) |
| [pascal-bounds](projects/pascal-bounds/) | 6 | 10 | 109 | 0 | — |
| [pascal-erasures](projects/pascal-erasures/) | 6 | 8 | 52 | 0 | — |
| [pascal-one-bit](projects/pascal-one-bit/) | 6 | 5 | 23 | 5 | — |
| [carry-recurrence](projects/carry-recurrence/) | 7 | 8 | 70 | 8 | [Record](receipts/carry-recurrence.txt) |
| [carry-reflection](projects/carry-reflection/) | 7 | 3 | 24 | 0 | [Record](receipts/carry-reflection.txt) |
| [upper-words](projects/upper-words/) | 7 | 3 | 41 | 3 | [Record](receipts/upper-words.txt) |
| [pascal-centers](projects/pascal-centers/) | 6 | 4 | 47 | 3 | [Record](receipts/pascal-centers.txt) |
| [pascal-bridge](projects/pascal-bridge/) | 6,7 | 11 | 42 | 11 | [Record](receipts/pascal-bridge.txt) |
| [interval-residues](projects/interval-residues/) | 4,6 | 15 | 70 | 14 | [Record](receipts/interval-residues.txt) |
| [query-budgets](projects/query-budgets/) | 4,6 | 8 | 31 | 8 | — |
| [crt-agreement](projects/crt-agreement/) | 4 | 8 | 79 | 8 | [Record](receipts/crt-agreement.txt) |
| [harmonic-signs](projects/harmonic-signs/) | 4 | 3 | 283 | 0 | — |
| [harmonic-noise](projects/harmonic-noise/) | 4 | 2 | 21 | 2 | — |
| [directions](projects/directions/) | 4 | 1 | 23 | 0 | [Record](receipts/directions.txt) |
| [synthesis](projects/synthesis/) | 4,6,7 | 30 | 213 | 30 | [Record](receipts/synthesis.txt) |
| [grid-cost](projects/grid-cost/) | 4 | 7 | 57 | 0 | [Record](receipts/grid-cost.txt) |
| [step-bounds](projects/step-bounds/) | 4 | 4 | 87 | 0 | [Record](receipts/step-bounds.txt) |
| [prediction-checks](projects/prediction-checks/) | 6 | 1 | 3 | 0 | [Record](receipts/prediction-checks.txt) |
| [bit-windows](projects/bit-windows/) | 6 | 4 | 65 | 0 | — |
| [rates](projects/rates/) | 4 | 4 | 38 | 0 | [Record](receipts/rates.txt) |
| [rank-and-work](projects/rank-and-work/) | 4 | 2 | 22 | 0 | — |
| [carry-factor](projects/carry-factor/) | 6,7 | 3 | 49 | 3 | [Record](receipts/carry-factor.txt) |
| [semiprime-foundations](projects/semiprime-foundations/) | 4,6,7 | 19 | 124 | 19 | [Record](receipts/semiprime-foundations.txt) |
| [balanced-certificates](projects/balanced-certificates/) | 4 | 1 | 107 | 0 | [Record](receipts/balanced-certificates.txt) |
| [fixed-curve](projects/fixed-curve/) | 4 | 1 | 2 | 0 | — |
| [general-factor-models](projects/general-factor-models/) | 4 | 5 | 29 | 0 | — |
| [idempotents](projects/idempotents/) | 4 | 5 | 25 | 0 | [Record](receipts/idempotents.txt) |
| [order-model](projects/order-model/) | 4 | 1 | 32 | 0 | — |
| [quadratic-products](projects/quadratic-products/) | 4,6 | 2 | 28 | 0 | [Record](receipts/quadratic-products.txt) |
| [sparse-witnesses](projects/sparse-witnesses/) | 4,7 | 11 | 81 | 0 | — |
| [contraction](projects/contraction/) | 4 | 7 | 34 | 0 | [Record](receipts/contraction.txt) |
| [eisenstein-count](projects/eisenstein-count/) | 4 | 1 | 7 | 0 | [Record](receipts/eisenstein-count.txt) |
| [gcd-sunflowers](projects/gcd-sunflowers/) | 5 companion | 18 | 101 | 1 | [Record](receipts/gcd-sunflowers.txt) |
| [binary-smooth-factor](projects/binary-smooth-factor/) | 4 | 1 | 68 | 0 | — |
| [certified-trial-factor](projects/certified-trial-factor/) | 4 | 1 | 41 | 0 | — |
| [factor-midpoint-search](projects/factor-midpoint-search/) | 4 | 1 | 21 | 0 | — |
| [factor-ratio-bounds](projects/factor-ratio-bounds/) | 2,3 | 1 | 5 | 0 | — |
| [factoring-search-bounds](projects/factoring-search-bounds/) | 4 | 1 | 33 | 0 | — |
| [factorization-threshold](projects/factorization-threshold/) | 4 | 1 | 38 | 0 | — |
| [kitty-factoring](projects/kitty-factoring/) | 4 | 1 | 28 | 0 | — |
| [matsui-statement](projects/matsui-statement/) | 1 | 1 | 0 | 1 | — |
| [twenty-witness](projects/twenty-witness/) | 5 companion | 1 | 3 | 0 | — |
| [threshold](projects/threshold/) | 4 | 1 | 38 | 0 | — |

## Source-level trust audit

The finite checks using native evaluation and any explicit proof placeholders or axiom declarations are listed below. The scan excludes comments and quoted strings. The shared edition additionally has the kernel-generated axiom report.

| Feature | Location |
| --- | --- |
| native_decide | [projects/prediction-checks/ExactCountBit.lean, line 19](projects/prediction-checks/ExactCountBit.lean#L19) |

[Tooth geometry, square-form and midpoint declarations](TOOTH-FORMULAS.md) · [Arithmetic and axiom audit](ToothAudit.lean).

# RSA formula papers

The [main RSA papers](../main/) now collect seven principal results under `problems/rsa/main/`, with a PDF and LaTeX source for every paper. [Download the collection](../main/rsa-main-papers.zip).

[Euclidean Descent in Reverse Multiplication](reverse-route-blocks/) develops exact affine rectangle counting and direct selection of the least compatible witness, evaluated through 4096-bit coordinate precision. All 4,042 fixed small `N`-only controls recover their factors, and the companion project adds 43 public Lean theorems. No 4096-bit factorizer or polynomial-cost global selector is claimed.

| Paper | Formats | Reproducibility |
| --- | --- | --- |
| [Constructive sieves for first-checkpoint factor recovery](constructive-sieves/) | [PDF](constructive-sieves/paper.pdf) · [TeX](constructive-sieves/paper.tex) | [Lean audit](../lean/projects/antiprime-probability/ConstructiveSieveAudit.lean) · [Python solvers and controls](constructive-sieves/README.md) |
| [Selecting a multiplier from a semiprime](weight-selection/) | [PDF](weight-selection/paper.pdf) · [TeX](weight-selection/paper.tex) | [Lean audit](../lean/projects/antiprime-probability/WeightSelectionAudit.lean) · [Python selectors and controls](weight-selection/README.md) |
| [Public candidate covers for semiprime factor recovery](public-factor-covers/) | [PDF](public-factor-covers/paper.pdf) · [TeX](public-factor-covers/paper.tex) | [Lean audit](../lean/projects/antiprime-probability/PublicCoverAudit.lean) · [Product-only searches and controls](public-factor-covers/README.md) |
| [Generating a separating residue from the product](separating-residue-generator/) | [PDF](separating-residue-generator/paper.pdf) · [TeX](separating-residue-generator/paper.tex) | [Lean proofs](separating-residue-generator/lean/README.md) · [Code and tests](separating-residue-generator/research/README.md) |
| [General sieves for semiprime factor recovery](general-sieves/) | [PDF](general-sieves/paper.pdf) · [TeX](general-sieves/paper.tex) | [Lean and replay](../lean/projects/antiprime-probability/) · [C++ and 4,096-bit controls](general-sieves/README.md) |
| [The first covering budget for quadratic norm-one splitting](antiprime-budget-threshold/) | [PDF](antiprime-budget-threshold/paper.pdf) · [TeX](antiprime-budget-threshold/paper.tex) | [Lean](../lean/projects/antiprime-probability/) · [4,096-bit certificate](antiprime-budget-threshold/obstruction_4096.json) |
| [Sharp success bounds for quadratic norm-one splitting of semiprimes](antiprime-probability/) | [PDF](antiprime-probability/paper.pdf) · [TeX](antiprime-probability/paper.tex) | [Lean project and verification](../lean/projects/antiprime-probability/) |
| [Prime-Pair Function Map](pq-function-map/) | [PDF](pq-function-map/paper.pdf) · [TeX](pq-function-map/paper.tex) | [Lean](../lean/RSA/FunctionMap.lean) |
| [Sawtooth Search V: A Map of 100 Functions of p and q](sawtooth-search-v/) | [PDF](sawtooth-search-v/paper.pdf) · [TeX](sawtooth-search-v/paper.tex) | [Lean](../lean/RSA/FunctionMapResidues.lean) |
| [Residue Crossings and the Factor Sum](residue-crossings/) | [PDF](residue-crossings/paper.pdf) · [TeX](residue-crossings/paper.tex) | [Lean](../lean/projects/residue-crossings/) |
| [Euclidean Descent in Reverse Multiplication](reverse-route-blocks/) | [PDF](reverse-route-blocks/paper.pdf) · [TeX](reverse-route-blocks/paper.tex) | [43-theorem Lean project](../lean/projects/reverse-route-blocks/) · [Verification receipt](../artifacts/reverse-route-blocks/lean-verification.json) · [Code](../code/reverse-route-blocks/) · [Evidence](../artifacts/reverse-route-blocks/) |
| [Precision Doubling and the Cost of Reverse Multiplication](reverse-route-scaling/) | [PDF](reverse-route-scaling/paper.pdf) · [TeX](reverse-route-scaling/paper.tex) · [Current claim register](reverse-route-scaling/CLAIMS.md) | [196-theorem Lean project](../lean/projects/reverse-route-scaling/) · [Verification receipt](../artifacts/reverse-route-scaling/lean-verification.json) · [Code](../code/reverse-route-scaling/) |
| [Reversible Ordered-Prime Multiplication](reversible-prime-multiplication/) | [PDF](reversible-prime-multiplication/paper.pdf) · [TeX](reversible-prime-multiplication/paper.tex) | [Verifier](../code/reversible-prime-multiplication/) · [Recorded checks](../artifacts/reversible-prime-multiplication/) |
| [Algebraic Sequences for Prime Products](algebraic-sequences/) | [PDF](algebraic-sequences/paper.pdf) · [TeX](algebraic-sequences/paper.tex) · [Markdown](algebraic-sequences/paper.md) | [Lean core](../lean/projects/algebraic-sequences/) · [Fixed checks](../code/algebraic-sequences/) · [Exact records](../artifacts/algebraic-sequences/) |
| [Geometric Aggregation and the Cost of Curved Centers](../main/geometric-aggregation/) | [PDF](../main/geometric-aggregation/paper.pdf) · [TeX](../main/geometric-aggregation/paper.tex) | [Code](../code/geometric-aggregation/) · [Recorded evidence](../artifacts/geometric-aggregation/) |
| [Reversible Prime-Pair Graphs](reversible-prime-graphs/) | [PDF](reversible-prime-graphs/paper.pdf) · [TeX](reversible-prime-graphs/paper.tex) | [Lean](reversible-prime-graphs/lean/) · [C++ checks and costs](reversible-prime-graphs/verification/) |
| [Batched Public Evaluation and the Remaining Factoring Bottlenecks](batched-evaluation/) | [PDF](batched-evaluation/paper.pdf) · [TeX](batched-evaluation/paper.tex) · [1024-bit trials](batched-evaluation/validation_1024.pdf) | [Code](../code/batched-evaluation/) · [Recorded evidence](../artifacts/batched-evaluation/) |
| [The Geometry of Semiprime Factorization](constant-floors/) | [PDF](constant-floors/paper.pdf) · [TeX](constant-floors/paper.tex) | [Exact verifier](constant-floors/verify.py) |
| [A Window for Every Factor Pair](coverage-core/) | [PDF](coverage-core/paper.pdf) · [TeX](coverage-core/paper.tex) | [Lean](../lean/RSA/CoverageCore.lean) · [Kernel audit](../lean/receipts/coverage-core.txt) |
| The Residue Engine: Prime-Power Lifts, Compressed Sieves, and Rounded Factor Hints | [PDF](residue-lifts/paper.pdf) · [TeX](residue-lifts/paper.tex) | [Written proofs](residue-lifts/) · [Python](../code/residue-lifts/) · [Measurements](../artifacts/residue-lifts/) |
| One Product, Many Characters | [PDF](index-map/paper.pdf) · [TeX](index-map/paper.tex) · [Markdown](index-map/paper.md) | [Exact verifier](../code/index-map/) · [Measured evidence](../artifacts/index-map/) |
| The Missing Sum: Algebra, Residues, and the Road to RSA Factoring | [PDF](missing-sum/paper.pdf) · [TeX](missing-sum/paper.tex) | [Written proofs](missing-sum/) · [Python](../code/missing-sum/) · [Measurements](../artifacts/missing-sum/) |
| What a product determines about its factor sum | [PDF](sum-residues/paper.pdf) · [TeX](sum-residues/paper.tex) | [All 75 rows](../artifacts/sum-residues/residues.csv) · [Checks and timings](../artifacts/sum-residues/) |
| Residue crossings and the factor sum modulo eight | [PDF](residue-crossings/paper.pdf) · [TeX](residue-crossings/paper.tex) | [Solver](../code/atlas-maps/#residue-crossings) · [Independent checks](../code/atlas-maps/check_crossings.py) |
| The fourth-root limit for Eisenstein arc certificates | [PDF](eisenstein-arcs/paper.pdf) · [TeX](eisenstein-arcs/paper.tex) · [Markdown](eisenstein-arcs/paper.md) | [Solver](../code/atlas-maps/) · [Experiments](../code/atlas-maps/eisenstein/) |
| Sawtooth Search III | [PDF](sawtooth-search-iii/paper.pdf) · [TeX](sawtooth-search-iii/paper.tex) | [Proofs and checks](sawtooth-search-iii/) |
| Why nine eighths? The geometry of the Sawtooth window | [PDF](sawtooth-window-geometry/paper.pdf) · [TeX](sawtooth-window-geometry/paper.tex) | [Python](../code/hurwitz-cutoff/check_window_geometry.py) · [Lean](../lean/RSA/WindowGeometry.lean) · [Data](../artifacts/sawtooth-window-geometry/checks.json) |
| Locating the Sawtooth survivor | [PDF](sawtooth-midpoint-decision/paper.pdf) · [TeX](sawtooth-midpoint-decision/paper.tex) | [Python](../code/hurwitz-cutoff/check_midpoint_information.py) · [Lean](../lean/RSA/MidpointInformation.lean) · [Data](../artifacts/sawtooth-midpoint-decision/checks.json) |
| Isolating the half-sum of a 1,000-bit semiprime | [PDF](sawtooth-isolation-tests/paper.pdf) · [TeX](sawtooth-isolation-tests/paper.tex) | [Python](../code/hurwitz-cutoff/check_isolation_1000.py) · [Lean](../lean/RSA/Isolation1000.lean) · [Data](../artifacts/sawtooth-isolation-tests/checks.json) |
| Implicit midpoint counts in Sawtooth Search | [PDF](sawtooth-implicit-ranks/paper.pdf) · [TeX](sawtooth-implicit-ranks/paper.tex) | [Python](../code/hurwitz-cutoff/implicit_rank.py) · [Lean](../lean/RSA/ImplicitRank.lean) · [Cutoff tests](../artifacts/sawtooth-implicit-ranks/cutoffs.json) |
| Counting Sawtooth survivors without scanning the interval | [PDF](hurwitz-prefix-ranks/paper.pdf) · [TeX](hurwitz-prefix-ranks/paper.tex) | [Python](../code/hurwitz-cutoff/prefix_rank.py) · [Lean](../lean/RSA/HurwitzPrefixRank.lean) · [Census](../artifacts/hurwitz-prefix-ranks/checks.json) |
| Sawtooth Search IV | [PDF](sawtooth-search-iv/paper.pdf) · [TeX](sawtooth-search-iv/paper.tex) | [Python](../code/hurwitz-cutoff/evaluator_checks.py) · [Lean](../lean/RSA/CutoffEvaluator.lean) · [Data](../artifacts/hurwitz-cutoff/checks.json) |
| Hurwitz Cutoff Proof | [PDF](hurwitz-cutoff/paper.pdf) · [TeX](hurwitz-cutoff/paper.tex) | [Python](../code/hurwitz-cutoff/verify_cutoff.py) · [Lean](../lean/RSA/CutoffArithmetic.lean) |
| Prime-Product Rows, Square Forms, and Exact Midpoint Counts | [IEEE PDF](tooth-midpoint/paper.pdf) · [IEEEtran TeX](tooth-midpoint/paper.tex) · [Markdown](tooth-midpoint/paper.md) | [Lean declarations and proof status](../lean/TOOTH-FORMULAS.md) · [Evidence](../artifacts/tooth-midpoint/) · [Python](../code/tooth-midpoint/) |
| The N-dimensional sawtooth box: two dimensions is the optimum | [Markdown](sawtooth-spiral/paper.md) | [Fast comparator](../code/atlas-maps/fast_comparator.py) · [General-d box](../code/atlas-maps/nd_sawtooth_box.py) · [Advance notes](../code/atlas-maps/HILO-ADVANCE.md) |
| One skeleton, two laws: a classification of factoring searches | [Markdown](unified-search/paper.md) | [Unified framework](../code/atlas-maps/unified_search.py) · [Class group / order-finding](../code/atlas-maps/BELOW-THE-BOX.md) |

The [RSA collection](../README.md) also indexes the previously published papers and the seven-volume research series.

## Companion papers in this directory

- [Factor-error curves and the case-21 experiment](factor-error/)
- [Factoring exponents and certificates](factoring-exponents/)
- [Equal GCD and LCM families](gcd-sunflowers/)
- [Sawtooth and regulator comparisons](sawtooth-regulator/)
- [Signed midpoint observations](signed-midpoints/)

## Exact cancellation and public shifted collisions

- [Exact Paired-Floor Cancellation and the Wide-Band Symmetry Theorem](paired-cancellation/) — complete restricted proofs, measured nonlinear floor-sum cancellation and weighted RSA-280 probes.
- [Spectral Cancellation and the Geometry of Sparse Nonunits](spectral-cancellation/) — shifted quadratic collision count, batched nonunit interval tests, and [The Reciprocity of the Hidden Gap](spectral-cancellation/conic.md). [Successful Lean kernel audit](spectral-cancellation/lean/README.md) of eight core theorems; no GNFS improvement.



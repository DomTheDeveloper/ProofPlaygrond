# Main RSA papers

**Dom the Developer · Collection edition: December 2, 2026**

Seven papers from the RSA research program, with a PDF and editable LaTeX source for each result. The dates inside the existing manuscripts are retained. Each paper states its mathematical hypotheses, prior-work attribution, and the scope of its formal or computational evidence.

[Reading page](https://domthedeveloper.com/math/problems/rsa/main/) · [Download all seven PDFs and LaTeX sources](rsa-main-papers.zip) · [Current publication inventory](publication-update.json) · [RSA collection](../)

| Paper | Main result | Downloads |
| --- | --- | --- |
| [Binary Multiplication with Missing Digits Is NP-Complete](missing-digits/) | A solution-preserving Exact Cover reduction for binary long-multiplication restoration, even with the odd multiplier printed in full. | [PDF](missing-digits/paper.pdf) · [LaTeX](missing-digits/paper.tex) |
| [Correlation Faces in Prime Multiplication Polytopes](product-hulls/) | An exact extension-complexity lower bound of $2^{\Omega(\sqrt w)}$ for the $w$-bit prime-product hull; a second family gives the same form in its padded width, with a public prime fixed within each hull. | [PDF](product-hulls/paper.pdf) · [LaTeX](product-hulls/paper.tex) |
| [Sharp Power-Sum Congruences on Product Fibers](power-sum-fibers/) | Sharp forced moduli for power sums on local product fibers, and a prime-square criterion that captures all degrees at each odd prime not dividing the product. | [PDF](power-sum-fibers/paper.pdf) · [LaTeX](power-sum-fibers/paper.tex) |
| [Exact Small Circuits and Lower Bounds for Reversible Prime Multiplication](small-width-circuits/) | In the stated positive-control NCT model: $L_2=1$, $L_3=8$, $11\le L_4\le40$, and the written lower bound $L_n\ge2n$ for $n\ge3$. | [PDF](small-width-circuits/paper.pdf) · [LaTeX](small-width-circuits/paper.tex) |
| [The Full-Period Barrier](full-period-barrier/) | A parity identity proves that the root-indicator row and aggregate quadratic collision count have full period for every positive odd modulus. | [PDF](full-period-barrier/paper.pdf) · [LaTeX](full-period-barrier/paper.tex) |
| [Geometric Aggregation and the Cost of Curved Centers](geometric-aggregation/) | Exact rectangular and box-product aggregation, certified affine enclosures, a quadratic-phase reduction, and a bounded construction-inclusive benchmark. | [PDF](geometric-aggregation/paper.pdf) · [LaTeX](geometric-aggregation/paper.tex) |
| [Knowing N: Exact Reversible Dynamics and the Missing Factor Selector](known-n-reversibility/) | Exact orbit classes, public-seed coverage, efficient coordinates, conditional gap recovery, mixed-end completion, and a restricted-information candidate-list bound. | [PDF](known-n-reversibility/paper.pdf) · [LaTeX](known-n-reversibility/paper.tex) |

## Proof and evidence scope

| Paper | Written proof | Formal or computational evidence | Boundary of the claim |
| --- | --- | --- | --- |
| Missing digits | Reduction, carries, canonical encoding, and counting consequences | Lean printer, witness-recovery, and counting results; worked examples | The bridge to an external encoded Turing-machine complexity framework remains a formalization task. The decision problem is multiplication-tableau restoration. |
| Product hulls | Two asymptotic lower-bound constructions, using cited prime-distribution and correlation-polytope theorems | Finite Lean identities and small examples | Exact linear extended formulations are the resource being bounded. In the second family, the public prime can vary with the member of the family. |
| Power-sum fibers | Local classification and all-degree saturation | Recorded finite residue and search checks | The residue theorem alone does not locate a factor sum efficiently over an unbounded interval. |
| Small-width circuits | Gate-model reductions and an all-width target-count lower bound | Recorded exhaustive finite searches; Lean checks of finite witnesses, inverse behavior, and masks | Lean does not certify the exhaustive-search optimality claim or the entire all-width argument. No uniform polynomial-size construction is established. |
| Full-period barrier | Normalization, root-indicator, parity, and aggregate-period theorems | Standalone Lean source and retained audit; bounded arithmetic controls | The obstruction concerns shorter explicit period tables. A full-period sequence can still admit a faster summation identity. |
| Geometric aggregation | Algebraic aggregation identities, geometric enclosures, and reduction to a published evaluator | Recorded construction-inclusive algebra benchmarks | The imported multivariate evaluator was not implemented or timed in this study; competitive global coverage and proper-divisor localization remain open. |
| Knowing N | Orbit classification, isometry, conditional recovery, residue boxes, and a scoped information/list tradeoff | 26 Lean theorems for the algebraic core and product-window certificate; fixed exact controls | Full modular orbit formalization and efficient general factor selection remain open. |

The [original six-paper build record](publication-verification.json) retains its historical status. The [current inventory](publication-update.json) adds the Knowing N edition and links its separate rendering, proof-audit, and finite-control receipts. Compiling a manuscript does not rerun its research computations.

## Build the papers

Install a TeX Live distribution with the packages named in the seven source files, then run:

```sh
python3 build.py
```

The script runs `pdflatex` twice for each manuscript, with shell escape disabled. Each manuscript is self-contained, including its bibliography and any figures. It only builds documents; it does not run proof assistants, exhaustive circuit searches, benchmarks, or factoring experiments.

The download archive contains the seven PDFs, their LaTeX sources and required document assets, this reading guide, the build script, and a checksum manifest. The repository additionally retains the supporting proof sources and historical evidence linked from the papers.

## Related papers

- [A Window for Every Factor Pair](../papers/coverage-core/): the coverage theorem and its Lean development.
- [Equal Pairwise GCDs and LCMs](../papers/gcd-sunflowers/): a formalization and exposition of the set-system bridge.
- [Reversible Prime-Pair Graphs](../papers/reversible-prime-graphs/): all-width existence and the cost of the explicit construction.

This is the repository publication edition. Each manuscript’s bibliography and attribution section document its relationship to prior work.

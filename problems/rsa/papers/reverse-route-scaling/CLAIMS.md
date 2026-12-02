# Claim register

By **Dom the Developer** · December 2, 2026

This register is authoritative for the scope of
*Precision Doubling and the Cost of Reverse Multiplication*.

| ID | Claim | Status | Evidence and limits |
|---|---|---|---|
| S1 | Exact ANF degree of the original odd modular partner for every width at least three. | End-to-end Lean theorem. | `OddPartnerDegree.lean`, `oddPartner_degree_all_width`; all actual-coordinate and affine bridges are included. Odd integer target is required. |
| S2 | The degree at precision 8192 is 8189, 8188, or 8187 according to the stated residue classes. | Lean corollary. | `oddPartner_degree_8192`; symbolic specialization of S1, not an exponential truth-table experiment. |
| S3 | No complete all-shortest vertex-disjoint packing exists for four-bit factors and the top slot 14. | Lean theorem. | `FourBitTopObstruction.lean`; two demands compete for word 158 after excluding other routes' terminals. The fixed encoding and disjoint one-bit route model are part of the statement. |
| S4 | The same four-bit problem has exact aggregate optimum 64 edges. | Lean lower bound and attaining certificate. | `FourBitTopRemedy.lean`; 15 routes, 79 vertices, maximum seven steps. One current eight-bit word; no additional route-state bits. |
| S5 | Extending a fixed odd prefix pair by `d` bits gives exactly `2^d` modular-compatible bounded high-block pairs. | Lean theorem. | `BlockLifting.lean`, `precision_doubling_exact_family` and its general block-family theorems. Canonical low-prefix bounds are needed for the ordinary word-range interpretation. No claim of `2^d` ordinary prime factorizations. |
| S6 | At doubling, `v = p^(-1)((N-pq)/2^m - q*u) mod 2^m`. | Lean theorem. | `BlockFormula.lean`, `doubling_block_formula`; signed exact carry and compatibility are proved. The first block `u` remains free. |
| S7 | Newton's inverse update doubles precision and computes the same modular partner map. | Lean theorem. | `NewtonPartner.lean`; includes operand reduction, bounded recursive inverse, product congruence, and involution. The odd operand is supplied. |
| S8 | A weighted sum of stage costs is bounded by twice the final stage cost under the formal growth hypothesis. | Lean theorem for the stated recurrence. | `stageWork_bound`. This is not a formal operational semantics or a Turing-machine complexity proof. |
| S9 | Supplied-operand partner evaluation has `O(M(w))` bit cost under the paper's multiplication assumptions. | Written algorithmic analysis, supported by S7–S8 and standard arithmetic literature. | Counts input size, operand truncation, additions, final multiplication, and workspace. The theoretical `O(w log w)` specialization does not assert a practical crossover or measured linear time. |
| S10 | 832 supplied-operand cases through 8192-bit precision satisfy the reference and invariant checks. | Reproducible bounded experiment. | `arithmetic/kernel_benchmark.json`; 64 cases at each of 13 widths, 5824 checked Newton stages, Python 3.12.16. The 8192-bit median is 126.2673125 microseconds in this run. No factor-recovery experiment is reported. |
| S11 | All small block extensions in the declared bounded audit agree with exhaustive modular compatibility. | Reproducible bounded experiment. | `arithmetic/block_lifts.json`; 5270 prefix cases and 57970 compatible lifts. Formal S5–S6 supply the unbounded proof. |
| S12 | Separately representing every active prime-pair root at 8192 packed-word bits requires at least `2^8168` records under the stated factor cap. | Written combinatorial argument plus published explicit prime-count bound and exact integer computation. | `scaling/SCALING_NOTES.md` and `scaling_bounds.json`. This is a bound for explicit all-pair representations, not arbitrary implicit graphs, programs, or factoring algorithms. |
| S13 | All 196 new public theorems compile and use only the three named standard Lean axioms. | Reproducible source build and exhaustive public audit. | `lean-verification.json`, `lean-logs/Audit.log`, and normal Lake build. 128 degree + 37 routing + 31 precision theorems. No unfinished proofs, added axioms, or native decision shortcuts. |
| O1 | A uniform polynomial- or linear-time selector obtains a nontrivial ordinary factor from `N` alone. | Open in this work. | Neither the partner evaluator nor the modular block formula supplies the first operand/high block. |
| O2 | A compact all-width one-bit autonomous routing rule has polynomial total cost. | Open in this work. | Requires construction, setup, path length, step evaluation, stopping, decoding, verification, description size, and workspace bounds. |
| O3 | The bounded equal-field encoding covers all semiprimes of each product width. | Not claimed. | Unequal factor widths need an explicit extension; the published promise is `2 <= q < p < 2^n` in a `2n`-bit packed word. |

## Formal evidence

The [Lean project](../../lean/projects/reverse-route-scaling/) and
[integrated receipt](../../artifacts/reverse-route-scaling/lean-verification.json)
are the final authority for formal scope. Component receipts preserve the
development stages. The imported atlas and follow-up proof sources are
unchanged. All new mathematical declarations are public and audited.

The accepted axiom dependencies are `propext`, `Classical.choice`, and
`Quot.sound`. Standard classical reasoning is therefore used; no claim of
axiom-free or executable constructive extraction from every theorem is made.

## Interpretation boundaries

A theorem about the odd modular partner is not automatically a theorem about
ordinary integer factors. A small number of precision updates is not a small
number of bit operations. One current graph word is not a bound on the memory
used to describe or evaluate its transition. A high Boolean polynomial degree
is not a lower bound on general arithmetic circuits. An explicit-table
count does not imply that every compact rule must enumerate those entries.

The four-bit impossibility is local to the stated shortest-packing problem.
Its 64-edge repair proves that dropping the all-shortest requirement can
restore a complete decoder without adding route-state bits. No all-width
impossibility theorem or polynomial-time factoring result is asserted.

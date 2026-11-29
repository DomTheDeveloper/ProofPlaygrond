# Verification

## Lean 4.35.0

The three source groups were checked against mathlib in the pinned Lean 4.35.0 environment. Each source file was read at an immutable Git revision and checked against its Git blob hash. The check blanked the project import lines, preserved the remaining source lines, and appended a theorem name derived from the combined SHA-256. Each group returned the expected theorem names, zero errors and zero failed declarations. The axiom reports contain no `sorryAx`. The 11 modules contain 71 explicit theorem or lemma declarations. [Machine-readable receipts](lean-audit.json) · [Verification program](../../code/pascal-prediction/lean_audit.py) · [Project and local Lake commands](../../lean/pascal-prediction/README.md)

| Source group | Scope |
| --- | --- |
| Interval | Public RSA-280 constants, word lifting, all 97 incorrect words, the complete first 1,048,576 midpoint exclusions, exact larger-interval endpoints and the implication from a trillion-midpoint modular cover to the gap bound |
| Coding | Binary cancellation on a differing row, the finite menu bound, recovery for the two-root polynomial, the obstruction to satisfying the 18-bit decoding threshold and the exact minimum hit counts |
| Paper | Typed mathematical and complexity claims, multiplicity vanishing, weighted substitution, seed polynomial root count and equivalence of the natural bit to two-square and negative-one criteria |

Only proofs attached to declarations were checked by the kernel. The [claim register](claims.md) identifies each remaining manuscript proof and open proposition. In particular, `Wide.ResidueCover` is the typed statement of the larger enumeration. The checked implication `Wide.gap_of_cover` takes its coverage as a hypothesis. The [original proof modules](../../lean/projects/pascal-one-bit/) and [earlier lifting proofs](../../lean/projects/pascal-bounds/) have their own historical records.

## Computations

Two independent enumerations using the public RSA-280 integer ruled out the first 1,099,511,627,776 consecutive Fermat midpoints. The grouped sieve and reversed-CRT progression masks separately reached an empty set using moduli through 163. They produced the same 254-bit lower bound on the difference of the factors. [Grouped survivor counts](../../witness/pascal-prediction/trillion-groups.json) · [Progression counts and endpoint](../../witness/pascal-prediction/trillion-midpoints.json)

The RSA-280 Python replay at commit `bc7e78122b870a4d13b4ca6054a38ad5403dd425` matched every field of the public witness, including rank 155, the 159,908-hit shortfall on the 17-bit grid and 48 exact square tests. An independent bit-mask calculation returned zero for the intersection of the 19 wheels covering the first million. Exhaustive enumeration of the four-by-four binary grids generated all 16 public-offset histograms. [RSA-280 witness](../../witness/pascal-prediction/rsa280.json) · [19 moduli](../../witness/pascal-prediction/modular-sieve.json) · [16 histograms](../../witness/pascal-prediction/grid-census.json)

At immutable commit `985e0459746bc67608103e794656b0b219ecfa28`, all four witness comparisons passed in Python. The run returned 254 bound bits, 1,099,511,627,776 midpoints, zero survivors, the empty million-offset mask and low-bit histogram [55,280, 9,424, 768, 64]. [Python result](python-audit.json)

The [portable Python replay](../../code/pascal-prediction/replay_published.py) compares the sparse decoder, both midpoint witnesses (million-offset mask and trillion-offset progression counts) and all grid histograms at a chosen immutable commit. The alternative [NumPy grouped sieve](../../code/pascal-prediction/trillion_grouped.py) has a separate witness.

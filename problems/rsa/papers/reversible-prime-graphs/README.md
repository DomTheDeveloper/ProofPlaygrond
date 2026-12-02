# Reversible Prime-Pair Graphs

## All-Width Existence and the Cost of Recovery

By **Dom the Developer** · December 2, 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean proof](lean/PrimePermutation.lean) · [Formal verification](lean/verification.json) · [C++ checks](verification/) · [Sources and comparison](SOURCES.md)

For every operand width `n`, multiplication on distinct descending prime pairs
`p > q`, both below `2^n`, extends to a permutation of the original `2n`-bit word
space. Its inverse returns the packed pair `2^n*p + q`. The written proof closes
disjoint decreasing chains; the Lean proof gives a general finite permutation
extension using reversible swaps. The two completions need not agree on unused
inputs.

The separate graph with edges `pq -> p` and `pq -> q` has exactly two prime
leaves. These are different constructions: the permutation inverse returns one
word containing both factors, whereas the two-leaf relation stores two edges.

## What is proved

- The all-width permutation-existence and inverse-recovery theorem.
- A written construction on the original data-word space.
- A finite circuit realization, with at most `(4n-1)*K_n` full-pattern-controlled
  bit flips for the chain completion, where `K_n` is its number of prescribed
  prime-pair edges. This gate bound is a written proof, outside the Lean scope.
- The exact two-leaf property for the separate relation.

The elementary extension principle and general reversible synthesis results are
classical. This publication does not claim priority for them.

## Verification

The Lean 4.35.0, Std-only development checks the universal theorem and recovery of
both output fields. Its audit covers **24 theorem declarations**, with only
`propext`, `Classical.choice`, and `Quot.sound` among their axiom dependencies.
The formal enumeration is noncomputable and is not an executable fast solver.

The C++17 verifier checks **21,488 width-specific distinct prime-pair cases** and
**1,398,096 word states**, for operand widths 2 through 10. It checks all inverse
identities, pair recovery, even parity, and the two-leaf relation. At width 10
the inverse array alone uses **4,194,304 bytes**. Complete timing and memory
definitions accompany the recorded results. Numeric inputs can recur across
widths.

## Exact small-width follow-up

The [small-width study](../../main/small-width-circuits/) proves exact positive-NCT gate optima of
**1 at width 2** and **8 at width 3**, with **11 <= L_NCT(4) <= 40** at width 4.
It includes a solver-independent exhaustive checker, a bounded Lean correctness
proof, and a verified 17-gate inherited circuit plus a 23-gate correction.
The written all-width lower bound is `L_NCT(n) >= 2n` for `n >= 3`.
A polynomial all-width correction rule remains open.

## Comparison with factoring algorithms

The current construction has **no demonstrated asymptotic or measured advantage
over GNFS**. Explicit pair enumeration has

\[
K_n=\binom{\pi(2^n)}2\sim\frac{4^n}{2n^2(\ln2)^2}
\]

records. A fast lookup after building this table does not make the first answer
efficient. Full-array realization initializes `4^n` states. These are costs of
this representation, not lower bounds on every possible implicit graph.

The comparison distinguishes standard heuristic GNFS, theoretical MNFS, recent
GPU factorization reports, a November 2026 heuristic precomputation working
paper, newer deterministic manuscript claims, and quantum Shor complexity.
There is no GNFS benchmark or cryptographic-size recovery experiment in this
publication.

## Reproduce

```sh
cd verification
python3 run_checks.py
cd ../lean
python3 verify.py --lean /path/to/lean-4.35.0
cd ..
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Build outputs are ignored. The Lean verifier requires only the pinned compiler
and its standard library. The C++ runner requires Linux, Python 3, and `g++`.

## Open theorem

The outstanding result is a uniform, efficiently generated transition rule or
reversible circuit with a proved small total construction and recovery cost.
The entire graph need not have polynomially many vertices; its description,
steps, stopping condition, and followed route need explicit resource bounds.
The existence theorem does not prove that an efficient specialized realization
is impossible.

Prepared with AI assistance. Public byline: Dom the Developer.

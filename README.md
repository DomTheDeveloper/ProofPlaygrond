# Mathematics

Papers, Lean proofs, and computational certificates. The [playground](playground/) lists open questions and unfinished formalizations.

## Number theory

| Paper | Result | Files |
| --- | --- | --- |
| [Fixed Points of a Proper-Divisor Sum](problems/divisor-sums/) | The weighted proper-divisor sum fixes 21. Exact certificates exclude other fixed points with least prime at most 647 and leave five exponent cases open when the least prime is 653. | [PDF · 18 pages](problems/divisor-sums/paper.pdf) · [TeX](problems/divisor-sums/paper.tex) · [Lean](problems/divisor-sums/lean/) |
| [The Eventual Minimum for Perfect-Power Products](problems/power-products/) | Valuation vectors give the eventual minimum in OEIS A343881 for every fixed k > 1. At k = 12, the full prime row is determined, with minimum 144 at all primes from 7 onward. | [PDF · 20 pages](problems/power-products/paper.pdf) · [TeX](problems/power-products/paper.tex) · [Lean](problems/power-products/lean/) |
| [Equal GCDs among Seven Semiprimes](problems/seven-semiprimes/) | Every seven distinct semiprimes contain three with equal pairwise gcds. A graph on prime factors classifies every six-member obstruction as two disjoint triangles. | [PDF · 19 pages](problems/seven-semiprimes/paper.pdf) · [TeX](problems/seven-semiprimes/paper.tex) · [Lean](problems/seven-semiprimes/lean/) |

## Discrete geometry

| Paper | Result | Files |
| --- | --- | --- |
| [No Three in Line on a Checkerboard](problems/checkerboard/) | For either color of an n × n checkerboard, at most 2n − 4 centers can be chosen with no three collinear when n ≥ 6. The paper builds the weighted-line certificate and enumerates the six-board. | [PDF · 18 pages](problems/checkerboard/paper.pdf) · [TeX](problems/checkerboard/paper.tex) · [Lean](problems/checkerboard/lean/) |
| [Contacts on the Honeycomb Lattice](problems/honeycomb/) | A boundary estimate and a family of clipped lattice patches give the exact maximum of 3n − ⌈√(3n)⌉ bonds among 2n honeycomb vertices. | [PDF · 18 pages](problems/honeycomb/paper.pdf) · [TeX](problems/honeycomb/paper.tex) · [Lean](problems/honeycomb/lean/) |

## Combinatorics and graph theory

| Paper | Result | Files |
| --- | --- | --- |
| [A Shortest-Path Tree of the Rationals](problems/rational-tree/) | Adding one and taking a negative reciprocal generate rational levels with a four-state recurrence. Exact breadth-first search traces their first appearances through depth 17. | [PDF · 18 pages](problems/rational-tree/paper.pdf) · [TeX](problems/rational-tree/paper.tex) · [Lean](problems/rational-tree/lean/) |
| [Spanning-Tree Leaves and Local Independence](problems/tree-leaves/) | Independent sets in local neighborhoods give a lower bound for the maximum number of leaves in a spanning tree. Cycles and a complete bipartite example illustrate equality. | [PDF · 18 pages](problems/tree-leaves/paper.pdf) · [TeX](problems/tree-leaves/paper.tex) · [Lean](problems/tree-leaves/lean/) |
| [A Coloring for the Bound W(3,20) ≥ 389](problems/w3-20/) | An explicit coloring of 388 integers avoids red three-term and blue twenty-term progressions. The paper reproduces the Lean certificate and counts the red blockers in each twenty-term window. | [PDF · 18 pages](problems/w3-20/paper.pdf) · [TeX](problems/w3-20/paper.tex) · [Lean](problems/w3-20/lean/) |

## Combinatorial games

| Paper | Result | Files |
| --- | --- | --- |
| [Three Opening Bites in Chomp](problems/chomp/) | Three legal bites on a 10 × 42 rectangle lead to explicit residual boards. The paper solves smaller boards by exact recursion and identifies the three losing-position certificates still needed in Lean. | [PDF · 18 pages](problems/chomp/paper.pdf) · [TeX](problems/chomp/paper.tex) · [Lean](problems/chomp/lean/) |

## Computational complexity

| Paper | Result | Files |
| --- | --- | --- |
| [Binary Multiplication with Missing Digits Is NP-Complete](problems/missing-digits/) | A solution-preserving Exact Cover reduction proves NP-completeness for binary multiplication with erased digits, even with a fully printed odd multiplier. The paper also analyzes counting and uniqueness. | [PDF · 24 pages](problems/missing-digits/paper.pdf) · [TeX](problems/missing-digits/paper.tex) · [Lean](problems/missing-digits/lean/) |

## Reading and reproducing the papers

Each problem page links to worked examples by PDF page number. From its problem directory, `latexmk -pdf paper.tex` builds the paper and its vector figures. `python3 examples.py` runs the finite examples using the Python 3.10+ standard library. Lean verification instructions accompany each proof.

[Website](https://domthedeveloper.com/math/) · [Proof review and prior work](problems/REVIEW.md) · [domthedeveloper.com](https://domthedeveloper.com/)

# Sawtooth Search V · Reproduce the 100-function map

From this directory, run the following command. It enumerates the prime pairs, writes every measurement and figure, checks every fast inverse on every pair, builds the Lean certificates with warnings as errors, compares the axiom output to its receipt, and typesets the paper twice.

~~~sh
./reproduce.sh
~~~

Use Python 3.11 or newer with the versions in `requirements.txt` (`python3 -m pip install -r requirements.txt`), Lean/Lake 4.35.0, and pdfLaTeX with Latin Modern, AMS, geometry, booktabs, array, graphicx, microtype and hyperref. The RSA project's pinned Lean setup uses the standard library. For data and graphs only, run `python3 -m pq_function_map`. To write the same data to a different directory, append `--output /path/to/results`.

[Paper](../../papers/sawtooth-search-v/paper.pdf) · [LaTeX](../../papers/sawtooth-search-v/paper.tex) · [Data and figures](../../artifacts/pq-function-map/README.md) · [Methods and complexity](methods.md) · [Lean audit](../../lean/FunctionMapAudit.lean)

## Reproduction scope

The historical summary did not include its row definitions or tags. This edition uses the 100 named rows preserved in repository commit `68f658c`, in the order recorded there. The first commit on PR #239 also used a reconstruction. The five named percentages can be compared directly. Aggregate counts compare two catalogues, and a row-by-row identification of the historical 40 remains unavailable. The experimental expression grammar, residue rule and prediction models have separate outputs and do not change the denominator of 100. [Earlier catalogue](https://github.com/DomTheDeveloper/math/blob/68f658c133069bbba57026c9f7d48e67eb53a9b4/problems/rsa/code/pq-function-map/pq_function_map/catalogue.py)

| Population | Selection and analysis |
| --- | --- |
| Function map | All 20,095 pairs of primes with `5 ≤ q < p ≤ 2q` and `p < 2000`. Each pair has weight one. Family sizes in definition order are 27 arithmetic, 12 roots, 14 modular, 18 bitwise, 14 digits/concatenation and 15 number theory. |
| Named-factor distances | First 300 distinct-prime products, sorted by product, with no balance or lower-prime restriction. |
| Shortest-route families | All 1,346 distinct-prime products through 5,000, with ties retained. |
| Blind work and balance | All 26,807 balanced distinct-prime products through 4,000,000, including small primes 2 and 3. |
| Held-out sum prediction | Catalogue pairs with product below 1,000,000 for fitting and products in [1,000,000, 2,000,000) for testing. Balance implies the 2,000 prime cut is inactive on both bands. |

For a bucket of multiplicity `m_v` and sample size `M`, the singleton percentage is `100 × #{v : m_v = 1}/M`, the entropy percentage is `100 × (1 − Σ m_v log₂(m_v)/(M log₂ M))`, and the mean preimage size seen by a random pair is `Σ m_v²/M`. Losslessness uses the exact integer singleton count. Fractions are reduced, positive fixed-degree radicals have their exact radicands as keys, and the six-decimal ratio uses nearest integer to `10⁶ p/q` with ties to even. Bit complements use the width of `p`.

The `from_N_alone` and `inversion` columns record judgments about uniform classical algorithms. A positive public tag requires polynomial bit time in the input product including output. A fast inverse receives the displayed value alone and has polynomial cost in that value's encoded length. If the value includes the product, the inverse can use it. The historical `slow` tag records an exhaustive decoder, `unknown` records no assigned general decoder, and `no known fast inverse` records the assessment for that encoding. Explicit collisions rule out a unique inverse on any domain containing both inputs. Each formula has an ID joined to the [bit-cost table](../../artifacts/pq-function-map/complexity.csv).

## Directed graph

Edges in order are `+1, −1, double, floor-half, floor-square-root, square, gcd(x,N)`. Keep positive destinations at most `4N`. Breadth-first search gives unit-cost distances. Blind work counts distinct dequeued states including the initial product and the first proper divisor dequeued. Neighbour ordering matters for work inside the terminal layer. The fitted slope uses unweighted ordinary least squares with intercept on individual log-work/log-product points. The square-root reference intersects that fitted line at the geometric mean product. Each point on the balance curve gives mean first-divisor depth in a five-percentage-point bin of `1 − q/√N`.

For ties, the program accumulates shortest operation words along every edge entering the next layer. Distinct labels going to the same state count separately. Both factor endpoints contribute if they appear in the first factor layer. A named root requires a square-root edge landing on `isqrt(N)`, `isqrt(2N)` or `isqrt(isqrt(N))`. This distinguishes “some shortest word” from “every shortest word.” [Complete discrepancy ledger](../../artifacts/pq-function-map/comparison.csv)

## Contents

- [Executable 100-function definitions and decoders](pq_function_map/catalogue.py) · [costs](pq_function_map/complexity.py) · [A/B examples](pq_function_map/expressions.py) · [extensible expression grammar](pq_function_map/grammar.py)
- [Data generation](pq_function_map/data.py) · [finite metrics and equality partitions](pq_function_map/measure.py) · [directed graph](pq_function_map/routes.py) · [historical comparisons](pq_function_map/report.py)
- [Public residue identities](pq_function_map/residues.py) · [held-out models and partition groups](pq_function_map/hierarchy.py) · [figures](pq_function_map/figures.py)

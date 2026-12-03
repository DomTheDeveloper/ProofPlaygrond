# The prime-pair function map

This package reproduces the five-page [Prime-Pair Function Map](../../papers/pq-function-map/paper.pdf). It measures 100 named functions and the first 10,000 expressions of a deterministic generator. Both panels use all 20,095 distinct prime pairs with `5 ≤ q < p ≤ 2q` and `p < 2000`, weighted equally.

## Reproduce

Use Python 3.11 or newer with NumPy and Matplotlib (`python3 -m pip install -r requirements.txt`), Lake with the repository's Lean 4.35.0 toolchain, and pdfLaTeX with Latin Modern, AMS, booktabs, microtype, geometry, graphicx and hyperref. From this directory run

~~~sh
./reproduce.sh
~~~

The command enumerates the data, checks each named fast decoder on every pair, regenerates all tables and figures, builds the Lean module, compares the live axiom audit to the checked-in receipt, and typesets the paper twice. The shared Lean project uses its pinned standard library. A data-only run is `python3 -m pq_function_map`. A shorter generator prefix can be directed to a separate folder, for example `python3 -m pq_function_map --count 500 --output /tmp/pq-map-500`. All runs use the same 100 named functions and graph census.

[All results](../../artifacts/pq-function-map/README.md) · [Reported and measured values](../../artifacts/pq-function-map/comparison.csv) · [Lean proofs](../../lean/RSA/FunctionMap.lean) · [Axiom audit](../../lean/receipts/function-map.txt)

## Function definitions and statistics

The original six-family table was unavailable. The independently specified 100-row catalogue includes all individually named functions in the research brief. Its family sizes are 27 arithmetic, 12 roots, 14 modular, 18 bitwise, 14 digits/concatenation and 15 number theory. IDs follow definition order. The five quoted percentages reproduce. The new manifest has 39 lossless rows (reported 40) and a 23/10/6/0 split (reported 20/13/7/0). Compare these as catalogues with different provenance.

For output multiplicities `m_v` and `M` equally likely pairs, `unique_pct = 100 × #{v : m_v = 1}/M`, `info_retained_pct = 100 × (1 − Σ m_v log₂(m_v)/(M log₂ M))`, and `mean_preimage = Σ m_v²/M`. We use integer singleton counts to test injectivity. The CSV rounds the published statistics to nine decimal places.

- The public flag records a known uniform classical polynomial-bit-time evaluator on the semiprime promise. The other evaluators take the factor pair. The fast-inverse tag applies to recovery of the ordered pair from the displayed value alone. These are judgments about algorithms. A witnessed collision excludes exact single-valued recovery from that output on any domain containing the witness.
- The `no known fast inverse` tag records our assessment for a studied encoding. The `slow` row, `p^3 q`, admits exhaustive trial division followed by reading the prime exponents. The `unknown` tag records that we assign no general decoder. These labels make no hardness assertion. The six public lossless encodings are N, its square, its exact square and cube roots, its Gray code and its reversed decimal digits.
- Fractions are reduced exactly. For positive fixed-degree radicals, the radicand is an exact equality key, and the root degree is part of the row definition. For six decimal places the key is the nearest integer to `10^6 p/q` with ties to even. Decimal reversal uses no leading zero, and complemented bit operations use the binary width of the larger prime. The Cantor entry is `s(s+1)/2+q` for `s=p+q`. F022 uses an ordinary binary integer, whose output has `p+1` bits.
- Each fast inverse appears in the [catalogue CSV](../../artifacts/pq-function-map/catalogue.csv), the [executable manifest](pq_function_map/catalogue.py) and the paper. In the CSV, `s=p+q`, `h=p−q`, and `Q(s,N)` returns the ordered roots of `X²−sX+N`. Decimal concatenation of balanced primes has a unique cut by digit count. For general prime pairs it has at most one candidate per internal boundary.

## Equation generator

[generator.py](pq_function_map/generator.py) takes coprime coefficients `a,b ≥ 2` with `b ≤ 2a` in increasing order of `(a+b,a)`. Every round emits ten templates in a fixed order. The public residue uses modulus `2000+j` in round `j`. Neither coefficient choice nor ordering uses the observed frequencies. The four arithmetic templates, integer root, XOR, AND, decimal digit sum, predecessor gcd and public modular reduction appear separately in the [full table](../../artifacts/pq-function-map/generated.csv). Distinct formulas can share an entire partition of the inputs.

The 500-, 1,000- and 10,000-row prefixes have 51, 102 and 1,179 lossless expressions. Of the last total, 1,000 have the proved form `z=a p²+b q`. Its inverse is `p=isqrt(z//a)` and `q=(z−a p²)//b`. The package checks this inverse during generation. The remaining 179 are mixed linear expressions in the product and gap. Widening the larger-prime bound to 5,000 and then 10,000 leaves four and then zero of them lossless. The [wider checks](../../artifacts/pq-function-map/wider-checks.csv) give the first tested bound with a collision and two actual inputs per expression. General inversion of a public observation would itself perform factoring. The generator supplies no such algorithm.

## Recovery when the product is supplied

The catalogue tags describe an inverse given only the displayed value. The [companion proofs](../../papers/pq-function-map/relationships.md) treat the different computational question with both the product and the displayed value supplied. Every fixed integer polynomial outside the polynomials in the product alone suffices by one-variable elimination, with a bounded exceptional set. Within the generator this covers all 4,000 polynomial expressions. The other 1,000 proved observations are rounded weighted norms. Of these, 724 have a monotone branch with constantly many candidate integers for the larger prime. The remaining 276 use the two-interval bound. The proof invokes the known-high-bits theorem. The experiment tests interval coverage directly using the labelled prime pairs.

[observations.py](pq_function_map/observations.py) checks both integer-root centers and the conservative radius on every rounded row and pair. It also compares a public midpoint estimate of the norm for coefficients 3 and 2 with the quarter-power tolerance on four disjoint prime bands up to 10,000. The output records the [template classification](../../artifacts/pq-function-map/hint-classes.csv), [per-coefficient checks](../../artifacts/pq-function-map/rounded-hints.csv), and [baseline counts](../../artifacts/pq-function-map/hint-baseline.csv). The Lean audit includes denominator clearing for every sparse integer polynomial and the weighted-norm identities. The complexity results and real interval argument are proved in the paper and companion.

## Directed graph experiments

- All vertices are positive integers at most `4N`. In order, the unit-cost moves are increment, decrement, double, integer halve, integer square root, square and gcd with N. Out-of-range moves are dropped. Graphs include q = 2 and q = 3. The first 300 have no balance restriction and are sorted by increasing product.
- For individual distances, breadth-first search (BFS) labels vertices from N. To classify **all ties**, it propagates counts of shortest operation sequences along every edge into the next BFS layer, including distinct move labels that lead to the same vertex. It sums both possible endpoints in the first factor layer. A named root counts when a square-root edge produces one of `isqrt(N)`, `isqrt(2N)` or `isqrt(isqrt(N))`. A separate counter retains words with no square-root edge anywhere.
- Blind work counts distinct dequeued vertices, including N and the first proper divisor popped. The stop predicate receives only N. The fit uses all 26,807 balanced inputs with `N ≤ 4,000,000`. It is ordinary least squares with intercept on individual log-work/log-N points. The reference curve shares the fitted height at the geometric mean of N. Balance bins have width five percentage points in `1−q/sqrt(N)`. The route length is the first-divisor depth.
- The given q = 3 path is always valid and attains minimum length on 162 of 259 inputs. For q ≥ 5, 490 of 721 have an anchor in every shortest word. On 676, at least one shortest word hits an anchor. Three admit a root-free optimum. The 15–20% bin has the largest mean depth. The fitted work exponent is 0.4588 with log-space R² of 0.226.

The recurrence checks also enumerate every adjacent pair of composites through 5,000 and all odd input and solution residues at widths one through eight. The Lean module proves the bit-count formula at every positive width.

## Historical reproduction variants

The distinct [Sawtooth Search V source from PR #244](history/sawtooth-v-pr244/README.md) is preserved with immutable blob references. It includes additional measurements, plotting, route counters, and residue-audit checks that were skipped during the additive integration. This partial historical snapshot is documented separately from the active reproduction procedure above.

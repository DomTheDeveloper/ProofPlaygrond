# RSA, factorization and cryptography

## Cancellation before construction

**[Cancellation Before Construction](papers/adjacent-quotient-cancellation/)** · [PDF](papers/adjacent-quotient-cancellation/paper.pdf) · [LaTeX](papers/adjacent-quotient-cancellation/paper.tex) · [Lean](papers/adjacent-quotient-cancellation/lean/AdjacentCancellation.lean) · [Evidence](papers/adjacent-quotient-cancellation/experiment/cancellation-results.json)

Exact adjacent-floor cancellation removes the summatory base table. All 140 fixed counts pass independent verification; the largest 24-bit case takes 2.016831 ms versus 283.339535 ms for a fresh paired summatory baseline. The paper proves exact divisor-dependent work counts and a sharp square-root arithmetic bound for this evaluator on distinct semiprimes. This is classical divisor enumeration, with full costs and formalization limits stated.

## Exact collision counts and constructive aggregation

**[Beyond the Truth Table](papers/sparse-collision-graphs/)** · [PDF](papers/sparse-collision-graphs/paper.pdf) · [LaTeX](papers/sparse-collision-graphs/paper.tex) · [Sparse Lean](papers/sparse-collision-graphs/lean/SparsePrefix.lean) · [Quotient Lean](papers/sparse-collision-graphs/lean/QuotientBlocks.lean)

A sparse constructor avoids the quadratic truth table and reproduces all 768 prior dense graphs, with 54 further order instances. A separate classical summatory-totient recurrence computes the scalar with O(N^(2/3) log N) arithmetic operations, including base construction. Full timing and storage accounting is retained. The bound remains exponential in input bit length; no fast general factorization is claimed. [Scalar experiment](papers/sparse-collision-graphs/scalar/) · [Sparse experiment](papers/sparse-collision-graphs/experiment/)

**[Exact Binary Collision Graphs](papers/binary-collision-graphs/)** · [PDF](papers/binary-collision-graphs/paper.pdf) · [LaTeX](papers/binary-collision-graphs/paper.tex) · [Lean](papers/binary-collision-graphs/lean/BinarySplit.lean)

The dense baseline: parity splitting, semantic residual merging, a blocked-order width theorem, and 768 fixed small graphs with full construction costs.

## Main papers

[The six-paper collection](main/) brings together binary restoration, prime-product hulls, power-sum fibers, small-width reversible circuits, full-period barriers, and geometric aggregation. Each has a PDF, editable LaTeX, and an explicit account of its proof and evidence scope. [Download all six](main/rsa-main-papers.zip) · [Reading page](https://domthedeveloper.com/math/problems/rsa/main/)

## Exact routes and the next-bit equation

[Exact Routes for Reverse Prime Multiplication](papers/reverse-route-atlas/) · [PDF](papers/reverse-route-atlas/paper.pdf) · [LaTeX](papers/reverse-route-atlas/paper.tex) · [Lean project](lean/projects/reverse-route-atlas/) · [Reproduction code](code/reverse-route-atlas/) · [Data and receipts](artifacts/reverse-route-atlas/)

The low-bit atlas explicitly lists 1,632,333 shortest paths through operand width five and gives exact compact catalogs through width eight. A complete three-bit decoder uses only the current six-bit word, reaches all six factor encodings in at most four steps, and attains the minimum total of 17 route edges. Lean verifies the shortest-path count, decoder, unique-mask equation, separated-encoding cost, all-width next-bit recurrence, and modular-partner nonlinearity. The branch selector required for efficient general recovery remains open; the claim register distinguishes formal proofs from measured patterns.

## Reversible prime-pair graphs

[All-Width Existence and the Cost of Recovery](papers/reversible-prime-graphs/) proves a reversible realization for every distinct prime pair with p > q. [PDF](papers/reversible-prime-graphs/paper.pdf) · [LaTeX](papers/reversible-prime-graphs/paper.tex) · [Lean](papers/reversible-prime-graphs/lean/) · [C++ verification](papers/reversible-prime-graphs/verification/) · [Current comparison](papers/reversible-prime-graphs/SOURCES.md). Explicit construction is exponential; efficient uniform routing remains open.

## Geometric aggregation and curved centers

[Geometric Aggregation and the Cost of Curved Centers](main/geometric-aggregation/) · [PDF](main/geometric-aggregation/paper.pdf) · [LaTeX](main/geometric-aggregation/paper.tex) · [Code](code/geometric-aggregation/) · [Evidence](artifacts/geometric-aggregation/)

Complete rectangular and box-product constructions, exact affine center enclosures, and a quadratic-phase reduction to published multivariate evaluation. The bounded 1024 × 1024 algebra test measured **19.16×** over independent row-wise compressed products. The quadratic-phase bit bound is theoretical; a competitive global cover and proper-divisor localization remain open.

## Batched evaluation and ten 1024-bit trials

[Batched Public Evaluation and the Remaining Factoring Bottlenecks](papers/batched-evaluation/) · [PDF](papers/batched-evaluation/paper.pdf) · [LaTeX](papers/batched-evaluation/paper.tex) · [Code](code/batched-evaluation/) · [Evidence](artifacts/batched-evaluation/)

Complete scoped proofs, a construction-inclusive implicit-product benchmark, and ten generated 1024-bit products. The fixed-budget recovery trials found **0 of 10 factors**. The 24.47-fold algebra speedup was measured over a 40-bit modulus; global family compression remains open. The theory incorporates the 2026 large-order theorem for unit stride. [Experiment report](papers/batched-evaluation/validation_1024.pdf)

**[The Full-Period Barrier](main/full-period-barrier/)** · [PDF](main/full-period-barrier/paper.pdf) · [LaTeX](main/full-period-barrier/paper.tex) · [Lean](main/full-period-barrier/lean/FullPeriodBarrier.lean)

Complete normalization and true-period theorems for shifted quadratic collisions. An exact parity identity proves that aggregation retains the full odd-modulus period. The scope is explicit period-table compression; alternative summation laws remain open.

[The Geometry of Semiprime Factorization](papers/constant-floors/) · [PDF](papers/constant-floors/paper.pdf) · [LaTeX](papers/constant-floors/paper.tex) · [Exact verifier](papers/constant-floors/verify.py)

Sharp floor spectra for shared prime prefixes, midpoint bounds, and local sieve equivalence.

[Harvey–Hittmeir full-family coverage in Lean](lean/RSA/CoverageCore.lean) proves that each proper split with unequal factors has a row whose finite window contains the true weighted sum. The decoder recovers the split at that index. [A Window for Every Factor Pair](papers/coverage-core/) · [PDF](papers/coverage-core/paper.pdf) · [LaTeX](papers/coverage-core/paper.tex)

## Exact candidate location

- [From Cavity Geometry to Batched Collision Certificates](papers/cavity-collision/) · [Complete proofs](papers/cavity-collision/paper.md) · [C/GMP](papers/cavity-collision/geometric.c) · [Exact RSA-280 replay](papers/cavity-collision/reproduce_target.py). Verified local interval products and adaptive weighted collision certificates; no general factoring exponent improvement.


- [The Geometry of Empty Cavities](papers/cavity-lattice/) · [Complete paper](papers/cavity-lattice/paper.md) · [C/GMP](papers/cavity-lattice/count.c) · [Measured evidence](papers/cavity-lattice/results.json) — Exact modular lattice counts and ranked local recovery; no general factoring exponent improvement.

[Locating the Sawtooth](papers/candidate-location/) proves the sharp partial-stationarity lift, exact progression geometry, complete quadratic recovery, inverse budget windows, and a geometric weight selector. The C/GMP interval and Hilo routines distinguish complete exclusion from exhausted work. [PDF](papers/candidate-location/paper.pdf) · [LaTeX](papers/candidate-location/paper.tex) · [C/GMP commands](code/candidate-location/) · [Correctness evidence](artifacts/candidate-location/). Performance benchmarking is deferred; no new global factoring exponent or challenge factor is claimed.

## Challenge trials and bounded recovery

[From Residues to Recovery](artifacts/challenge-solver/) records actual attempts
on 29 stored challenge targets, a verified and resumable `solve(x)`, and measured
multiplier filtering. No challenge factor was found. The two completed sum
windows exclude 33,554,432 consecutive positions per target; that finite
coverage does not settle global factoring. [Code](code/atlas-maps/) ·
[Targets](challenges.txt) · [Results](artifacts/challenge-solver/summary.csv)

## Prime-power lifts and compressed constraints

[The Residue Engine](papers/residue-lifts/) gives complete lifting and compression proofs, exact interval counts and ranked selection, measured adaptive CRT extraction, and certified recovery from supplied rounded hints. [PDF](papers/residue-lifts/paper.pdf) · [LaTeX](papers/residue-lifts/paper.tex) · [Code and exact checks](code/residue-lifts/) · [Measured evidence](artifacts/residue-lifts/)

## Index maps and multiplicative characters

[One Product, Many Characters](papers/index-map/) proves how discrete-log coordinates generate finite multiplicative characters, gives the exact residue-pair ambiguity, and explains the CRT mechanism behind elliptic-curve factoring. The results synthesize classical theory and include fresh exact checks; they do not establish a general factoring lower bound. [PDF](papers/index-map/paper.pdf) · [LaTeX](papers/index-map/paper.tex) · [Markdown](papers/index-map/paper.md) · [Verifier](code/index-map/) · [Measured evidence](artifacts/index-map/)

[The Missing Sum: Algebra, Residues, and the Road to RSA Factoring](papers/missing-sum/) · [PDF](papers/missing-sum/paper.pdf) · [LaTeX](papers/missing-sum/paper.tex) · [Proof checks](code/missing-sum/) · [Bounded factor solver and completed extraction results](artifacts/missing-sum-extraction/)

## Sawtooth Binary Search comparator subseries

The outer search is logarithmic. The difficult step is the exact `hilo(N, R)` decision. [Subseries index](sawtooth-search/) · [All formulas](sawtooth-search/FORMULAS.md) · [Research catalogue](sawtooth-search/paper.pdf) · [Current Python](sawtooth-search/code/sawtooth_search.py) · [Historical comparator implementations](sawtooth-search/code/hilo_catalog.py) · [Finite verifier](sawtooth-search/code/verify.py)

[Sawtooth Search III](papers/sawtooth-search-iii/) · [PDF](papers/sawtooth-search-iii/paper.pdf) · [TeX](papers/sawtooth-search-iii/paper.tex) · [Python](code/sawtooth-search-iii/) · [Lean](lean/RSA/ClassNumberMoments.lean)

[Why nine eighths? The geometry of the Sawtooth window](papers/sawtooth-window-geometry/) · [Locating the Sawtooth survivor](papers/sawtooth-midpoint-decision/) · [Isolating the half-sum of a 1,000-bit semiprime](papers/sawtooth-isolation-tests/) · [Implicit midpoint counts in Sawtooth Search](papers/sawtooth-implicit-ranks/) · [Counting Sawtooth survivors without scanning the interval](papers/hurwitz-prefix-ranks/) · [Sawtooth Search IV](papers/sawtooth-search-iv/) · [Hurwitz Cutoff Proof](papers/hurwitz-cutoff/) · [Python checks](code/hurwitz-cutoff/) · [Lean](lean/RSA/CutoffEvaluator.lean)

[Certified sawtooth decisions for balanced semiprimes](papers/sawtooth-regulator/paper.pdf) · [TeX](papers/sawtooth-regulator/paper.tex) · [Markdown](papers/sawtooth-regulator/paper.md) · [Lean](lean/projects/sawtooth-regulator/) · [Evidence](artifacts/sawtooth-regulator/) · [Python](code/sawtooth-regulator/)

[Certified midpoint exclusions and signed measurements](papers/signed-midpoints/paper.pdf)

## Selected publications

- [Where the Sieve Stops: Exact residue barriers and the one-fifth factoring search](papers/sieve-barriers/) by @domthedeveloper · [PDF](papers/sieve-barriers/paper.pdf) · [LaTeX](papers/sieve-barriers/paper.tex) · [Sieve code](code/atlas-maps/hh_sieve.py) · [Batch code](code/atlas-maps/hh_collision.py) · [Verification and costs](artifacts/hh-sieve/verification.json) · [Batch checks](artifacts/hh-batch/collision-verification.json) — Complete proofs of residue-list costs over every modulus and redundant tests in stationary Harvey–Hittmeir rows, with a verified weighted sieve over finite windows. Includes exact mask orbits, an N-only HH cover generator, a certified union hierarchy, aligned batched collisions, and an order guard using block products. The $N^{1/5-o(1)}$ lower bound applies to complete explicit construction of the specified HH cell records and baby lists. No general factoring lower bound or factoring exponent improvement is claimed.

- [Residue crossings and the factor sum modulo eight](papers/residue-crossings/) · [PDF](papers/residue-crossings/paper.pdf) · [LaTeX](papers/residue-crossings/paper.tex) · [Solver and checks](code/atlas-maps/#residue-crossings)

- [What a product determines about its factor sum](papers/sum-residues/) · [PDF](papers/sum-residues/paper.pdf) · [75 residue rows](artifacts/sum-residues/residues.csv) · [Costs and measurements](artifacts/sum-residues/)
- [What Survives the Product?](main/power-sum-fibers/) · [PDF](main/power-sum-fibers/paper.pdf) · [LaTeX](main/power-sum-fibers/paper.tex) · [480 residue rows](artifacts/power-sum-fibers/quadratic-residues.csv) · [Costed holdouts](artifacts/power-sum-fibers/)
- [The fourth-root limit for Eisenstein arc certificates](papers/eisenstein-arcs/) · [PDF](papers/eisenstein-arcs/paper.pdf) · [TeX](papers/eisenstein-arcs/paper.tex) · [Atlas solver](code/atlas-maps/)
- [A Sixth-Root Bound for Finding a Small Prime Factor with Deterministic Factorial Blocks](small-factor-sixth-root/) · [PDF](small-factor-sixth-root/paper.pdf)
- [What Does It Cost to Break a Cryptosystem?](cryptographic-costs/) · [PDF](cryptographic-costs/paper.pdf)
- [Algorithmica-Resistant Password-Gated Records and Bounded-Copy Quantum Keys](one-time-pad-thesis/) · [PDF](one-time-pad-thesis/paper.pdf)
- [Equal Pairwise GCDs and LCMs in Families of Almost Primes](papers/gcd-sunflowers/paper.pdf) · [Markdown](papers/gcd-sunflowers/paper.md) · [Lean](lean/projects/gcd-sunflowers/) · [Witnesses and verification](artifacts/gcd-sunflowers/)
- [Original binary multiplication paper](binary-multiplication/)

## Seven-volume research series

Seven illustrated papers on integer multiplication, the information visible in a semiprime, and the complexity of predicting its factors. The November 28, 2026 edition includes editable TeX, figures and supporting evidence. [Seven-volume reading index](series.html) · [RSA collection and earlier notes](https://domthedeveloper.com/math/problems/rsa/).

| Volume | Paper | Sources |
| --- | --- | --- |
| I | [Binary multiplication with missing digits is NP-complete](missing-digits/paper.pdf) | [TeX](missing-digits/paper.tex) · [Evidence](missing-digits/data/) · [Lean](lean/RSA/Restoration.lean) |
| II | [What the middle bits of a semiprime reveal](middle-bits/paper.pdf) | [TeX](middle-bits/paper.tex) · [Evidence](middle-bits/data/) · [Lean](lean/RSA/MiddleBits.lean) |
| III | [A magnitude baseline for factor-prefix prediction](prefix-baselines/paper.pdf) | [TeX](prefix-baselines/paper.tex) · [Evidence](prefix-baselines/data/) · [Lean](lean/RSA/PrefixScores.lean) |
| IV | [The information in a semiprime sawtooth](sawtooth/paper.pdf) | [TeX](sawtooth/paper.tex) · [Evidence](sawtooth/data/) · [Lean](lean/RSA/Sawtooth.lean) |
| V | [Linear descriptions of prime multiplication](main/product-hulls/paper.pdf) | [TeX](main/product-hulls/paper.tex) · [Evidence](main/product-hulls/data/) · [Lean](lean/RSA/ProductHulls.lean) |
| VI | [Pascal counts and the cost of predicting them](pascal/paper.pdf) | [TeX](pascal/paper.tex) · [Evidence](pascal/data/) · [Lean](lean/RSA/Pascal.lean) |
| VII | [Multiplication carries and factor information](carries/paper.pdf) | [TeX](carries/paper.tex) · [Evidence](carries/data/) · [Lean](lean/RSA/Carries.lean) |

[The error curve of a semiprime factor estimate](papers/factor-error/paper.pdf) · [Markdown](papers/factor-error/paper.md) · [Lean proofs](lean/projects/factor-error/README.md) · [Experiment archive](artifacts/factor-error/README.md)

## What the results establish

The missing-digits paper gives an Exact Cover reduction for an explicit multiplication puzzle. The product-hull paper proves a lower bound for an exact linear representation of a family of binary strings. The middle-bits and sawtooth papers prove limits for particular observations of a prime product. The Pascal and carry papers identify extra information that suffices under stated hypotheses. The benchmark paper measures empirical gains over explicit baselines. These claims have different quantifiers. General polynomial-time classical factoring and a factorization of the public RSA-2048 challenge remain open in this collection.

[Project history by research question](RESEARCH-INDEX.md) · [Source evidence and prior work](SOURCES.md) · [Assumptions and open questions](lean/QUESTIONS.md) · [Formal source catalogue](lean/CATALOG.md)

## Which findings have a claim to novelty?

The clearest comparison with a published open question is Volume I. Tomomi Matsui identified the base-two case of arithmetical restoration as open in 2013. The paper gives a count-preserving reduction from Exact Cover to the binary puzzle. Its original Lean development proves the combinatorial printer, recovery and counting theorems. Connecting its explicitly encoded binary language to the external Turing-machine complexity library remains an open formalization task. The historical comparison establishes what Matsui left open. It cannot certify publication priority over all later work. [Original paper, p. 403](https://doi.org/10.2197/ipsjjip.21.402) · [Exact statements](lean/QUESTIONS.md)

Volume II gives a finite, numerical result about a specified product-bit observation and a specified prime sampling law. Volume IV gives an exact ceiling for a concrete observation made by the original sawtooth proposal. In Volume V the lower bound concerns the number of inequalities in exact linear extended formulations. These are precise candidate contributions because the family, observation and resource are specified. The baseline and carry measurements record reproducible findings on particular cohorts. They have a different bearing on novelty from a universal complexity theorem.

The [research index](RESEARCH-INDEX.md) connects named conversations to corrections and outcomes. The [source register](SOURCE-REGISTER.tsv) fingerprints 122 distinct records, including 82 original source files and 40 preserved text extractions. A set of conversations can revise one artifact, and a single conversation can produce many.

## Reproduce the edition

From this directory run the following commands with Python 3.10 or later, NumPy, Matplotlib, a C++17 compiler, TeX Live with the packages listed in the sources, and Lean via Elan.

~~~sh
python3 verify.py --full
python3 figures.py
python3 build_papers.py
cd lean
lake build
lake env lean Audit.lean
~~~

The figure script regenerates 14 plots. Six original figures are preserved in the edition. [Independent 68-bit baseline replay](prefix-baselines/data/replayed-68-bit.txt). The larger learning cohort uses its archived predictions and scores.

The self-contained Lean build checks 27 named theorems. A separate replay typechecked 40 original files across five historical projects. The [historical catalogue](lean/CATALOG.md) includes all 270 archived Lean sources from 48 collections.

The full verifier regenerates the complete 8,191-row sawtooth census and verifies the primality chains of the constructed full-width collision pairs. The [numerical receipt](verification.json) records the actual counts. The [formalization guide](lean/README.md) gives the pinned environments for the older versions. The [notebook](middle-bits/data/product-windows.ipynb) retains the controlled prime generators and benchmark definitions. Its full rerun also needs pandas, SymPy, threadpoolctl, and GMP or gmpy2 for fast prime generation.

Pages, experiments, analytic proofs, and original Lean console records are documented separately so a numerical confirmation is never counted as a proof of a universal statement.

[Historical studies on sawtooth paths, factor bands and carries](artifacts/sawtooth/README.md)

[Factoring and restoration research archive](artifacts/README.md) · [Lean statements](lean/FACTORING-STUDY.md) · [Python](code/README.md) · [Worked witnesses](witness/README.md)

## Experiments

[RSA experiment records and data](experiments/)

[Reciprocal exponents in semiprime factoring](papers/factoring-exponents/paper.pdf) · [Formal results](lean/projects/factoring-exponents/README.md) · [Data](artifacts/factoring-exponents/README.md)

[Prime-product rows, square forms and exact midpoint counts](papers/tooth-midpoint/paper.pdf) · [Formula sources](papers/README.md) · [Formal statements](lean/TOOTH-FORMULAS.md) · [Evidence and replay](artifacts/tooth-midpoint/)

[Pascal prediction on RSA-280](artifacts/pascal-prediction/README.md) · [One-bit claims, proofs and open statements](artifacts/pascal-prediction/claims.md)




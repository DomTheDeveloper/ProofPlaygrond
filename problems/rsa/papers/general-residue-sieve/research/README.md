# The general residue sieve theorem

Dom the Developer · December 2026

Suppose N=pq for distinct odd primes, labeled p<q in this package. The two coordinate pairs in the first quadrant are G=((p+q)/2,(q−p)/2) and O=((q−p)/2,(p+q)/2). Reflections supply the other quadrants. Bit sizes refer to N.

## Main results

1. For every N≥2 and finite residue stream, one gcd and one accumulator decide whether some term has a proper gcd. For squarefree N, Boolean combinations of divisibility tests distinguish prime factors exactly by their complete test signatures. Gcd refinement computes the product of the primes in every occupied signature class.
2. For an orbit with local periods r,s and public width w≥1, 2w exponent marks distinguish the periods exactly when r≠s and min(r,s)≤w². A monic polynomial product/remainder tree locates a separating pair. For additive integer marks the periods are the prime factors themselves, giving a complete deterministic search at the classical Pollard–Strassen fourth-root scale.
3. The complete unprojected multiplicative search with one uniform unit succeeds with probability ≥3/4. Excepting N=15 improves this to 5/6. On balanced p<q≤2p, N>15, the bound is ≥31/36. Equality occurs at 15, 21 and 91 in the respective classes. On q<2p−1 the sharp bound is 11/12, reached at 35. These probabilities concern a proper gcd. A pair of nonzero residues multiplying to zero has its own criterion.
4. On balanced products, constant success from unprojected random-unit windows requires total width at least N^(1/4−o(1)). This matches the full-window exponent for this model. window_optimality.md contains the exact bounded-window probability and a conditional union-bound proof.
5. The public exponent N−1 projects local unit groups to coprime orders u=(p−1)/g and v=(q−1)/g with g=gcd(p−1,q−1). Any nonidentity projected unit has unequal local periods. A dyadic search needs at most the first permitted width at least ceil(sqrt(u)), and at most two random base draws on average. This gives polynomial expected bit complexity on any family with u polynomially bounded in the bit length. The generic worst-case bound of this construction remains exponential in bit length.

## Run the product-only solvers

Python 3.12 and python-flint 0.9.0 were used for the fast polynomial routines. Run from this research directory.

```sh
python -m pip install python-flint==0.9.0
python projected_sieve.py 91 --max-width 0 --seed 3
python block_sieve.py 3168138414521164122221
python orbit_sieve.py 91 --width 0 --trials 3 --seed 3
python collision_sieve.py 77 --values 0 14 2
python -c 'from batch_sieve import split_stream; print(split_stream(77,[14,2]))'
```

The projected solver returns verified factors and coordinates using N alone. A positive width cap reports a bounded miss when appropriate; zero requests the complete search. The integer block solver defaults to complete. The plain power solver tries a finite number of bases and may report exhaustion. A seed makes a run reproducible. The mathematical probability bounds use uniform draws.

## Verification and costs

```sh
python verify_general.py
python divisor_verify.py
python orbit_analysis.py
python rough_projection.py --verify
```

- [paper.pdf](../paper.pdf) and [paper.tex](../paper.tex) are the technical report. separator_proof.md, signature_atoms.md, collision_theorem.md, algebraic_limits.md, coverage.md, rough_projection.md and window_optimality.md give detailed component arguments. scope_and_discovery.md distinguishes finite certificates from automatic classification of arbitrary generator programs.
- orbit_benchmarks.json contains 30 generated products from 24 to 64 bits. All 30 were recovered by the unprojected full-window search. projected_results.json contains another run on those 30 products, five certified shared-predecessor products of 511–8,190 bits, and ten bounded ordinary controls from 512 to 16,384 bits. All 35 ordinary-complete or constructed cases yielded factors. The ten ordinary controls missed at width 16 and again at width 128 in matched_projection.json. On the 16,384-bit control the exact probability of success in the width-128 projected search, including chance base gcds and conditioning on acceptance, is in [2^-8177, 2^-8176). orbit_law_results.json records exact probabilities for width 1,024 on the same labeled controls.
- On the 8,190-bit constructed input u=7,475. Its sufficient width is 87 and the projected search crossed at width 64 in 1.270 seconds. On the separately constructed 8,873-bit input from rough_projection.json the common predecessor divisor included a 2,203-bit odd prime. The search split in 2.047 seconds and constructing its primes took 32.671 seconds. Product-only search and fixture certification are separate.
- block_72.json records 12.244 seconds on a generated 72-bit input with the deterministic complete sieve. It includes polynomial building, giant evaluations and gcd counts. This is independent of the preceding SIQS benchmark. Installing dependencies, compiling proofs and generating labeled inputs are outside the online times. Peak resident memory and a total dependency build time were not recorded.
- coverage.md gives a distinct compressed search over the divisor exponents of a publicly factored L. order_exception.md gives a small-ratio prefilter and its effect on power-sieve success probabilities. Input generation and ordinary controls are identified in the notes for each family.
- The probability tables and prime-pair theorems assume distinct primes. Empirical timing is machine dependent. All tested numbers are generated mathematical examples or identified published-number fixtures. No general polynomial-time factoring claim follows.

Most Lean modules use core Lean 4.33.1. The module names, numerical checks, dependencies, and proof scopes are recorded in their accompanying logs and in [the Lean proof guide](../lean/FORMAL.md). The asymptotic work bound and runtime measurements have separate written proofs and executable checks.

## Signed and higher-dimensional projections

The addendum gives a public four-sign construction in a quadratic algebra and a uniform finite-field construction for any public degree. signed_projection_theorem.md proves the expected bound using the best of the four neighbor gcds. signed_density.md bounds how often that parameter is small. higher_dimensions.md proves the general degree bound and explains what happens in towers. extension_sieve.py implements it; for example, run `python extension_sieve.py 2911 --degree 2 --max-width 8 --seed 18`. extension_checks.json records all 24 small generated checks at degrees 1 through 4.

The fixed D=−1 comparison in signed_fixtures.json recovered six certified balanced products, from 256 to 8,192 bits, at the same cap 256 where the unsigned projection missed all six. On the 8,192-bit case the two signed image orders are 27,993 and 32,765 and the actual crossing occurred at width 128 in 2.984 seconds. This is a constructed family with common successor factors. The 8,873-bit common-predecessor example and the ten unstructured controls above are separate cohorts.

The [matched ordinary-control replay](signed_matched_controls.py) uses the same fixed signed projection, seed rule and width cap of 256 on nine frozen controls at 512 through 8,192 bits. It recovered zero factors. The paired result on constructed products at those same sizes was five recoveries in five runs. [Ordinary results](signed_matched_controls.json).

# Hurwitz cutoff checks

Run the following commands from the repository root with Python 3.10 or newer. Both scripts use the standard library.

```sh
python3 problems/rsa/code/hurwitz-cutoff/verify_cutoff.py
python3 problems/rsa/code/hurwitz-cutoff/evaluator_checks.py
```

The first command checks the [companion cutoff proof](../../papers/hurwitz-cutoff/). The second prints the complete [committed JSON results](../../artifacts/hurwitz-cutoff/checks.json) for [Sawtooth Search IV](../../papers/sawtooth-search-iv/). It independently computes fundamental discriminants and conductors, certifies all five printed table entries, checks the midpoint error on the balanced test set, and counts surviving half-sums in the worked example and on all 7,883 balanced pairs with smaller prime at least 101 and product at most one million. It also counts the negative Jacobi symbols on a complete character period for 527.

The Lean project uses version 4.35.0. From `problems/rsa/lean`, run `lake build RSA.CutoffArithmetic RSA.CutoffEvaluator` followed by `lake env lean -DwarningAsError=true HurwitzCutoffAudit.lean`. Lean checks divisor-side and rounding statements. The papers contain the analytic proofs and cite the conditional least-prime theorem.

Each TeX source compiles with two passes of `pdflatex paper.tex` from its own directory.

## Exact prefix counts

From the repository root, run the command below with Python 3.10 or newer to reproduce the [census and edge checks](../../artifacts/hurwitz-prefix-ranks/checks.json).

```sh
python3 problems/rsa/code/hurwitz-cutoff/check_prefix_rank.py
```

In [prefix_rank.py](prefix_rank.py), `PrefixRank(n, primes).count(low, high)` returns an inclusive interval count for the full supplied prime list. `StreamedRank` gives the same answer with four smaller base lists. `compress_on_window` uses whole-window count queries to remove redundant primes. The optional existence guarantee is justified for the balanced semiprime window in the [proof](../../papers/hurwitz-prefix-ranks/paper.pdf). Compressed counts apply to subintervals of the window used to construct them.

## Implicit midpoint counts

[The paper](../../papers/sawtooth-implicit-ranks/paper.pdf) proves the modulus bound, a reflection identity for parity, and the orders of uniform constant-coefficient recurrences. In [implicit_rank.py](implicit_rank.py), `LocalMaskRank(n, primes, width_hint=H).count(low, high)` counts the full finite filter. It stores a bounded wheel and periodic masks for individual primes. `ReflectionParity(n, primes).parity(low, high)` assumes supplied odd primes coprime to the input and tests only the shortest of two period remainders and a reflection correction. Both accept inclusive signed endpoints. `parity_factors` constructs the factored binary polynomial in equation (2). `recurrence_orders` uses local polynomial gcds to evaluate equation (3).

Run the following from the repository root. The first command reproduces deterministic [census and algebra checks](../../artifacts/sawtooth-implicit-ranks/checks.json). The others reproduce exact counts and fresh machine-dependent timings for the [fixed cutoff](../../artifacts/sawtooth-implicit-ranks/scaling.json), the [cutoff sweep](../../artifacts/sawtooth-implicit-ranks/cutoffs.json), and the [matched control](../../artifacts/sawtooth-implicit-ranks/control.json).

```sh
python3 problems/rsa/code/hurwitz-cutoff/check_implicit_rank.py
python3 problems/rsa/code/hurwitz-cutoff/check_implicit_rank.py --scaling
python3 problems/rsa/code/hurwitz-cutoff/check_implicit_rank.py --cutoffs
python3 problems/rsa/code/hurwitz-cutoff/check_implicit_rank.py --control
```

### Larger balanced windows

[The larger-input benchmark](check_larger_midpoints.py) applies the same counter, default wheel, and full balanced interval to one predetermined synthetic product apiece at 90, 92, 96, and 100 bits. It first uses all odd primes through 199. If more than one candidate survives, it repeats both counts with all odd primes through 251. The prime factors specify the test fixtures and verify the true side. The measured counter receives only the product and cutoff. Timings include one index build and both exact counts, with fixture generation and verification outside the timer.

```sh
python3 problems/rsa/code/hurwitz-cutoff/check_larger_midpoints.py
python3 problems/rsa/code/hurwitz-cutoff/check_larger_midpoints.py --bits 100
```

An empty half certifies the direction since the true half-sum always passes every test. A total count of one additionally certifies uniqueness on the full window. The [run record](../../artifacts/sawtooth-implicit-ranks/larger-bits.json) includes every attempted cutoff, both half counts, both interval boundaries, and the separate build and query times.

### Full-window counts through 108 bits and fixed-cutoff obstructions

The timed extension repeats the earlier 100-bit fixture at cutoff 251 and continues the same alternating fixture rule at 104 and 108 bits. Eight Linux processes share the unchanged index and count every one of the 32 subintervals. The [JSON lines file](../../artifacts/sawtooth-implicit-ranks/window-reach.jsonl) contains the count per piece in increasing endpoint order, the totals for each half and the wall times. Only the arithmetic results are machine-independent.

```sh
python3 problems/rsa/code/hurwitz-cutoff/check_window_reach.py --workers 8
python3 problems/rsa/code/hurwitz-cutoff/fixed_cutoff_reach.py
python3 problems/rsa/code/hurwitz-cutoff/check_cutoff_obstructions.py
```

The second command reconstructs the [finite Fourier bounds](../../artifacts/sawtooth-implicit-ranks/fixed-cutoff-reach.json) in Appendix A using integer convolution and rational arithmetic. The third verifies the [two opposite-side examples](../../artifacts/sawtooth-implicit-ranks/obstructions-251.json), their fixture primes and their common square-root certificate for all moduli through 251. It also counts both halves on the 66-bit example at cutoffs 251 and 257. [Lean checks the finite witnesses](../../lean/RSA/FixedCutoffReach.lean). From the Lean directory, run `lake build RSA.FixedCutoffReach` or build the whole project and run `lake env lean -DwarningAsError=true HurwitzCutoffAudit.lean`.

### Isolation tests at 1,000 bits

The [isolation supplement](../../papers/sawtooth-isolation-tests/) proves probability bounds for 832 draws on one fixed balanced product and 1,500 shared draws across all balanced 1,000-bit products. It also gives a deterministic prime list under Dirichlet GRH. The fixture has two publicly known 500-bit Proth primes. Its known half-sum selects the difficult control panel and verifies the results.

```sh
python3 problems/rsa/code/hurwitz-cutoff/check_isolation_1000.py
```

This replays the [1,500 denominators](../../artifacts/sawtooth-isolation-tests/jacobi-1500.hex) in draw order and prints the [committed JSON](../../artifacts/sawtooth-isolation-tests/checks.json). Each line of the denominator file is one unsigned hexadecimal integer. The first 832 lines are the original fixed-input sample. The verifier checks the fixture primes, endpoints, true survivor, disjoint panels, all first-rejection counts and the finite numerical bounds in both proofs. It regenerates the 43,389 odd primes in increasing order. The true symbol is checked at every denominator. Each false candidate needs only its first rejection.

For a fresh independent list, pass `--draw-new /tmp/independent-1500.hex` and replay it with `--replay /tmp/independent-1500.hex`. Drawing uses operating-system randomness and requires a new file path. Panel counts and hashes can vary across draws. From the Lean directory, `lake build` and `lake env lean -DwarningAsError=true HurwitzCutoffAudit.lean` check the [integer certificates](../../lean/RSA/Isolation1000.lean).

## Weighted midpoint estimates

The [midpoint paper](../../papers/sawtooth-midpoint-decision/) bounds the total false weight in a prefix. Reproduce its [window sizes, toy-prefix tests and finite model checks](../../artifacts/sawtooth-midpoint-decision/checks.json) from the repository root.

```sh
python3 problems/rsa/code/hurwitz-cutoff/check_midpoint_information.py
```

The replay uses every candidate of two products with known factors and the archived 1,500 denominators. It reads the RSA-280 modulus to calculate the balanced window and reads the 108-bit benchmark to calculate the full-sweep projection. The [Lean companion](../../lean/RSA/MidpointInformation.lean) verifies the Boolean trade-volume bound and the two integer inequalities used for the failure probabilities.

## The geometry of the window

The [window geometry paper](../../papers/sawtooth-window-geometry/) classifies the best single linear coordinate under each of three residue conditions. From the repository root, reproduce its [exact endpoint counts, residue classes and rational bounds](../../artifacts/sawtooth-window-geometry/checks.json).

```sh
python3 problems/rsa/code/hurwitz-cutoff/check_window_geometry.py
```

The verifier uses 10,838 small prime pairs, the published 1,000-bit Proth fixture and eight constructed 2,048-bit products with known factors. The [Lean file](../../lean/RSA/WindowGeometry.lean) checks the algebraic identities, the integer envelope and the modulo-8 identities used in the proof.

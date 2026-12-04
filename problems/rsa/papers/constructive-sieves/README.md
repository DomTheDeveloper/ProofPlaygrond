# Constructive sieves for first-checkpoint factor recovery

Dom the Developer · 3 December 2026

[Paper (PDF)](paper.pdf) · [Standalone TeX](paper.tex) · [Lean theorem audit](../../lean/projects/antiprime-probability/ConstructiveSieveAudit.lean)

## Every semiprime

Run the product-only solver with Python 3.10 or later. It handles equal primes, even inputs, and unequal prime factors of any ratio.

```sh
python3 all_semiprimes.py 33431
```

It checks for a square and tries divisors through the ceiling cube root. It then constructs weights by subdividing intervals between adjacent rational slopes. Each weight takes one gcd and at most one exact square candidate. In this example the fifth weight is 30, the residual is 17², and the result is 331 × 101.

Building and scanning the intervals takes O(N^(1/3) log(2N)) arithmetic operations on integers of O(log N) bits. There is no precomputed index. Trial division, weight generation and testing are included in the first-answer bound. Verifying returned factors takes an integer multiplication. The implementation streams weights one interval at a time on a depth-first stack. The same bound applies to a later input. This cost is exponential in binary input length.

## Other constructions

| Program | Inputs and guarantee |
| --- | --- |
| [sparse_menu.py](sparse_menu.py) | For q ≤ p ≤ 2q the default cap computed from N guarantees recovery using at most one square test per multiplier. The menu at cap K contains O(K^(2/3)) directed slopes. An optional smaller cap can miss. |
| [rays.py](rays.py) | Given a public rational slope or interval and a product cap, quotient jumps locate the boundary rays. Runtime for listing an interval includes the number of emitted rays. |
| [fraction_selector.py](fraction_selector.py) | Computes a bounded-denominator rational from N and tests a single multiplier. It recovers all members of the counted family in the paper and can miss on other inputs. |

## Reproduce the calculations

```sh
python3 universal_controls.py
python3 sparse_controls.py
python3 ray_controls.py
python3 fraction_controls.py
python3 fraction_large.py
```

The universal replay enumerates all semiprimes through one million, including prime squares. Every solver call receives only the product. The sparse replay checks every balanced 16- and 20-bit pair and includes an example where pruning changes the earliest split. The rational-query replay compares against brute-force neighbors on small caps. The fraction replay counts guaranteed products and checks nearest-fraction ties against an independent enumeration. The large replay certifies a 4,096-bit and an 8,192-bit hit and a same-weight miss at each width.

From the repository root run

```sh
cd problems/rsa/lean/projects/antiprime-probability
lake exe cache get
bash verify.sh constructive
```

The operation counts, fixed-menu size lower bounds and prime-population estimates are proved in the paper. The Lean audit lists the arithmetic statements verified by the kernel.

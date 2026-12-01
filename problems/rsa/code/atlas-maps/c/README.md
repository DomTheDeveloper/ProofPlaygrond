# C factoring engine

A C/GMP port of the core of `factor_portfolio.py` — the speed-critical factoring
stages — so ECM and the other engines run far faster than in CPython. Same
verified-or-abstain discipline: a split is returned only after `p*q == N` is
checked by exact integer arithmetic, and a spent budget abstains (`complete =
false`), never guesses. It does not factor a balanced RSA modulus; ECM's time is
governed by the smaller factor, not by `log N`.

## What is ported

| Stage | Function | Notes |
| --- | --- | --- |
| Primality | `fe_is_prime` | GMP Baillie–PSW + Miller–Rabin (`mpz_probab_prime_p`, 25 reps) |
| Trial division | (in `fe_factor`) | primes up to `trial_bound` |
| Fermat | `fe_fermat` | near-balanced split |
| Pollard rho | `fe_pollard_rho` | Brent's variant, batched gcd |
| Pollard p−1 | `fe_pollard_pm1` | two stages |
| Williams p+1 | `fe_williams_pp1` | Lucas chains, two stages, seeds {5,8,23} |
| Lenstra ECM | `fe_ecm` | Montgomery curves, Suyama parametrization, two stages |
| Dispatcher | `fe_factor` | trial → Fermat → rho → p−1 → p+1 → ECM, recursing on cofactors |
| Weak indicator | `fe_weakness_scan` | the fast red-flag screen |

The quadratic-sieve backend is **not** ported (it needs GF(2) linear algebra); for
a balanced product beyond ECM's reach, use the Python `quadratic_sieve_stage`. The
atlas residue/observation code stays in Python — it is diagnostic, not speed-critical.

## Build and run

Requires a C compiler and **GMP** (`libgmp-dev`, which provides `gmp.h` and `-lgmp`;
the repository's reproduction notes already list GMP). On Debian/Ubuntu:
`sudo apt-get install -y libgmp-dev`.

```sh
make                      # builds ./factor
./factor 1000036000099    # -> 1000003 * 1000033  (method=fermat)
./factor <N> --strong --seconds 60
./factor <N> --weak       # red-flag screen a secure RSA modulus does not trip
make check                # cross-validate vs codes/test_codes.json + C-vs-Python speedup
```

Options: `--weak`, `--strong`, `--seconds S` (wall-clock budget), `--seed K`,
`--trial-bound B`, `--ecm-b1 B`, `--ecm-b2 B`, `--ecm-curves C`. `N` is decimal or
`0x`-hex. Exit status is 0 when fully factored, 1 on abstention, 2 on a usage error.

## Correctness and speed

`crosscheck.py` (via `make check`) runs the binary on every known-factor entry of
`codes/test_codes.json` and requires each to return the exact prime pair (verified
by product) or abstain — never a wrong split — then times C against the Python
default on balanced semiprimes per size.

Measured on this host (CPython 3.13, GMP 6.3, shared Xeon; `make check`):

- **Correctness:** 35/37 `test_codes.json` entries returned the exact known prime
  pair; 2 honest abstentions; **0 wrong splits**. The balanced ladder solved through
  128 bits (trial → rho through 80b, p−1 at 96b, ECM at 112–128b), and every special
  structure (small/close/smooth/medium) via its intended engine.
- **ECM throughput (fair, same-algorithm):** running a fixed 60 curves on a hard
  220-bit composite,

  | ECM stage | C curves/s | Python curves/s | C speedup |
  | --- | ---: | ---: | ---: |
  | stage one (B1=11000) | 57.7 | 16.1 | 3.6x |
  | stage one+two (B1=11000, B2=1.1M) | 22.4 | 5.6 | 4.0x |

  More curves in the same budget means a larger ECM-reachable factor: the C engine
  factors a 128-bit balanced product (two 64-bit primes) via ECM in ~3 s.

- **Parallel ECM (OpenMP over the curve loop).** `fe_ecm`'s independent curves now
  run across cores; build with `-fopenmp` (default in the Makefile; `make OPENMP=`
  for serial). Measured with `make bench-ecm` on this 4-core host (B1=50000,
  B2=5M, 64 curves, hard 160-bit composite): **6.8 → 13.5 → 25.0 curves/s** at
  **1 / 2 / 4 threads (3.67× on 4 cores)** — near-linear. Stacked on the 3.6×
  C-over-Python, that is ~13× the pure-Python ECM pretest rate. Still-open ECM
  speedups (not yet built): PRAC addition chains and an FFT / Brent–Suyama stage 2.

**Honest caveat — C is not a blanket speedup.** For *balanced* semiprimes in the
~40–96-bit range the Python default is often faster, because it leads with the
atlas progression / missing-sum **sieve**, which is a better algorithm for that
regime and is deliberately *not* ported here. The C win is the ECM/rho arithmetic
throughput (and a standalone fast tool); it extends the ECM frontier and speeds any
unbalanced-factor or 100+-bit balanced case, but the balanced mid-range still belongs
to the Python sieve. Porting that sieve to C is the natural next step. None of this
changes the infeasibility of an RSA-challenge-size balanced modulus.

## Parity with the Python

`fe_default_options` / `fe_strong_options` mirror `factor_portfolio.DEFAULT_OPTIONS`
/ `STRONG_OPTIONS`. Method names (`fermat`, `pollard_rho`, `pollard_pminus1`,
`williams_pplus1`, `lenstra_ecm`, `trial_division`, `perfect_power`) match the
Python so results are directly comparable. The RNG is seeded reproducibly from `N`
(or `--seed`); exact curve/iteration sequences differ from Python (different RNG), so
the *set* of solved inputs matches up to the usual ECM randomness, not call-for-call.
# Native-code factoring kernels (C)

A C port of the atlas factoring engine for word-size inputs (`N < 2^63`), where
leaving Python is worth the most. The hot `O(N^1/4)` loops — Pollard rho (Brent)
and SQUFOF — are in native 64-bit arithmetic with **Montgomery multiplication**;
the full word-size dispatcher mirrors the Python ladder: trial division,
deterministic 64-bit Miller–Rabin, Fermat (with a mod-64 square screen), Pollard
`p-1` (Montgomery), SQUFOF, Williams `p+1` (Lucas `V`-sequence), Hart's one-line,
and Lehman, then a recursive split of each cofactor. Out-of-range `N ≥ 2^63` are
reported, not silently truncated.

```
make                       # build (cc -O2 ... -lm)
./atlasfactor 10142789312725007          # 100711409 * 100711423
./atlasfactor --challenges ../challenges.txt   # factors the word-size subset
./atlasfactor --bench --samples 200      # rho vs SQUFOF kernel timings
```

## Why C, and is anything faster?

Measured here (identical balanced semiprimes, full factorization):

| factor bits | Python `factor()` | C `atlasfactor` | speedup |
| ----------: | ----------------: | --------------: | ------: |
|          32 |          1.5 ms   |        0.17 ms  |   ~9×  |
|          48 |          3.2 ms   |        0.28 ms  |  ~11×  |
|          62 |         16.8 ms   |        0.65 ms  |  ~26×  |

Pure kernel times (`--bench`) are 4–770 µs. The headline finding:

* **C vs Go:** both are within ~1.5–3× of each other; essentially all of the win
  over Python is *leaving the interpreter*, not the specific compiled language.
* **Faster than naive C?** Yes, but via technique, not language: **Montgomery
  reduction** replaces the division in `a·b mod n` with a multiply and a shift,
  which is why the rho inner loop here beats a `%`-based C loop. The next lever is
  **better algorithms** (ECM, SIQS), not instruction tuning.
* **Raw assembly?** Not necessary. For the bignum range this tool deliberately
  excludes, **GMP already ships hand-tuned per-CPU assembly** (its `mpn` layer),
  so "C + GMP" *is* the assembly route — hand-writing it buys a small constant
  factor at a large maintenance cost. For the word-size range here, Montgomery-in-C
  is at the practical ceiling.

## Scope and correctness

`N < 2^63` only. Larger atlas challenges (balanced 128–256 bit, which the Python
Fermat sieve splits in one step) need a bignum build and are reported as
*skipped*. Every factor is verified by exact division; `full_factor` cross-checks
3/3 hundred random word-size semiprimes against the Python `strategies.factor`
reference (see the project's check script). SQUFOF uses the same multiplier race
and even-index square-form rule as the Python/reference implementation, with
`__int128` for the `k·N` discriminant.

`benchmark.txt` is a recorded run with host and toolchain noted.

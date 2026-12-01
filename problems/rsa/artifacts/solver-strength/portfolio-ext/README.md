# Portfolio extension: ECM, p+1, p-1 stage two, and a quadratic-sieve backend

Measured effect of the complementary factoring stages added to `factor_portfolio.py`
on top of the missing-sum/progression default. Five studies, produced by
[`../../../code/atlas-maps/bench_portfolio_ext.py`](../../../code/atlas-maps/bench_portfolio_ext.py):

```sh
cd ../../../code/atlas-maps
python bench_portfolio_ext.py all --count 16 --sizes 32 48 64 80 96
```

Cohorts are reproducible from the seed. Every reported split is verified by exact
division; sympy results are checked the same way. Measurements used CPython 3.13 on
a shared Intel Xeon host; wall-clock numbers are environment-dependent and include
lazy index construction and unsuccessful bounded calls. `results.json`, `ablation.csv`
and the console log carry the raw figures.

## 1. Ablation — what the new stages add (balanced cohorts, 16 per size)

"Pre-extension" disables the new stages (`ecm_curves=0, pplus1_bound=0, pminus1_b2=0`),
i.e. the missing-sum/progression/rho default. "New default" is the shipped
`DEFAULT_OPTIONS` (a bounded ECM round added).

| Size of N | Pre-extension | New default | Added | New median | Winning methods (new) |
| ---: | ---: | ---: | ---: | ---: | --- |
| 32-bit | 16/16 | 16/16 | +0 | 0.1 ms | progression, one fermat |
| 48-bit | 16/16 | 16/16 | +0 | 0.1 ms | progression |
| 64-bit | 14/16 | 16/16 | +2 | 0.9 ms | progression, ECM (2) |
| 80-bit | 0/16 | 16/16 | **+16** | 262 ms | ECM (16) |
| 96-bit | 0/16 | 10/16 | **+10** | 706 ms | ECM (10) |

Through 64 bits the atlas progression sieve already carried the default. The ECM
round is the entire difference at 80 and 96 bits: it splits the ~40–48-bit factor
of a balanced product that progression, Fermat and rho all miss. This is a finite,
distribution-specific result, not a success guarantee, and it does not touch an
ordinary RSA challenge number (whose factors are hundreds of bits).

## 2. Schedule — ECM bound/curve trade-off and rho restart splits (96-bit cohort)

| Config | Solved | Total time | Solved per second |
| --- | ---: | ---: | ---: |
| `ecm_b1=2000 × 80 curves` | 6/16 | 6.1 s | 0.99 |
| `ecm_b1=11000 × 30` (default) | 9/16 | 11.2 s | 0.81 |
| `ecm_b1=50000 × 12` | 10/16 | 21.6 s | 0.46 |
| `rho 50k×4` (default) | 9/16 | 10.7 s | 0.84 |
| `rho 200k×1` | 9/16 | 11.4 s | 0.79 |
| `rho 25k×8` | 9/16 | 10.9 s | 0.83 |

A larger `B1` raises coverage but lowers throughput; the default `B1=11000` sits
between the extremes. Rho restart allocation barely moves coverage on this cohort —
the rho budget is not the binding constraint at 96 bits; ECM `B1` is. This is the
concrete schedule-optimization signal: spend the next unit of work on ECM `B1`,
not on more rho restarts, for factors in this range.

## 3. Quadratic-sieve backend — a balanced product the default misses

| Size | Default (ECM-limited) | Default + QS |
| ---: | --- | --- |
| 70-bit | `lenstra_ecm` 0.13 s | `lenstra_ecm` 0.13 s |
| 79-bit | `lenstra_ecm` 0.03 s | `lenstra_ecm` 0.03 s |
| 90-bit | abstain 0.21 s | **`quadratic_sieve` 0.39 s** |

With ECM deliberately starved (`ecm_curves=8`), the 90-bit balanced product is beyond
the quick medium-factor reach, and the quadratic-sieve backend (`qs_max_bits=160`)
is what splits it. QS factors a balanced N directly rather than hunting one factor,
so it is the right backend once both factors grow past easy ECM range.

## 4. Baseline — new default vs `sympy.factorint` under a 5 s cap

| Size | Portfolio solved | Portfolio time | sympy solved | sympy time |
| ---: | ---: | ---: | ---: | ---: |
| 32-bit | 16/16 | 0.00 s | 16/16 | 0.01 s |
| 48-bit | 16/16 | 0.00 s | 16/16 | 0.06 s |
| 64-bit | 16/16 | 0.09 s | 16/16 | 0.96 s |
| 80-bit | 16/16 | 3.97 s | 16/16 | 2.50 s |
| 96-bit | 10/16 | 9.96 s | 16/16 | 3.75 s |

The portfolio matches the established library through 80 bits and is faster at the
small sizes (its progression sieve resolves balanced products before sympy's trial
and rho warm up). At 96 bits sympy's tuned ECM pulls ahead (16/16 vs 10/16). The
honest reading: the atlas stages add real value at small balanced sizes and are
competitive into the 80s; a production backend (or a larger ECM schedule / NFS) is
needed beyond that. See study 5's recommendation below.

## 5. Challenge sweep — the real RSA numbers

`bench_portfolio_ext.py challenges` runs `solve()` on every entry of
[`../../../code/atlas-maps/codes/challenge_codes.json`](../../../code/atlas-maps/codes/challenge_codes.json):
the public profile (diagnostic observations) and a bounded default factor attempt.

- The public profile stays cheap at every size — single-digit to ~tens of
  milliseconds from RSA-100 (330-bit) through RSA-2048 (2048-bit).
- Every factor attempt **abstains**. No official RSA number is split, and no false
  factor is ever returned (a `factored` status requires `p*q == N`).
- The attempt's wall time grows with `log N` (≈2.7 s at 330 bits, ≈18 s at 1024
  bits) because ECM stage one does a fixed number of prime-power Montgomery ladders
  whose per-operation cost scales with the modulus size. This is the expected cost
  of a bounded attempt, not progress toward a factorization.

Full per-number rows (profile time, attempt time, composite certificate, the public
`(p+q) mod 8` deduction) are in `results.json`.

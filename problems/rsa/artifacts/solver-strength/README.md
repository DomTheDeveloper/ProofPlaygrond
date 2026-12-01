# What `solve(N)` can currently factor

The strengthened default solver recovered **154 of 224** fixed random equal-width prime products, compared with **6 of 224** for the previous default call. It recovered every tested product through 48 bits and 26 of 32 products with 63–64 bits. It recovered none of the tested ordinary equal-width products with 95–96 or 127–128 bits at the default work limits. All tested public RSA challenges remained unresolved. These are finite measurements on the distributions below, not a general success guarantee for 64-bit integers or a new asymptotic factoring bound. [Exact comparison](strength-comparison.json)

The implementation combines the existing progression sieve with exact square and close-factor checks, bounded missing-sum extraction, and classical Pollard p−1 and Brent rho fallbacks. Its public result distinguishes `factored` from `unknown`, verifies every returned integer split, and makes no primality claim about the returned factors. [API and work limits](../../code/atlas-maps/README.md) · [Portfolio implementation](../../code/atlas-maps/factor_portfolio.py)

## Paired results on the fixed primary cohort

Each row contains 32 separate products of two independently sampled, distinct primes with the same specified factor bit length. Consequently, a nominal *b*-bit cohort contains products with *b−1* or *b* actual bits. The old and new methods receive the same `N`; their scorer alone receives the factor labels.

| Actual product bits | Factor bits | Previous default: verified splits | Final default: verified splits | Final default median | Final compact median |
| --- | ---: | ---: | ---: | ---: | ---: |
| 23–24 | 12 | 6/32 | 32/32 | 54.30 ms | 3.73 ms |
| 31–32 | 16 | 0/32 | 32/32 | 60.64 ms | 16.57 ms |
| 39–40 | 20 | 0/32 | 32/32 | 58.20 ms | 18.01 ms |
| 47–48 | 24 | 0/32 | 32/32 | 60.35 ms | 18.53 ms |
| 63–64 | 32 | 0/32 | 26/32 | 65.42 ms | 20.13 ms |
| 95–96 | 48 | 0/32 | 0/32 | 89.66 ms | 39.89 ms |
| 127–128 | 64 | 0/32 | 0/32 | 98.15 ms | 45.65 ms |

“Compact” means `include_catalog=False`; it skips the 1,488-row expression catalog and preserves the factor-search behavior. Default and compact outcomes agreed on every tested input. The table reports medians over all calls, including unresolved calls. Setup and work-budget details are explained below. [Previous raw measurements](baseline-results.json) · [Final raw measurements](final-results.json)

For the 63–64-bit row, the winning methods were 23 progression searches, two Pollard p−1 runs, and one bounded missing-sum search. Thus 26/32 is a measured outcome on this particular cohort. Thirty-two cases do not establish a general 81.25% success probability. The progression stage initially tries an equal-factor-width interval inferred from `N`; that heuristic particularly suits this declared distribution.

### What changed from the old default

The baseline is repository commit `0898d739b88e1b24ea79ff47da311d4887a6a4e1`. Its ordinary `solve(N)` call mainly generated a public profile. It could report small divisors through 199 and factor pairs from the minus-three route, but progression factoring ran only when the caller supplied `tooth_bounds`. A minus-three result with `status="decided"` often meant that a residue question was decided; it did not mean the factors were found. This benchmark counts only verified proper integer factors.

The final ordinary call invokes the progression engine automatically, then tries the remaining bounded methods when necessary. The unchanged profile is still available, alongside a unified factorization result. This integration accounts for much of the measured improvement.

The earlier result of 399/512 progression completions used the declared promise that both factors lay in the same exact bit interval. It was not a measurement of the former ordinary `solve(N)` call. A controlled ablation on the same 32 primary 63–64-bit products illustrates the difference:

| Configuration for the old progression engine | Verified splits |
| --- | ---: |
| Ordinary old `solve(N)`, without a progression call | 0/32 |
| Public broad bounds derived from `q < p < 2q` | 7/32 |
| Additional promise: both factors are 32-bit integers | 23/32 |

The broad bounds were `floor(sqrt(N/2))` and `floor(sqrt(2N))`; the exact-width bounds were `[2^31, 2^32−1]`. No specific factor location was supplied. The separate progression-only ablation measured an 11.92 ms shared-index build and a 0.772 ms median warm query. Those warm query times exclude catalog generation and should not be substituted for the full-call timings above. [Ablation records](baseline-bounds-ablation.json) · [Earlier benchmark implementation](../../code/atlas-maps/bench_progression_fibers.py)

## Other distributions and constructed controls

The supplemental fixtures test whether strength depends on equal factor widths, small factors, or special structure.

| Distribution | Previous default | Final default |
| --- | ---: | ---: |
| 31-bit `q`, 32-bit `p`, conditioned on `p < 2q` | 0/32 | 17/32 |
| 16-bit `q`, 48-bit `p` | 0/16 | 16/16 |
| 24-bit `q`, 40-bit `p` | 0/16 | 16/16 |
| 32-bit `q`, 64-bit `p` | 0/16 | 2/16 |
| 48-bit `q`, 80-bit `p` | 0/16 | 0/16 |
| Nine constructed cases listed below | 1/9 | 9/9 |
| Four prime inputs | No false factors | No false factors |

The cross-bit cohort is a **regression cohort**. It exposed the first upgraded version’s domain gap: that version solved 9/32 cases. Adding a second progression domain based on the broad ratio-at-most-two heuristic raised the result to 17/32, while sharing the same global block and candidate-square budgets between the two domains. These cases informed the fix, so the final 17/32 is not an untouched holdout result. Its final successful methods were ten progression searches, four Pollard p−1 runs, and three rho runs. [Supplemental baseline](supplemental-baseline.json) · [Final supplemental measurements](final-supplemental.json)

The nine structured inputs are useful method and correctness controls. Their large bit sizes do not establish equivalent random-RSA capability.

| Fixture ID | Actual product bits | Structure | Winning final method |
| --- | ---: | --- | --- |
| `small-199` | 135 | A factor of 199 | Existing minus-three result |
| `small-211` | 135 | A factor just beyond the old trial bound | Pollard p−1 |
| `unbalanced-1009` | 137 | A factor of 1009 | Pollard p−1 |
| `unbalanced-65537` | 144 | A factor of 65537 | Pollard p−1 |
| `close-128` | 127 | Closely spaced prime factors | Short Fermat search |
| `square-128` | 127 | An exact prime square | Integer-square shortcut |
| `near-square-256` | 255 | Closely spaced large factors | Short Fermat search |
| `smooth-pminus1` | 158 | A factor of `2^31−1` with smooth predecessor | Pollard p−1 |
| `small-257` | 136 | A factor of 257 | Pollard p−1 |

The IDs preserve their generator labels; the actual bit counts in the table are authoritative. The four prime controls were 2, 199, 65537, and `2^127−1`. Returning `unknown` for them is permitted: this interface does not claim to certify primality. Likewise, its successful proper integer split does not certify that both returned factors are prime.

## Public challenge attempts

Each challenge was supplied only as its public integer. No known factors, factor-derived intervals, or selected secret windows were passed to the solver. RSA-100 serves as an already-published challenge control; the table makes only a claim about this implementation’s bounded attempts.

| Challenge | Actual bits | Final default outcome and time | Final compact outcome and time |
| --- | ---: | --- | --- |
| RSA-100 | 330 | `unknown`, 0.180 s | `unknown`, 0.094 s |
| RSA-280 | 928 | `unknown`, 0.774 s | `unknown`, 0.363 s |
| RSA-2048 | 2048 | `unknown`, 1.816 s | `unknown`, 1.059 s |

These times are the duration of finite attempts, not estimated time to factor the challenges. An exhausted schedule proves neither primality nor resistance to another algorithm. Literal integers and per-stage counters are in the [primary fixtures](cases-primary.json) and [final records](final-results.json).

## Fixture generation and experimental separation

The primary random generator used Python `random.Random(20261130)`. For each factor bit length in `(12, 16, 20, 24, 32, 48, 64)`, it sampled integers uniformly from `[2^(k−1), 2^k)`, set the low bit, and rejected nonprimes using SymPy `isprime`. It drew independent factors, resampled the second if equal, and sorted the resulting pair. Each odd candidate has the same sampling multiplicity, so this rejection procedure is uniform over accepted primes in the specified interval. It made 32 products per band. The resulting 224 random inputs were fixed before implementation changes.

Seven additional primary fixtures used `P = nextprime(2^127 + 123456789)` and `Q = nextprime(2^63 + 123456789)`: products `199P`, `211P`, `1009P`, `65537P`, `Q * nextprime(Q+1000)`, `Q^2`, and `P * nextprime(P+1000000)`. Three public challenge integers completed the 234-input primary fixture.

The supplemental generator used the integer seed **20261131**. It used the same prime rejection procedure to generate 32 pairs with 31-bit `q` and 32-bit `p`, rejecting pairs until `p < 2q`. It then generated 16 products for each factor-bit pair `(16,48)`, `(24,40)`, `(32,64)`, and `(48,80)`. Two structured cases were `(2^31−1)P` and `257P`; four prime controls completed the 102-input supplemental fixture. Primality labels on large constructed factors are the generator’s SymPy outputs; the benchmark’s independent correctness requirement is the exact proper split.

The full decimal fixtures are preserved, so replay does not depend on regenerating random numbers or on a particular version of the generator’s primality routines. The solver workers receive only `N` and the explicit public configuration. They do not receive `p`, `q`, the random seed, or a factor-derived sum. The outer scorer checks a proposed pair by exact arithmetic and compares it with labels when provided.

## Work limits, costs, and timing

The final default portfolio uses 16 short Fermat positions; a total progression budget of 256 blocks and 16 candidate square tests across both progression domains; 64 missing-sum blocks of 4096 half-sum positions and 256 candidate square tests; Pollard p−1 bound 1000 with bases 2 and 3; and 50,000 total rho polynomial evaluations shared across at most four restarts. The prior minus-three and profile work also remains part of a normal call. These are operation limits, not wall-clock guarantees or a proof of polynomial-time factoring. [Exact options and cost record](../../code/atlas-maps/factor_portfolio.py) · [Missing-sum costs](../../code/atlas-maps/missing_sum.py)

The progression and missing-sum routes share the prime-square screening index. Cold index construction is charged when it occurs, and per-stage records include the available build, setup, search, and verification measurements. The portfolio and missing-sum modules state their six-component cost records `(T_build, T_setup, T_online, T_verify, S_index, S_peak)`. The fixed small-prime index is bounded independently of the input bit length; the unbounded search domain is not. No exponent is inferred from the short runtime table.

Measurement conditions:

- CPU: **Intel Xeon Platinum 8573C**.
- Runtime: **CPython 3.12.14**, Linux x86-64; exact platform and CPU affinity are recorded in the raw JSON.
- Model: Python arbitrary-precision integers, single-process solver calls, shared virtual host without CPU exclusivity.
- A fresh worker process was used for each call. `perf_counter` surrounded `solve` itself; lazy index construction is included, while imports, process creation, fixture generation, and the outer scorer are excluded. The final records separately include import and whole-process wall times.
- Default and compact calls used the same factor-work limits. Compact skips only the expression catalog.
- Each worker had a five-second process wall ceiling. No final call reached it.
- Final maximum whole-worker peak RSS was **44,130,304 bytes**, about **44.13 MB / 42.09 MiB**. This includes the interpreter and imported objects; it is not an incremental index or workspace measurement and should not be used as an old-versus-new memory comparison.

The final verification covered **672 calls over 336 distinct inputs**. Every call completed without a recorded exception or crash. Every reported split was checked as proper and multiplied exactly to `N`. No false factor was returned for the prime controls. Default and compact factor outcomes agreed for all 336 inputs. The recorded totals were independently checked against the global progression block/square, missing-sum block/candidate, and rho step/restart limits. [Machine-readable comparison](strength-comparison.json)

## Source snapshots and raw records

The raw files preserve the original measurements. The baseline files identify the old commit and/or hash the Python sources used. Both final runs contain identical source-hash snapshots. The following are the relevant final source SHA-256 values; these identify measured files, without assuming a future publication commit:

| Source | SHA-256 |
| --- | --- |
| `geniustree.py` | `ce9f69357b4320c9336616d2cc8c863c48f91e04c48e98b4ba11955c9551d115` |
| `factor_portfolio.py` | `c890dc51f21957c84ea31e758d9bc53db0951ecd2ccbc80be7d69ea434b08504` |
| `missing_sum.py` | `26898da22ac2dd95cd75d5f4c1296edcad0b1710339b4cf7750c522344bb85f0` |
| `progression_fibers.py` | `08524aad581d40d9f1689b6f27f960d6c86c34a6e2b9d6a510b9e36402b92690` |

| File | Contents |
| --- | --- |
| [cases-primary.json](cases-primary.json) | All 234 primary inputs and outer-scoring labels |
| [cases-supplemental.json](cases-supplemental.json) | All 102 supplemental inputs and labels |
| [baseline-results.json](baseline-results.json) | Original default and explicitly enabled broad-bound calls; primary generator metadata and sources |
| [supplemental-baseline.json](supplemental-baseline.json) | Original default on the supplemental cohort |
| [baseline-bounds-ablation.json](baseline-bounds-ablation.json) | Same-cohort exact-factor-width progression comparison |
| [final-results.json](final-results.json) | Final default and compact primary calls, with stage evidence |
| [final-supplemental.json](final-supplemental.json) | Final default and compact supplemental calls |
| [strength-comparison.json](strength-comparison.json) | Tables, validation summary, hardware, and hashes of accompanying records |
| [attachment-audit.md](attachment-audit.md) | Mathematical and implementation audit of the supplied experiments |
| [attachment-audit.json](attachment-audit.json) | Machine-readable attachment audit evidence |
| [missing-sum-upload.zip](missing-sum-upload.zip) | Original supplied experiments |

The final primary run read its cases from the full baseline-results container; its `fixture_sha256` therefore hashes that container, not the extracted `cases-primary.json` object. Their case arrays are identical. The supplemental input-container hash matches `cases-supplemental.json`. Full source hashes remain in each raw record, including supporting modules.

## Reproduce the fixed fixtures

From the repository root, run the [portable harness](../../code/atlas-maps/replay_strength.py):

```bash
python3 problems/rsa/code/atlas-maps/replay_strength.py \
  --solver-dir problems/rsa/code/atlas-maps \
  --cases problems/rsa/artifacts/solver-strength/cases-primary.json \
  --output /tmp/solver-strength-primary.json \
  --configs default compact

python3 problems/rsa/code/atlas-maps/replay_strength.py \
  --solver-dir problems/rsa/code/atlas-maps \
  --cases problems/rsa/artifacts/solver-strength/cases-supplemental.json \
  --output /tmp/solver-strength-supplemental.json \
  --configs default compact
```

The harness uses Linux multiprocessing with a fresh forked worker per call. It verifies proper factors independently, records source hashes and per-call work evidence, and enforces its stated wall ceiling. Timing values will vary with host conditions; the exact integer inputs and expected successful factor pairs are preserved.

To replay the previous default, prepare a detached checkout of the recorded baseline and pass its solver directory to the same harness:

```bash
git worktree add --detach /tmp/math-solver-baseline \
  0898d739b88e1b24ea79ff47da311d4887a6a4e1

python3 problems/rsa/code/atlas-maps/replay_strength.py \
  --solver-dir /tmp/math-solver-baseline/problems/rsa/code/atlas-maps \
  --cases problems/rsa/artifacts/solver-strength/cases-primary.json \
  --output /tmp/solver-strength-baseline.json \
  --configs default
```

The resulting assessment is that `solve(N)` is now a useful bounded portfolio for small ordinary products, small factors, and special structure. The remaining large-input task is to find enough additional information or use stronger factoring backends within explicitly measured budgets; the tested RSA challenges have not been factored here.

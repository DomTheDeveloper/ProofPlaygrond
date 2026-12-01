# From residue compatibility to a bounded factor solver

November 30, 2026 (Pacific time). Completed follow-up to the six-program replay.
By @domthedeveloper.

**The integrated solver recovered a new held-out 72-bit test product within a
budget that defeated the previous implementation. It also completed larger,
previously unvisited challenge windows and complementary multiplier, p−1, p+1,
and elliptic-curve attempts. No archived RSA challenge factor was found.**

[Solver API](../../code/missing-sum-extraction/#integrated-factor-search) ·
[Complete new proofs](solver-proofs.md) · [Original replay](README.md) ·
[Exact recovery example](solver-recovery-example.json) ·
[Integration checks](solver-checks.json)

## 1. An actual factor-search mode in solve(N)

The existing atlas profile remains available. Calling
`solve(N, factor_search=True)` now runs a finite public-input portfolio and
returns immediately after independently verifying a proper factor pair.

The schedule is:

1. Exact small-prime divisions and perfect-square detection.
2. Up to four direct Fermat square probes before constructing a residue index.
3. Bounded residue-filtered sum windows selected from N, or caller-supplied
   public windows.
4. Public odd-multiplier windows on kN, followed by a proper gcd with N.
5. A separately time-bounded p−1, Lucas p+1 and installed SymPy ECM portfolio.

The sum and multiplier stages share global block and exact-square budgets;
preliminary Fermat probes consume the same exact-square budget. Small divisions,
index construction, local setup, traversal and final multiplication checks are
charged separately. Zero search budgets still allow the disclosed cheap
preflight. A successful return certifies a proper split, not primality of both
parts for a general composite input.

The result exposes `status`, `pair`, `method`, all attempted stages, public
parameters, remaining budgets, actual index configuration, and the six cost
fields. An `unknown` result does not certify primality. Even when every selected
sum window is exhausted, the overall factor-search result stays unknown unless
an exact pair was found. Automatic windows use a balanced search geometry; the
solver never infers a factor-ratio promise from N.

The direct path was checked with 47897 = 211 × 227, returning before index
construction. Separate controls exercised the multiplier and smoothness paths.
497 small-domain inputs, 16 aggregate budget cases, seven invalid plans, the CLI,
and the original profile/interval interfaces passed their integration checks.

## 2. A concrete new recovery under the same block cap

A fresh held-out product is

    3556229853746151256859 = 42455648311 × 83763409469.

It has 72 actual input bits. On the same balanced search interval:

| Policy | Result | Packed blocks | Exact square tests | Observed warm query |
| --- | --- | ---: | ---: | ---: |
| Previous 4K implementation | Budget unknown | 4,096 | 1 | 31.320 ms |
| Optimized 4K implementation | Verified pair | 4,090 | 3 | 34.906 ms |
| Optimized 16K implementation | Verified pair | 878 | 3 | 30.143 ms |

The 4K improvement uses the same block width and cap. It selects prime-prefix
components 3, 5, 11 and 13, producing stride 42,900. Its successful query is
slightly slower than the old capped miss: the useful gain here is recovery
within the declared block allowance, not a faster elapsed result on this case.
The wider policy permits more positions per block and is separately labelled.

The integrated `solve` mode independently recovered the same pair with 4,090
blocks and two exact square tests when its direct warmup was disabled. That
cold call took 66.610 ms including 28.544 ms for construction and diagnostics.
Those single-call timings are observations, not hardware-independent forecasts.
The exact returned record is [solver-recovery-example.json](solver-recovery-example.json).

## 3. Better residue-prefix selection and traversal

The core retains the exact adaptive prime-power predicates. It now considers
lane-feasible subsets of small prime-square components through 23, including
choices omitted by the former fixed-order greedy prefix. N-only estimates rank
all feasible subsets; the eight best estimated candidates are materialized and
compared by actual block/cell counts. The existing greedy layout remains an
eligible candidate. This is a declared finite planning policy, not a theorem of
global optimum.

Each lane's reduced modular origin is computed once during setup instead of
repeatedly multiplying and reducing the large absolute endpoint every slab.
A one-candidate direct warmup handles close inputs before modular preparation;
its exact-square cost is explicitly counted. A mixed filter-ordering experiment
was slower and was removed.

### Repeated comparison over exactly the same completed positions

Three rounds rotated the policy order over the same 224 archived public windows.
Each policy completely processed 962,072,674,304 half-sum positions per round.
These repeated measurements are not credited as new distinct coverage.

| Policy | Median total query time | Blocks per round | Modular survivors | Exact tests |
| --- | ---: | ---: | ---: | ---: |
| Frozen previous core, 4K | 11.333 s | 1,241,568 | 763 | 763 |
| Optimized core, 4K | 9.771 s | 1,157,504 | 763 | 987 |
| Optimized core, 16K | 8.059 s | 294,368 | 763 | 987 |

The reductions are 13.8% and 28.9% in this repeated comparison. All 672 paired
query comparisons have equal modular-survivor counts and covered endpoints.
The extra 224 exact tests are charged direct warmups. These configurations use
the default local predicates; the original expanded replay used its separately
reported optional higher-power configuration, so its older 8.382-second time
should not be substituted as the baseline for this comparison.

The optimized 4K index measured 590,993 serialized bytes and 745,079 Python
object-graph bytes. Its measured constructor components were 13.337 ms build
plus 2.995 ms diagnostics. The 16K index measured 2,275,235 serialized bytes,
2,540,919 object-graph bytes, 13.052 ms build and 9.670 ms diagnostics. The
benchmark keeps each constructor separate from repeated query time.

### Held-out successes and retained regressions

120 fresh exact 32–96-bit test products contain 72 ordinary balanced cases and
48 deliberately close pairs. The previous 4K core recovered 98, optimized 4K
99, and optimized 16K 101. The new 4K policy lost none of the old successes.
A 4,096-block allowance with 16K masks permits four times as many projected
positions, so 101 versus 98 is not an equal-work recovery comparison.

Across the close-pair cohort, median warm query time changed from 42.274 to
5.812 microseconds with 4K masks. On ordinary 64-bit balanced examples, extra
prefix planning increased the median from 0.926 to 2.135 ms. Ten of twelve
ordinary 80-bit cases and eleven of twelve ordinary 96-bit cases remained
unknown under optimized 4K. These results support a useful configuration choice,
not a universal speedup or a large-RSA recovery claim.

[Full optimization benchmark](solver-optimization/optimization-benchmark.json) ·
[Focused checks](solver-optimization/optimization-checks.json) ·
[Independent review](reviews/optimization-review.json)

## 4. Additional ordinary-sum challenge coverage

The new campaign selected one centered window in each of the seven gaps between
the eight previously exhausted windows. It explicitly checked disjointness from
those old windows and from the much larger initial-prefix exclusions in the
existing archive. Its coordinates and decisions depend only on N and prior
public search records. This establishes disjointness from the named prior
records; unrelated transformed searches may overlap subsets.

RSA-280 used seven windows of 2^38 half-sum positions. Each of the other 27
archived targets used seven windows of 2^34 positions. All 196 windows completed
within the declared per-target caps.

| Outcome | Observed value |
| --- | ---: |
| Additional ordinary half-sum positions excluded | **5,171,140,624,384** |
| Completed windows / targets | **196 / 28** |
| Packed blocks | 1,262,982 |
| Exact square tests | 2,359 |
| Verified challenge factors | **0** |
| Driver time | 30.063 s |

RSA-280 alone processed 1,924,145,348,608 new half-sum positions with 415,527
blocks and 842 exact tests in 9.902 seconds of solver time. These enormous
absolute counts still form a tiny fraction of its full possible interval.

### Six measured costs for the new ordinary-window campaign

| Field | Recorded value and scope |
| --- | --- |
| T_build | 55.193 ms actual shared constructor, including 30.153 ms build and 25.030 ms automatic diagnostics |
| T_setup | 0.313289 s summed solver setup |
| T_online | 29.510681 s summed traversal and orchestration |
| T_verify | 0.019134 s summed exact verification |
| S_index | 2,276,518 serialized bytes; 2,542,636 Python object-graph bytes, including optional higher lifts |
| S_peak | 23,484 KiB parent-process high-water RSS |

The driver time includes checkpoint output and loop overhead; it is not exactly
the sum of solver phase times. Shared construction occurs before the timed
driver loop. Python/import costs are outside those constructor/query timings.
All runs used the shared virtualized host recorded in their artifacts.

[Every new interval and result](solver-challenge-windows.json)

## 5. Multiplier windows reach different factor ratios

For a public odd multiplier k=ab and N=pq,

    (a*p + b*q)^2 - 4*k*N = (a*p - b*q)^2.

A window near sqrt(kN) can therefore find a scaled near-equal pair even when p
and q themselves are not close. After verifying U*V=kN, the algorithm takes a
gcd with N. The strict guard U+V<N+1 proves that a split found in the search
window yields a proper divisor of N. The [proof appendix](solver-proofs.md)
gives the complete argument and the exact meaning of shifted-window exclusions.

With the fixed public odd multipliers through 63 and 4,096-position windows,
this route recovered 12 of 12 deliberately structured products near ratios
5/3 or 7/5, from 64 through 2,049 actual bits. Ordinary k=1 windows recovered
zero of those 12. A separate set of 12 ordinary balanced 95–97-bit controls also
produced zero multiplier recoveries. Large synthetic factors were generated by
SymPy nextprime without separate primality certificates; all returned proper
factor products were checked exactly.

### Fresh multiplier challenge windows

The historical weighted C++ scan covered the first 4,096 half-sum positions
for each odd k through 262,144. The first new Python pass extended odd k<=63
through offset 2^20−1. The follow-up starts at offset 2^20 and excludes k=1,
whose initial range already had much larger ordinary-Fermat exclusions.

| Target group | Multipliers | Width per k | Fully completed windows |
| --- | --- | ---: | ---: |
| RSA-280 | Odd k=3..63 | 2^30 | 31 |
| Other 27 targets | Odd k=3..63 | 2^26 | 837 |

All 868 windows completed: 89,456,115,712 weighted half-sum positions,
94,021 packed blocks, 1,108 exact square checks and zero factors. Summed query
time was 2.635092 seconds, excluding shared construction. These counts concern
different kN coordinates and must not be added to ordinary p+q coverage as
though they were distinct positions of the same interval.

[Multiplier extension](multiplier-extension.json) ·
[Final source-specific checks](multiplier-checks-v2.json)

## 6. Complementary smoothness and elliptic-curve attempts

A separate bounded portfolio runs p−1 and Lucas p+1 with stage-two continuations,
then deterministic-seed one-curve calls to the installed SymPy ECM implementation.
No external compute service, paid infrastructure, factor labels or network
factoring service is used. Curve workers are cancellable subprocesses; a time
limit can overshoot slightly due to an in-flight operation and process cleanup.
The observed times and deadline outcomes are retained instead of claiming a
strict real-time bound.

All 28 archived targets were attempted. RSA-280 received p−1 bases 2, 3 and 5,
Lucas parameters 3, 4 and 6 at B1=20,000/B2=1,000,000, then an extension at
B1=30,000/B2=3,000,000 with p−1 bases 2, 3 and 5 and new Lucas parameters 5 and 7.
Each completed extension method processed 213,571 stage-two primes.

The completed challenge ECM trials were:

- RSA-280: 24 curves at B1=10,000/B2=100,000, followed by 16 curves at
  B1=20,000/B2=200,000.
- The other 27 targets: one curve each at B1=2,000/B2=20,000.
- Total: **67 completed one-curve ECM calls**, with no factor. A completed call means SymPy returned from its one-curve
allowance; an internally degenerate curve need not reach both stages.

The initial pass took 48.787 seconds, including its small controls; the RSA-280
extension took 43.261 seconds. Old base-2 smoothness work and recomputation below
one million are explicitly identified, rather than counted as new exclusions.
A p−1/p+1/ECM miss establishes only the outcome of that bounded attempt.

[Initial portfolio](target-portfolio.json) ·
[RSA-280 extension](target-portfolio-extension.json) ·
[Positive controls](target-portfolio-controls.json) ·
[Algebra, continuation and cancellation checks](target-portfolio-validation.json)

## 7. Reproduce and inspect

From the repository root:

```sh
python problems/rsa/code/atlas-maps/geniustree.py 47897 --factor-search
python problems/rsa/code/missing-sum-extraction/check_factor_solver.py
python problems/rsa/code/missing-sum-extraction/check_optimization.py --help
python problems/rsa/code/missing-sum-extraction/solve_challenges.py
python problems/rsa/code/missing-sum-extraction/run_multiplier_extension.py --help
python problems/rsa/code/missing-sum-extraction/target_portfolio.py --seconds 120
python problems/rsa/code/missing-sum-extraction/run_target_extension.py --help
```

Use fresh output paths for experiments to preserve existing measurements.
The standard-library residue/multiplier paths do not require a third-party
factoring package. Synthetic generators and the ECM route use the installed
SymPy version recorded in the evidence; unavailable ECM dependencies produce
an explicit skipped attempt.

Frozen pre-optimization sources and measurement-time drivers are retained in
[baselines](../../code/missing-sum-extraction/baselines/). The later solver
cost-description correction is documented there; it changes no search operation.
Source hashes distinguish the historical replay, repeated comparison, new
challenge campaign and final API checks.

This is completed implementation, proof and finite experimental work. There is
no claim of a polynomial-time factoring method, global challenge coverage,
new challenge factor, or Lean verification of these additions.

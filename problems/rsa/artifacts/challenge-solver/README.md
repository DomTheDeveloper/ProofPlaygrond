# From Residues to Recovery

## Challenge trials and an actual `solve(x)`

**No proper factor was found on any of the 29 stored challenge targets.**
The implemented solver now attempts factor recovery, checks every claimed split
by exact arithmetic, and returns a bounded `unknown` result when the work is
exhausted. The sum search can continue from an exact cursor without repeating
its completed interval. This record concerns measured finite searches; it does
not establish a general factoring algorithm or a lower bound for factoring.

[Code and API](../../code/atlas-maps/README.md#actual-bounded-factor-recovery) ·
[Direct entry point](../../code/atlas-maps/solve.py) ·
[Challenge integers](../../challenges.txt) ·
[Per-target summary](summary.csv) · [Exact aggregate record](summary.json)

## What was tested

The cohort consists of 28 public RSA challenge entries marked unresolved in
`experiments/rsa-280/audit.zip::values.json`, plus the distinct 2,048-bit
`number15` integer in `artifacts/sawtooth-regulator/results/number-15.json`.
The archive contains 54 public entries; its 26 entries with factor columns were
excluded from this challenge cohort. Only each target's integer N was passed
to the solver. The target names RSA-309 and RSA-1024 refer to different integers;
so do RSA-617 and RSA-2048. `number15` is not a generated control.

[inputs.json](inputs.json) records paths and hashes. “Unresolved” describes the
repository's archived status, not a current external status lookup. No factor
answers were obtained from an external service, and no archived factor labels
were supplied to any challenge attempt.

All runners stop immediately after independently checking a proper split.
No candidate survived this final verifier on the actual targets.

## Completed search work

| Pass | Work per target or across the cohort | Outcome |
| --- | --- | --- |
| Baseline | Pairwise GCDs across 406 distinct pairs; prime trial division through 100,000; the original atlas call; the first 1,048,576 raw sum positions | 0/29 factored |
| Expanded direct core | Odd trial divisors through 100,000; 16,777,216 raw sum positions; 64 squarefree multiplier windows of 1,024 raw positions; p−1 bound 100,000 with bases 2 and 3; 131,072 total Brent-rho evaluations per target | 0/29 factored |
| Resumed sums | The next adjoining 16,777,216 raw sum positions, with the other searches disabled | 0/29 factored |
| Canonical portfolio's additional routes | Two heuristic progression domains sharing 256 blocks and 16 candidate square tests; 50,000 evaluations on distinct N-seeded rho walks | 0/29 factored |
| Optional classical routes | Lehman with 64 requested multipliers and 65,536 global square tests; Williams p+1 bound 10,000 with seeds 5, 7 and 9 | 0/29 factored |

The expanded and resumed passes give a contiguous prefix of **33,554,432 raw
sum positions for each target**, or **973,078,528 positions across the cohort**.
The baseline prefix overlaps and is not added again. Raw positions include
values rejected by modular predicates; only survivors incur exact discriminant
checks. These totals are not counts of full factoring attempts or of integer
square roots. Per-stage operation counts and actual wall times appear in the
JSON records and summary table. The two unique sum windows required **403,009
exact candidate checks** across all targets. The multiplier route covered
1,900,544 raw `(k,A)` positions using 15,931 square tests. Its k=1 window overlaps
the sum search, so the summary keeps those counts separate.

| Recorded pass | Recorded runner wall time |
| --- | ---: |
| Historical baseline | 21.542 s |
| Expanded direct core | 124.028 s |
| Resumed sum windows | 1.130 s |
| Additional canonical routes | 20.340 s |
| Optional Lehman and Williams p+1 | 23.334 s |

These are single passes with their recorded cache state and CPU affinity, not
cross-machine speed predictions. Expanding the portfolio increased the work;
its whole-run timing is not presented as a speedup over the baseline.

The additional progression stage returned `span_budget` on all 58 proposed
domains, before scanning any block. This is an abstention caused by the domain
size, not an exclusion of those domains. The additional rho route completed
1,450,000 polynomial evaluations across the cohort and found no divisor.

A concurrent main-branch update added optional Lehman and Williams p+1 searches,
disabled by default. The combined solver preserves them. The separate
[optional run](optional-portfolio.json) completed all 29 targets. Lehman used
all 65,536 square tests at k=1 on each target, then returned `square_budget`:
its classical window is enormous at these sizes, so the global cap never
reached a second multiplier. All 1,900,544 of those square tests repeated sums
inside the already excluded prefix. They add no new interval coverage.
Williams p+1 completed 87 seed plans, with 106,923 Lucas-sequence calls and
2,623,746 ladder multiplications, without a proper GCD. This run took 23.334
seconds on its recorded runner timer.

That comparison gives a practical scheduling lesson: a global cap can be
spent in one very large window. The new filtered multiplier route deliberately
limits each of its 64 windows to 1,024 positions, so it actually reaches all
64 requested multipliers. This is a bounded search choice; it does not inherit
a full Lehman-search guarantee.

The main portfolio's short Fermat prefix and default missing-sum interval were
already inside the expanded sum interval. Its smaller p−1 schedule was also
excluded **for these particular recorded runs**: both bases completed the
bound-100,000 exponent with final gcd 1 and no saturated block, and every
bound-1,000 prefix exponent divides that final exponent. This does not mean
larger p−1 bounds always dominate smaller ones. Saturation can destroy a useful
proper gcd; the implementation explicitly tests and recovers certain such
cases.

[Baseline](baseline.json) · [Expanded run](attempts.json) ·
[Resumed run](resumed.json) · [Additional canonical routes](main-portfolio.json) · [Optional routes](optional-portfolio.json)

## Why the searches did not factor the targets

### A fast local screen still needs the right interval

For a genuine factor sum S, the exact decoder is

```text
D = S*S - 4*N
D = d*d, d >= 0
p = (S+d)//2, q = (S-d)//2
check parity, 1 < q <= p < N, and p*q == N
```

Residue predicates remove impossible sums. They do not identify which distant
interval contains S. Our completed N-only windows begin at `ceil(sqrt(4*N))`.
For odd N, an unconditional upper bound for the sum of a proper factor pair is
`N//3 + 3`. The checked prefix occupies a tiny portion of that broad domain.
A balance promise could narrow the domain but was not supplied as truth.

Let `L = ceil(sqrt(4*N))` and let C be the final untested `next_sum`. A completed
search of every possible candidate in `[L,C-1]` implies that any proper pair
has sum at least C. Hence its gap obeys

```text
abs(p-q) >= ceil(sqrt(C*C - 4*N)).
```

The summary derives this integer bound separately for each target and records
the exact range and cursor. It is a consequence of the checked prefix, not an
extra factoring method. The identity

```text
(p+q) - 2*sqrt(N) = (p-q)^2 / ((p+q) + 2*sqrt(N))
```

explains why short Fermat-style windows target unusually close factors. Even
when both factors have roughly half the bit length of N, a modest interval in
the sum coordinate covers only a small neighborhood of equality.

### Multipliers help particular ratios

The multiplier route looks for `A*A - 4*k*N = B*B`. If `k = u*v`, then the
factor pair produces the witness `A = u*p + v*q`, `B = abs(u*p - v*q)`.
When `u*p` and `v*q` nearly match, that witness lies near `2*sqrt(k*N)`.
Scanning 64 small squarefree multipliers therefore adds useful ratio-sensitive
windows. It does not guarantee a small multiplier close enough to the unknown
ratio. Every discovered square still undergoes a proper-GCD and exact-product
check; a trivial square identity is not counted as success.

### Classical fallbacks are finite attempts

Pollard p−1 can succeed when a factor's relevant modular order divides the
chosen smooth exponent. The completed bases here produced no proper gcd.
Brent rho can succeed after a collision modulo a factor; both finite walk
schedules here stopped without such a usable collision. An exhausted walk is
not evidence that the integer is prime. These routines and their limitations
are classical: [Brent's original paper](https://maths-people.anu.edu.au/brent/pd/rpb051i.pdf),
[Pollard's original paper](https://doi.org/10.1017/S0305004100049252), and
[Handbook of Applied Cryptography, chapter 3](https://cacr.uwaterloo.ca/hac/about/chap3.pdf).

No ECM, quadratic-sieve or number-field-sieve backend was implemented in this
change. A production general-factorization comparison would need such
baselines and substantially different resource expectations.

## What improved in the implementation

The new `factor_solver.py` combines exact shortcuts, adaptive prime-power sum
constraints, the published split-CRT reporter, filtered multiplier windows,
bounded p−1, and bounded Brent rho. A caller may supply a certified rounded
hint, but the code does not manufacture such a hint from hidden factors.
The published hint decoder validates its assumptions and candidate interval.

Adaptive component compression removes redundant lifting levels before
building each split index. Every stage has named operation limits. The sum
result records `checked_through`, `window_complete`, `positions_covered`, and
`next_sum`. If a candidate or deadline cap stops the iterator, an emitted but
untested value is retained as the next cursor. A one-candidate lookahead can
distinguish an exhausted interval from a pending candidate. Deadline checks
are cooperative, and the finite preprocessing limits are reported separately.

For multiplier windows, the existing seven-prime masks screen `A*A-4*k*N`
before taking an integer square root. The scale factor 4 also handles even
squarefree multipliers; the independent checks include those cases.

On two explicitly synthetic inputs, each benchmark completed the same 65,536
raw positions with no factor found:

| Input bits | Scalar square tests | Filtered square tests | Cold scalar call | Cold filtered call | Warm scalar median | Warm filtered median |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 928 | 65,536 | 581 | 159.60 ms | 4.84 ms | 154.25 ms | 3.08 ms |
| 2,048 | 65,536 | 555 | 245.76 ms | 8.08 ms | 248.62 ms | 4.73 ms |

This is roughly 30–33 times faster for the measured cold multiplier calls and
50–53 times for their warm medians. It measures this bounded search component,
not full RSA factorization. The cold calls include helper import and fresh
schedule/index setup. Interpreter and operating-system caches were not reset.
Separate `tracemalloc` peaks are Python allocation measurements, not RSS.

[multiplier-comparison.json](multiplier-comparison.json) contains exact inputs,
source hashes, hardware, cache boundaries, timings and a reproducer.
[multiplier-checks.json](multiplier-checks.json) records 393,216 independently
screened positions in 6,144 windows, with no lost square witness.

## The API and compatibility contract

The direct entry point is deliberately small:

```python
from solve import solve, SolverBudget

answer = solve(47897)
assert answer["status"] == "factored"
assert answer["factors"] == [227, 211]
assert answer["p"] * answer["q"] == 47897
```

Run that example from `problems/rsa/code/atlas-maps`, or add that directory to
Python's import path. A result is one of:

- `factored`: a verified proper integer split; neither entry is claimed prime.
- `prime`: the available divisor range has actually been exhausted.
- `unknown`: the declared work ended without a proper split.

The direct core uses `budget`, `sum_interval`, `next_sum`, `hint`, and optional
`measure`/`deadline` controls. Its output is deterministic when measurements
and deadlines are disabled. `measure=True` adds timings
and retained-index memory records. The six cost fields distinguish index
construction, per-input setup, query, verification, retained index and peak
workspace. Timing subfields can overlap; their boundaries are stated in the
record and must not be blindly summed.

`geniustree.solve` remains the canonical atlas API and preserves the newer
portfolio introduced in PR #253. Default calls add the residue/multiplier
fallback only after the existing portfolio is inconclusive. Explicit legacy
budgets retain their meaning unless new recovery controls are requested.
`factor_search=False` disables that search. Direct `factor_only=True` mode
uses the new core without constructing the atlas. The additional result is retained at `factorization.residue_recovery`.
The full profile retains ascending factor order; the direct core retains descending factor order.
The profile's timing telemetry is not part of the deterministic-core promise.

## Verification and controls

[checks.json](checks.json) records 15 passing groups. They include all integers
from 2 through 4,096: 3,531 composites received valid proper splits and all 564
primes were correctly classified through exhaustive divisor coverage. The
checks also cover squares, invalid inputs, combined-modulus GCD edge cases,
saturated p−1 blocks, global rho limits, even multipliers, 54 rounded-hint
endpoint cases, and exact continuation at an inclusive endpoint.

The 58 prespecified held-out products produced 56 splits and two `unknown`
results, both in the generic 64-bit family. All 128-, 512- and 2,048-bit controls
were intentionally easy-factor, close-factor or small-ratio examples. Their
success establishes those specific capabilities and large-integer handling;
it does not establish generic RSA recovery. The generator used SymPy probable
primality for large factors without attaching primality certificates. Exact
products and every returned split were independently checked. Reference
factors remained outside the solver inputs.

[integration-checks.json](integration-checks.json) also records the existing
portfolio and progression checks plus 28 focused API compatibility checks.
These cover default and explicit-budget behavior, stopping after a verified
main result, factor ordering, direct-core delegation, CLI/API arithmetic
agreement, and the historical observation hashes.

## Reproduction

From the repository root, with Python 3.10 or later:

```sh
python3 problems/rsa/code/atlas-maps/solve.py 47897 --measure
python3 problems/rsa/code/atlas-maps/run_challenges.py --cpu 0 --seconds-per-target 20 --budget '{"trial_limit":100000,"sum_positions":16777216,"sum_candidates":131072,"pm1_bound":100000,"pm1_bases":[2,3],"rho_steps":131072,"rho_restarts":4,"multiplier_count":64,"multiplier_steps":1024,"hint_candidates":10000}'
python3 problems/rsa/code/atlas-maps/run_challenges.py --cpu 0 --resume-sums problems/rsa/artifacts/challenge-solver/attempts.json --output problems/rsa/artifacts/challenge-solver/resumed.json --budget '{"sum_positions":16777216,"sum_candidates":131072}'
python3 problems/rsa/code/atlas-maps/run_portfolio_challenges.py --cpu 0
python3 problems/rsa/code/atlas-maps/run_portfolio_challenges.py --cpu 0 --optional
python3 problems/rsa/code/atlas-maps/summarize_challenges.py
python3 problems/rsa/code/atlas-maps/check_factor_solver.py
python3 problems/rsa/code/atlas-maps/check_recovery_integration.py
```

Choose a permitted CPU or omit `--cpu`. SymPy is needed for the held-out
control generator, not for the recovery core. Each runner verifies proper
splits and stops on the first success. Measured runs share caches across their
targets and use one timing pass on a shared host. Their actual source hashes,
input hashes, CPU affinity and peak process RSS are recorded. The runner timers exclude interpreter startup and argument parsing. The core
runner includes its timed factor-module import; the portfolio runner starts
after its module imports. The historical
baseline refers to its recorded pre-integration commit, while the final core
and additional-portfolio runs fingerprint the files they execute.

## Next research priorities

The final expanded run spent 121.149 seconds in p−1 and rho: **98.48% of summed
target-call time**, or 97.68% of the recorded runner time. The multiplier
stage used 0.130 seconds, about 0.106% of target-call time. Further optimizing
that already small component cannot materially accelerate this particular
portfolio. A separate bounded comparison of native big-integer arithmetic and
an established ECM implementation would test a more relevant engineering
change; it has not been implemented or measured here. Curve counts and stage
bounds would need to be recorded. ECM would probe for unexpected smaller
factors, not establish a route to arbitrary balanced RSA factors.

1. **Improve candidate location.** A new N-only interval or ranking needs an
   independently testable reason to contain the true sum more often than a
   declared baseline. The entire cost of producing that information counts.
2. **Measure multiplier selection.** Compare schedules on prespecified factor
   ratio distributions, holding raw coverage and time budgets explicit.
   Structured successes alone do not establish a better generic schedule.
3. **Track total cost.** Additional prime powers can reduce survivors while
   increasing index construction and join work. Compare complete cold and
   warm calls at the same covered interval, not square-test counts alone.
4. **Keep window allocation explicit.** The optional Lehman pass consumed its
   entire global cap at k=1. Compare per-window allocations against the same
   total work cap, and state which full-search guarantees a truncation loses.
5. **Use appropriate classical comparisons.** Evaluate the residue filter as
   a component alongside established factoring approaches, with fixed public
   inputs and no hidden hints. Keep conditional hint recovery separate from
   blind N-only recovery.

The useful deliverable is a verified, resumable recovery engine and a precise
record of its reach. The unresolved step is obtaining enough useful global
information from N to reach the true factor sum at a competitive cost.

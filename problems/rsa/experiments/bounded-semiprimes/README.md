# Generated semiprimes: a fixed 20-bit experiment

**Dom the Developer**

The two elementary discriminant scans recovered **66 of 100** generated products
under the same 2,048-position budget. The modular filters reduced online exact square-root
checks from **81,727 to 2,729**, but the instrumented filtered scan took **1.95 times
as long** in the recorded run. Its 34 budget misses were the same as the plain
scan's. The elementary trial-division reference recovered all 100 products.

This completed experiment tests the certified-filter and shared-product components
formalized in the Lean packages. It establishes neither a new factoring algorithm
nor a practical RSA speedup. All input products have exactly 20 bits. The worker
rejects larger inputs and exposes no size, budget, or filter-tuning interface.

## Protocol and data flow

The generator forms finite pools using exhaustive elementary primality checks,
retains products with `N.bit_length() == 20`, samples without replacement using
the fixed seed `2026120207`, and shuffles before assigning case identifiers.

| Cohort | Cases | Selection rule |
| --- | ---: | --- |
| Balanced, nonclose | 40 | Distinct primes in `[512,1024)`, gap greater than 16 |
| Close controls | 20 | Consecutive primes in `[725,1024)`, gap at most 16 |
| Unbalanced | 40 | One prime in `[64,128)`, the other in `[4096,8192)` |

These deliberately selected cohorts are not a representative random RSA-key
distribution. Every product is distinct, odd, and a product of two distinct
primes. No auxiliary filter modulus divides a generated product.

The worker receives only `case_id`, `N`, and the fixed public configuration.
It runs as a copied script in a separate temporary working directory, with the
public JSON on standard input and Python isolated mode enabled. The factors,
cohort labels, and generation seed are not passed. This is an inspected data-flow
separation, not an operating-system security sandbox or a formal noninterference
proof. Ground truth is published for reproducibility after the experiment.

`protocol.json` records the public fixture and worker hashes before the run.
`results.json` is written and hashed before the parent joins the labels to form
cohort statistics. The fixed input digest is
`a43fa70659d41beabb87e3e06a9a833b7c14b79ff24042745c39d86b4be07ece`.

## Methods exercised

The plain reference enumerates even sum coordinates

\[
s_j=2\lceil\sqrt N\rceil+2j,\qquad 0\le j<2048,
\]

and tests the integer discriminant `s_j*s_j - 4*N` for exact squareness.
This is ordinary Fermat-style enumeration. A decoded pair must be integral,
proper, ordered, and multiply exactly to `N` before success is returned.

The filtered reference uses exactly the same candidate order and budget. Before
each exact square-root check, it rejects discriminants that are not squares
modulo the fixed moduli `3,5,7,11,13`, in that order. A filtered-out position still
consumes one position of the budget. Tables include the zero residue. This is a
necessary-condition filter, not a sufficient factor test.

The trial reference checks odd divisors through `floor(sqrt(N))`. It has a
different natural work unit and a complete elementary search over these tiny
inputs. Its work is not silently available as a fallback to either scan.

The comparison fixes **candidate coverage**, not equal wall time or equal
bit-operation cost. Giving the filtered method 2,048 exact-square calls would
give it a different candidate budget and answer a different question.

## Recorded recovery results

| Cohort | Trial reference | Plain scan | Filtered scan | Scan budget misses |
| --- | ---: | ---: | ---: | ---: |
| Balanced, nonclose | 40/40 | 40/40 | 40/40 | 0 |
| Close controls | 20/20 | 20/20 | 20/20 | 0 |
| Unbalanced | 40/40 | 6/40 | 6/40 | 34 |
| **Total** | **100/100** | **66/100** | **66/100** | **34** |

All misses remain in the totals and timings. A budget miss means no recovery
within the declared window; it does not mean that the integer is unfactorable.

| Example | Generated product | Scan outcome | Candidate positions |
| --- | --- | --- | ---: |
| `case-001`, close | `837209 = 911 * 919` | Verified | 1 |
| `case-002`, balanced | `590299 = 719 * 821` | Verified | 2 |
| `case-028`, unbalanced | `607441 = 127 * 4783` | Verified | 1,676 |
| `case-009`, unbalanced | `827201 = 109 * 7589` | Budget exhausted | 2,048 |

The last example's true sum would be reached at position 2,940, counting the first
position as one. That diagnosis is computed from the withheld factors after the
run; it is not information supplied to the worker. More generally the true
position is `(p+q)/2 - ceil(sqrt(N)) + 1`. This explains the selected close-prime
controls and the finite-window misses without changing any search parameter.

## Exact work counts and runtime observations

| Online event, over all 100 cases | Plain scan | Filtered scan |
| --- | ---: | ---: |
| Candidate positions | 81,727 | 81,727 |
| Discriminant constructions | 81,727 | 81,727 |
| Exact integer-square-root calls | 81,727 | 2,729 |
| Exact square comparisons | 81,727 | 2,729 |
| Modular reductions and matching table lookups | 0 | 161,833 |
| Returned verified answers | 66 | 66 |

Filtering removes about **96.66%** of exact square-root calls, a **29.95-fold**
reduction in that particular counter. These unlike operations are not summed
using invented equal-cost weights. The trial reference performs 24,900 trial
remainders and returns 100 verified answers. Named event counters are not a
complete count of all arithmetic or interpreter instructions.

These counts describe one 100-case pass. Including the separate 100 setup roots,
the plain and filtered scans make 81,827 and 2,829 `isqrt` calls respectively.
The whole worker invocation performs seven passes of each method.

Seven instrumented repetitions rotate the whole-method execution order.
Deterministic outputs and counters agree in all seven. For each repetition the
reported batch subtotal is the sum of measured setup, online, and answer-check
phases, plus fresh table construction for the filtered method only.

| Method | Median batch phase subtotal | Observed range | Per input, same batch |
| --- | ---: | ---: | ---: |
| Trial reference | 1.704 ms | 1.516–2.137 ms | 0.0170 ms |
| Plain scan | 24.777 ms | 24.049–26.491 ms | 0.2478 ms |
| Filtered scan | 48.360 ms | 47.315–54.342 ms | 0.4836 ms |

These are measurements of this simple Python implementation **including event
instrumentation**, not an optimized implementation benchmark or a bit-complexity
bound. They exclude interpreter startup, JSON I/O, output-record assembly, and
parent audit work. The separate full worker-process wall time was 615.390 ms for
all three methods over all seven repetitions, including process/I/O overhead.
No statistical confidence interval or large-input extrapolation is claimed.

### Construction, setup, verification, and storage

The resource ledger keeps phases and unlike work units separate:

| Phase or storage item | Recorded scope |
| --- | --- |
| Fixture generation | 4,672 primality calls, 57,947 trial remainders; 9.402 ms, outside recovery |
| Reusable table construction | 39 root-residue reductions, 39 enumeration assignments, 39 Boolean cells; median 0.006099 ms |
| Per-method setup | One `isqrt(N)` per input; 100 setup roots per batch, separate from online counts |
| Online work | Event vector above; per-case stage counters in `results.json` |
| Returned-answer verification | 66 multiplication checks per scan; 100 for trial division |
| Parent label join/check | 232 recovered outputs checked; 0.550 ms, outside worker timings |
| Table container storage | 592 measured Python shallow container bytes; shared Boolean objects excluded |
| Worker peak storage | 14,208 KiB whole-process RSS before serialization, including stored experiment records |

The global square-residue tables depend only on the five fixed test moduli, so
their construction is reusable across this batch of different `N`.
There is no N-dependent index credited as reusable across products.
The recorded `table_writes` counter counts enumeration assignments; it excludes
the initial filling of the 39 cells with `False`. Construction timing includes
both initialization and enumeration.

For the first shuffled input (`837209`, a close control), all methods succeed.
Median preparation-inclusive phase subtotals for this first input are 0.030034 ms
for trial division, 0.003205 ms for the plain scan, and 0.012287 ms for the filtered
scan. The filtered value includes constructing all five tables. These are fresh-
table costs inside an already-running Python process, not cold process-startup
latencies. Per-input batch averages amortize that construction over exactly 100
inputs, including failures. Per-phase medians need not sum to the median of their
totals. Only the first repetition retains individual case timings; later timing
aggregates cannot be independently reconstructed from per-case observations.

## Shared-product component audit

`shared_product_check.py` checks the four fixed rows `(1,12)`, `(3,4)`, `(4,3)`,
and `(12,1)` at the same 64 public free coordinates for each generated input.
Every row has product 12. It compares complete Boolean output arrays with and
without reusing identical discriminant tests; all cache access and output
reconstruction events are reported separately in `component_receipt.json`.

All **25,600 Boolean outputs** agree, including false entries. The naive arm
makes 25,600 discriminant constructions and predicate `isqrt` calls; the shared
arm makes 6,400 of each. The shared arm also performs 25,600 cache lookups, 6,400
stores, and 25,600 output writes. There are 19,200 cache hits. Each input gets a
fresh dictionary, with a peak of 64 cached entries; these counts are not memory
in bytes. The common coordinate setup has 100 further `isqrt` calls and 6,400
coordinate constructions, reported separately. No runtime comparison is made
for this component.

This component check does not decode factors, select different row coordinates,
or extend a search window. Equal products share `s*s - 4*a*b*N` only at the same
`N,s`. A separate negative control demonstrates that different rows retain
different weighted coordinate maps and can have different pullback membership.
A reduction in repeated identical calls is not a measured end-to-end recovery
speedup.

The separate negative control uses target `N=15` and supplied candidate `(2,7)`,
whose product is 14, so it is not a true factor pair of the target. Rows `(3,4)`
and `(4,3)` both have product 12 but map this candidate to coordinates 29 and 34.
Their discriminants are 121 and 436, giving different exact-square decisions.
This is a concrete failure of identifying row pullbacks merely from equal
coefficient products; it does not contradict preservation of genuine solutions.

## Connection to the Lean results

- [ArithmeticCertificates.lean](../../lean/RSA/ArithmeticCertificates.lean): a
  certified square-residue predicate preserves every genuine integer square;
  row pullbacks and supplied block certificates have explicit premises.
- [SharedSignature.lean](../../lean/RSA/SharedSignature.lean): equal coefficient
  products share tests at the same free coordinate.
- [CoverageCore.lean](../../lean/RSA/CoverageCore.lean): decoding validates supplied
  row coordinates; full-family recovery has coverage hypotheses. The present
  budgeted elementary scan does not execute that full family.
- [ReuseAccounting.lean](../../lean/RSA/ReuseAccounting.lean): construction and
  per-query charges remain distinct; declared weights are not automatically
  measured runtime or bit operations.

The Python experiment is independently checked arithmetic. It is not extracted
Lean code and is not itself kernel verified. No Lean proof source was changed
for this experiment.

## Independent verification result

The checker completed **1,449,957 explicit checks with zero failures**. It
reconstructed all 300 retained method records and their counters without importing
or executing either experiment program. Exact-square membership was reconstructed
from a complete bounded set of integer squares, independently of the worker's
per-position `isqrt` tests. Prime eligibility, selected pools, the seeded fixture,
public bytes, hashes, cohort summaries, and timing-summary arithmetic also agree.

Across all **204,800 declared window positions**, including positions after early
answers, the checker performed 1,024,000 modular-membership checks. All 66 exact
square positions pass every filter and decode properly. There are 6,317 full-window
filter survivors, of which 6,251 are not exact squares. This full-window audit is
separate from the worker's 81,727 visited positions and 2,729 exact-square calls.

The receipt records current hash consistency and reproducibility; it is not an
independently timestamped commitment to execution chronology. The protocol pins
the worker and inputs, while the verification receipt also hashes the current
generator and independent checker.

## Files and reproduction

- `inputs.json`: public fixture; `ground_truth.json`: separately retained labels
  and generator receipts.
- `protocol.json`: fixed input/source hashes, cohort sizes, and budget.
- `results.json`: all 300 method/case records and seven timing repetitions.
- `summary.json`: cohort totals and timing arithmetic after labels are joined.
- `verify_results.py` and `verification.json`: independent arithmetic replay,
  full-window filter soundness checks, hash checks, and coverage diagnostics.
- `shared_product_check.py` and `component_receipt.json`: separate common-coordinate
  sharing audit and negative control.

From this directory, `python3 verify_results.py` checks the recorded recovery
artifacts without rerunning their timings. `python3 shared_product_check.py`
replays the component audit. `python3 run_experiment.py` regenerates the same fixed
inputs and reruns the worker; it replaces measurement artifacts, so timings and
their content hashes will change. It supplies no command-line options for larger
inputs or parameter sweeps.
The runner rejects Python's `-O` mode so its assertion-based verification cannot
silently disappear. The independent checker and component audit use explicit
checks that remain active under optimized Python. The runner's guard was added
after the recorded normal-Python run; it changes neither the fixture nor worker
execution.

## What this result decides

The filters are sound mathematical exclusions, and sharing identical tests removes
redundant calls. The first fixed recovery experiment provides no runtime advantage
for the modular filters and no additional candidate coverage. Close-prime successes
are an expected consequence of the elementary scan's geometry. The remaining
mathematical obligations are a justified construction of sufficient coverage from
public data, and a cost bound covering construction, evaluation, verification, and
storage together. Neither obligation is discharged by having fewer exact-square
calls on these toy inputs.

# Fixed synthetic N-only recovery benchmark

By **Dom the Developer**. December 2, 2026.

## Status and domain

This package freezes inputs and a prospective measurement protocol. Its
dataset generator and verifier perform no recovery calls; the timing runner
is a separate tool. All inputs are generated synthetic products below
`2^32`; there is no external-target or arbitrary-N command line interface.

`dataset.json` contains the exact inputs. `expected.json` contains the
generating factors in a separate file for verification. The generator uses
trial primality through 65,535. The independent verifier uses an Eratosthenes
sieve and checks every product, factor size, primality, ordering, case
identifier, and partition boundary.

| Partition | Domain | Cases |
|---|---|---:|
| Control | Every distinct pair of odd primes of the same factor bit length, 3 through 10 | 4,042 |
| Train | 25 fresh products at each exact product width 24, 28, 32 | 75 |
| Test | 100 fresh products at each exact product width 24, 28, 32 | 300 |
| Total | All products are distinct across all partitions | 4,417 |

The complete small domain reproduces the preceding experiment's input/factor
digest `0d4271b55f57a639fb78ecb4bcf022dd8cdad4b883d664fe06670635fec2b899`.
Small controls reach the actual product 1,040,399, which has 20 bits.

The new sampled test groups have these **actual**, verified bounds:

| Exact product bits | Factor bits | Test cases | Smallest N | Largest N |
|---:|---:|---:|---:|---:|
| 24 | 12 | 100 | 8,420,107 | 15,823,259 |
| 28 | 14 | 100 | 134,392,309 | 256,959,379 |
| 32 | 16 | 100 | 2,169,420,683 | 4,134,093,077 |

The largest input in the entire package is **4,134,093,077**, case
`test-w32-023`, with bit length **32**. A nominal storage limit or maximum
allowed width must never be reported as the largest tested input.

## Generation and separation

The seed is `2026120231`. A versioned SHA-256 counter sampler has separate
streams for every role/width pair. Rejection reduction produces bounded
indices; two distinct equal-width primes are selected, and products are
rejected if duplicated or not exactly the requested bit width. The choice
of cases uses no solver outcome. Exact integers and source hashes are saved,
so results do not depend on reproducing a language library's random stream.

The 4,042 controls and 75 training cases may be used for development and
threshold tuning. Freeze all algorithm, adapter, and relevant dependency
source hashes before evaluating the 300 held-out test cases. If test
outcomes are used to modify a variant or choose its thresholds, that set
becomes development data; a new disjoint held-out set and a new versioned
receipt are required for a fresh hold-out claim.

Expected factors are for correctness checks only. They must not select
methods, initialize a search, choose a prefix, populate a candidate list,
or create cached answers. Training does not authorize memorizing generating
factors. General prime tables or residue tables are allowed only when
generated independently of the answers and their construction/storage costs
are accounted for.

## Callable contract

The timed callable is:

```python
solve(N: int) -> tuple[int, int] | None
```

Only the integer `N` is passed. Do not pass the case identifier, partition,
expected factors, factor gap, chosen prefix, or dataset row. A successful
result has descending factors `p > q > 1` and `p*q == N`.

The measured call includes its N-range checks, width derivation, per-input
setup, traversal, final nontriviality/range and product verification, and
result construction. The fixed-domain check must reject inputs outside the
supported synthetic cap. Dataset generation and loading are harness work
and are outside this call. Independent benchmark validation checks the
returned factors against the answer record and the independently verified
prime domain after timing; it is recorded separately. That outer validation
does not replace the product check inside the timed kernel.

Where supported, diagnostics use a separate untimed call:

```python
stats: dict[str, int] = {}
answer = solve(N, stats)
```

The diagnostic answer must agree with the timed answer. Counters must not
change the mathematical search or stopping rule. Run this diagnostic pass
after the timed pass. Record every named counter and its definition, including
setup and rejected work; do not report only successful candidate checks.
For example, an affine solver may count prefixes constructed, boxes visited,
count queries, witness queries, and exact product checks. A square-based
solver may count square tests, grid increments, and residue-filter work.
Counters with different meanings are not interchangeable operation units.

The published legacy implementation returns `(factors, work)`. An adapter
may return `legacy(N)[0]`, but its timing still includes the original
instrumentation and dictionary allocations. Label it **instrumented legacy**.
Prefer also reporting an algorithmically equivalent uninstrumented legacy
control, with the same bounds, traversal order, pruning, and success check.
Do not attribute a gain caused by removing instrumentation solely to a new
mathematical method. If the old 20-bit input cap is extended, name and hash
that adapted baseline separately from the unchanged published program.

## Interleaved repeated measurements

The default measured experiment uses seven repetitions per case and
`time.perf_counter_ns()` around one complete `solve(N)` call. Preserve every
raw duration. Do not subtract empty-loop overhead, select a best repetition,
or discard a slow successful invocation. If the final runner selects a
different repetition count using training measurements, freeze and record
that choice before the held-out run.

Use an independent deterministic schedule seed, `2026120232`. For each
repetition, permute the cases deterministically. For each case, run all
frozen solvers adjacent to one another, rotating solver order across
repetitions from a seeded initial order. Keep positions as balanced as the
chosen repetition count permits. Running an entire old-method batch before
an entire new-method batch is not an interleaved comparison.

Warm-up is confined to development cases. Record the exact warm-up calls.
Do not cache per-N answers. N-dependent setup, residues, and indexes are
recomputed within the measured call unless a separately declared amortized
workload explicitly charges their construction. General input-independent
preparation may persist in warm runs, but its cost and size are reported.

Use the same garbage-collection policy, process environment, and workload
conditions for all solvers. Record the Python version and implementation,
platform, CPU description if available, timer resolution, repetition count,
schedule seed/order, source hashes, and process/collection policy. Avoid
running competing benchmark workers concurrently. Time or resource limits
must be chosen on training inputs and frozen before testing. A failure or
timeout remains in the results; successful-subset summaries cannot be
reported as the whole benchmark.

## Summaries and matched comparisons

For each `(solver, case)`, first compute the median of its measured
durations. Within each distinct-case group, report:

1. The median of these per-case medians.
2. The nearest-rank 95th percentile: sorted index `ceil(0.95*n)-1`.
3. The largest per-case median, with its exact N, case identifier, and
   actual bit length.
4. The largest single measured invocation separately, with its case and
   repetition; this statistic is particularly sensitive to scheduling noise.

Group small controls by factor bit length and report each group's actual
product-bit range. Group fresh held-out tests by exact product bit length.
Keep training and test summaries separate. Do not combine all 4,417 cases
into a headline median dominated by the 4,042 smaller controls.

Compare methods on the same cases using their per-case medians. A ratio of
group medians differs from the median of per-case speedup ratios; identify
which statistic is shown. Include absolute timings and failures. These
measurements establish performance on a finite synthetic workload; they
do not establish an asymptotic complexity or a result at larger widths.

## Cold calls, preparation, and memory

The default cold panel consists of `test-w24-001`, `test-w28-001`, and
`test-w32-001`, with seven fresh processes per case and solver. Freeze any
change to this panel or repetition count before evaluating it. This is a
setup-cost panel, not a substitute for the 100-input tail distribution at
each width. The harness chooses a fixed case identifier and passes only N
across the solver boundary; it need not expose an arbitrary-target CLI.

Record process/startup wall time, module-import time, explicit
input-independent preparation, solve time, and independent verification
time. State any phase that cannot be separated. Report first-answer cost
as well as warm solve cost.

For each reusable table or index, record its generation method, source/data
hashes, generation time, logical entries and bytes, and available allocation
measurements. A literal table contributes program/import storage. An
offline-generated table still has an offline construction cost. Arithmetic
scratch space is additional. A trace started after preparation does not
measure total preparation-plus-query peak memory; label its measurement
window explicitly. Use a separate untimed run for intrusive memory tracing.

For a declared batch of Q queries, an amortized summary may report
`(setup + sum(solve) + sum(verification)) / Q`. State whether process startup,
imports, and offline construction are included. A warm query measurement
must not be presented as a first-answer measurement.

## Required result receipt

The runner's result artifact must include the following information:

- Hashes of the input dataset, expected answers, and this protocol.
- Solver, adapter, dependency, and frozen-configuration hashes.
- Machine/timer metadata, preparation costs, and cold-call accounting.
- Raw per-invocation timings, exact returned answers, and independent
  correctness checks.
- All separately collected diagnostics, with counter definitions.
- Group summaries reproducible from the raw records, including failures.
- A second source-hash check after the run to detect mid-run source changes.

The runner is intentionally not implemented in this dataset package. It is
assembled separately after the competing variants and adapters are frozen.
Its receipt records actual repetition counts and any explicitly declared
departures from these prospective defaults. The dataset verification
receipt's `solver_runs: 0` describes that verifier only; it does not claim
that a subsequently run benchmark has performed no recovery calls.

## Reproduction and integrity

The scratch package uses Python's standard library only and can be checked
from any working directory:

```sh
python /path/to/benchmark/generate_dataset.py
python /path/to/benchmark/verify_dataset.py
```

Generation is deterministic. The generator writes the fixed input and answer
files beside its source. The verifier checks all 4,417 cases independently
and writes `dataset-verification.json`; it performs no recovery call.
Published wrappers redirect these fixed outputs to the repository's
`problems/rsa/artifacts/reverse-route-speed/benchmark` directory while
preserving the frozen generator bytes and dataset hash. From the repository
root, use:

```sh
python problems/rsa/code/reverse-route-speed/generate_dataset.py
python problems/rsa/code/reverse-route-speed/verify_dataset.py
```

The publication package manifest records their source hashes and port
provenance. All published paths in that manifest are relative to the
repository root.

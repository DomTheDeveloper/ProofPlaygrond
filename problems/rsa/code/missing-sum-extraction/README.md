# Missing-sum extraction: replay and bounded factor solver

This directory accompanies the uploaded six-script experiment archive and adds
an exact streaming implementation built from the RSA directory's existing
prime-square, dyadic, and progression screens. The solver is
[`../atlas-maps/sum_extraction.py`](../atlas-maps/sum_extraction.py); it does not
receive prime-factor labels. Passing a modular screen is never called a
factorization.


## Integrated factor search

With `atlas-maps` on the Python path:

```python
from geniustree import solve
from solve_factor import FactorPlan
answer = solve(47897, factor_search=True, factor_plan=FactorPlan())
assert answer["pair"] == (211, 227)
```

An explicit `factor_plan=FactorPlan()` selects this finite factor-search
portfolio instead of the current upstream atlas profile. It stops on the first independently verified proper pair.
It tries exact cheap divisions/squares, a few direct Fermat probes, public sum
windows, public odd-multiplier windows, and a separately time-bounded p−1,
Lucas p+1 and ECM portfolio. All search inputs are N, public configuration and
optional public windows; no factor labels or private ratio hints are accepted.
The current upstream profile and its existing HH/recovery options remain available when no explicit FactorPlan is supplied.

`FactorPlan` in `../atlas-maps/solve_factor.py` declares the block/square caps,
window policy, multiplier list, lift settings and smoothness time allowance.
Pass it as `factor_plan`; pass public interval pairs as `factor_windows`, and
an existing `StreamingIndex` as `factor_index` when reusing construction. The
actual supplied index configuration is recorded even when it differs from the
plan's constructor defaults. An unknown result retains every attempted stage
and the global remaining budgets. Complete exhaustion of selected windows is
not a global factoring or primality conclusion.

CLI: `python problems/rsa/code/atlas-maps/geniustree.py N --factor-search`.
Use `--factor-max-blocks`, `--factor-max-squares`, `--factor-window-bits`,
`--factor-window-count`, `--factor-multiplier-max`, `--factor-multiplier-steps`,
and `--factor-smoothness-seconds` to declare the work. A smoothness time limit is
cooperative between bounded arithmetic batches; subprocess cleanup can add a
small overrun. Every observed phase time is retained.

[Completed results and reproduction](../../artifacts/missing-sum-extraction/solver-progress.md)
· [Complete new proofs](../../artifacts/missing-sum-extraction/solver-proofs.md)
· [Original replay](../../artifacts/missing-sum-extraction/README.md)

## Public API and result meanings

```python
from sum_extraction import StreamingIndex, balanced_sum_interval, extract_sum

shared = StreamingIndex()
N = 10403
low, high = balanced_sum_interval(N)
answer = extract_sum(N, low, high, shared=shared,
                     max_blocks=4096, max_squares=100000)
assert answer['pair'] == (101, 103)
```

`balanced_sum_interval` derives
`ceil(sqrt(4*N)) <= s <= floor(sqrt(9*N/2))` from the explicit promise
`1 < q <= p <= 2*q` and `N = p*q`. The program does not infer that ratio promise
from N. `extract_sum` itself also accepts any declared inclusive sum interval.
For odd N it tests even sums; its filters are valid for arbitrary odd factors,
not just prime factors.

- `factor`: `1 < q <= p`, the sum lies in the requested interval, and `p*q == N`
  have been checked exactly. This certifies a proper split, not primality of both
  factors for an arbitrary input.
- `exhausted`: every possible proper split with its sum in the stated interval
  has been excluded. This is not a global primality conclusion.
- `unknown`: a public block or exact-square budget was exhausted.
- `unsupported_even`: N is even and the cheap split `2*(N//2)` is not in the
  requested interval. No interval exclusion is asserted for this case.

`max_blocks` counts screened blocks, each containing at most `shared.width`
projected half-sum positions. `max_squares` counts exact discriminant tests, including the optional direct warmup (`direct_squares=1` by default).
`None` removes the corresponding cap. Small-prime divisions and the final
multiplication check are separate public work and appear in elapsed time.

`covered_sum_through` is a conservative exact excluded prefix whenever no
factor has been returned. In the initial contiguous block it can advance to
just before the next untested candidate. In the progression stage it advances
only after every lane in a slab has finished. It deliberately does not count
partially screened later slabs as an excluded contiguous interval. For an
unsupported even input it is `sum_low - 1`.

## How streaming changes the upload

The upload's `sieve_strategy` constructs `numpy.arange(L,U+1)` and masks the
whole interval before checking any candidate. Its array memory grows with the
interval width, despite its “segmented” label. The new solver:

1. Reuses the existing packed `HalfSumIndex`, including sparse prime-square
   lifts and the all-power dyadic conditions.
2. Checks a charged direct Fermat candidate, then screens one initial contiguous
   block, so close pairs can return before traversing the rest of the interval.
3. Retains the old CRT progression prefix and, for sufficiently large planned
   scans, compares it with eight candidates selected from lane-feasible subsets
   of the existing prime-square screens through 23. Public estimates rank the
   subsets; exact block/cell counts choose the materialized winner.
4. Screens bounded slabs of progression lanes and immediately verifies their
   survivors. It retains no full-interval array or survivor list.
5. Rechecks every accepted pair using integer arithmetic of arbitrary size.

The byte index and lane count remain bounded independently of N for the fixed
configuration. Search time still depends on how much of the interval is visited.
No polynomial-time factoring claim follows from streaming or packing.

The default shared index has width 4096 and at most 256 lanes. It uses odd
primes 3 through 97, with the RSA directory's sparse prime-square screens.
The optimized 4K index has 590,993 serialized bytes and a 745,079-byte
measured Python object graph in the new comparison; the earlier replay used
589,608 serialized bytes. `StreamingIndex(width=16384)` is the measured faster
configuration for large complete windows, at a larger retained index size. Serialization and
object-size diagnostics are timed separately from constructing the index.

## Optional higher local powers

```python
shared = StreamingIndex(dyadic_bits=10, triadic_power=5)
```

This optionally builds reusable square-membership tables modulo `2**10` and
`3**5`. During N-specific setup it constructs exact admissible half-sum rows
`a*a - N` square modulo those powers. It considers those rows alongside the
baseline progression prefixes, always retaining the baseline as a candidate.
It selects the prefix with the fewest planned blocks, breaking ties by projected
positions. Extra setup is included in the query's `setup_ns`; the stronger
screens are not treated as free oracle information.

The extra dyadic row is useful when `N % 8 == 1`. For the concrete unit residue
N = 1, 48 of 1024 half-sum classes survive the exact `2**10` square test, whereas
the existing all-power dyadic condition admits one quarter of half-sum positions.
The higher local condition is stronger than that particular family of power-sum
congruences. It still does not identify the true integer sum.

`benchmark_lifts.py` freezes a separate 72-input corpus, with 24 actual 64-,
72-, and 80-bit balanced semiprimes. The 4096-block cap gives baseline recoveries
24/24, 21/24 and 5/24; the optional dyadic prefix gives 24/24, 22/24 and 5/24.
The dyadic-plus-triadic variant has the same recovery counts on this corpus.
This is a bounded experiment, not an asymptotic improvement. The raw operation
counts, per-input outcomes, extra setup, input labels and timings are retained
in `lift-ablation.json`. A single shared-host timing pass does not establish a
stable runtime advantage for the higher-power policy.

## Correctly accounting for CRT meet-in-the-middle

`crt_extract(N, L, U, mode='join')` uses two CRT residue lists balanced by
cardinality. Let their sizes be A and B and their coprime moduli be M_A and M_B.
After scaling each list to its contribution modulo M = M_A*M_B, one list is
sorted. For each element of the other list, binary searches select contributions
whose sum modulo M lies in the requested interval. The implementation explicitly
handles wraparound and intervals that cover more than one period.

For interval width below M, the join uses
`O(B log B + A log B + K)` arithmetic/comparison operations after building the
lists, where K is the number of compatible sums actually emitted. Each of those
K outputs still requires an exact discriminant test if the interval is fully
searched. For intervals spanning t full periods the repeated lifts are also
charged. The memory `O(A+B)` is not a time bound `O(sqrt(A*B))`: the output term
can dominate. The code does not claim the upload's `2**(0.205*b)` time estimate.

`mode='scan'` instead visits the A-compatible arithmetic progressions and checks
membership in a B-residue hash set. `stop_on_factor=False` makes both methods
enumerate their whole declared survivor set, allowing exact output-count
comparisons. These two modes use the same partition and tables. The separate
`uploaded_mitm` benchmark runs the unchanged uploaded method, which balances
modulus products and stops at its first verified split.

On the three tiny uploaded cases, the sorted join is slower than the common-
partition progression scan; setup dominates. That unfavorable result is included
in the data. The join is useful for auditing the missing output term and for
intervals where the scan visits many locally impossible positions; it is not
adopted as the default factoring policy.

## Reproduction and measurements

```sh
python problems/rsa/code/missing-sum-extraction/check_extraction.py \
  --output problems/rsa/artifacts/missing-sum-extraction/improvements/checks.json

python problems/rsa/code/missing-sum-extraction/benchmark_extraction.py \
  --original-dir problems/rsa/code/missing-sum-extraction/original \
  --corpus problems/rsa/artifacts/missing-sum-extraction/original-replay/seeded_corpora.json \
  --output problems/rsa/artifacts/missing-sum-extraction/improvements

python problems/rsa/code/missing-sum-extraction/benchmark_lifts.py
```

`benchmark_extraction.py` extracts the upload's function definitions and constants
with Python's AST without editing them or executing its top-level benchmark loop.
Every solver receives N, interval endpoints, public budgets, and any shared
index. The input prime labels are used only to generate the corpus and compare a
returned pair after the solver finishes.

The principal comparison uses exactly the 11 original `extract.py` inputs, all
210 original coverage inputs, the three original MITM inputs, and 108 fresh
24–64-bit inputs with their actual bit lengths enforced. The streaming solver
recovers all 332 declared synthetic trials (331 distinct products; the uploaded
coverage and MITM corpora share one product). The full-array and Fermat comparison
runs use the same 11 uploaded extraction inputs. Each method is run in three
fresh sequential worker processes, with complete per-input times and results.
Original script startup/import time is outside the query timing; reusable index
construction is separate and must be included in a cold query or amortized
across explicitly declared queries.

In the final three-worker run, the largest uploaded balanced example has an
actual 47-bit N. Its per-input medians are 157.416 ms for the uploaded whole-array
sieve, 0.113791 ms for the warm streaming query, and 33.615 ms for the upload's
Fermat baseline. The approximately 1,383-fold warm comparison is against that
specific full-array implementation, and combines streaming/early stopping with
stronger existing prime-square screens. It is not a scaling law.

The streaming index construction median is 15.527 ms, and its automatically
executed serialization/object-size diagnostics add 3.139 ms. The median of the
observed constructor totals is 18.666 ms. Charging that constructor to the
47-bit query gives an accounting total of 18.780 ms, approximately 8.38 times
faster than the uploaded sieve on this example. This is the sum of the measured
constructor and warm-query medians, not a separately timed cold invocation.
Amortization must divide the **whole** observed constructor, including these
mandatory diagnostics, by the number of actual queries.

In that original replay, Fermat was faster on the close-prime examples. The
completed follow-up adds charged direct Fermat probes before residue setup and
measures their improvement separately; the historical comparison above remains
unchanged. See the linked solver-progress report for the current implementation.

All source hashes, input hashes, seeds, Python/host metadata, timings, and raw
outcomes are in the companion artifacts. Process RSS includes the interpreter,
imported modules, the index, retained benchmark records, and process-launch
high-water effects. It is not an isolated per-query allocation measurement.
Use the reported index payload/object sizes and the streaming working-space
bound when comparing algorithm memory; do not interpret RSS as only the sieve.

## Six-part cost record

The model uses arbitrary-precision Python integers and packed integer bitsets;
there is no assumption that b-bit N fits one hardware word. Let C be the number
of blocks actually screened, w the block width, k the number of prime screens,
J the number of retained progression lanes, R the exact candidates tested, and
b = max(bit_length(N), bit_length(abs(LOW)), bit_length(abs(HIGH)), 2), since
the API accepts arbitrary interval endpoints. Let A(b) conservatively bound one exact multiplication,
division or square-root operation, for example `O(b**2 * log(b+1))` with
schoolbook arithmetic. Fixing the prime base, w and lane cap makes index build
and payload constants with respect to b, not with respect to these parameters.

| Field | Implementation and interpretation |
| --- | --- |
| T_build | For the actual constructor, `StreamingIndex.build_ns + diagnostics_ns`, measured once. The two components are recorded separately: packed screen/optional QR construction, then automatically executed serialization and object sizing. Every cold run pays both. |
| T_setup | `setup_ns`: public bounds, small-prime divisions, row selection, prefix planning and optional higher local rows. For fixed base and lane cap it is polynomial in b; explicit higher rows require their modulus-many membership tests. |
| T_online | `online_ns`: candidate-block production, packed filters and traversal, excluding separately timed exact checks. A conservative bound is `O((C+1)*k*(w+A(b)) + (C+1)*J*A(b))`; the implementation usually does much less because it stops empty masks early. C may be exponential in b. |
| T_verify | `verify_ns`: exact discriminant, parity and multiplication checks; `O(R*A(b))`, plus the explicit cheap split check when applicable. |
| S_index | Serialized index bytes and deduplicated Python object-graph bytes; optional lift table sizes are added explicitly. |
| S_peak | Observed Linux process `peak_rss_kib` plus the algorithmic working-space description: index, O(J) lane records with b-bit endpoints, O(k) prepared rows and one w-bit working mask; no O(interval width) array. Optional higher lifts additionally materialize O(2^dyadic_bits + 3^triadic_power) temporary small-modulus row entries before applying the lane cap; omitted lifts contribute zero. |

The six fields must be read together. A very small number of surviving exact
square tests does not make all candidate generation and setup free. Amortized
cost over Q queries is `T_build/Q + mean(T_setup + T_online + T_verify)`, where the actual constructor includes its automatically executed diagnostics;
the raw measurements also disclose those diagnostics separately.

The branch also checks compatibility with the subsequently merged [Residue Engine](../residue-lifts/) using `check_residue_engine.py`. Ten common-predicate intervals match, including large public inputs.

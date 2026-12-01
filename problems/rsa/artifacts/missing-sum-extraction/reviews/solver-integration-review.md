# Independent solver integration review

## Outcome

The reviewed integration preserves the public-input boundary, shares the stated
block/square budgets, stops after a verified proper split, and accounts for
component phases without charging the same elapsed interval twice. No functional
factorization or interval-coverage defect was found. This is a reasoning review;
its finite checks and measurements are separately retained in the referenced
JSON records. No new challenge search was run during this final review.

The exact source bytes reviewed are identified in the table below. Later source
changes should be compared against this snapshot rather than assuming that a
review of one file hash applies to every subsequent revision.

## Public inputs and early termination

`geniustree.solve(..., factor_search=True)` dispatches before the older profile
pipeline. The search accepts N, public configuration/intervals, and reusable
indices; it has no argument for true factor labels. Synthetic labels are kept in
the external harness. Caller-supplied windows remain explicit inputs and are not
represented as facts inferred from N.

Each successful component is followed by a proper positive-pair/multiplication
check in the central finalizer, after which the function returns immediately.
The multiplier wrapper additionally checks its scaled product, sum-window guard,
proper gcd with N and final product. A miss is unknown overall, not a primality
result. The automatic balanced-region windows carry no inferred balance promise.

## Budgets

Direct Fermat probes increment the common square counter. Sum-window calls
receive the remaining global block and square budgets; their redundant direct
probes are disabled by `direct_squares=0` after the wrapper's direct stage.
Multiplier calls receive the remaining pools and enforce their per-multiplier
cap inside them. There is no reset between these search stages. Preflight small
divisions and perfect-square detection are explicitly available even when search
budgets are zero. The independent smoothness/curve portfolio has its own stated
seconds allowance and reports its attempts; it is not silently charged as sum
coverage. Remaining block/square budgets are reported on both factor and miss
returns.

## Phase timing and memory

The wrapper charges actual new StreamingIndex construction, including automatic
serialization/object-size diagnostics. A caller-supplied streaming index has zero
new construction charge. Each component's setup and exact-verification durations
are added once. The wrapper's online time is the residual elapsed duration after
those phases, retaining imports, dispatch and traversal. Output serialization is
outside the query timer. The smoothness component reports whether its separate
index is newly built or reused, and only a newly incurred build is added.

RSS is a process high-water mark; child-curve memory is retained in its component
record. Working-space statements must include optional full local-row and
prefix-proposal temporaries, along with retained per-window output records.
When block width is varied, bit extraction for each survivor also costs work;
the conservative parameterized bounds in `../solver-proofs.md` include it.
The ordinary schoolbook exact-arithmetic bound used there is
`A(b)=O(b^2 log(b+2))`, with b including target and endpoint sizes.

## Corrections made after initial review

- `FactorPlan.validate` now includes dyadic and triadic settings in its exact
  integer-type guard; floating-point lift settings can no longer pass validation
  and subsequently fail at a bit shift.
- The result records the active supplied index's actual block width, prime base,
  lift exponents, lane cap and optimization settings, so plan defaults are not
  confused with a different reused index.
- Small preflight divisions and remaining global budgets are explicitly reported.
- Wrapper sum-window calls disable duplicate direct probes after the wrapper's
  own direct stage. Multiplier direct probes concern distinct scaled products
  and remain part of their component's shared square-test budget.

## Correctness evidence and version boundary

`../multiplier-checks-v2.json` passed 249 small odd input cases, 48 budget cases
and 198 shifted-window cases. Its wrapper and engine dependency hashes match the
current frozen sources checked below. Its favorable synthetic controls recovered
12/12 deliberately near-rational products, versus 0/12 for ordinary narrow windows;
independent balanced controls recovered 0/12. Large synthetic factors use
`nextprime` without separate primality certificates; exact divisor products are
fully checked.

`../multiplier-extension.json` records 868/868 completed shifted multiplier
windows on 28 archived targets, 94,021 packed blocks, 1,108 exact checks, no
factor, and 2.635092309 summed query seconds. Those times exclude reusable index
construction and output serialization, are one shared-host observation, and do
not imply a general factoring runtime. Its complete recorded dependency hash set
also matches the frozen sources. Each exclusion concerns its own kN window.

The initial record is preserved byte-for-byte as
`../multiplier-checks-initial.json`; its exact wrapper snapshot is
`code/missing-sum-extraction/baselines/multiplier_search_v1.py` within RSA.
That snapshot's SHA-256 equals the original record's `source_sha256`. The initial
record did not capture all engine dependency hashes, so it is historical evidence,
not a claim of complete source-provenance equivalence to the final v2 run. No
original measurements were rewritten to match later source code. The original
snapshot is a baseline, not the active imported API; its original relative import
layout can be supplied with an explicit atlas-maps PYTHONPATH when replaying it.

## Historical overlap

The extension embeds the inspected `run_weighted.py`, `weighted.cpp` and two
stored summaries from `experiments/rsa-280/audit.zip`. The archive's k=1..262144,
8192 consecutive sum centers correspond, for odd k,N, to exactly 4096 half-sum
positions. The initial Python pass reached offset 2^20-1 for odd k<=63. The final
extension starts at offset 2^20 and uses k=3,5,...,63, avoiding those particular
prior windows. Other transformed-coordinate archives may overlap subsets; no
claim is made that all original-N search regions are globally disjoint. No new
replay of the full historical C++ campaign was performed for this review.

## Reviewed source identities

| Repository path | SHA-256 |
|---|---|
| `problems/rsa/code/atlas-maps/solve_factor.py` | `64e8f12de6f5f38c8584cff8f9df140a51c8823b0a2a630da1e8e0fc78030449` |
| `problems/rsa/code/atlas-maps/geniustree.py` | `4b6827d8e0b7651395a29aae7b583cce53522c71d14bbf094b0fa6c7bc60e7db` |
| `problems/rsa/code/atlas-maps/sum_extraction.py` | `73750f808ab248bd46a1d4d8d02da93568377494a268b67df783ef28d5e753ba` |
| `problems/rsa/code/atlas-maps/progression_fibers.py` | `08524aad581d40d9f1689b6f27f960d6c86c34a6e2b9d6a510b9e36402b92690` |
| `problems/rsa/code/atlas-maps/power_fiber_search.py` | `c724adc01fcccd0c36052b1cb569b8ef005844c157fc132dffaf4fe73ae3ea4a` |
| `problems/rsa/code/atlas-maps/power_congruences.py` | `873e156644ef959a61f913a4147c3a9e744911b6efc4f30b41e6fde41b9781db` |
| `problems/rsa/code/missing-sum-extraction/multiplier_search.py` | `4fde35800643fe89a24b6206f770e040b880aa62e43d32e2d2d1e798601bb0ed` |
| `problems/rsa/code/missing-sum-extraction/check_multiplier_search.py` | `da6d9e058d1121a5752985cddedb41e36cc2b47b5da74ca7875b2e77f3baf46c` |
| `problems/rsa/code/missing-sum-extraction/run_multiplier_extension.py` | `99f66dd37bcae93849ac4d0b474aedcc5f623fc1808fdc05a133a991763bbb91` |
| `problems/rsa/code/missing-sum-extraction/target_portfolio.py` | `584569dd17910ffff624a698113b61bc5858a467c39cf6e6fff228499d6cb86f` |

## Source-record checks

- `multiplier-checks-v2.json`: all 4 recorded source hashes match the current files.
- `multiplier-extension.json`: all 6 recorded source hashes match the current files.
- Exact v1 baseline hash matches the initial wrapper record.

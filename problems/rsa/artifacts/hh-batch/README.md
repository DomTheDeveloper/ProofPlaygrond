# Shared sieve masks and batched collisions

This directory records completed finite verification and measured workloads for the follow-up sections of [Where the Sieve Stops](../../papers/sieve-barriers/). The [paper](../../papers/sieve-barriers/paper.pdf) gives complete proofs of mask classification, coordinate normalization, the composite-ring block-product order guard, conditional collision correctness, and restricted explicit-list barriers.

## What is implemented

- [hh_batch.py](../../code/atlas-maps/hh_batch.py) shares exact predicate scans across identical or shifted masks. It stores shared group candidates and row slices; exact recovery remains charged per row-candidate incidence.
- [hh_collision.py](../../code/atlas-maps/hh_collision.py) performs actual modular collisions using packed polynomial multiplication, monic remainder trees, the block-product guard, sorted whole-modulus matching, and product gcds.
- [hh_batch_api.py](../../code/atlas-maps/hh_batch_api.py) exposes both modes through `solve(N, hh_batch=request)`. The caller supplies rows and a finite half-open window. Covering-row generation and the general large-order constructor remain external.

These are classical exact-arithmetic implementations. The ledger retains the integer-multiplication cost `M_int` and explicit operand sizes. No Python big integer is treated as a unit-cost operation. The mathematical fast-arithmetic bounds and the measured Python workloads are distinguished.

## Records

| Record | What it verifies |
| --- | --- |
| [mask-verification.json](mask-verification.json) | 64,734 raw-mask/moment cases, 64,734 affine-template cases, 8,221 correlations, and 950 stationary realizations. |
| [filter-verification.json](filter-verification.json) | Individual, raw-grouped, and aligned predicate scanners against independent local factor-pair enumeration; signed and degenerate rows; large CRT gaps. |
| [collision-verification.json](collision-verification.json) | Independent polynomial kernels, 2,016 guard cases, 600 candidate-index cases, 14 collision fixtures, exact guard products, timing and memory measurements. |
| [guard-verification.json](guard-verification.json) | A separate direct-polynomial guard implementation on 38,502 cases, with certificates checked at every prime divisor. |
| [integration.json](integration.json) | Eight default atlas outputs matching the synchronized main-branch baseline, preserved single-row behavior, new filter/collision examples, and coexistence with the power-sum and bounded-search options. |

All runs use Python 3.12.14 on Linux with the exposed Intel Xeon Platinum 8573C CPU. Each JSON states its parameters and measurement scope. Filter timings use `tracemalloc`; guard and collision timings do not, and measure memory in separate calls. Neither protocol represents an unknown-RSA benchmark.

## Measured controlled cases

The complete `N=47897, m=7, L=15` cohort has 120 raw classes and eight centered classes. Over `0 <= i < 7680`, raw grouping scans 921,600 positions and aligned grouping scans 61,552. Both expand to 230,400 recovery incidences and retain all 120 true row witnesses. The recorded shared scan is about 15.25 times faster; setup plus scan plus recovery is about 1.93 times faster. Coefficients in this cohort are constructed from `N` and public CRT parameters; factors are used separately for verification. Other engineered and 648-bit controls explicitly use known factors to select coefficients or windows.

This comparison is between predicate scanners. The original HH collision algorithm already shares a baby list. The complete centered-family formula here gives `J*phi(15)/4 = 2J` baby entries over full periods, so the scan speedup does not establish an improvement over that HH budget.

The actual two-row collision fixture recovers `100160063 = 10007*10009` through `batch_gcd`, with one group, 33 babies, two giants and guard span 127. A separate fixture recovers `47897 = 211*227` through the same polynomial-gcd route. Every returned split is checked exactly.

For the guard product at modulus `1000000007`, base `5`, and `H=1048576`, the final untraced pass took 0.075735 seconds blocked versus 0.122617 seconds linear (about 1.619 times faster). The blocked implementation was slower at the other three tested sizes in that final run. Separate traced peaks were 970,418 bytes blocked and 200 bytes linear. This is a time–memory tradeoff on a declared product computation, not a measured factoring exponent.

## Reproduce

From `problems/rsa/code/atlas-maps/`, run the following separately:

```sh
python check_hh_masks.py --output ../../artifacts/hh-batch/mask-verification.json
python check_hh_batch.py --output ../../artifacts/hh-batch/filter-verification.json
python check_hh_collision.py --output ../../artifacts/hh-batch/collision-verification.json
python check_hh_guard.py --output ../../artifacts/hh-batch/guard-verification.json
python render_batch.py
```

The verifiers print JSON when `--output` is omitted. `render_batch.py` reads these records to regenerate the paper's figure and measurement tables; it does not rerun a timing experiment. The combined paper compiles from `paper.tex` with the adjacent TeX inputs and PDF figures.

Shared precomputation is allowed and charged as `(T_build, T_setup, T_online, T_verify, S_index, S_peak)`. Amortization uses distinct products, not the number of rows or repeated queries. No general factoring lower bound, new factoring exponent, or Lean certification is claimed.

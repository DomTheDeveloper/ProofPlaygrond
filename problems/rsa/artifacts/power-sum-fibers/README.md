# What Survives the Product?

The [paper](../../papers/power-sum-fibers/paper.pdf) proves the exact unit-fiber modulus of every factor power sum, the equivalence of all forced degree tests at one odd prime to a square test modulo its square, and the corresponding two-adic result. All run data below come from generated inputs. The numeric tooth is the larger prime itself.

## Published residues

[quadratic-residues.csv](quadratic-residues.csv) contains every eligible product class modulo 1,440 for distinct primes greater than three. It gives the largest modulus and the two squared-coordinate residues. The 480 rows occupy 8,095 bytes. [quadratic-sum-u16le.bin](quadratic-sum-u16le.bin) contains the unsigned little-endian squared sum for each row, in the CSV order, in 960 bytes. For r = N mod 1440 with r mod 6 equal to 1 or 5, take row 2 floor(r/6) + [r mod 6 = 5]. Subtract 4r modulo the indicated modulus to obtain the squared gap. For the full table and the compact payload the online rule is exact on the declared domain. The implementation has a formula for the remaining product classes.

[quadratic-benchmark.json](quadratic-benchmark.json) compares four routes returning the same triple on 1,024 distinct public integers at each bit width. It contains query and verification timings, build, first answer, amortization, heap peaks and measured payback estimates. Each run screened every integer from 2 through 11,521 against the general-degree theorem. At 2,048 input bits, the specialized zero-build query took 0.98 μs, the full table took 0.58 μs with a 0.541 ms build, and the general-degree route took 6.32 μs. The 960-byte representation took 1.09 μs. These are seven-round medians, prior to the separately timed public answer comparison.

## Searches and cost records

| Data | Contents |
| --- | --- |
| [design.json](design.json) and [progression-design.json](progression-design.json) | Fixed rules, seeds, budgets and scoring for two successive holdouts |
| [contiguous-benchmark.json](contiguous-benchmark.json) · [individual inputs](contiguous-inputs.csv.gz) | Original endpoints, no residue index, seven or fourteen primes, and dense or sparse prime squares |
| [progression-benchmark.json](progression-benchmark.json) · [individual inputs](progression-inputs.csv.gz) | Same predicates in two layouts, two prime ranges, six independent product sizes, per-input setup/search/verification |
| [costs.csv](costs.csv) · [narrowing.csv](narrowing.csv) | Six-field complexity records and search narrowing per build millisecond or KiB on the common 2,048-input cohort |
| [fallback-payback.json](fallback-payback.json) | Equal-output comparisons for each search index, including real fallback on misses and estimated distinct-input break-even |
| [power-verification.json](power-verification.json) · [progression-verification.json](progression-verification.json) | Exhaustive/local checks, higher precision witnesses, rank queries, public CLI comparison and a complete worked trace |

In both designs the only public per-input parameters are N and the common factor interval for that bit width. No classifier was fitted. For each generated product the teacher's q and p are provided only to generation and scoring. Every returned pair is verified. The rate conditional on an emitted direction is reported separately from coverage over all correct-path decisions, which includes the suffix after an abstention. An input can use zero candidate square tests after building and consulting a large public residue screen.

Timings use CPython 3.12.14, a single pinned Intel Xeon Platinum 8573C core, 64-bit Linux, and a monotonic wall clock. The first benchmark took 7.115 s including 0.409 s of input generation. The second took 11.962 s including 2.135 s of generation and reading exclusions. The 512-input coverage pass for the through-97 progression variant had a warm mean of 1.095 ms, a first attempt including build of 12.603 ms, and an amortized 1.118 ms per input. The rotated 128-input timing pass gave 0.836 ms, 10.655 ms and 0.908 ms respectively. The full second experiment peaked at 54,828 KiB process RSS. The traces and independent scoring are outside the timed solver stages except for constructing the requested trace on the coverage pass. Timed L includes the solver's leaf division and product check. Timed V rechecks the public order/bounds/product for a returned pair or records the empty status. Timed reference functions have their own recorded setup, online and verification costs.

The arithmetic-progression and contiguous layouts matched on all 804 mutually indexable products per prime range, including all surviving half-sums and all midpoint decisions. On the 63–64-bit cohort the through-97 progression search reached 399 of 512 complete teeth, with 364 singleton cases; all 113 misses hit the block cap. The contiguous layout with the identical predicates reached 8. At 79–80 bits all 64 products exceeded the setup budget. Index-construction payback varies with the distribution, what counts as an answer, and the implementation. In the 32-input total-factor control, both methods used the same version of SymPy (1.14.0), with its factor cache cleared before every product in both arms. The common import is charged once to cold starts in addition to the JSON method totals.

On a separate equal-output timing run, the fallback workload achieved a paired estimated crossover of nine distinct 39–40-bit inputs for the dense seven-prime-square build versus odd trial, and one for each sparse prime layout. Among 32 fresh 63–64-bit inputs, the contiguous controls had zero hits, so neither could repay any build on that sample. The two progression layouts repaid their extra build at an estimated one input each versus the common library fallback. Pairing cancels the identical fallback work on every shared miss. The raw unpaired wall-clock estimates are published as well. Setup, ordinary timing variation and sample size affect these thresholds.

## Reproduce

From the repository root, Python 3.10+ suffices for the solvers and checks. The two SymPy baseline scripts also require SymPy 1.14.0. The benchmarks use POSIX resource accounting. Output these into a fresh directory to preserve the published timings. The last script reads the published input files directly.

```sh
src=problems/rsa/code/atlas-maps
out=$(mktemp -d)
python3 "$src/check_power_fibers.py" > "$out/power-verification.json"
python3 "$src/check_progression_fibers.py" > "$out/progression-verification.json"
python3 "$src/bench_quadratic_table.py" "$out" > "$out/quadratic-benchmark.json"
python3 "$src/bench_power_fibers.py" --raw "$out/contiguous-inputs.csv.gz" > "$out/contiguous-benchmark.json"
python3 "$src/bench_progression_fibers.py" --prior-raw "$out/contiguous-inputs.csv.gz" --raw "$out/progression-inputs.csv.gz" > "$out/progression-benchmark.json"
python3 "$src/bench_fiber_payback.py" > "$out/fallback-payback.json"
```

The individual CSV files supply all factor labels, status, candidate counts, square tests and certified/true steps. Timing fields in the second compressed CSV vary on rerun. `path_digest` in the first study and `digest` in the second omit wall-clock timing. The verification and the deterministic quadratic CSV/binary files can be checked independently.

# Actual run and prospective-protocol departures

By **Dom the Developer**. December 2, 2026.

This addendum describes the completed run in
[recovery-benchmark.json](recovery-benchmark.json) and its
[raw record](recovery-benchmark-raw.jsonl.gz). The
[prospective protocol](../../../code/reverse-route-speed/BENCHMARK_PROTOCOL.md)
is preserved unchanged, including its original hash in the dataset manifest.
This note documents deviations; it does not retroactively redefine that
protocol or claim exact adherence.

## Measurement schedule actually used

The runner validates all 75 training cases again without including them in
the final timing groups. It shuffles the 4,342 control/test inputs once
using seed `2026120232`. For each input, it makes one untimed validation and
warm-up call per method, then seven adjacent timing rounds. Method order
rotates by `(case_index + repetition) % 7`; every method occupies every
position exactly once for that input. This gives 212,758 timed calls.

Only `N` crosses the solver boundary. No per-input answers or factor data
are cached. The generating factors are used by the outer validator after
each timed call. A separate untimed diagnostic pass records work counters.
All durations are retained. The selected wheel size and kernel were frozen
using the 75 training cases before held-out timings; no held-out result was
used to retune the selected method.

## Deviations and their consequences

1. **Warm-up includes each held-out input.** The prospective protocol
   confines warm-up to development cases. The actual runner warms every
   input before its seven measurements. These are therefore explicitly
   **warm-per-input** results, not first-answer measurements or exact
   adherence to the prospective warm-up rule. The warm-up does not supply
   factors to solvers or select algorithm parameters.

2. **The cases are shuffled once.** The prospective schedule asks for a
   new case permutation each repetition. The actual runner instead makes
   seven adjacent balanced rotations for each case. This is an interleaved
   comparison with balanced method positions, but it uses a different
   schedule and should not be described as repeated independent shuffles.

3. **Startup and memory use a post hoc example.** The prospective default
   panel names three fixed case IDs. Instead, the runner chooses the
   held-out 32-bit case with the most wheel square tests:
   `test-w32-093`, `N = 2,232,008,011`. This is an illustrative setup and
   memory measurement, not the predeclared panel or a population-wide cold
   speed comparison. Each startup total includes interpreter startup,
   imports, and one complete query, measured from the parent process.
   Filesystem caches are not flushed, and those phases are not separately
   measured inside the child.

4. **Source integrity uses final hashes and separate earlier records.**
   The runner records final source hashes, but does not implement its own
   explicit before/after source-hash comparison. The selected Fermat
   kernel's earlier selection hash and the independently frozen
   affine/control hashes match the published sources. A subsequent
   independent read-only audit also matched all nine receipt source hashes,
   both dataset hashes, and the compressed and uncompressed raw hashes.
   This evidence is not a claim that the runner performed the missing
   two-snapshot check. The protocol hash is in the dataset manifest and
   verification receipt, rather than in the benchmark receipt itself.

5. **Cold parity import includes an unused wheel.** The parity control
   imports the bounds helper from `factor_pair.py`, which initializes the
   fixed table. Its search never consults that table. Cold parity-versus-
   wheel totals therefore do not isolate the table's import cost. Separate
   table decoding measurements account for that preparation operation.

The environment record supplies Python/platform/garbage-collection details
and the schedule seed. It does not provide a CPU model or timer resolution.
The measurements describe this execution environment and are not a hardware-
normalized benchmark. No competing benchmark worker ran during the final
timing interval.

## Integrity review and interpretation

An independent read-only review recomputed every per-case median, all 11
group summaries, percentile/max statistics, summed work counts, and paired
speedup medians from the raw record without rerunning a solver. All values
matched. It also independently checked each wheel byte against the modular
square-residue rule and verified the partition counts and product widths.

The primary result is a substantial improvement over the previous box
traversal on a fixed finite workload. The separately labeled classical
Fermat wheel is faster on these cases. Its 7.311-microsecond 32-bit median
is a warm search statistic. The one-case startup totals are approximately
11.94 ms for the wheel, 11.49 ms for affine traversal, and 31.99 ms for old
boxes; they do not show the wheel beating affine process startup.

Neither these timings nor the arithmetic Lean theorems establish polynomial
factoring, recovery at 4096 bits, or an impossibility result for other graph
representations.

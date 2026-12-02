# Faster Bounded Factor Recovery

By **Dom the Developer**. December 2, 2026.

[Paper and web page](../../papers/reverse-route-speed/) · [PDF](../../papers/reverse-route-speed/paper.pdf) · [LaTeX](../../papers/reverse-route-speed/paper.tex) · [Recomputed timing evidence](../../papers/reverse-route-speed/evidence.json)

This iteration accelerates complete recovery from **only `N`** and extends
the measured synthetic inputs from 20 to 32 bits. Direct affine traversal
improves the earlier reverse-route graph search. A separate classical Fermat
search with a fixed residue wheel is the fastest measured implementation on
this finite workload.

All **4,417 distinct products** were recovered correctly. The largest was

\[
\boxed{4{,}134{,}093{,}077=64{,}817\times63{,}781.}
\]

That is a **32-bit product**, with two 16-bit factors. Neither implementation
establishes polynomial-time factoring or recovery at 4096 bits.

[Evidence and raw timings](../../artifacts/reverse-route-speed/README.md) ·
[Main Lean proofs](../../lean/RSA/BoundedRecovery/README.md) ·
[Previous graph construction](../../papers/reverse-route-blocks/README.md)

## Standalone callable

Download [factor_pair.py](factor_pair.py). It uses only Python's standard
library and includes its input-independent residue table.

```python
from factor_pair import getPair

assert getPair(4_134_093_077) == (64_817, 63_781)
assert getPair(1_040_399) == (1_021, 1_019)
```

The accepted numerical range is odd `15 <= N < 2**32`. The completeness
promise is for two distinct odd prime factors of the same bit length. The
larger factor is returned first. Other accepted integers may produce an
equal-width composite factor pair, a square pair, or `None`; the callable
is not a general primality certificate. Raising its cap would not establish
scalable recovery.

The graph implementation is separately available as
[affine_recovery.py](affine_recovery.py), with `solve(N)`. Both callables
derive their per-input search data from `N`. Neither receives the generating
factors, an input identifier, a factor gap, or a cached answer.

## Measured complete-recovery times

Each entry is the median across inputs of their seven-call median, in
**microseconds**. Old boxes uses the control without work counters. The
first row includes all distinct 10-bit odd-prime pairs; the other rows are
disjoint held-out groups with the exact product width shown.

| Product width | Cases | Old boxes | Affine rows | Refined trial division | Parity Fermat | Fermat wheel 128 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 19–20 bits | 2,775 | 45.919 | 6.340 | 1.712 | 1.212 | 0.992 |
| 24 bits | 100 | 213.587 | 19.735 | 5.874 | 2.058 | 1.432 |
| 28 bits | 100 | 599.839 | 45.940 | 14.086 | 5.028 | 2.975 |
| 32 bits | 100 | 1,911.448 | 155.420 | 73.015 | 18.023 | 7.311 |

At 32 bits the ratio of the old-box and affine group medians is **12.299×**.
The median of paired per-input speedup ratios is **13.406×**; these are
different statistics. The original instrumented box adapter takes
2,042.119 microseconds by the same group-median measure, so the gain is not
explained solely by removing counters.

The wheel is a separate classical algorithm. Its 32-bit group median is
7.311 microseconds, its 95th percentile of case medians is 70.076
microseconds, and its largest case median is 92.780 microseconds. Its
largest individual invocation is 362.026 microseconds. Medians are
observations, not runtime bounds.

The comparison includes plain trial division and refined trial division
using the same sound factor bounds as the graph scan. The refined trial
baseline is faster than affine traversal on these recorded groups. This
prevents crediting every benefit of a tighter bound to the graph mapping.

The benchmark validates 4,042 complete small controls, 75 training cases,
and 300 held-out cases. It times the 4,342 non-training cases with seven
methods and seven repetitions, retaining all **212,758 durations**. Solvers
see only `N`. Independent expected-factor checks run outside timing;
bounds, search, and exact return verification remain inside it.

These are warm-per-input measurements from one Python 3.12.16 environment.
The [actual-run addendum](../../artifacts/reverse-route-speed/benchmark/RUN_ADDENDUM.md)
discloses departures from the frozen prospective protocol, including
per-input warm-up, a single shuffle with adjacent rotations, and the post
hoc startup/memory example. There is no input-dependent factor cache.

## What changed in the graph search

The preceding algorithm recursively subdivided rectangles, counted modular
points, and extracted witnesses. The new implementation walks affine rows
directly. For product bit length `L`, set

\[
n=\lceil L/2\rceil,\quad m=\lceil n/2\rceil,\quad M=2^m.
\]

For each odd lower residue `a`, compute

\[
b=Na^{-1}\bmod M,\quad c=(N-ab)/M,\quad
A=a^{-1}c\bmod M,\quad B=-a^{-1}b\bmod M.
\]

Candidates satisfy

\[
q=a+Mu,\quad p=b+Mv,\quad v=(A+Bu)\bmod M.
\]

After initialization, the next row uses

\[
q\leftarrow q+M,\qquad v\leftarrow(v+B)\bmod M.
\]

The code tightens the smaller factor's interval using
`q >= ceil(N/(2**n-1))`, skips empty prefix classes, and checks exact products
only when the partner lies inside its valid band. It performs no rectangle
count or witness queries. The written
[completeness proof](../../artifacts/reverse-route-speed/affine/AFFINE_COMPLETENESS.md)
shows that the true pair's unique prefix and row are retained.

Across the 100 held-out 32-bit inputs, old boxes perform 85,240 count queries
and 23,991 witness queries. Affine traversal performs 247,224 row visits and
52,774 exact product checks, with zero count or witness queries. It checks
more products but avoids the more expensive query machinery.

## The fastest measured alternative

The separate Fermat callable uses

\[
N=x^2-y^2,\qquad p=x+y,\qquad q=x-y.
\]

It scans a finite midpoint interval, skipping residues for which
`x*x-N` cannot be a square modulo 128. The wheel stores the first allowed
offset and next positive jump for every midpoint residue and odd
`N mod 128`. With jump `d`, it updates the gap exactly:

\[
\Delta\leftarrow\Delta+d(2x+d),\qquad x\leftarrow x+d.
\]

Wheel sizes 8, 16, 32, 64, and 128 were compared with plain and parity-only
Fermat on the 75 training cases. Modulus 128 was selected by the smallest
aggregate sum of training case medians, before held-out timings. The
[selection receipt](../../artifacts/reverse-route-speed/tuning/selection.json)
freezes that choice and the final source hash. The table stores arithmetic
residues, not input/factor pairs.

The [finite-search proof](../../artifacts/reverse-route-speed/fermat/COMPLETENESS.md)
explains coverage and termination. An
[independent audit](../../artifacts/reverse-route-speed/fermat/FACTOR_PAIR_REVIEW.md)
checks all 8,192 first offsets, all 8,192 jumps, all 64 wheel cycles, and
all 8,185 odd integers in `15 <= N < 2**14`, including square and
non-semiprime inputs. Diagnostic counts are checked against actual calls.

## Preparation, startup, and memory

The fixed table has **16,384 payload bytes**, occupying 24,744 bytes as the
measured Python objects. Arithmetic regeneration takes a recorded median
of 1.525 ms; decoding the frozen bytes and constructing the tuples takes
23.296 microseconds. Generation is offline and decoding occurs at import.
Both costs are reported separately from warm queries.

For one disclosed post hoc input, seven fresh-process measurements include
interpreter startup, imports, and one complete query. Their median totals
are 31.993 ms for old boxes, 11.486 ms for affine rows, and 11.940 ms for the
wheel. Filesystem caches were not flushed. This is an illustrative startup
measurement, not a population-wide cold comparison. The parity control
imports shared bounds from `factor_pair.py`, loading an unused wheel table;
its warm loop does not consult that table. Its cold measurement therefore
does not isolate a table-free parity implementation's startup cost.

On the same input, the wheel query's traced allocation peak is 284 bytes
after the input and table already exist. This excludes preparation and
process RSS and is not total memory. The receipt supplies all measurements
and their scopes.

## Complexity and formal scope

The selected affine scan has the conservative written bit-cost bound

\[
O(2^{L/4}L^3+2^{L/2}L^2),
\]

using ordinary product checks and elementary integer-arithmetic charges.
The old box construction has the conservative upper bound
`O(2**(L/2) * L**4)` under the same model. These are upper bounds, not tight
lower bounds. The exponential search component remains.

Fermat's work depends on the distance from `ceil(sqrt(N))` to `(p+q)/2`.
Equal factor widths do not bound that distance polynomially in `L`. A fixed
wheel improves constants; it does not establish a new factoring exponent.
The code deliberately remains capped at 32-bit synthetic inputs.

The shared [main Lean file](../../lean/RSA.lean) now imports
[172 public theorems](../../lean/RSA/BoundedRecovery/README.md): 151 additions
and the earlier 21 arithmetic certificates. They prove exact N-only recovery
for both finite references under the same-width odd-prime promise, first-answer
square-test domination, periodic-wheel limits, conditional gap lower bounds,
finite row/tree budgets and the declared arithmetic-model envelopes.
[Verification receipt](../../lean/receipts/bounded-recovery.json).

These model charges do not establish operational cost semantics for either
the Lean references or Python. In particular, inverse reuse per prefix is
part of the declared model, and square-test counts exclude screening and
allocation overhead. The original [21-theorem standalone project](../../lean/projects/reverse-route-speed/)
and its historical audit remain available.

The full Python loops, `isqrt` implementation, byte-table construction, and
runtime claims are not Lean verified. The
[cost-and-scope note](../../artifacts/reverse-route-speed/formal/COST_AND_SCOPE.md)
also proves an optional additive affine product recurrence. That design is
not the measured selected implementation; its lower polynomial factor
must not be assigned to these timings.

## Reproduce

From the repository root:

```sh
python problems/rsa/code/reverse-route-speed/verify_dataset.py
python problems/rsa/code/reverse-route-speed/make_wheel.py
python problems/rsa/code/reverse-route-speed/audit_factor_pair.py --output /tmp/factor-pair-audit.json
python problems/rsa/code/reverse-route-speed/audit_fast_recovery.py --output /tmp/recovery-benchmark.json
```

The final command writes a fresh summary and compressed raw timings beside
the requested output. Timings vary by machine; the frozen published results
remain available. See the Lean README for independent proof verification.

## Paths forward

Test the proved additive recurrence against native multiplication on a new
frozen synthetic workload. Report larger bounded inputs with failures and
tails, and keep tuning separate from evaluation. A polynomial claim would
need a bound on total visited candidates, not only a cheap local step.

Prepared with AI-assisted implementation and independent review. Public
authorship: **Dom the Developer**.

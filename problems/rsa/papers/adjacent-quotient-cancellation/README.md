# **Cancellation Before Construction**

## Exact differences, quotient endpoints, and the cost of locating nonzero terms

By **Dom the Developer**.

This study combines the two adjacent summatory queries before constructing
their tables. Exact cancellation leaves a proper-divisor recurrence, evaluated
through floor-quotient endpoints. The fixed run verifies **140/140 odd inputs**
through 24 bits. Its direct first answer beats the freshly reconstructed
summatory baseline on **139/140 inputs** and the independent histogram on
**114/140 inputs**. These are single paired observations, not a general
factoring-speed result.

Read the [PDF](paper.pdf), [LaTeX source](paper.tex),
[experiment notes](experiment/README.md), and
[complete results](experiment/cancellation-results.json). The companion
[Beyond the Truth Table](../sparse-collision-graphs/) supplies the preceding
sparse-graph and summatory constructions.

## Exact cancellation

For positive integers n and k,

\[
\left\lfloor n/k\right\rfloor-\left\lfloor(n-1)/k\right\rfloor
=\mathbf1_{k\mid n}.
\]

Consequently, for a prefix sum A(t) of any sequence a(j), the adjacent
prefix difference is zero unless k divides n, when it equals a(n/k).
The written statement allows abelian-group-valued sequences; the Lean
certificate treats nonnegative natural increments through an additive
equality before deriving subtraction.

At a quotient-block start l, set q=floor(n/l) and r=floor(n/q). Every index
through r has quotient q. The only possible divisor of n inside this block
is its right endpoint, and it survives exactly when **q*r=n**. The entire
block therefore contributes either a(q) or zero.

For odd n the collision count R_n(1) equals phi(n). Starting from phi(1)=1,
the resulting constructor subtracts surviving proper-divisor contributions
from n. It memoizes counts in two sorted key/value arrays, without building
the previous summatory base. Both binary searches and shifted fields are
counted. The insertion position is recomputed after recursive children
return, because those insertions can invalidate the original position.

The identities and divisor recurrence are classical. The contribution here
is the exact construction, its bounded comparison, and its explicit cost
and verification record; no factoring breakthrough is claimed.

## Fresh measurements

Every case starts both methods from fresh state. Their order alternates,
70 cases each way. Both finish before the independent histogram is built.
No historical answer or timing file enters the comparison.

| N | Exact count | Direct first (ms) | Fresh summatory first (ms) |
|---:|---:|---:|---:|
| 253 | 220 | 0.011898 | 0.064297 |
| 64,507 | 64,000 | 0.144338 | 4.061503 |
| 1,022,117 | 1,020,096 | 0.527535 | 37.545987 |
| 16,777,207 | 16,769,016 | **2.016831** | **283.339535** |

The largest pair gives a ratio of approximately 140.49 for these two
implementations in this run. It is not a comparison against general
factoring algorithms. The direct method loses to the summatory baseline
at N=135; small timings remain sensitive to process state. Alternating
order does not produce a repeated timing distribution.

At the largest input, initialization takes 0.019069 ms and the complete
cold count/memo construction takes 1.997762 ms. Independent structural
verification adds 0.475547 ms, the histogram adds 8,358.464711 ms, and
comparison adds 0.001542 ms. The **first validated answer costs
8,360.958631 ms**. The fresh baseline's corresponding total is
8,641.805788 ms.

Each hypothetical validated answer pays the full shared histogram cost;
physical batch timing counts it once. Per-case first-answer timing starts
before method initialization and ends after the answer returns. Interpreter
startup, imports, receipt writing, and postanswer diagnostics are excluded;
the baseline import is separately recorded at 3.843555 ms. Warm reuse is
reported separately and cannot replace a fresh first answer.

## Work and storage bounds

Let t=tau(N), and define

\[
g(n)=\lfloor\sqrt n\rfloor+
\left\lfloor n/(\lfloor\sqrt n\rfloor+1)\right\rfloor.
\]

The written analysis proves exact counts
G(N)=sum over d dividing N of (g(d)-1) for quotient blocks, and
E(N)=sum over d dividing N of (tau(d)-1) for surviving contributions.
There are exactly t memo states and E(N)+1 recursive calls.

Including deterministic searches and insertion shifts, the bound is
O(G+(E+t)log(t+1)+t²), hence O(t*sqrt(N)+t²log(t+1)) arithmetic/index
operations. Storage is O(t+log N) integer cells. For a distinct semiprime,
there are four memo states and six calls, but this specified evaluator
still performs **Theta(sqrt(N))** arithmetic work. These are written
proofs, not machine-certified complexity theorems. Growing integer
arithmetic is not constant-time in bits.

At the largest retained input the direct method visits **8,440 blocks**,
of which **five survive**, and retains four key/value pairs. Its core
array payload is **64 bytes**, compared with **528,392 bytes** plus
4,096 diagnostic bytes for the summatory baseline.

A separate fresh probe at that input records **1,300 peak Python-traced
bytes** for direct construction and 1,058,956 for the baseline. The
1,300-byte figure is a selected probe, not a global bound or process RSS.
Both traces exclude histogram and structural-verification allocations.
The largest histogram has a separate **67,108,828-byte payload**. The
direct suite's largest memo payload is actually 144 bytes at N=225.

A separate [allocation sweep](experiment/memory-sweep.json) subsequently
reused all 140 verified inputs with fresh direct construction and individual
tracing windows. Its measured maximum was also **1,300 bytes**, attained at
five inputs. N=225 and N=243, the cases with the largest memo and deepest
stack, each peaked at 1,172 bytes. This closes measured allocation coverage
for the declared suite, without creating new independent inputs or a
performance benchmark. Histogram, baseline, and structural verification
were not rerun; interpreter/imports and expected answers remained outside
tracing. It is not a worst-case bound beyond these inputs or a process-RSS
measurement.

## Formal verification and audit

[AdjacentCancellation.lean](lean/AdjacentCancellation.lean) contains
**16 new audited declarations**, with **16 unchanged dependency
declarations**. It certifies the adjacent-floor increment, endpoint
localization, actual endpoint routine, complete adjacent-prefix difference,
and exact second-pass guard/evaluation/call counters. It does not certify
the totient divisor identity, complete Python recursion/cache, or total
complexity analysis.

The [Lean README](lean/README.md) and
[verification receipt](lean/adjacent-verification.json) describe 6,630 sum
cases, 17,502 emitted block rows, and 235,178 correlated result comparisons.
Fresh Lean 4.19.0 compilation treats warnings as errors. Standard axiom
dependencies are audited: propext, Quot.sound, and Classical.choice.
The adjacent-floor chain inherits Classical.choice through Std's
Nat.succ_div; no custom axiom or placeholder is declared.

The certificate builds a complete block list before its endpoint fold.
Its fold counters exclude that construction and do not constitute an
end-to-end refinement of Python's fused loop. The separate
[read-only experiment audit](verification/experiment-review.json) passed
source, counter, cost, storage-boundary, and frozen-hash checks without
rerunning either constructor.

## Reproduce

From this package directory, using Python 3.10 or later:

```bash
python3 experiment/cancellation_experiment.py
python3 lean/verify_adjacent.py --lean /absolute/path/to/lean-4.19.0/bin/lean
```

To replay the allocation diagnostic against the retained record, run
`python3 experiment/memory_sweep.py` before rerunning the main experiment,
or restore the committed `cancellation-results.json` first. The sweep
deliberately pins the retained source and result hashes; fresh timing fields
change the result hash.

The experiment accepts no arguments or arbitrary targets. Its unchanged
baseline source is included under `reference/scalar/`; the baseline's
standalone main function is not invoked. Reruns overwrite measurements
and timestamps. Compile `paper.tex` twice with a standard pdfLaTeX
installation. No cryptographic-size evaluation or recovery interface is
included.

## Paths forward

1. Reduce the cost of locating surviving endpoints, not only the number
   of retained contributions. Five surviving terms can still require
   thousands of inspected blocks.
2. Evaluate proposed endpoint compression against the exact G/E identities,
   including setup, arithmetic, searches, shifts, and verification.
3. Extend the formal chain through the complete scalar recurrence and
   cache representation, while preserving the distinction between
   mathematical identities, verified code components, and measured speed.

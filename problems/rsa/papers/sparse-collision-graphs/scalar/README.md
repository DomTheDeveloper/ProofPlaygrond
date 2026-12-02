# Quotient-grouped scalar collision counts

By **Dom the Developer**.

This fixed experiment computes the square-difference collision count for odd N from **N alone**, using the classical summatory-totient recurrence. It does not enumerate N inverse candidates or construct a collision graph. The retained run verifies **all 140 declared inputs**, including the largest 24-bit input, against an independent linear histogram.

## Files and reproduction

- `scalar_experiment.py`: bounded constructor, deterministic array caches, independent histogram verification, and separate allocation probe.
- `scalar-results.json`: all inputs, base work, memoized quotients, root counters, complete timing ledgers, index payloads, and verification statuses.
- `retained-run.log`: output from the retained run.

From the package root:

```bash
python3 scalar/scalar_experiment.py
```

The script accepts no arguments or arbitrary targets. It uses Python's standard library. The retained run used **Python 3.12.16** on Linux x86-64. A rerun changes the timed and timestamped JSON. Historical graph results are read through a relative package path only after all fresh scalar construction and reference verification have finished. The frozen sparse source and result files were not modified.

## Exact scalar construction

Let `S(n)=sum(phi(j), j=1..n)` and `S(0)=0`. The recurrence is

\[
S(n)=\frac{n(n+1)}2-\sum_{k=2}^{n}S(\lfloor n/k\rfloor).
\]

The requested scalar is `S(N)-S(N-1)`. For odd N this equals the square-difference count `R_N(1)`; the N=1 case returns `S(1)-S(0)=1`.

Set

\[
B=\min\!\left(N,2^{\lceil2\,\mathrm{bit\_length}(N)/3\rceil}\right).
\]

Every input receives a **fresh** base and two fresh root caches. To build the base, initialize `phi[j]=j` for `j=0..B`. In increasing order `d=1..B`, subtract the finalized `phi[d]` from `phi[2*d]`, `phi[3*d]`, and every remaining multiple through B. Prefix sums then provide S through B. There is no prime test, prime list, factor table, factorization input, or factor output. The exact number of executed divisor subtractions is counted.

For a query n above B, group consecutive indices k by their common quotient. Starting at `l=2`, put `q=n//l` and `r=n//q`; subtract `(r-l+1)*S(q)`, then continue at `r+1`. The program records actual group visits, not the much larger number of ungrouped k terms they represent.

### Deterministic separate root caches

The roots N and N−1 have separate arrays. For a root m, its cache has length

```text
m//(B+1)+1
```

and a queried quotient `q>B` is stored at index `m//q`. On the root's quotient set, `m//(m//q)==q`; the implementation checks this identity on every nonbase access. Consequently these indices are injective on queried quotients. There is no hash memoization or average hash-time assumption. Zero is the unset sentinel because every stored S(q) is positive.

The JSON records each memoized quotient, its array index, its summatory value, and its local group count. It also records calls, base hits, cache hits, memo entries, group visits, represented k terms, index divisions/checks, and maximum recursion depth for each root. A second same-sized array holds diagnostic group counts and is charged explicitly.

The two roots share their paid prefix base but do not share memo entries. The implementation uses unsigned 64-bit arrays because all summatory values in the fixed 24-bit suite fit within 64 bits. This storage decision is not an arbitrary-size integer implementation.

## Fixed inputs and verification

The **140 moduli** are all 128 odd integers from 1 through 255, followed by

```text
257, 289, 323, 899, 1763, 3599, 10403, 47053, 64507,
99991, 1022117, 16777207
```

The independent reference allocates a 32-bit histogram `A[t]` and visits every `x<N` once, adding to `A[x*x % N]`. A second linear pass sums `A[t]*A[t-1]` with cyclic indexing. It uses neither the totient base nor the quotient recurrence. No N-by-N table is constructed.

Each histogram has a **128 MiB payload budget** and a **60-second wall budget**. A failure to complete would be recorded as incomplete verification, with no passed claim for that input. **All 140 references completed and agreed**, including N=16,777,207. The largest histogram payload was **67,108,828 bytes**. Reference times include allocation, both linear passes, budget checks, and deallocation.

There are 280 related summatory roots, one explicitly measured warm re-evaluation per modulus, and one allocation probe reusing the largest case. These are not additional independent mathematical inputs.

## Results and timing comparisons

The table reports a fresh scalar first answer, including its base and both cache arrays, against the independently measured histogram construction and count.

| N | B | Count | Fresh scalar (ms) | Histogram (ms) |
|---:|---:|---:|---:|---:|
| 253 | 64 | 220 | 0.048724 | 0.032319 |
| 64,507 | 2,048 | 64,000 | 4.280162 | 14.860613 |
| 99,991 | 4,096 | 99,990 | 6.821073 | 20.970024 |
| 1,022,117 | 16,384 | 1,020,096 | 31.186685 | 332.198293 |
| 16,777,207 | 65,536 | 16,769,016 | 235.587736 | 8,263.203637 |

The scalar first answer was faster than the histogram on **15 of 140 inputs**, and slower on the others. Small cases often favor the histogram; N=253 is one explicit example. These are single descriptive measurements, without randomized order or repeated timing distributions. The large-case difference is an observation about these two implementations on the stated inputs, not a benchmark against cryptographic algorithms.

### Largest-case complete ledger

For N=16,777,207:

| Stage | Milliseconds |
|---|---:|
| Threshold setup | 0.004987 |
| Full divisor base and prefix construction | 81.488709 |
| Both root cache allocations, including diagnostics | 0.010005 |
| Cold root query and subtraction | 154.084035 |
| **Fresh first answer** | **235.587736** |
| Independent histogram reference | 8,263.203637 |
| Scalar comparison | 0.002844 |
| **First validated answer** | **8,498.794217** |

Within the base stage, initialization took 2.642214 ms, divisor subtractions 74.475787 ms, and prefix sums 4.364790 ms; the measured base total also includes surrounding work and temporary-array release. Within the cold query, S(N) took 70.146420 ms and S(N−1) took 83.936294 ms. Nested stage timings should not be added again to their enclosing totals.

The separately measured **warm query took 0.002573 ms** after both roots were memoized. It is not a fresh first-answer figure. The raw projections for 1, 10, and 100 evaluations use

```text
(first_answer + (q-1)*one_observed_warm_query)/q
```

for the same N and retained caches. They are arithmetic projections, not repeated-query measurements, and exclude separately charged reference verification. Each new N receives fresh base and cache construction.

The stored largest summatory values are:

```text
S(16777207) = 85558049537476
S(16777206) = 85558032768460
difference = 16769016
```

### Historical graph context

The JSON includes separate-run graph observations at N=253 and N=64507. At N=253, the earlier x-then-y sparse graph first answer was 0.935478 ms, versus the new scalar's 0.048724 ms. At N=64507, those numbers are 799.734692 ms and 4.280162 ms. The older method builds a graph; the new method returns a scalar. These are different retained runs and different output tasks, not paired speed benchmarks. The independent histogram comparison above is measured within this scalar run.

## Exact work and cache counters

For the full fresh main suite:

| Counter | Total |
|---|---:|
| Verified moduli / separate roots | 140 / 280 |
| Executed divisor subtractions | 902,313 |
| Base prefix additions | 97,516 |
| Cold recurrence calls | 597,787 |
| Cold base hits | 593,851 |
| Cold cache hits | 2,484 |
| Cold memo entries | 1,452 |
| Executed quotient-group visits | 597,507 |
| Ungrouped k terms represented by those groups | 216,776,277 |
| Cache-index divisions / fixed-point checks | 3,936 / 3,936 |
| Histogram source visits / correlation products | 18,044,792 / 18,044,792 |

At the largest input, the base executes **671,438 divisor subtractions**. Each root allocates **256 cache slots**, fills **255 memo entries**, and records **249,289 quotient-group visits**, **248,087 base hits**, **948 cache hits**, and maximum recursion depth **9**. The complete quotient/value/index list is retained in the JSON rather than printed as a large table here.

The classical grouping construction is compatible with the supplied logical-operation bound `O(B log B + N/sqrt(B))`. The timing sample is not evidence establishing that theorem. Logical-operation counts also do not make unbounded arithmetic constant-time; the bound in N remains exponential in its bit length.

## Retained index and separate peak probe

At N=16,777,207 the retained core payload is:

- 65,537 base-prefix entries, occupying **524,296 bytes**.
- Two 256-entry root caches, together occupying **4,096 bytes**.
- **528,392 bytes** of core array payload in total.
- A further **4,096 bytes** for the two diagnostic group-count arrays.

These payload figures exclude Python headers, recursion frames, and record metadata. During base construction the temporary phi array and prefix array coexist; their combined payload is **1,048,592 bytes**.

A separate fresh scalar-only `tracemalloc` probe at that same input measured **1,058,892 peak traced bytes** and **535,044 current traced bytes**. It includes threshold selection, divisor base construction, both root arrays and diagnostics, cold queries, and the final scalar comparison. The base prefix and cache arrays remain alive at the reading; the temporary phi array has been released.

**The histogram is not allocated in this tracing window.** Its 67,108,828-byte payload is reported separately and its verification time is fully charged above. Existing records, the already verified scalar reference, imports, and interpreter allocations are outside tracing. The peak is Python-traced allocation, not process RSS or native memory. The probe took 6.552691 seconds with tracing enabled and is not an ordinary-speed timing.

The fresh main suite, including references and warm queries, took **8.939800 seconds**. The separate allocation stage took **6.556778 seconds**; total time before result assembly was **15.526996 seconds**. These boundaries exclude final result-dictionary assembly, JSON encoding, and writing.

## Scope and provenance

This is a classical recurrence applied to a bounded scalar-counting task. It demonstrates computation of the scalar without enumerating all N units or constructing the full collision predicate. It contains no factorization or factor-extraction procedure, arbitrary-target interface, cryptographic-size trial, or GNFS comparison. The exact proofs and the logical cost model belong to the accompanying mathematical note; this script supplies its retained implementation evidence.

Frozen SHA-256 values:

```text
scalar/scalar_experiment.py
75822b7a430afc4b0e8b7d274ed7e3fe1d0305d682389e18e4b29695e9691f67

scalar/scalar-results.json
db71f4cc27a7dbf12dfdfd46221275c970e58c028357a1c08a3f0cf01b32382a

experiment/sparse-diagram-results.json (unchanged historical record)
34ac562d6f1c287d07c4c9bbb892d0b563c61eacc035d4a2794f198069449b9a
```

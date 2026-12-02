# Cancellation before construction: fixed scalar experiment

By **Dom the Developer**.

The retained run verifies **140/140 fixed odd inputs**, through 24 bits, using two fresh scalar constructors and an independently built square-residue histogram. Adjacent cancellation makes the direct constructor much smaller on this suite: it is faster than the fresh summatory baseline on **139/140** inputs and faster than the histogram on **114/140** inputs. These are single paired observations, not repeated timing estimates or a general factoring-speed result.

## Files and reproducibility

- [cancellation_experiment.py](cancellation_experiment.py): fixed experiment and exact counters.
- [cancellation-results.json](cancellation-results.json): all input records, costs, counters, reference results, and allocation probes.
- [retained-run.log](retained-run.log): retained console output.
- [memory_sweep.py](memory_sweep.py), [memory-sweep.json](memory-sweep.json), and [memory-sweep.log](memory-sweep.log): separate direct-only allocation coverage over all existing inputs.
- [Unchanged baseline source](../reference/scalar/scalar_experiment.py): the earlier summatory implementation, copied byte-for-byte with SHA-256 `75822b7a430afc4b0e8b7d274ed7e3fe1d0305d682389e18e4b29695e9691f67`.

Run from the package directory with Python 3.10 or later:

```bash
python3 experiment/cancellation_experiment.py
```

The script accepts no arguments and checks the declared input set. It overwrites its measurement receipt on a rerun. No prior result JSON is used. The copied baseline module is imported for its threshold, base, cache, query, and histogram functions; its standalone `main()` and graph-result dependency are not invoked.

The inputs are all odd N from 1 through 255, plus 257, 289, 323, 899, 1763, 3599, 10403, 47053, 64507, 99991, 1022117, and 16777207. They are a fixed mathematical suite, not a random sample of RSA moduli. The program returns counts and aggregate work only; it supplies no factor output, recovery routine, or cryptographic-size trial.

## Direct construction

The mathematical target is the collision count R_N(1)=phi(N) for odd positive N. Starting with phi(1)=1, the direct routine sets `value=n` and traverses the maximal floor-quotient blocks for k=2 through n. At a left endpoint l it computes

```text
q = n // l
r = n // q
```

The block contributes only when `q*r == n`. In that case the routine subtracts the recursively computed value at q. It then advances to r+1. The accompanying written proof identifies this endpoint condition with the single possible surviving divisor contribution in the block. The procedure is a classical proper-divisor recurrence expressed through quotient blocks, not a new general factoring algorithm.

Memoization uses two sorted arrays of unsigned 64-bit keys and values. A custom lower-bound search counts every comparison. **The insertion position is recomputed after recursive children return**, because those insertions can invalidate the position found on entry. The record counts both searches, equality tests, inserted fields, and shifted fields. There is no hash-table cost assumption. Preseeded key1/value1 is included in retained state counts.

The implementation asserts, inside its measured recursion, that every requested state is a positive divisor of the fixed root. It checks that results fit the fixed array representation. This is a bounded 64-bit storage implementation, not an arbitrary-size integer implementation.

## Fresh paired results

Both constructors finish on each N before the reference histogram is built. Method order alternates by case index: 70 direct-first and 70 summatory-first cases. Each method starts with fresh state. The summatory baseline pays for its complete divisor-subtraction base and both root caches; the direct method builds its memo while obtaining its cold answer.

| N | Exact count | Direct first (ms) | Fresh summatory first (ms) | Histogram (ms) |
|---:|---:|---:|---:|---:|
| 253 | 220 | 0.011898 | 0.064297 | 0.032729 |
| 64,507 | 64,000 | 0.144338 | 4.061503 | 20.989145 |
| 99,991 | 99,990 | 0.134983 | 5.818002 | 21.593576 |
| 1,022,117 | 1,020,096 | 0.527535 | 37.545987 | 324.005450 |
| 16,777,207 | 16,769,016 | 2.016831 | 283.339535 | 8,358.464711 |

The largest retained pair gives a baseline/direct ratio of **140.4875**. It compares these two exact-count implementations in this run, not a general factoring algorithm. The direct method loses to the summatory baseline at N=135: 0.043766 ms versus 0.037707 ms. Small timings are sensitive to interpreter and process state. Alternating order does not provide a timing distribution or eliminate every confounder.

## Complete largest-case ledger

| Direct stage at N=16,777,207 | Milliseconds |
|---|---:|
| Initialization, fixed-input check, and preseeded memo | 0.019069 |
| Cold count and memo construction | 1.997762 |
| **First answer** | **2.016831** |
| Independent structural/counter verification | 0.475547 |
| Independent histogram | 8,358.464711 |
| Pair and reference comparison | 0.001542 |
| **First validated answer** | **8,360.958631** |

The fresh summatory baseline's first answer is 283.339535 ms: 0.006731 ms threshold selection, 110.102769 ms base construction including return overhead, 0.015023 ms both-cache allocation, and 173.215012 ms both-query work including return overhead. Its first validated answer is 8,641.805788 ms.

The histogram is physically built once per case. Its full time and the pair/reference comparison are charged to each hypothetical validated answer. The direct-specific structural check is charged additionally to the direct answer. Physical batch timing counts the shared histogram once. Nested stage measurements must not be added twice.

Per-case first-answer timing begins before each method's initialization and ends once its answer has returned. Interpreter startup, module import, input-list construction, postanswer diagnostics, and receipt serialization are outside that boundary. The baseline import is separately recorded at 3.843555 ms. A single warm reuse of each retained cache is reported separately after validation; it does not replace the fresh first-answer cost. A repeated unchanged scalar could simply be retained.

## Exact work

| Direct counter | All 140 cases | Largest input |
|---|---:|---:|
| Calls | 823 | 6 |
| Base hits | 360 | 3 |
| Filled-cache hits | 104 | 0 |
| Freshly computed nonbase states | 359 | 3 |
| Retained states, including preseeded ones | 499 | 4 |
| Quotient blocks | 16,400 | 8,440 |
| Nonzero blocks | 683 | 5 |
| Zero blocks | 15,717 | 8,435 |
| Quotient divisions | 32,800 | 16,880 |
| Endpoint products / equality checks | 16,400 each | 8,440 each |
| Entry-search comparisons / equality checks | 763 / 211 | 4 / 1 |
| Insertion-search comparisons / equality checks | 592 / 107 | 5 / 1 |
| Shifted memo pairs / integer fields | 134 / 268 | 1 / 2 |
| Inserted integer fields after the seed | 718 | 6 |

At the largest input, the 8,440 blocks account for 16,785,396 original summation terms; only five endpoint contributions survive. Those represented cardinalities are not termwise evaluations. At the largest input the recursion depth is three; across the full suite the maximum is six at N=243. The largest memo contains nine entries at N=225.

The fresh summatory baseline executes 902,313 base subtractions, 97,516 prefix additions, and 597,507 quotient blocks across the suite. At the largest input it performs 671,438 base subtractions and 498,578 quotient blocks. These exact work counts agree with the unchanged prior implementation; timing is newly measured.

Source-level counters omit other Python bytecodes, allocation overhead, and arithmetic bit costs. The accompanying mathematical analysis gives the precise operation model and distinguishes the semiprime specialization from general composite inputs.

## Independent verification

The fresh square-residue histogram uses N alone and an independent counting identity. It never receives either constructor's output or memo. All 140 references completed within the 128 MiB payload budget and below the periodically checked 60-second threshold. A budget failure would be labeled incomplete, not verified.

The direct structural check runs after both constructors. It checks sorted unique keys, divisor-state membership and completeness by an independent small divisor count, and the exact group-count identity

```text
G(N) = sum over stored divisor states d of (isqrt(d) + d//(isqrt(d)+1) - 1).
```

It also checks nonzero-block and call counts using independent divisor counts at the stored states, represented-term totals, and comparison/shift instrumentation identities. Internal divisor values remain unprinted. This check is independently timed and included in the direct validated ledger.

These checks validate the fixed implementation on the stated inputs. They are separate from the written general proofs and from the Lean module's explicitly stated formal scope.

## Storage and allocation boundaries

| Largest-input storage measure | Direct | Summatory baseline |
|---|---:|---:|
| Core retained array payload, bytes | 64 | 528,392 |
| Additional diagnostic-array payload, bytes | 0 | 4,096 |
| Peak Python-traced bytes in separate fresh probe | 1,300 | 1,058,956 |
| Current traced bytes at probe reading | 1,204 | 536,528 |

The direct core payload consists of four key/value pairs, two 64-bit fields each. Payload excludes array headers, capacity slack, counters, recursion, and metadata. The full-suite maximum core payload is 144 bytes at N=225; the peak-allocation probe uses only the largest input and is not a bound over every case.

Each trace includes a fresh constructor/query, its returned diagnostics, and a final scalar comparison, with method state retained at the reading. It excludes histogram and structural-verification allocations, earlier batch records, imports, and the interpreter's preexisting state. These are Python-traced allocations, not process RSS or native-memory totals. The largest histogram has a separate **67,108,828-byte payload**, and its time remains charged to validation.

Traced elapsed times are 0.059957854 s for direct and 6.010664613 s for summatory, including tracing overhead. They are not ordinary execution timings. The whole main suite takes 9.095773088 s; both allocation probes together take 6.074783299 s; all work before result assembly takes 15.178870211 s. These boundaries exclude JSON assembly/encoding/writing.

### Additional direct-only allocation coverage

A separate diagnostic sweep now covers **all 140 existing inputs**, with a fresh direct constructor and a new `tracemalloc` window for each. It reruns neither the summatory baseline nor the histogram nor the structural verifier. Expected scalars, source imports, and the original receipt exist outside tracing. Each cold scalar is compared with its already independently verified answer inside the trace; original counters and payloads are checked afterward.

The measured maximum is **1,300 peak traced Python bytes**, attained at N=47,053, 64,507, 99,991, 1,022,117, and 16,777,207. The maximum-payload case N=225 and maximum-depth case N=243 each measure **1,172 peak traced bytes**. Thus the sweep closes allocation coverage for this fixed suite; it does not establish a worst-case bound beyond these inputs or measure process RSS. Its 140 constructions are diagnostic reruns, not new independent mathematical samples.

The sweep's summed traced windows take **0.091881768 s**; the whole sweep before receipt assembly takes **0.220070314 s**, including per-case garbage collection and frozen-file checks. These tracing times are not ordinary-speed benchmarks. Run this diagnostic separately with `python3 experiment/memory_sweep.py` from the package directory. The source and original result hashes are verified before and after the sweep; both remain unchanged. Run the diagnostic against the committed result file before rerunning the main experiment, or restore that committed result first: a main rerun changes timing fields and therefore the pinned result hash.

## Integrity and limits

The source and retained result are frozen:

```text
cancellation_experiment.py
035af06eef68821114a8d488057282ae04a4126c491373f3e9f7443449bae697

cancellation-results.json
528ec3030febe18002d1cd02c1caff157989665b17b68a3ca8793bf991f02811
```

Only the new fixed experiment was run. The copied baseline source remains byte-identical, and neither earlier result file was modified. The construction removes the earlier summatory base and many recursive calls on these bounded inputs. The surviving support is exactly divisor incidence, so this does not establish a new general factoring exponent or practical large-key evaluation.

## Paths forward

1. Use the exact G/E/state identities to evaluate any proposed endpoint compression, including its cost of locating the surviving endpoints.
2. Keep the distinction between a small retained divisor-state set and the quotient blocks actually visited to discover it.
3. Extend formal verification through the complete scalar/cache program while retaining the measured preprocessing, query, verification, and storage boundaries.

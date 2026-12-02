# Sparse N-only collision graphs

By **Dom the Developer**.

The fixed experiment builds canonical layered binary diagrams directly from the accepted assignments of

\[
F_N(x,y)=[x<N][y<N][x^2-y^2\equiv1\pmod N],
\qquad 0\le x,y<2^b,\quad b=(N-1).\mathrm{bit\_length}().
\]

**The sparse constructor allocates no dense truth vector.** It produces the same graph widths and counts as the earlier dense construction on every shared case. This is a concrete improvement in constructing these graphs. It is not a faster scalar counting algorithm than the independent histogram reference, and it does not make the work polynomial in the bit length of N.

## Files and reproduction

- `sparse_diagram_experiment.py`: fixed suite, sparse constructor, complete-set validation, small paired dense comparisons, and allocation probe.
- `sparse-diagram-results.json`: the retained results, including every layer width, nonzero-prefix count, work counter, timing stage, and amortization projection.
- `retained-run.log`: output from that retained run.
- `../reference/dense/dense_diagram_experiment.py`: exact unmodified copy of the prior dense source.
- `../reference/dense/dense-diagram-results.json`: exact unmodified copy of the prior retained results.

From the package directory:

```bash
python3 experiment/sparse_diagram_experiment.py
```

The script accepts no arguments or arbitrary targets. It uses Python's standard library and resolves its reference files relative to its own location. The retained run used **Python 3.12.16**, Linux x86-64, and `perf_counter_ns`. A rerun changes the timed and timestamped output. All observations below refer to the supplied JSON, not to a statistical benchmark.

The previous working folder is untouched. Both reference copies are checked against their original SHA-256 values before and after the new run:

```text
dense_diagram_experiment.py
ed1e209f2e3bcd7700be33d021dae782be57bcfd21bd5519bf2fe1ef93c40d02

dense-diagram-results.json
2fbdea56c8726b94a5cbf269d6988c2c79e06dccf230d2933998264dcd913df8
```

## Construction from N alone

For odd N greater than one, the constructor scans every candidate `u` from zero through N−1. It attempts `pow(u, -1, N)` and retains the candidate only when the modular inverse exists. With `v` equal to that inverse, and `half=(N+1)//2`, it emits

\[
x=(u+v)\,\mathrm{half}\pmod N,\qquad
y=(v-u)\,\mathrm{half}\pmod N.
\]

These assignments are exact: `x−y=u`, `x+y=v`, and therefore `x²−y²=uv=1` modulo N. Conversely, every solution gives an invertible `u=x−y`, whose inverse is `v=x+y`. Because two is invertible for odd N, the two transformations are inverse bijections. Thus every accepted assignment occurs once. The N=1 case is handled explicitly by the single pair `(0,0)`.

No factors, totient, previous count, expected answer, or decomposition enters construction. The old result file is loaded only after all fresh constructors have finished. No factor-recovery routine or cryptographic-size evaluation is included.

Each emitted pair is encoded according to one of the six unchanged orders: x then y, y then x, interleaved least-significant-first, interleaved most-significant-first, interleaved middle-out, and interleaved outside-in. Within a blocked coordinate its bits run most significant first. Each interleaved position reads x before y. Middle-out positions sort by `abs(2*j-(b-1))`, breaking ties by lower position; outside-in alternates low, high, next-low, next-high without repeating a position.

### Sparse layer construction

At the terminal layer the map contains only accepted full words, each mapped to terminal one. At each earlier layer, the constructor creates the parent prefixes of the currently present prefixes. A missing child uses the zero residual. Ordered child pairs are interned independently within that layer, and each present parent maps to its resulting nonzero node ID.

ID zero denotes the identically zero residual. A zero node is stored at a layer **only if some prefix at that layer is missing**. Its children are both the next layer's zero residual. Consequently the reported graph contains only reachable states, including reachable zero states. Equal-child nodes remain present; weighted evaluation adds both child counts even when their IDs agree. This is a canonical layered diagram, not a fully reduced OBDD with skipped variables.

Let `r` be the number of accepted words and `d=2b`. At each depth there are at most r present prefixes; the root contributes one. The total number of present prefix entries over all depths is therefore at most `1+d*r`. This is a direct property of the construction, not an extrapolation from timings. Word encoding also visits `d*r` bit positions. The scan still tests N inverse candidates, and arithmetic/dictionary costs are not constant-time at arbitrary bit lengths.

## Fixed coverage and correctness

The suite contains **137 moduli and 822 order instances**:

- All 128 odd moduli from 1 through 255, under six orders.
- Nine additional fixed moduli: 257, 289, 323, 899, 1763, 3599, 10403, 47053, 64507.
- The maximum is **16 bits per coordinate**. No additional modulus is accepted by the program.

For each modulus, validation checks every emitted pair for range, congruence, and uniqueness. For each graph it reconstructs **all accepted paths**, pruning only the structurally checked all-zero residual; compares the reconstructed and encoded word sets; and decodes every accepted word back into the original pair set. No padded dense square is allocated for this verification.

An independent N-only histogram constructs `A[t]=#{x<N : x*x mod N=t}` and checks the count against `sum(A[t]*A[(t-1)%N])`. The enumeration's predicate checks and uniqueness, together with agreement with this independent complete count, also check completeness on the declared cases.

After construction, all **768 historical overlap instances** match the previous results in every complete layer-width vector, count, total states, nonterminal states, terminal states, edges with multiplicity, equal-child-node count, and peak width. All checks passed. The six orders encode the same predicate; these repeated encodings, historical checks, fresh dense pairs, and memory probe are not independent mathematical samples.

### Extension state counts

All numbers include reachable terminal states. The six columns use the order sequence specified above.

| N | Accepted pairs | x then y | y then x | LSB | MSB | Middle-out | Outside-in |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 257 | 256 | 598 | 584 | 717 | 720 | 741 | 730 |
| 289 | 272 | 595 | 617 | 818 | 802 | 882 | 889 |
| 323 | 288 | 449 | 468 | 870 | 829 | 890 | 952 |
| 899 | 840 | 1,165 | 1,129 | 2,365 | 2,421 | 2,486 | 2,569 |
| 1,763 | 1,680 | 2,208 | 2,235 | 4,645 | 4,702 | 4,949 | 5,063 |
| 3,599 | 3,480 | 4,396 | 4,478 | 9,782 | 9,953 | 9,640 | 10,153 |
| 10,403 | 10,200 | 13,029 | 13,370 | 28,249 | 28,505 | 29,230 | 29,373 |
| 47,053 | 46,620 | 57,377 | 57,828 | 128,279 | 127,739 | 130,167 | 130,385 |
| 64,507 | 64,000 | 75,601 | 76,330 | 176,127 | 175,388 | 177,811 | 177,396 |

For each of these nine cases, each tested interleaving has more states than the better blocked order. This remains an observation about these fixed orders and inputs, not a proof of global optimality or asymptotic ordering behavior. Smaller state count also does not ensure the smallest measured construction time.

### Exact work totals

The following totals cover the main sparse suite only; the paired dense blocks and allocation probe reuse cases and have separate records.

| Work or validation | Total |
|---|---:|
| Candidate visits, including the N=1 special case | 145,477 |
| Modular inverse attempts | 145,476 |
| Successful inverses / rejected nonunits | 140,866 / 4,610 |
| Accepted pairs, including the N=1 output | 140,867 |
| Histogram source visits / products | 145,477 / 145,477 |
| Present child-prefix visits across orders | 13,184,513 |
| Parent-prefix pair visits across orders | 12,340,133 |
| Child dictionary lookups | 24,680,266 |
| Intern dictionary lookups | 12,340,133 |
| Accepted-word insertions across orders | 845,202 |
| Present prefix entries across all layers/orders | 13,185,335 |
| Encoding bit-position visits | 25,081,440 |
| Weighted count additions | 1,955,177 |
| Accepted graph paths reconstructed | 845,202 |

For N=253 with x then y, the sparse compiler visits **1,654 parent pairs**, while the dense compiler visits **65,535**. They retain exactly the same **306 states and 608 edges**. At N=64507, x then y uses **962,292 parent-pair visits**; the middle-out order uses **1,033,546**. The corresponding padded truth space has **4,294,967,296 positions**, which was not allocated or benchmarked densely.

## Timings and fully charged costs

For each sparse order, the recorded first-answer cost is

```text
setup + inverse candidate scan + word encoding + sparse compilation + weighted count
```

The first validated answer also includes pair validation, complete accepted-path reconstruction and decoding, histogram construction, and the scalar comparisons. Setup conservatively creates all six order lists. Candidate enumeration, pair validation, and the histogram are physically shared within one modulus but are each charged once to every hypothetical first answer. No work is shared across different moduli. The historical audit is reported separately.

| Stage | N=253, x then y (ms) | N=64507, x then y (ms) |
|---|---:|---:|
| Setup | 0.024997 | 0.117366 |
| Inverse candidate scan | 0.086440 | 39.555681 |
| Word encoding | 0.224137 | 154.733403 |
| Sparse compilation | 0.579033 | 597.044622 |
| Online weighted count | 0.020871 | 8.283620 |
| **First answer** | **0.935478** | **799.734692** |
| Pair validation | 0.047942 | 24.808321 |
| Accepted-path reconstruction and decoding | 0.667074 | 535.343365 |
| Histogram reference | 0.025498 | 8.438402 |
| All-order scalar comparison | 0.000461 | 0.005448 |
| **First validated answer** | **1.676453** | **1,368.330228** |

The histogram is much faster than constructing and verifying the graph in these examples. Even the inverse scan alone still visits every candidate. The sparse graph result is not a claim to improve scalar collision counting over that reference.

### Same-run small dense comparisons

Fresh dense work is restricted to N=15,143,253,255: four reused moduli and 24 paired orders. For each such modulus the sparse block ran first, then the dense block. Each method's first answer includes its own measured candidate/truth preparation. The dense source is the exact reference copy. Its full truth-vector verification and count check also pass.

Sparse first-answer time was lower in **all 24 paired observations**. Representative x-then-y values are:

| N | Sparse first answer (ms) | Dense first answer (ms) |
|---:|---:|---:|
| 15 | 0.040912 | 0.141524 |
| 143 | 0.518812 | 17.181404 |
| 253 | 0.935478 | 20.322835 |
| 255 | 0.615477 | 19.721471 |

These are one retained paired pass, without randomization or repeated timing samples. Python data structures, allocation, garbage collection, and process state contribute to the measured times. They do not establish an asymptotic speedup, and no dense timing was attempted for an extension case.

### Amortization

Raw results give projections for 1, 10, and 100 evaluations of the **same compiled N/predicate/order**. The unvalidated average is `construction/q + online`; the validated projection repeats the full observed validation cost for every evaluation. These are arithmetic projections using one measured online evaluation, not measurements of repeated-query performance. They do not remove construction from a first answer or provide free construction for new moduli. The physical case wall time divided by six is merely a batch average across six orders.

## Index and peak allocation

The logical index includes each stored node ID, two child IDs per nonterminal, terminal values, and the root ID. Its integer-field count excludes container overhead, integer object sizes, layer/order/prefix metadata, and verification sets. Unlike the old list-based format, sparse dictionaries explicitly store node IDs, so the two formats' integer-field figures should not be treated as identical byte costs.

A separate fresh allocation probe uses N=64507 with **middle-out**, the greatest-state order at that modulus. It has **177,811 states**, **355,618 edges**, **37,021 peak layer width**, and **19 equal-child nodes**. `tracemalloc` measured:

- **52,620,944 peak traced Python bytes**.
- **34,042,064 current traced Python bytes** after verification returned.
- **12.348609 seconds** with tracing enabled, which is not an ordinary-speed timing.

The probe includes fresh order setup, inverse enumeration, word encoding, sparse compilation, counting, pair checks, and complete accepted-path reconstruction/decoding. The pairs, words, and graph remain alive at the reading; verification's temporary sets have returned. Batch records and the independent scalar reference are outside tracing. This is not process RSS, native allocation total, or a worst-case peak over every order and modulus. Avoiding a dense 2^32-entry vector is a separate structural fact from the measured traced allocation.

The full retained main suite plus the small paired dense blocks took **15.297647 seconds**; the historical audit took **10.757759 ms**; the separate allocation stage took **12.472780 seconds**. The overall boundary before result assembly was **27.781200 seconds**. These are nested measurements, not additive independent totals. JSON dictionary assembly, encoding, and file writing lie outside that overall boundary.

## Scope

The accepted-word construction resolves a concrete weakness of the previous graph builder: it no longer discovers sparse truth functions by scanning their entire padded square. The resulting graph semantics and widths remain unchanged on every overlap case. The new method still enumerates N candidates, stores the accepted words and intermediate prefixes, and performs work exponential in the bit length in this fixed representation. No factorization procedure, cryptographic trial, improvement over the histogram counting baseline, or universal ordering theorem follows from this experiment.

# Exact divisor intervals for distinct semiprimes

By **Dom the Developer**.

Write N = pq with primes q < p and U = floor(sqrt(N)). For any interval of
positive integers below p, compute G as the GCD of N and the product of the
interval terms modulo N. The larger prime divides no term, so G is 1 or q.
The interval [lo, hi] with lo ≥ 2 contains a divisor precisely when
lo ≤ G ≤ hi. For example, [6, 6] gives G = 3 at N = 129. The interval
contains a multiple of 3, and the recovered factor lies outside the interval.

[IntervalGCD.lean](Research/IntervalGCD.lean) proves the interval predicate,
the one-GCD recovery on [2, U], and its exact U − 1 reference multiplication
count. The two-sided threshold selects the shorter of [2, t − 1] and [t, U],
with min(t − 2, U + 1 − t) modular multiplications for 2 ≤ t ≤ U. It also
supplies the previously certified threshold search. A positive GCD gives
the smaller factor directly, followed by one exact division.

For even binary input length b = 2k + 6, the first threshold is 2^(k + 2)
and the shorter-side reference scan costs at least 2^k modular multiplications
before making the first decision. The proof uses the canonical input lower
bound N ≥ 2^(b − 1) to lower-bound both candidate interval widths.

The [dyadic reference search](Research/DyadicIntervalGCD.lean) starts at 2,
uses disjoint doubling intervals clipped at U, and stops at the first
nontrivial GCD. It recovers the smaller prime with at most
min(U − 1, 2q − 2) reference modular multiplications and floor(log2 U)
GCD calls. These are arithmetic counts. For a block evaluator with
square-root width cost, the square roots of the doubling widths form a
geometric sum of order sqrt(q), apart from backend polylogarithmic factors.

The product splits over adjacent intervals. For an explicit block computation
with degree s, k evaluation points, and a tail r < s, the width is W = sk + r.
If s and k are both at most C, Lean proves W < C(C + 1). An interval evaluator
that materializes both lists must therefore use a list or polynomial of size
at least on the order of sqrt(W). At W = floor(sqrt(N)) − 1, that is exponential
in binary input length. Strassen batching and interval divisor algorithms
provide the established comparisons. [Costa and Harvey](https://doi.org/10.1090/S0025-5718-2013-02707-X) · [Kim and Cheon](https://doi.org/10.1090/S0025-5718-2014-02840-8)

## Synthetic measurements

The [benchmark](../problems/rsa/artifacts/interval-threshold/benchmark.py)
uses the repository's existing bounded polynomial kernel. The
[receipt](../problems/rsa/artifacts/interval-threshold/results.json) records
4,976 exact interval checks, including 142 false positives for the
`G > 1` shortcut. Streaming products, full-stride batching and odd-only
batching passed the exact endpoint checks. The timings are medians of five
fresh calls. The kernel admits moduli through 2^40.

At width 524,288 on the multiple-only miss, direct testing took 42.65 ms,
streaming took 60.55 ms, and odd-only batching took 49.17 ms. Batching used
29,941 scalar modular products and 479 packed integer products on that row.
Those operation types have different costs.

The [doubling-band control](../problems/rsa/artifacts/interval-threshold/doubling_bands.py)
returned the smaller prime for all six synthetic 40-bit inputs. At q = 4,093,
it took 2.53 ms versus 32.14 ms for the same batched evaluator over the full
odd prefix. At q = 150,001, the times were 38.36 ms and 39.66 ms. These are
comparisons to full-prefix batching. [Doubling-band receipt](../problems/rsa/artifacts/interval-threshold/doubling_results.json)

To reproduce from the repository root:

```sh
python3 problems/rsa/artifacts/interval-threshold/benchmark.py --output /tmp/interval-benchmark.json
python3 problems/rsa/artifacts/interval-threshold/doubling_bands.py
```

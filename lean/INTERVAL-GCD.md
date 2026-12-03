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

## What the compressed summary buys

[IntervalCompression.lean](Research/IntervalCompression.lean) proves that
replacing each operand by its GCD with N preserves the GCD of their product.
Two residues induce the same GCD under every continuation exactly when their
summaries agree. The four possible interval summaries of a distinct semiprime
are 1, q, p, and N. All four occur on singleton intervals. Below the larger
prime the earlier interval theorem reduces the possibilities to 1 and q.

When the factors are supplied, two quotient tests compute the summary of any
half-open interval, including empty intervals. For each factor d, compute the
last multiple of d at or below the right endpoint and compare it to the left
endpoint. On b-bit factors and endpoints, two ordinary long divisions and
fixed-size arithmetic take O(b²) bit operations. Conversely, a single exact
summary on [2, floor(sqrt(N))] returns q, followed by a division to recover p.
This proves a pair of arithmetic reductions. A verified charge in the
repository's finite-control machine is a separate requirement.

[IntervalWheelCost.lean](Research/IntervalWheelCost.lean) charges the size M of
a full explicit wheel scan as well as the block degree and point count. If
all three sizes are at most C, the original interval width is strictly below
C²(C+1). The proof counts at least one survivor per complete wheel period.
It also proves a sharper density bound. A wheel of 210 retains exactly 48
residues in every complete period, giving W < 210 + 5C(C+1) when C caps the
degree and point count. These limits apply to the explicit constructions.

## Can the compressed state skip ahead?

[PrefixSummaryRecurrence.lean](Research/PrefixSummaryRecurrence.lean) proves the
exact capped factorial GCD. At width k, take the GCD of N and the factorial of
min(k, floor(sqrt(N))). The sequence is 1 for k < q and q for k ≥ q.

The minimum fixed lag is exactly q. Any shorter lag sees two identical windows
of ones, one followed by 1 and one followed by q. The update may be nonlinear
and may depend on the modulus. It receives just the past outputs and uses one
rule at every position. The lag is the window span. An autonomous hidden-state generator also needs q+1
distinct reachable states. If it repeats at i < j ≤ q, advancing both states by
q − j forces equal outputs at i + q − j and q. A saturated counter with q supplied
attains the state count, and saturated addition jumps directly to any position.
These are state and lag bounds for the stated models. The counter can store
its state in O(log(q)) bits. Public construction of the cut remains open.

For balanced products with p ≤ 2q and even bit length b = 2k + 2, Lean proves
that every such window update needs lag at least 2^k. At 4,096 bits this means
at least 2^2047 past outputs. This follows from N ≥ 2^(b−1) and N ≤ 2q².

## Recovering a factor after a saturated power GCD

[PowerGCDRecovery.lean](Research/PowerGCDRecovery.lean) uses a public base a
and a public exponent E supplied as a list of prime factors. The first probe
computes gcd(N, a^E − 1). If it returns N, the search tests one prime deletion
at a time. A deletion is accepted when both local congruences survive and
rejected when both fail. If exactly one survives, the GCD yields its prime.
The implementation uses binary modular powering. [Pollard p−1 baseline](https://cacr.uwaterloo.ca/hac/about/chap3.pdf)

Lean proves that the saturated search returns a factor exactly when the orders
of a modulo p and q differ. If every probe gives 1 or N, each retained prime is
necessary for both local orders. Each order divides the final exponent. If
one were a proper divisor, a prime divisor of the quotient could be deleted
while retaining that order, a contradiction. The final exponent is therefore
both orders. The full search returns both factors after a successful probe and
supplies the compressed interval-GCD evaluator.

At most one modular-power and GCD probe is spent per listed prime factor of E,
in addition to the initial probe. With E = lcm(1, …, B), its bit length and
prime list length are O(B log B). For B polynomial in the input bit length,
schedule construction, arithmetic, and the probe loop take polynomial bit
time using ordinary integer arithmetic. The success criterion retains the
local-order divisibility conditions. The probe count is kernel-checked. An
end-to-end runtime in the repository's finite-control model remains open.

The [experiment and replay](../problems/rsa/artifacts/interval-threshold/exponent_refinement.py)
tested 4,560 small odd semiprimes at four bounds. At B = 128, the first GCD
found 704 factors, returned 1 in 28 cases, and saturated in 3,828 cases. Full
refinement recovered 3,823 of the saturated cases. The 2-only control recovered
2,799. The five saturated misses had equal local orders for base 2.

The deliberately structured 4,096-bit input used B = 4,096 and E of 5,925 bits.
One initial probe and 24 refinement probes recovered the factor pair in 4.63 s
of search time, excluding fixture and schedule construction. The refinement
read the modulus and the public schedule. Both recovered factors passed
Pocklington certificate verification using small primes certified by trial
division. The Lean executable independently recovered a factor in the same
25 probes. The receipt includes the synthetic modulus and both certificates.
[Replay receipt](../problems/rsa/artifacts/interval-threshold/exponent_refinement_results.json) · [Pocklington's criterion](https://androma.org/theorems/12101)

Replay from the repository root without regenerating the input.

```sh
python3 problems/rsa/artifacts/interval-threshold/exponent_refinement.py --replay problems/rsa/artifacts/interval-threshold/exponent_refinement_results.json
```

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

Run these commands from the repository root.

```sh
python3 problems/rsa/artifacts/interval-threshold/benchmark.py --output /tmp/interval-benchmark.json
python3 problems/rsa/artifacts/interval-threshold/doubling_bands.py
python3 problems/rsa/artifacts/interval-threshold/check_compression.py --large
```

The [compression check](../problems/rsa/artifacts/interval-threshold/check_compression.py)
matched 60,189 intervals against streamed multiplication. The optional
large test used a supplied pair of 2,048-bit probable primes and checked
seven intervals for their 4,096-bit product. Its full square-root interval
has a 2,048-bit width. The wide checks use an independent first-multiple
formula, and the short crossing also uses streamed multiplication. [Receipt](../problems/rsa/artifacts/interval-threshold/compression_results.json)

The targeted Lean 4.35.0 build of the full `better` import closure passed.
The audit covered 28 modules and 281 declarations with warnings treated as
errors. Its only reported axioms were `propext`, `Classical.choice`, and
`Quot.sound`.

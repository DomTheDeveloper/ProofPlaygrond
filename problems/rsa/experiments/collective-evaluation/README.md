# Collective evaluation: exact checks and RSA applicability

by Dom the Developer

## Executed results

The small-ring geometric-evaluation identity passed **215,595 exact output comparisons**, exhausting **71,865 coefficient triples** across five composite rings. A separate factor-assisted audit found that all five previously generated **1,024-bit** products support **2,048 distinct geometric evaluation points modulo both generator-supplied prime factors**. The associated evaluation matrices are therefore invertible, under the recorded prime-factor assumption.

These are arithmetic correctness and structural results. No higher-bit performance benchmark or unknown-factor recovery was completed.

| Existing input | Earlier root-based transform: maximum length | New geometric grid: points distinct modulo each factor |
|---|---:|---:|
| generated-1024-01 | 2 | 2,048 |
| generated-1024-02 | 8 | 2,048 |
| generated-1024-03 | 2 | 2,048 |
| generated-1024-04 | 2 | 2,048 |
| generated-1024-05 | 2 | 2,048 |

**2,048 is a point count in this table, not an RSA bit length.** The grid audit performed 20,470 modular doublings using the supplied factors, checked all five product identities and bit lengths, and observed no return of a power of two to 1 through exponent 2,047 modulo either factor. It established a lower bound on the orders, not their exact values. No determinant or full evaluation matrix was constructed.

[Machine-readable record](polynomial_validation_results.json) · [Replay verifier](verify_validation_record.py) · [Historical source archive](../../artifacts/research-record/)

The record's publication-status field is a snapshot from its creation before this publication. It is not a live GitHub status.

## Complete finite coefficient checks

For every triple of residues, evaluate the degree-at-most-two polynomial at 1, 2 and 4. The chirp formula was compared with independent direct substitution. A separate complete enumeration counted images and fibers.

| Modulus | Coefficient triples | Output comparisons | Distinct output triples | Preimages per attained output |
|---:|---:|---:|---:|---:|
| 9 | 729 | 2,187 | 243 | 3 |
| 15 | 3,375 | 10,125 | 1,125 | 3 |
| 21 | 9,261 | 27,783 | 3,087 | 3 |
| 25 | 15,625 | 46,875 | 15,625 | 1 |
| 35 | 42,875 | 128,625 | 42,875 | 1 |
| Total | 71,865 | 215,595 | — | — |

Correct evaluation does not require injectivity. For these three-point maps, the integer matrix has Smith normal form diag(1,1,6): it has an entry 1, a two-by-two minor 1, and determinant 6. Consequently its kernel modulo m has size gcd(m,6), and its image has size m^3/gcd(m,6). The exhaustive counts agree. When 3 divides m, the nonzero coefficient vector (2m/3,0,m/3) evaluates to zero at all three points.

The original correctness and image enumerations visited the same finite domains separately. They do not represent 143,730 distinct coefficient triples. The replay verifier combines both checks in one pass. The original loop timings in the JSON are correctness-check observations, not convolution performance measurements, and are not expected to reproduce exactly.

## General geometric-evaluation identity

Let m be any odd integer at least 3, let n be positive, and let the supplied polynomial be

    f(X) = sum(i=0..n-1) a_i X^i.

Put tau(k)=k(k-1)/2 and define, modulo m,

    u_i = a_i * 2^(-tau(i)),       0 <= i < n,
    r_i = u_(n-1-i),              0 <= i < n,
    v_t = 2^tau(t),               0 <= t <= 2n-2.

Since 2 is a unit modulo m, the negative powers are valid. For the ordinary convolution c=r*v,

    f(2^j) = 2^(-tau(j)) * c_(n-1+j) mod m,   0 <= j < n.

Indeed, c_(n-1+j)=sum_i u_i v_(i+j), and
tau(i+j)-tau(i)-tau(j)=i*j converts that expression to
2^tau(j) sum_i a_i 2^(i*j). This proves the identity, including n=1.
Only powers of the unit 2 are inverted; zero-divisor coefficients cause no problem. Repeated points do not invalidate forward evaluation.

The arrays can be built using successive ratios in O(n) modular operations. The convolution and its workspace are additional costs. A naive convolution can be slower than direct evaluation. The backend must support the composite modulus; an incompatible roots-of-unity transform cannot be assumed valid inside it.

This package implements a fixed degree-two verifier. A general fast geometric evaluator was not implemented or benchmarked here. The identity is not claimed as a novel algorithm.

## Exact information-preservation criterion

For the n-by-n matrix V with entries V[j,i]=2^(i*j),

    det V = 2^(n*(n-1)*(n-2)/6)
            * product(d=1..n-1, (2^d-1)^(n-d)).

Proof: the Vandermonde determinant is the product over a<b of
(2^b-2^a). Factor each difference as 2^a*(2^(b-a)-1), sum the exponents a,
and group pairs by d=b-a.

For N=pq with distinct odd primes, this determinant is a unit exactly when

    ord_p(2) >= n and ord_q(2) >= n.

The executed known-factor audit establishes this condition for n=2048 on all five stored products. It uses the prime factors returned by the original generator; it is not an N-only recovery method. Primality relies on the original standard RSA generation record, with no independent certificates.

Invertibility here recovers polynomial coefficients from polynomial evaluations. It does not recover the prime factors of N or supply a useful factoring polynomial.

## Original fixed-field benchmark

The three original artifacts are preserved byte for byte:

- [Source](batch_polynomial_evaluation.py)
- [Explicit polynomial inputs](polynomial_inputs.json)
- [Recorded results](polynomial_evaluation_results.json)

They implement a classical radix-2 transform over the fixed prime 998244353, a **30-bit modulus**.

| Coefficients / points | Plan build (ms) | Transform median (ms) | Horner median (ms) | Evaluation ratio |
|---:|---:|---:|---:|---:|
| 256 | 0.023786 | 0.239721 | 3.745641 | 15.625 |
| 512 | 0.064467 | 0.610219 | 14.625075 | 23.967 |
| 1,024 | 0.126129 | 1.416603 | 58.201620 | 41.085 |
| 2,048 | 0.333232 | 3.550848 | 244.358348 | 68.817 |

Three alternating-order repetitions support each median. This ratio compares evaluation alone. It is not an RSA factoring speedup, a large-modulus measurement, or a guarantee on other machines.

At 2,048 points, T_build was 0.333232 ms; common field validation was 1.633660 ms once, reference-point setup 0.173161 ms, and fixture generation 0.367894 ms. T_online had median 3.550848 ms. T_verify included the 244.358348 ms Horner median plus equality checks. S_index was 74,399 bytes of reachable Python plan objects. Incremental traced S_peak was 166,956 bytes for plan construction and evaluation, excluding pre-existing inputs and interpreter. Process peak RSS at result assembly was 15,466,496 bytes.

The first plan-plus-evaluation answer took 3.493671 ms; including full Horner verification it took 239.813172 ms. The corresponding three-answer amortized costs were 3.941569 ms and 246.027959 ms. These exclude startup and the separately reported common validation and fixture-generation costs. They are arithmetic-answer costs, not recovery costs.

## Reproduction and provenance

From this directory, run:

    python verify_validation_record.py

It replays the finite checks and the known-factor grid audit against the committed inputs and record. It does not generate keys, recover factors, or reproduce historical timing samples.

To rerun the original fixed-field benchmark, copy its source into a separate temporary directory and run that copy. The original program writes its output files beside itself, so running it directly here would replace the frozen inputs and result record.

The [archive manifest](../../artifacts/research-record/manifest.json) covers the 65 unchanged historical files and their original source/fixture hash links. This experiment contains the three fixed-field files once, rather than duplicating them into the archive. Cross-round imports remain intact in the archive.

This work has separate source and data provenance from the repository's pre-existing batched-evaluation project. Its separate ten-input trial and benchmark results are not included in the counts here.

## Status and paths forward

The executed results are the bounded checks, structural audits and original fixed-field benchmark above. Higher-bit RSA evaluator timings, a general fast convolution evaluator, and unknown-factor recovery remain unperformed. Recovery successes, failures, timeouts, runtime, first-answer cost, amortized cost and the six recovery cost fields are unmeasured.

The next generic algebra target is a composite-compatible implementation of the proved convolution identity, checked against direct evaluation. Any timing study must vary operand width and point count separately, charging construction, setup, verification and memory. Supplying useful polynomial coefficients and connecting outputs to a recovery claim remain separate obligations.

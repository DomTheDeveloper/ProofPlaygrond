# Exact transformations, prepared floor sums, and exclusion certificates

This document explains the new results in release 0.3.0. The proof sources are
`Sieve/ExactTransform.lean`, `Sieve/IntegerPolynomial.lean`,
`Sieve/Periodic.lean`, `Sieve/BulkPolynomial.lean`, `Sieve/BulkBounds.lean`, and
`Sieve/BulkExclusion.lean`. `verification.json` records the complete rebuild and
theorem audit. The Python implementation is independently cross-checked; it is
not extracted from Lean or formally verified as Python source.

## A. Stronger constraints require an exact justification

Suppose a supplied certificate establishes

\[
L(x)=aL_0(x),\qquad R(x)=aR_0(x),\qquad a\ne0.
\]

Then the exact solution sets agree:

\[
L(x)=R(x)\iff L_0(x)=R_0(x).
\]

The normalized test modulo a fixed integer \(m\) preserves every exact solution
and implies the original test modulo \(m\). The reverse implication can fail.
The information gained has an exact characterization:

\[
\boxed{aL_0(x)\equiv aR_0(x)\pmod{am}
\iff L_0(x)\equiv R_0(x)\pmod m.}
\]

The Lean theorem allows signed nonzero \(a\). For the usual positive-modulus
interpretation one can take \(a,m>0\). Cancellation at the **same** modulus has
a different premise: the module checks that a supplied inverse satisfies
\(ba\equiv1\pmod m\). A supplied Bezout equality is also sufficient.

### A concrete strict improvement

Take the exact equation \(2x=2\), candidates \(x\in\{0,\ldots,7\}\), and
modulus 2.

| Test | Survivors |
| --- | --- |
| Original equation modulo 2 | 0, 1, 2, 3, 4, 5, 6, 7 |
| Normalized equation \(x=1\) modulo 2 | 1, 3, 5, 7 |
| Original equation modulo 4 | 1, 3, 5, 7 |

The exact witness 1 survives every sound test. The normalized test rejects four
additional candidates at the original modulus. This does not make the modular
test exact: 3, 5, and 7 still survive. The lifted-modulus equivalence explains
the improvement without treating it as unexplained new information.

The module also proves exact root-set preservation for a polynomial whose
coefficient list is a supplied nonzero scalar multiple of another list. It does
not discover maximal coefficient content or prove a greatest-common-divisor
normalizer. Its `ContentCertificate` stores the factorization evidence; names
such as `primitiveLeft` do not assert that a coefficient gcd is one.

Principal declarations are `content_exact_equivalence`, `primitive_test_sound`,
`normalized_refines_original`, `lifted_modulus_equivalent_normalized`, and
`normalization_preserves_exact_candidates`, in `CertifiedSieve.ExactTransform`.

## B. An implemented bulk evaluator for signed polynomial floor sums

Fix integer-coefficient polynomials \(P,E\), a positive integer denominator
\(D\), and a natural query length \(n\). The specification is

\[
F(n)=\sum_{i=0}^{n-1}
\left(\left\lfloor\frac{P(i)+E(i)}D\right\rfloor
-\left\lfloor\frac{P(i)}D\right\rfloor\right).
\]

The coefficients and the values of \(P\) and \(E\) may be negative. In
particular, this is a signed floor-difference sum, not automatically a count of
positive events. The denominator is fixed for each prepared plan. Queries use
nonnegative indices; a denominator varying with the index is outside this API.

### Separate the polynomial contribution from a periodic correction

Put

\[
c(i)=P(i)\bmod D-(P(i)+E(i))\bmod D.
\]

Integer division with remainder gives the pointwise exact identity

\[
D\left(\left\lfloor\frac{P(i)+E(i)}D\right\rfloor
-\left\lfloor\frac{P(i)}D\right\rfloor\right)=E(i)+c(i).
\]

Every integer polynomial satisfies \(P(i+D)\equiv P(i)\pmod D\). Consequently
\(c(i+D)=c(i)\). `correction_period` proves this universally from polynomial
congruence; finite sampling is not used to justify an infinite period.

Prepare the full prefix table

\[
T(r)=\sum_{i=0}^{r-1}c(i),\quad 0\le r\le D,
\qquad C=T(D).
\]

If \(n=qD+r\), where \(0\le r<D\), the correction sum is exactly

\[
\sum_{i<n}c(i)=qC+T(r).
\]

### Check a polynomial antidifference

Supply an integer polynomial \(A\) and a positive integer \(a\) with

\[
A(x+1)-A(x)=aE(x).
\]

The checker forms the coefficient list of
\(A(x+1)-A(x)-aE(x)\) and verifies that every coefficient is zero.
`antiderivativeCheck_sound` proves that success implies the identity for every
integer \(x\). The Python constructor obtains a candidate using exact rational
arithmetic and clears its denominators; the Lean interface checks a supplied
candidate. A general theorem proving termination and completeness of the
Python candidate generator is not part of the formalization.

Telescoping and the periodic correction yield

\[
\boxed{
(aD)F(n)=A(n)-A(0)
+a\left(\left\lfloor n/D\right\rfloor C+T(n\bmod D)\right).
}
\]

The evaluator performs exact division by \(aD\). The Lean correctness theorem
proves its result equals the original sum for every natural \(n\). The Python
query checks that the final division has zero remainder, in addition to the
complete validation performed when a plan is prepared.

For a fixed residue class of \(n\) modulo \(D\), the formula is a polynomial
expression with rational coefficients. Thus the formula also exhibits the
usual quasi-polynomial structure: \(P\) affects the periodic correction, while
the higher-degree growth comes from the antidifference of \(E\). This is a
mathematical consequence of the displayed formula, not a separately formalized
polynomial-ring classification theorem or a claim of novelty.

### The actual Lean interface

`BulkPolynomial.Plan` stores the polynomials, positive scale and modulus,
successful coefficient certificate, cache array, and proof that the full cache
check succeeds. Its main operations are:

```lean
build P E A a D : Option Plan
buildWithCache P E A a D cache : Option Plan
query plan n : Int
queryInterval plan start count : Int
```

`build` returns a plan exactly when the scale and modulus are positive and the
coefficient certificate passes. It constructs a correct cache. The external
cache constructor additionally checks its size, zero origin, and every
successive difference against the true correction sequence.

`query_correct` applies to every inhabitant of `Plan`. Theorems for successful
construction also prove that the returned plan preserves the caller's actual
inputs, so the result concerns the requested sum. Invalid certificates, zero
modulus, nonpositive scale, and invalid external caches are rejected.

The interval operation returns the sum on \([start,start+count)\) using two
prepared queries. `queryInterval_correct` proves that exact endpoint convention.

### The Python interface

From the project directory:

```python
import sys
sys.path.insert(0, "python")
from bulk_floor import PeriodicFloorPlan

plan = PeriodicFloorPlan.prepare(
    polynomial=[29, -17, 0, 3, 0, -4, 1],
    offset=[7, 1, 3, 0, 2],
    modulus=1009,
)
assert plan.validate()
assert plan.prefix(1_000_000) == 396431119922365377271218639
value = plan.prefix(10**1000 + 123)
interval_value = plan.interval(100, 107)  # Python uses lower, upper.
```

Coefficient lists use increasing degree order. The Python interval API takes
**lower and upper endpoints**, whereas Lean takes **start and length**. The
default preparation budget is \(D\le65{,}536\); overriding that budget does not
remove the cost of constructing a full period.

Use plans returned by `prepare`. Python permits manually constructing or
replacing dataclass fields; such an object must pass `validate` before its
queries are trusted. Query integrality alone is not a complete integrity check.
The Lean proof-carrying type has a stronger construction guarantee than an
ordinary Python object.

## C. A zero bulk query now connects to an exclusion certificate

Let

\[
\delta(x)=\left\lfloor\frac{P(x)+E(x)}D\right\rfloor
-\left\lfloor\frac{P(x)}D\right\rfloor.
\]

On a specified interval \(I=[s,s+\ell)\), assume \(E(x)\ge0\) for all its
integer points. Positive \(D\) implies \(\delta(x)\ge0\). The generic
nonnegative-prefix theorem and actual prepared evaluator therefore prove

\[
\boxed{\operatorname{queryInterval}(plan,s,\ell)=0
\iff \forall x\in I,\ \neg(\delta(x)>0).}
\]

This is `BulkExclusion.queryInterval_zero_iff_empty`, expressed using the
existing `Atlas.EmptyFor` interface. Nonnegativity is interval-local; mixed
signed coefficient lists are allowed if the required values are nonnegative
on the certified region.

For a different target property `Good`, an additional supplied implication is
required:

\[
x\in I\ \text{and}\ Good(x)\quad\Longrightarrow\quad\delta(x)>0.
\]

`queryInterval_zero_excludes_good` then proves that `Good` has no point in that
interval. A finite list of such certificates gives a certified union.
`covered_certificates_exclude` excludes a claimed domain only with an explicit
proof that the union covers it. The module does not discover the implication,
find useful regions automatically, or supply continuous geometric coverage.

### Why signed cancellation cannot certify emptiness by itself

The module contains a kernel-checked executable counterexample:

\[
P(x)=0,\qquad E(x)=1-2x,\qquad D=1.
\]

The two increments at indices 0 and 1 are \(1\) and \(-1\), so the interval
sum is zero despite a positive crossing at index 0. The example uses a valid
prepared plan with \(A(x)=2x-x^2\) and \(a=1\). Therefore the nonnegativity
premise is logically necessary for this exclusion argument.

## Costs and magnitude bounds

The table construction performs exactly \(D\) declared evaluations of the
correction sequence and retains \(D+1\) entries. `BulkBounds` proves

\[
-(D-1)\le c(i)\le D-1,
\qquad |T(r)|\le r(D-1)\le D(D-1)\quad(0\le r\le D).
\]

The first statement concerns the instrumented builder's source-evaluation
count. It is not a complete CPU-operation count. The Python implementation also
checks every cache recurrence, adding another traversal of the full period.

With dense coefficient lists and \(k=\max(\deg P,\deg E)\), those passes use
\(O(D(k+1))\) modular Horner steps, with the empty polynomial treated in the
usual constant-work manner. The antidifference construction and coefficient
check require additional coefficient work. The exact rational triangular
construction has quadratically many coefficient updates in the offset degree;
binomial arithmetic, fraction arithmetic, and coefficient sizes still have to
be charged in a bit-cost analysis.

A prepared query uses polynomial evaluation, a constant number of large-integer
arithmetic operations outside that evaluation, and two table reads. It does
not scan \(n\), \(n/D\), or a new partial period. The number of polynomial
evaluation steps depends on the degree of \(A\); their bit cost depends on
the sizes of \(n\), the coefficients, and the intermediate values.

Under an ordinary signed binary encoding, the proved table bound implies
\(O(D\log(D+1))\) integer payload bits, plus representation overhead. That
encoding consequence is explained here; the Lean module proves the underlying
magnitudes and entry counts, not a bit-length or allocation theorem.

**The decisive limit is numeric \(D\).** Preparing a full period is not
polynomial in the bit length \(\log D\). This method removes dependence on
the long query interval after preparation; it does not solve preparation for
an enormous denominator. A 1,001-digit query length with \(D=1009\) is a
different task from preparing a 1,001-digit denominator.

## Recorded benchmark

The synthetic benchmark uses

\[
P(x)=29-17x+3x^3-4x^5+x^6,\qquad
E(x)=7+x+3x^2+2x^4,\qquad D=1009.
\]

The checked antidifference is

\[
A(x)=104x-15x^2+25x^3-15x^4+6x^5,\qquad a=15.
\]

All figures below are observations from the recorded CPython run, not
complexity theorems or promised performance. See `receipts/baseline-v0.3-bulk-benchmark.json`.

| Measured cost | One million terms | \(10^{1000}+123\) terms | 1,000 prepared queries |
| --- | ---: | ---: | ---: |
| Antidifference construction | 0.1013 ms | 0.0754 ms | 0.0741 ms |
| Residue table construction | 1.7441 ms | 0.9465 ms | 0.9217 ms |
| Coefficient and full cache verification | 1.5913 ms | 1.0671 ms | 1.3881 ms |
| Complete preparation, including other overhead | 3.4551 ms | 2.1070 ms | 2.4068 ms |
| First online query | 7.602 microseconds | 92.349 microseconds | — |
| Complete first answer | **3.4631 ms** | **2.1997 ms** | **2.4140 ms** |
| Warm query median, 31 repetitions | 1.392 microseconds | 83.225 microseconds | — |
| Complete batch, including preparation | — | — | **3.3512 ms** |
| Amortized per query, including preparation | — | — | **3.3512 microseconds** |

The batch uses \(n_i=1{,}000{,}000+7919i\), \(0\le i<1000\). Every batch
answer matched an independent Newton-forward-difference summation oracle for
\(E\), combined with a separately evaluated complete correction period.

The directly enumerated million-term sum took **1.15075 seconds** and agreed
exactly with the bulk answer

```text
396431119922365377271218639
```

That is an observed **332.3 times** ratio against the complete fresh-plan
first-answer cost. The direct baseline was measured once. The huge query
returns a **4,997-digit integer** and has no measured direct-enumeration
baseline; no enormous-input speedup or extrapolated direct runtime is claimed.

"First answer" means that the Python integer has been computed. It includes
new preparation and the first query, while process startup, module imports,
independent verification, decimal rendering, hashing and report writing are
outside the timer. The slightly faster preparation in the huge-query run is
runtime variation, not evidence that larger queries are cheaper.

The retained plan occupies approximately **37.9 KB of Python objects**. In
separate instrumented runs, peak traced Python allocations are 51,504 bytes
for the million-term query, 51,488 bytes for the huge query, and 91,580 bytes
for the batch with all 1,000 outputs retained. Inputs already exist when
tracing starts. These measures are not process RSS or a formal memory bound.

## Evidence and reproduction

The new exact-transformation suite passes **154,126** bounded assertions. The
bulk suite passes **1,135** Python assertions across 33 signed polynomial
families, plus **631 scalar comparisons against actual Lean output** across
five batches. Those five batches group the scalar comparisons; they are not
five additional independent survivor-list tests.

The bulk controls include direct small-prefix and interval sums, independent
coefficient arithmetic, valid constant shifts of \(A\), invalid coefficient
changes, corrupted external caches, invalid scales and moduli, large signed
coefficients, zero offsets, and huge-prefix checks. Fresh isolated compilation
of the relevant Lean modules prevents these comparisons from silently using
stale compiled source.

```bash
python3 verify_all.py
lake env lean BulkDemo.lean
python3 python/benchmark_bulk_floor.py
```

The benchmark is separate from the correctness gate because elapsed time is
environment-dependent. The reports record source hashes. Full package details
and remaining mathematical obligations are in `README.md`.

## What remains

The next substantive improvement would replace full-period preparation with a
verified compressed representation for a precisely stated arithmetic family.
Its construction, size, incomplete-prefix queries, coefficient sizes, and
verification cost all need bounds. A period reduction must be proved for all
indices; agreement on a finite sample does not suffice.

For stronger constraints, the current supplied-content and inverse certificates
can serve as targets for a future verified normalizer. Its discovery cost and
information gain should be compared with simply lifting the original modulus.

For coverage, this release now has an actual evaluator-to-exclusion bridge.
Continuous logarithmic geometry, useful region selection, detection-implication
construction, and a total bit-cost bound for a complete family remain distinct
obligations. The package establishes no new general factoring exponent or
factoring performance result.

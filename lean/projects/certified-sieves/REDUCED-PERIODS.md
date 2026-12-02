# Automatic normalization and certified shorter-period evaluation

Release 0.4.0 advances the preceding exact arithmetic package in three connected
ways: automatic greatest-content normalization, polynomial certificates for
periods independent of the denominator, and prepared evaluation/exclusion using
those periods. All new Lean sources use the pinned Lean 4.19.0 toolchain and Std.
The Python implementations are independently checked against exact arithmetic
and actual Lean output; they are not formally extracted from Lean.

## 1. Automatic normalization now has a total correctness theorem

For an increasing-degree coefficient list

\[
P=[c_0,c_1,\ldots,c_d],
\]

compute \(g=\gcd(|c_0|,\ldots,|c_d|)\). Use content \(a=g\) when \(g>0\),
and the explicit convention \(a=1\) for the empty or all-zero list. Divide each
coefficient by \(a\), preserving the original list length and trailing zeros.

The finite reconstruction checker verifies

\[
a\ne0,\qquad P=aQ
\]

as an exact equality of coefficient lists. `Normalization.autoNormalize_success`
proves that the automatic construction succeeds for every input coefficient
list. The additional theorems prove:

- the chosen content is positive and divides every coefficient;
- every common signed coefficient divisor divides the chosen content for a
  nonzero polynomial;
- \(P(x)=aQ(x)\) for every integer \(x\);
- \(P(x)=0\iff Q(x)=0\) for every integer \(x\);
- \(Q\) has coefficient gcd one whenever the input has a nonzero coefficient.

Thus the new result includes discovery and its correctness, extending the
earlier supplied-factor interface. "Primitive" means coefficient gcd one; it
does not mean monic, irreducible, or that roots have been found.

The existing precision tradeoff is inherited:

\[
Q(x)\equiv0\pmod m\ \Longrightarrow\ P(x)\equiv0\pmod m,
\]

\[
\boxed{Q(x)\equiv0\pmod m\iff P(x)\equiv0\pmod{am}.}
\]

The normalization preserves exact roots and can strengthen the same-modulus
filter. Its strength is exactly identified with the original polynomial at
the lifted modulus.

### Checked example and zero convention

```text
Input:    [-6, 0, 12, -18, 0]
Content:  6
Output:   [-1, 0, 2, -3, 0]
```

The trailing zero is retained. The empty list and `[0,0,0]` retain their shapes
and use content 1. Supplied-factor normalization also accepts negative exact
factors, rejects zero factors, and rejects inexact division. It uses exact
reconstruction, so differently padded coefficient lists are not interchangeable
inside this particular finite checker.

Lean provides `normalizeBy`, `autoNormalize`, `normalizeRecord`, and
`automaticRecord`. Python provides `normalize_by` and
`NormalizedPolynomial.prepare`. The automatic path has the greatest-content
property; an arbitrary record that merely passes `validate` is certified for
exact reconstruction, not automatically certified as maximally normalized.

## 2. The correction period is a separate certified parameter

For integer polynomials \(P,E\), positive denominator \(D\), and natural \(n\),
the unchanged specification is

\[
F(n)=\sum_{i<n}\left(
\left\lfloor\frac{P(i)+E(i)}D\right\rfloor
-\left\lfloor\frac{P(i)}D\right\rfloor\right).
\]

Define

\[
c(i)=P(i)\bmod D-(P(i)+E(i))\bmod D.
\]

The original construction always used the valid period \(D\). The new
construction accepts a positive period \(m\), supported by finite certificates
that establish

\[
P(x+m)\equiv P(x)\pmod D,
\qquad E(x+m)\equiv E(x)\pmod D
\]

for every integer \(x\). These imply \(c(i+m)=c(i)\) for every natural index.

`CertifiedPeriod.periodCheck` computes the exact coefficients of
\(P(x+m)-P(x)\) and checks their divisibility by \(D\). Its soundness theorem
translates successful finite coefficient checking into universal evaluation
congruence. There is no inference from a sampled list of sequence values.

### A precise small example

Take

\[
P(x)=1+6x+3x^2,\qquad E(x)=-3+6x,\qquad D=12.
\]

The shift by 2 satisfies

\[
P(x+2)-P(x)=12x+24,\qquad E(x+2)-E(x)=12.
\]

The correction sequence has period 2, and the module proves it does not have
period 1. Its first two values are \(-9,9\). The prepared cache is therefore
\([0,-9,0]\), containing three entries instead of the thirteen entries in a
full denominator-period cache. With \(A(x)=3x^2-6x\) and scale \(a=1\), the
actual Lean query returns \(F(100)=2450\).

### Exact prepared formula

For the certified period \(m\), set

\[
T_m(r)=\sum_{i<r}c(i),\quad 0\le r\le m,
\qquad C_m=T_m(m).
\]

With the checked antidifference \(A(x+1)-A(x)=aE(x)\), \(a>0\), the formula is

\[
\boxed{(aD)F(n)=A(n)-A(0)+a\left(
\left\lfloor\frac n m\right\rfloor C_m+T_m(n\bmod m)\right).}
\]

The period in the quotient and table lookup is \(m\). The denominator of the
final exact division remains \(aD\). Confusing those two quantities would give
an incorrect algorithm.

`ReducedBulk.Plan` stores both parameters and their separate positivity proofs,
the antidifference certificate, both period certificates, and a checked cache.
`build` constructs the cache; `buildWithCache` checks a supplied one. The query
theorems apply to every accepted plan and every natural query length. A
recurrence-correct table paired with an invalid period is rejected: cache
validation cannot replace a global period proof.

An accepted period need not divide \(D\) or be at most \(D\). The generic
theorems only require a positive valid period. The default Python proposer
produces divisors of \(D\), while explicit certified periods can be different.

## 3. What the automatic period proposer does—and does not establish

The Python proposer starts with

\[
g=\gcd\bigl(D,\text{all nonconstant coefficients of }P\text{ and }E\bigr),
\qquad m_0=D/g.
\]

Constants impose no restriction on this shift. The seed is justified because
each coefficient of a shifted difference contains a nonconstant input
coefficient and at least one factor of \(m_0\).

The proposer then tries divisions by the fixed list
\(2,3,5,7,11,13\), retaining a smaller candidate only when both complete
coefficient period checks succeed. The final candidate is checked again before
a plan is accepted. This discovery routine is Python code; Lean validates its
returned certificates. The code does not claim to find the least period.

For \(P(x)=x^8\) modulo \(8192\), the nonconstant coefficient gcd is one,
but coefficient-checked shifts reduce the proposed period to \(1024\). This
example demonstrates a reduction beyond common coefficient scaling. A constant
offset does not change the period certificate requirement for \(E\).

### A proved limitation of coefficient certificates

For every integer \(x\),

\[
x^3-x=x(x-1)(x+1)\equiv0\pmod2.
\]

The polynomial function therefore has period 1 modulo 2. However,

\[
P(x+1)-P(x)=3x^2+3x
\]

has odd coefficients, so the coefficient-divisibility checker rejects that
true period. Lean proves both facts. The checker is sound but incomplete for
equality of polynomial functions on integer inputs.

There is a second restriction: checking periods of \(P\) and \(E\) separately
is a sufficient condition for a correction period. The correction itself may
have a smaller period. For example, \(E=0\) makes the correction zero regardless
of the period of \(P\). No least-correction-period theorem is claimed.

## 4. Construction, validation, query, and memory costs

The new builder performs exactly \(m\) declared correction-source evaluations
and retains exactly \(m+1\) cache entries. Complete recurrence validation
performs a further traversal of the period; Python also checks integer types.
Coefficient construction, period discovery, coefficient checks, and arithmetic
costs are additional work.

The formal magnitude bound is

\[
|T_m(r)|\le r(D-1)\le m(D-1),\qquad 0\le r\le m.
\]

Under ordinary signed binary encoding, the cache payload consequently requires
\(O(m\log(mD+1))\) bits, plus representation overhead. The Lean results prove
entry counts and magnitudes, not this encoding theorem or allocation behavior.

For dense coefficient lists with maximum degree \(k\), table construction and
recurrence checking require \(O(m(k+1))\) modular Horner steps. Polynomial shift
and antidifference construction require their own coefficient work. Binomial,
fraction, coefficient, and operand bit costs remain explicit unresolved parts
of a total bit-cost model.

When the certified period is short, preparation can be small even for a large
denominator. For arbitrary inputs, the proposed period can still equal \(D\).
The result is conditional on certified structure; it is not a uniformly small
period guarantee.

## 5. Exact integer validation boundary

Review found that numerical equality alone could admit floating-point entries
into a Python cache validator. A later large query could then round an answer.
The same issue allowed a fractional quotient coefficient to pass a
normalization reconstruction comparison.

Both were corrected. Certificate and cache validators now require lists or
tuples whose entries are exact Python integers, excluding booleans. Scales,
moduli and periods also receive integer-domain checks. The existing full-period
validator received the same correction. New regression cases cover these
externally constructed records. Normal `prepare` paths already created integer
data, but an external validator must enforce the same domain as Lean's `Int`.

This strengthens Python's checked boundary. It does not constitute a formal
refinement proof for Python execution. Manually constructed or replaced records
must still pass the complete validator before their query results are trusted.

## 6. Exclusion certificates remain connected to the actual query

The shorter-period interval operation is proved correct on \([start,start+count)\).
If offsets are nonnegative throughout that interval, a zero query is equivalent
to absence of positive floor increments. A separate supplied implication from
a property `Good` to a positive increment yields `Atlas.EmptyFor Good`.

These local results use the same interval and certificate-composition layer as
the preceding release. Domain exclusion still requires explicit coverage.
Signed sums remain valid computations; without an adequate sign argument, a
zero sum is not an emptiness certificate.

## 7. Recorded performance experiments

| Case | Certified period | Full-period first answer | Reduced-period first answer | Observed ratio | Cache entries |
| --- | ---: | ---: | ---: | ---: | ---: |
| Structured input, D=65,536 | 64 | 90.3846 ms | **0.1455 ms** | 621.20x | 65 |
| Unit-leading polynomial x^8, D=8,192 | 1,024 | 19.0374 ms | **2.4433 ms** | 7.79x | 1,025 |
| Structured input, D=2^4096 | 64 | Not run | **0.7222 ms** | — | 65 |

The first two queries have length 1,000,000; the third has length 10^1000+123. These are measured CPython medians for the stated implementations and inputs, not asymptotic bounds.

| Case | Retained plan bytes | Peak traced Python allocations |
| --- | ---: | ---: |
| Structured input, D=65,536 | 3,902 | 5,984 |
| Unit-leading polynomial x^8, D=8,192 | 38,254 | 53,408 |
| Structured input, D=2^4096 | 41,886 | 49,064 |

The 1,000-query structured batch took **0.8522 ms including preparation**, or **0.8522 microseconds per query**. All outputs matched the independent oracle. Full stages, repetitions, memory conditions and source hashes are in `python/reduced-bulk-benchmark.json`.

The structured family is

\[
D=64K,\quad P(x)=K(x^3+5x)+7,\quad E(x)=2Kx^2+11.
\]

For \(K>18\), both large-denominator floors reduce exactly to a denominator-64
reference. If \(z=64q+r\), \(0\le r<64\), and \(0\le c<K\), then

\[
Kz+c=64Kq+(Kr+c),\qquad 0\le Kr+c<64K,
\]

which proves \(\lfloor(Kz+c)/(64K)\rfloor=\lfloor z/64\rfloor\).
Apply this with constants 7 and 18. The independent benchmark oracle uses that
exact reduction, Newton summation, and separately evaluated small residues.
The deliberately visible structure explains the huge-denominator result.

For the huge query \(n=10^{1000}+123\), the small correction has total \(-64\),
the tail length is 59, and its correction prefix is \(-82\). An independent
closed expression for the answer is

\[
\frac{n(n-1)(2n-1)/3-64\lfloor n/64\rfloor-82}{64}.
\]

It has 2,999 decimal digits. No full enormous-period preparation was performed,
and no runtime for such an enumeration is extrapolated.

The performance report measures complete preparation plus the first computed
integer answer. Startup, imports, independent oracle checks, decimal rendering,
hashing and report writing are outside those timers. Each reported first-answer
median uses five fresh preparations; warm query medians use 31 calls. Component
times come from an actual representative run. Separate memory runs retain the
outputs and measure Python allocations, not process RSS.

## 8. Reproduce and inspect

```bash
python3 verify_all.py
lake env lean ReducedDemo.lean
python3 python/benchmark_reduced_bulk.py
```

```python
import sys
sys.path.insert(0, "python")
from normalization import NormalizedPolynomial
from reduced_bulk import ReducedFloorPlan

normalized = NormalizedPolynomial.prepare([-6, 0, 12, -18, 0])
assert normalized.content == 6
assert normalized.primitive == (-1, 0, 2, -3, 0)

plan = ReducedFloorPlan.prepare([1, 6, 3], [-3, 6], 12)
assert plan.period == 2
assert plan.prefix(100) == 2450
assert len(plan.correction_prefix) == 3
```

The Python interval API uses lower and upper endpoints; Lean uses start and
length. Python's preparation budget limits \(m\), not \(D\), and defaults to
65,536. Raw Lean algebraic period checkers permit zero shifts and general
integer moduli; the actual plan constructor requires positive parameters.
Python's plan-facing period checker enforces positivity immediately.

The audit inventory is in `verification.json` and `theorems.tsv`.
`python/normalization-checks.json` and `python/reduced-bulk-checks.json` separate
finite assertions, actual Lean scalar results, complete coefficient-list
comparisons, and batch containers so evidence is not counted twice.

## 9. Next mathematical obligations

The proved incomplete-period example points to a precise next step: certificates
for integer-valued polynomial functions, potentially using finite differences
and the binomial basis. These would address divisibility of values that does
not appear as divisibility of power-basis coefficients.

Such a representation could also distinguish ordinary coefficient content from
a polynomial's fixed divisor. That extension needs its own exact normalization
and modular-precision theorems; dividing coefficients by a value-only divisor
would leave the present integer-coefficient representation.

Period discovery still needs cost and completeness analysis. The present
certificate mechanism proves every accepted period, but does not promise an
affordable period for every input. Continuous geometry, useful domain coverage,
and a complete bit-cost theorem remain separate from these arithmetic results.

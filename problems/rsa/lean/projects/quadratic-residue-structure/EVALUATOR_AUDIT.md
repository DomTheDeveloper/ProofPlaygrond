# Certified blocks and the missing boundary evaluator

**Dom the Developer**

This extension supplies a finite arithmetic certificate that excludes every
denominator in an affine progression. It also proves why two simpler proposed
shortcuts do not supply the divisor-boundary evaluator. These are completed
mathematical results. No efficient complete-cover construction or unconditional
fast factoring bound follows from them.

The subsequent [implicit-family extension](IMPLICIT_FAMILIES.md) proves
endpoint interpolation, exact distinct-image counting, and a clipped coverage
bound for all certified points sharing a step and quotient drop. It studies
a specific implicit representation beyond the explicit-record model below.

The preceding [decision criteria](DECISION_CRITERIA.md) identify the exact
quantity: for positive N and a finite set I of positive denominators,

\[
F_N(I)=\sum_{d\in I}\lfloor N/d\rfloor,
\qquad F_N(I)-F_{N-1}(I)=C_N(I),
\]

where C counts actual divisors. The new positive result certifies a zero
contribution from a whole block using finitely many scalar inequalities.

## 1. A finite certificate for a whole progression

[AffineBlockCertificate.lean](AffineBlockCertificate.lean) works over integers.
For positive N, a, h, B, L and an integer A, write

\[
d_j=a+hj,\qquad k_j=A-Bj,\qquad 0\le j\le L.
\]

The block contains L+1 denominators. Its quotient values may vary. Set
b=Bh>0 and c=Ah-Ba. The certificate consists of the sign conditions above
and three inequalities:

\[
\boxed{
\begin{aligned}
c^2&\le4b(N-1-Aa),\\
N&<(A+1)a,\\
N&<(A-BL+1)(a+hL).
\end{aligned}}
\]

No premise already asserts exclusion at every index. The certificate contains
a fixed number of integer expressions, independent of the represented block
length. This is a representation statement; unbounded integer arithmetic is
not unit-cost.

The theorem proves, for every integer j in the block,

\[
\boxed{k_jd_j<N<(k_j+1)d_j,\qquad d_j\nmid N.}
\]

The stronger paired-quotient theorem gives

\[
\boxed{\lfloor N/d_j\rfloor=\lfloor(N-1)/d_j\rfloor=k_j.}
\]

Lean uses integer Euclidean division here. Nonnegative numerators and positive
denominators make these the ordinary floor quotients.

### Why the certificate works

The lower product is the concave quadratic g(j)=Aa+cj-bj². Completing
the square yields

\[
4b\bigl(N-1-g(j)\bigr)
=(2bj-c)^2+4b(N-1-Aa)-c^2\ge0.
\]

Thus g(j)<=N-1. The upper product (k_j+1)d_j is also concave and lies
above the chord between its endpoint values. Both endpoints exceed N, so
the entire block does. The Lean proof uses an exact integer chord identity,
without sampled interior checks or numerical approximation.

### Concrete example

For N=247, a=10, h=1, A=24, B=2, L=2, the curvature comparison is
16<=48. The upper endpoint products are 250 and 252, both above 247.

| Denominator | Floor quotient at 247 | Floor quotient at 246 | Divides 247? |
| ---: | ---: | ---: | --- |
| 10 | 24 | 24 | No |
| 11 | 22 | 22 | No |
| 12 | 20 | 20 | No |

All three exclusions follow from the same general certificate. The supplied
factorization 247=13*19 is unnecessary for its verification.

### Arbitrarily long blocks in a constructed family

For every integer L>=1, set

\[
a=L^2+2,\qquad A=a+2L,\qquad N=(a+L)^2+1,\qquad h=B=1.
\]

The curvature condition holds with equality. The first upper endpoint exceeds
N by exactly one; the other exceeds it by a+L-1. Three new family theorems
prove the certificate, all exclusions with (a+j)²<N, and the paired quotient
value a+2L-j. The exact residual also displays the arithmetic:

\[
N-(A-j)(a+j)=(L-j)^2+1.
\]

The certificate therefore represents L+1 denominators below the square-root
cutoff, with distinct quotients, for arbitrary L>=1. These are constructed
targets, with no semiprime promise or representativeness claim. This does not
establish a small complete cover for an arbitrary target.

### Counterexamples delimit the certificate

The global-vertex bound is sufficient, not necessary. For N=221, denominators
9,10,11 have paired quotient sequence 24,22,20, but the certificate rejects
those parameters. Rejection supplies no divisor information.

Endpoints alone are unsound. For N=91, d_j=6+j and k_j=15-2j strictly
bracket N at j=0 and j=2, while the interior denominator 7 divides 91.
The curvature condition rejects this block. Strict upper inequalities also
matter: replacing 247 by 250 in the concrete example puts an endpoint exactly
on a multiple of 10.

## 2. Equal-quotient grouping has no saving in the lower range

[QuotientPlateaus.lean](QuotientPlateaus.lean) proves that 0<d<e and
de<=N imply floor(N/e)<floor(N/d). If e²<=N, the same holds for N-1,
because de<e²<=N implies de<=N-1. Consequently, whenever t²<=N,

\[
\#\{\lfloor N/d\rfloor:2\le d\le t\}
=\#\{\lfloor(N-1)/d\rfloor:2\le d\le t\}
=\max(t-1,0).
\]

Every denominator gets its own literal equal-quotient group, for each sum.
The theorem includes the exact square endpoint and empty prefixes. It is not
a lower bound against arithmetic compression: Section 1 supplies a different
mechanism, certifying varying quotients whose paired differences vanish.
Nor does this group-count theorem establish the cost of identifying the
zero/one difference classes.

## 3. The harmonic main term omits the decisive information

[HarmonicBoundary.lean](HarmonicBoundary.lean) defines exact rational sums

\[
H_I=\sum_{d\in I}1/d,\qquad R_N(I)=\sum_{d\in I}(N\bmod d)/d.
\]

The quotient-remainder law gives F_N(I)=NH_I-R_N(I). For positive N,

\[
\boxed{R_N(I)-R_{N-1}(I)=H_I-C_N(I).}
\]

The residual retains the actual divisor-count information. For the specified
surrogate U=NH_I+bias, V=(N-1)H_I+bias, with identical rational bias,
the paired estimate is H_I and its error is H_I-C_N(I). Changing the shared
bias does not change that error.

For distinct primes p<q, N=pq, and t²<=N, the prefix count is zero or one.
But H_[2,7]=223/140>3/2. Monotonicity therefore proves, on every such query
with t>=7,

\[
\boxed{|(U-V)-C_N([2,t])|>1/2.}
\]

This surrogate always fails the established half-unit accuracy certificate
on that range. Richer analytic corrections, other decisive enclosures, and
direct paired evaluation remain outside this exclusion.

Six cannot replace seven in this universal statement. At N=55 and t=6, the
count is one and the error is 9/20, below one half. At t=7, the error is
83/140, above one half. Both are valid queries for the supplied 55=5*11.

## 4. A size barrier for explicit covers by these certificates

[AffineBlockSize.lean](AffineBlockSize.lean) proves a necessary size bound for
the supplied certificate family. Writing b=Bh and d_L=a+hL, every valid
certificate satisfies

\[
\boxed{bL^2\le2(a+d_L)-8.}
\]

For a block contained below a cutoff t, positive integer B and h give b>=1,
and a<=d_L<=t. Therefore

\[
\boxed{L^2<4t.}
\]

The same reasoning applies to a clipped prefix of a certified progression.
It bounds the number of represented denominators by less than 2*sqrt(t)+1.
The constructed family above attains this order of block size: its cutoff is
t=L²+L+2, with L²<=t<=4L² for L>=1. Unbounded individual compression
therefore coexists with a precise restriction on how much each block covers.

The following cover consequence is elementary cardinality arithmetic using
the width theorem. For t>=2, suppose k explicitly represented blocks of this
certificate form and a residual set of at most r individual denominators cover
[2,t]. The cardinality
of a union is at most the sum of the constituent cardinalities, even when
blocks overlap. Hence

\[
t-1\le r+k(2\sqrt t+1),\qquad
\boxed{k\ge\frac{t-1-r}{2\sqrt t+1}.}
\]

At t=floor(sqrt(N)), leaving only polynomially many residual candidates in
the binary input length requires Omega(N^(1/4)) explicit block records.
Writing that many records already has a corresponding output cost. Thus a
polynomial-size explicit cover of this form cannot supply polynomial-time
factoring through the proposed full-range exclusion route.

The Lean module proves the algebraic width restrictions. The displayed
asymptotic and output-cost conclusions are stated mathematical consequences,
not mechanized bit-complexity theorems. This is a bound for a specified
certificate representation and explicit-cover model. It does not constrain
implicit families of blocks, another certificate representation, or general
factoring algorithms. A separate sieve changes the universe to be covered and
requires the corresponding cardinality in place of t-1. Streaming can reduce
peak memory; this record-count bound is not a peak-storage lower bound.

## 5. Primary-source comparison

This source review inspected the stated algorithms and the passages relevant
to boundary evaluation. It did not independently verify every imported proof.

- **D. H. J. Polymath, Proposition 3.2:** nearby numerators admit a partition
  of an upper denominator strip into arithmetic progressions with linear
  individual floor quotients and constant paired differences. Its construction
  bound still has a positive power of the numerical target. This supports
  investigating certified paired blocks; our certificate does not formalize
  the proposition or its complexity theorem.
  [Primary paper](https://arxiv.org/pdf/1009.3956).
- **Sladkey, Theorem 1:** the geometric summatory algorithm states O(N^(1/3))
  time and O(log N) space, and discusses lower-half suffix sums. Its headline
  is not stated as a bit-operation/bit-storage theorem. We do not transfer its
  full-sum claim to a stronger uniform boundary evaluator.
  [Primary paper](https://arxiv.org/pdf/1206.3369).
- **Li, September 2026:** the claimed expected N^(9/28+o(1)) bit-time and
  bit-space summatory method obtains its smoothing correction by factoring
  nearby integers. Lemma 6 assumes their divisor counts are given. This is
  a stated dependency of that algorithm, and prevents treating the correction
  as a factoring-independent oracle here.
  [Primary paper](https://arxiv.org/html/2609.29949v1).

For binary input length n, a fixed positive power N^alpha is exponential in
n. Improving such an exponent can be useful, but does not establish polynomial
time in the input length. Full summatory values, truncated denominator sums,
and certified paired differences are different interfaces.

## 6. Verification and remaining implication

This extension adds **31 public theorems and 36 public declarations** across
four modules. At completion of that extension, the package had **162 public
theorems, 198 public named declarations, and five private helpers in sixteen
modules**; the [current inventory](README.md) includes the later implicit-family
extension. The pinned
targeted verifier builds the aggregate, audits every public declaration, and
reruns the independent finite suites. Only `propext`, `Classical.choice`,
and `Quot.sound` are permitted axiom dependencies.

[evaluator_checks.py](evaluator_checks.py) performs **366,183** checks using
exact integers and rational fractions on fixed small domains. It covers the
floor/remainder identities, quotient-image sizes, semiprime error bound,
certificate implications, and explicit failure controls. The semiprime
portion has 153 supplied distinct prime pairs, maximum product 3,599, and
2,630 eligible prefix queries: 1,600 zero-divisor and 1,030 one-divisor cases.

The block grid evaluates 45,900 parameter choices for targets 2 through 256.
It accepts 3,499 certificates, representing 9,184 positions with multiplicity;
713 accepted blocks lie entirely below the square-root cutoff. Direct division
checks every accepted position. These counts are not a coverage rate or a
runtime benchmark. Seven small constructed-family examples are also checked,
with 35 represented positions and maximum target 3,365.

[Finite-check receipt](receipts/evaluator-checks.json) ·
[Integrated pinned verification](receipts/verification.json) ·
[Complete axiom audit](receipts/axioms.txt).

The representation bound changes the remaining objective. A possible advance
must aggregate a family **without explicitly materializing its block records**,
or use a different representation that avoids this capacity bound. The
existing finite-sieve and decision results still explain the conditional
recovery implication, but cheap certification of one affine block does not
produce a cheap full-range evaluator.

A complexity claim must charge construction, certificate production, coverage
verification, remaining exact checks, output, index storage, and peak storage.
All integer parameter lengths matter. First-answer cost includes construction;
amortization needs a workload on which the data is reusable. No uncharged
divisor information or target-specific advice may enter the construction.
Those obligations remain open.

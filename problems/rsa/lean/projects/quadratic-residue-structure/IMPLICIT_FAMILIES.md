# Implicit affine certificates and exact distinct coverage

**Dom the Developer**

This extension separates three questions: certifying a supplied family,
counting its distinct denominators, and constructing enough such families
to answer the divisor-boundary problem. The first two admit compact exact
formulas in this setting. The geometric restriction on a common step and
quotient drop remains substantial. No general fast factoring result follows.

## 1. Two endpoint certificates imply every row

The [preceding certificate](EVALUATOR_AUDIT.md) concerns
\(d_j=a+hj\), \(q_j=A-Bj\), \(0\le j\le L\).
Its sign conditions and three scalar inequalities imply
\(q_jd_j<N<(q_j+1)d_j\), so both neighboring floor quotients equal \(q_j\).

For integers \(u,v\ge0\), \(R>0\), let
\(a_r=a+ur\), \(A_r=A-vr\), \(0\le r\le R\).
The target, denominator step, quotient drop, and last column index stay fixed.
[ImplicitAffineFamily](ImplicitAffineFamily.lean) proves that valid block
certificates at rows zero and \(R\) imply a certificate at every intermediate
integer row. `AffineFamilyEndpoints` contains exactly those two certificates
and scalar sign conditions, with no premise quantifying over all rows.

The central equivalence is

\[
(Ah-Ba)^2\le4Bh(N-1-Aa)
\iff (Ah+Ba)^2\le4Bh(N-1).
\]

Along the family, the weighted sum is
\(hA_r+Ba_r=hA+Ba+(Bu-hv)r\). Its square is convex, so its common endpoint
bound controls every intermediate row. Both upper-bracket products are
concave quadratics in \(r\), with curvature \(uv\ge0\). Their strict endpoint
lower bounds extend to every row. Consequently,

\[
\boxed{
\left\lfloor\frac{N}{a+ur+hj}\right\rfloor
=\left\lfloor\frac{N-1}{a+ur+hj}\right\rfloor
=A-vr-Bj.}
\]

Every represented denominator is excluded. The paired boundary sum over any
supplied bounded finite set of index pairs is exactly zero. This indexed
identity permits overlaps because each summand vanishes individually.

### A nonconstant quotient pattern

The formally checked example is
\(N=692,a=21,h=3,A=32,B=4,L=1,u=v=1,R=2\).

| Row | Denominators | Both neighboring quotients |
| ---: | --- | --- |
| 0 | 21, 24 | 32, 28 |
| 1 | 22, 25 | 31, 27 |
| 2 | 23, 26 | 30, 26 |

The union is the full interval 21 through 26, below the square-root cutoff.
Its sorted quotient sequence is \(32,31,30,28,27,26\); no single constant
drop describes that consecutive sequence. The weighted sums are 180, 181,
182, so the example has nonzero drift \(Bu-hv=1\). Its proof supplies only
the first and last row certificates. This is a fixed mathematical example,
with no representative-input or semiprime-distribution claim.

## 2. Count distinct denominators without expanding the rectangle

[ImplicitCoverageCount](ImplicitCoverageCount.lean) defines the finite image

\[
S=\{a+ur+hj:0\le r\le R,\ 0\le j\le L\},
\qquad a,u,R,L\in\mathbb N,\quad h>0.
\]

Set \(g=\gcd(u,h)\), \(U=u/g\), and \(H=h/g\). The Lean theorem gives

\[
\boxed{|S|=(R+1)(L+1)
 -(R-H+1)_+(L-U+1)_+,}
\qquad x_+=\max(x,0).
\]

The actual Lean expression uses natural subtraction. It includes \(u=0\),
where the formula reduces to \(L+1\). The subtraction removes duplicate
representations. For \(u=h=2\), \(R=L=2\), nine pairs represent only five
distinct values; omitting gcd normalization would incorrectly give eight.

Two pairs have the same image exactly when their difference is an integer
multiple of \((H,-U)\). Each fiber inside the rectangle forms one finite
path, with one more vertex than edge. The rectangle has \((R+1)(L+1)\)
vertices and \((R-H+1)_+(L-U+1)_+\) edges. Subtracting counts the fibers.
The Lean proof selects the equivalent canonical pairs with no predecessor:
\(r<H\) or \(j+U>L\). It proves existence and uniqueness of representatives,
counts them, and then applies gcd normalization.

This formula counts a supplied geometric image. It does not assert
divisibility, certificate validity, or coverage of a required search interval.
The `Finset` definition is the mathematical set being counted; the inexpensive
expression is the theorem's right side, not a claim that constructing the
whole `Finset` is inexpensive.

## 3. Exact clipped coverage and a checked floor-sum evaluator

For \(u,h>0\), define the index-pair count

\[
V(R,L,T)=\#\{(r,j):0\le r\le R,\ 0\le j\le L,\ ur+hj\le T\},
\]

with value zero for a negative rectangle dimension. Clipping by a denominator
threshold is constant on each fiber. The same vertex-minus-edge argument gives

\[
|S\cap(-\infty,t]|=
V(R,L,t-a)-V(R-H,L-U,t-a-hU).
\]

`affineRectangleImage_filter_card` proves the complete gcd-normalized clipped
identity in Lean, including \(u=0\). Its precise statement uses half-open
row/column counts and retains the origin inside the comparison. Defining
\(W(a,u,h,n,m,t)\) as the number of pairs \(r<n,j<m\) with
\(a+ur+hj\le t\), it proves

\[
\#\{d\in S:d\le t\}=W(a,u,h,R+1,L+1,t)
-W(a+hU,u,h,(R+1-H)_+,(L+1-U)_+,t).
\]

This handles empty rectangles and thresholds below the origin without
silently truncating a negative threshold to zero. The efficient evaluator
in [implicit_checks.py](implicit_checks.py) is a separately checked finite
experiment; its Euclidean recurrence is not Lean-formalized. Each \(V\)
splits into full, partial, and empty rows. Partial rows reduce to

\[
F(n,m,c,b)=\sum_{i=0}^{n-1}\left\lfloor\frac{ci+b}{m}\right\rfloor.
\]

After extracting integer quotients from \(c,b\), a Euclidean recurrence
reduces the modulus. The checker compares its exact-integer implementation
with direct sums, including negative slopes and intercepts, and compares
clipped image counts with explicit finite sets. The linear numerator and
fixed denominator are essential: this recurrence does not evaluate the
reciprocal sum \(\sum_d\lfloor N/d\rfloor\) on an arbitrary interval.

## 4. Phase rigidity and adjacent-row collapse

[ImplicitFamilyRigidity](ImplicitFamilyRigidity.lean) proves that every valid
block with fixed \(N,h,B\), writing \(S=hA+Ba\), \(K=4Bh(N-1)\), satisfies

\[
0\le S,\qquad S^2\le K<(S+h)^2.
\]

Any two such blocks, even with different lengths and origins, have weighted
sums differing by strictly less than \(h\). The implicit family therefore obeys

\[
\boxed{|(Bu-hv)R|<h.}
\]

If the integer drift is nonzero, then \(R<h\). If rows are adjacent in one
progression, \(u=h(L+1)\), the inequality forces \(v=B(L+1)\). The module
then constructs one ordinary block certificate whose last index is
\((R+1)(L+1)-1\). Adjacent rows do not improve the coverage order by themselves.
Interleaving, as in the 692 example, gives a broader quotient pattern but
remains geometrically restricted.

## 5. Geometry of all certificates with a common step and drop

Consider distinct denominators represented by any collection of valid
certificates sharing \(N,h,B\). Origins, lengths, and initial quotients may
differ arbitrarily. Let \(D\) be their finite set of points with
\(0<d\le t\), where \(t^2\le N\). For each point write
\(q=\lfloor N/d\rfloor\), \(S=hq+Bd\), \(c=hq-Bd\), and \(K=4Bh(N-1)\).
The pointwise conditions imply

\[
S\ge0,\qquad S^2\le K<(S+h)^2,
\qquad c^2\le4Bh(d-2).
\]

The last inequality follows from \(c^2=S^2-4Bhqd\) and integer strictness:
\(N<(q+1)d\) gives \(N-1-qd\le d-2\). Thus \(d\ge2\), and the cutoff gives
\(q\ge d\). A single such point forces \(h\le2B\). Otherwise, putting
\(x=h-2B>0\), one obtains \(c\ge(B+x)d>0\), but

\[
((B+x)d)^2-4Bh(d-2)
=B^2(d-4)^2+2Bx((d-1)^2+3)+x^2d^2>0,
\]

contradicting the bound on \(c^2\). The factor two is necessary for clipping:
the valid block \(N=19,a=4,h=2,A=4,B=1,L=1\) represents 4 and 6, only the
first below the root, and has \(h=2B>B\).

The common phase strip gives \(|S'-S|<h\). Therefore, for \(d\le d'\le t\),

\[
d'-d<\frac{h}{2B}+2\sqrt{\frac hB(t-2)}
\le1+2\sqrt{2(t-2)}.
\]

For a nonempty integer set, \(|D|\le\max D-\min D+1\). Consequently

\[
\boxed{|D|<2+2\sqrt{2(t-2)}<4\sqrt t.}
\]

The sharper radical display above explains the geometry. Independently,
[ImplicitGroupWidth](ImplicitGroupWidth.lean) proves the terminal bound
\(\boxed{|D|^2<16t}\) entirely with integer inequalities, including the empty
case for \(t>0\). It explicitly converts inclusive integer span to distinct
cardinality. Its direct endpoint-family corollary uses a `Finset.image` and
cutoff filter, deriving each point's scalar bounds from the two endpoint
certificates. There is no injectivity or per-point correctness assumption.
Both the theorem and the argument include blocks extending above the cutoff.

At \(t=\lfloor\sqrt N\rfloor\), one common-\((h,B)\) group covers fewer than
\(4N^{1/4}\) distinct denominators. If \(k\) such groups and at most \(r\)
individually handled residual denominators cover \([2,t]\), then

\[
t-1\le r+4k\sqrt t,\qquad k\ge\frac{t-1-r}{4\sqrt t}.
\]

This applies even to implicitly described groups. It constrains this
certificate system with a fixed step and drop per group, not all implicit
methods, a separately reduced candidate universe, general factoring, or peak
memory. A description that varies \(h,B\) and aggregates many groups without
listing them needs a separate theorem.

## 6. Construction and full resource account

Let \(b\) be the total binary length of one family's supplied scalar
parameters and the current query cutoff, when present. These are elementary
implementation cost observations, separate
from Lean's mathematical equalities. They use exact integer arithmetic,
without assigning unit cost to operations on arbitrarily large integers.

| Stage | Established cost or remaining obligation |
| --- | --- |
| Construction | No inexpensive procedure constructs useful endpoint parameters from arbitrary \(N\). Charge its full cost separately, and bound parameter length relative to \(\log N\). |
| Setup | Gcd normalization suffices for the rectangle count. Euclidean division gives a coarse \(O(b^3)\) bit-time bound with schoolbook arithmetic. No table proportional to the rectangle area is needed. |
| Certificate verification | A fixed number of sign checks and fixed-degree polynomial inequalities verify the two endpoints. Intermediate integers have \(O(b)\) bits, giving coarse \(O(b^2)\) schoolbook bit time. This does not bound Lean proof-term construction. |
| Online full-image count | After normalization, a fixed number of products, comparisons, and subtractions evaluates the exact count in coarse \(O(b^2)\) bit time. |
| Online clipped count | Euclidean descent in the checked linear-floor-sum implementation gives coarse \(O(b^3)\) exact-integer bit time. The evaluator and this runtime analysis are not Lean-formalized. |
| Index | One family needs a fixed number of integers, \(O(b)\) bits. Intersections and unions between different families need their own representation and cost account. |
| Peak space | These scalar procedures can keep \(O(b)\) working bits with ordinary arithmetic routines. This does not bound an unknown constructor, Lean proof checking, or the direct-enumeration test harness. |
| Output | An exact count has \(O(b)\) bits. Explicitly listing all denominators requires at least one record per distinct output. |

A first answer incurs construction, setup, verification, query, and output.
Repeated cutoffs on the same verified family can reuse its parameters and
gcd. Construction is not thereby amortized across unrelated targets. Cheap
image counting and supplied-certificate checking do not establish a cheap
global divisor-boundary decision.

## 7. Primary-source comparison

- [Barvinok and Woods, *Short rational generating functions for lattice point
  problems*](https://arxiv.org/abs/math/0211146), Theorem 1.7, gives a polynomial
  construction for the distinct integral image of a rational polytope in fixed
  source dimension. Theorem 2.6 supports counting by specialization. A rectangle
  or a linearly clipped rectangle projected by \((r,j)\mapsto ur+hj\) fits that
  setting. The variable product in a reciprocal boundary does not become a
  linear inequality for free. Description growth across many unions must be
  charged separately. Our two-dimensional closed formula is more specific.
- The [official AtCoder linear-floor-sum documentation](https://atcoder.github.io/ac-library/master/document_en/math.html)
  and [implementation](https://github.com/atcoder/ac-library/blob/master/atcoder/internal_math.hpp)
  document Euclidean reduction and logarithmic arithmetic-operation depth.
  Their public interface has fixed-width constraints and overflow semantics;
  it is not an arbitrary-precision complexity theorem. The checker uses exact
  integers, and the coarse bit-cost observations above are a separate analysis.
- [Tulsyan's November 2026 conditional preprint](https://hexagonmath.org/2611.00115v2)
  reports a divisor-summatory machine bound of \(2^{O(n/\sqrt{\log n})}\).
  The source expressly depends on a claimed ETH refutation under review,
  reports astronomical constants and exponential space, and says no human
  expert has reviewed it. This review inspected its statement and dependency
  disclosure; its proof is not imported or independently certified here.
  The claimed rate is subexponential in bit length, not polynomial.

These source comparisons identify interfaces and limits. They do not certify
the complete external algorithms or transfer their complexity claims into
this Lean package.

## 8. Verification and finite evidence

This extension adds **27 public theorems and 32 public named declarations**
in four modules. At this extension's initial verification, the package contained **189 public
theorems, 230 public declarations, and fourteen private helpers in twenty
modules**. The later [varying-family extension](VARYING_FAMILIES.md) adds
changing steps and drops, bilinear product aggregation, and balanced size
bounds. The [package inventory](README.md#package-and-proof-scope) records
the current totals.
The declaration inventory excludes generated auxiliaries and imported
Mathlib declarations. Nine of the private helpers belong to the new
distinct-count proof; all helpers are inventoried and checked by compilation.

| New module | Public theorems | Public declarations |
| --- | ---: | ---: |
| [ImplicitAffineFamily](ImplicitAffineFamily.lean) | 7 | 8 |
| [ImplicitFamilyRigidity](ImplicitFamilyRigidity.lean) | 6 | 6 |
| [ImplicitCoverageCount](ImplicitCoverageCount.lean) | 3 | 5 |
| [ImplicitGroupWidth](ImplicitGroupWidth.lean) | 11 | 13 |
| Total added | 27 | 32 |

The [targeted verifier](verify.py) checks the Lean 4.35.0 and Mathlib pins,
builds the aggregate target with warnings treated as failures, audits every
public declaration, and checks source and receipt hashes. Its allowed axioms
are only `propext`, `Classical.choice`, and `Quot.sound`. The retained
[verification record](receipts/verification.json), [axiom transcript](receipts/axioms.txt),
and [implicit-family receipt](receipts/implicit-checks.json) give the actual
gate outcome and complete inventory. This is not a repository-wide build.

The new fixed checker performs **577,047 explicit exact checks**, including:

| Check population | Size and scope |
| --- | --- |
| Rectangular images | 5,184 rectangles, steps 1 through 8 and last indices 0 through 8 |
| Translated images | 15,552 cases at origins 0, 7, and 31 |
| Clipped queries | 36,288 cases; seven threshold expressions per rectangle, retaining repeated threshold values as separately labeled cases |
| Signed linear floor sums | 20,808 direct comparisons; counts 0 through 8, moduli 1 through 8, slopes and offsets -8 through 8 |
| Negative dimensions | 45 empty-rectangle comparisons |
| Supplied prime products | All 55 products of distinct primes below 32; maximum 899 |
| Initial block grid | 123,120 candidates, 6,954 accepted |
| Endpoint-family grid | 375,516 candidates, 9,375 accepted; 2,088 have nonzero drift |
| Accepted prime-product families | 1,314 accepted, including 264 with nonzero drift |
| Represented positions | 49,963 with multiplicity; distinct counts summed separately within each family total 39,133 |

The two explicit family controls are excluded from those batch totals: the
692 example has six distinct denominators, while four repeated rows for
247 contain twelve index pairs but only three denominators. A named
\(N=19\) fixture verifies the clipped step counterexample. The nonprimitive
image control distinguishes five actual values from nine pairs and from the
incorrect unnormalized count eight.

Certificate acceptance uses exact rational vertex evaluation, independently
of the polynomial inequality written in Lean. Every accepted family is then
checked at all represented rows and positions for its certificate, both
quotients, and exclusion. The explicit grid construction is charged by its
candidate counts; it is not offered as an efficient global constructor.
An independent read-only review checked the new proof statements, clipping
semantics, source formulas, and cost qualifications, including eighty further
edge-case comparisons outside the recorded checker totals.

## Paths forward

The constructive pieces now separate supplied-family verification, exact
distinct coverage, and clipping. The next mathematical target must address
coverage across changing slope parameters or a different paired-boundary
certificate. Another arrangement with fixed \(h,B\) remains subject to the
same geometric limit.

A proposed extension should first supply an exact aggregate with a bounded
description, then prove useful global coverage or certified boundary accuracy,
and finally justify construction, verification, output, and memory costs.
Generating larger instances alone would not resolve those missing theorems.

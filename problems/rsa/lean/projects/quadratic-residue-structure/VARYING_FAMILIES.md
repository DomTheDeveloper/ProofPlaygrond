# Varying-row certificates and bilinear product aggregation

**Author: Dom the Developer**

This extension proves a finite certificate for rows whose denominator step
and quotient drop both vary. It also proves a division-free product identity
for their bilinear denominator array and an exact natural-number bound on
the polynomial construction size, evaluation count, and remaining factors.
The three modules add **31 public theorems and 43 public declarations**.

The completed results concern supplied families and their aggregates. They
do not construct an economical cover of every relevant denominator or
establish a faster general factoring algorithm. The fast polynomial backend
used in the cost deduction is established literature, separate from the
algebraic identities and size inequalities checked in Lean.

[Varying certificates](VaryingAffineFamily.lean) ·
[Bilinear identities](BilinearRectangle.lean) ·
[Balanced size bounds](BilinearBudget.lean) ·
[Verification inventory](receipts/verification.json) ·
[Fixed arithmetic checks](receipts/varying-checks.json)

## 1. A family beyond a common step and drop

The [previous extension](IMPLICIT_FAMILIES.md) bounds the number of distinct
certified denominators in any group sharing the target, denominator step,
and quotient drop. Changing the step and drop removes that theorem's shared
parameter premise; it does not by itself prove a better coverage bound.

For integer row and column indices, define

\[
a_r=a+ur,\qquad h_r=h+wr,\qquad A_r=A-vr,\qquad B_r=B+zr,
\]

\[
d_{r,j}=a+ur+(h+wr)j,\qquad
q_{r,j}=A-vr-(B+zr)j,
\qquad 0\le r\le R,\quad 0\le j\le L.
\]

`VaryingAffineFamilyCertificate` supplies:

- \(u,v,w\ge0\), \(R>0\), and \(v+zL\ge0\);
- ordinary affine block certificates for the first and last rows;
- five nonnegative integer controls for a quartic margin.

The drift \(z\) may be positive, zero, or negative. The endpoint certificates
include positivity of the target, origins, steps, drops, and column length.
There is no premise asserting correctness at every intermediate row or
every represented denominator.

The terminal theorems prove, throughout the supplied rectangle,

\[
\boxed{
\left\lfloor\frac{N}{d_{r,j}}\right\rfloor
=\left\lfloor\frac{N-1}{d_{r,j}}\right\rfloor=q_{r,j}.
}
\]

Consequently \(d_{r,j}\nmid N\), and every indexed sum of the paired floor
differences over this rectangle is zero. Repeated denominator values cause
no difficulty for this zero sum: every summand is independently zero.

The principal names are `varyingAffineFamily_row_certificate`,
`varyingAffineFamily_paired_quotients`, `varyingAffineFamily_excludes`, and
`varyingAffineFamily_boundary_sum_eq_zero`.

## 2. Five scalar controls certify all rows

An ordinary block uses the weighted maximum inequality

\[
(A_rh_r+B_ra_r)^2\le4B_rh_r(N-1).
\]

Put

\[
s_0=Ah+Ba,\qquad
s_1=Aw-hv+Bu+az,\qquad s_2=zu-wv.
\]

The margin is the quartic

\[
F(r)=4(N-1)(B+zr)(h+wr)-(s_0+s_1r+s_2r^2)^2
=\sum_{i=0}^{4}c_ir^i,
\]

with explicit coefficients

\[
\begin{aligned}
c_0&=4(N-1)Bh-s_0^2,\\
c_1&=4(N-1)(Bw+hz)-2s_0s_1,\\
c_2&=4(N-1)wz-s_1^2-2s_0s_2,\\
c_3&=-2s_1s_2,\qquad c_4=-s_2^2.
\end{aligned}
\]

The certificate checks the five scaled Bernstein controls

\[
\begin{aligned}
C_0&=12c_0,\\
C_1&=12c_0+3c_1R,\\
C_2&=12c_0+6c_1R+2c_2R^2,\\
C_3&=12c_0+9c_1R+6c_2R^2+3c_3R^3,\\
C_4&=12(c_0+c_1R+c_2R^2+c_3R^3+c_4R^4).
\end{aligned}
\]

Lean proves the exact polynomial identity

\[
12R^4F(r)=\sum_{k=0}^{4}\binom4k C_kr^k(R-r)^{4-k}.
\]

For \(0\le r\le R\), every factor on the right is nonnegative when the
five controls are nonnegative. Since \(R>0\), this proves the required
margin inequality. This is a sufficient certificate; a nonnegative quartic
need not have all these controls nonnegative on the chosen interval.

The upper quotient brackets are handled separately. The two endpoint
products are concave quadratics in the row index, with curvatures \(uv\)
and \((v+zL)(u+wL)\). Their nonnegativity follows from the supplied signs.
The first and last row bounds therefore propagate to every intermediate
row. Positivity of \(B_r\) follows from the appropriate endpoint according
to the sign of \(z\).

Checking these supplied scalar inequalities takes a fixed number of exact
integer operations. Their bit cost depends on the encoded parameter sizes.
Finding parameters that satisfy them and cover a useful region is a
different task, with no search-cost bound provided here.

## 3. A checked example with genuine variation and overlap

The named Lean example uses

\[
(N,a,h,A,B,L,u,v,w,z,R)=(835,19,2,43,4,1,1,2,1,1,3).
\]

Its quartic coefficients are \((444,-72,-184,124,-1)\), and its five
controls are \((5328,4680,720,3492,22068)\).

| Row | Step \(h_r\) | Drop \(B_r\) | Denominators | Quotients for both \(N\) and \(N-1\) | Margin \(F(r)\) |
| ---: | ---: | ---: | --- | --- | ---: |
| 0 | 2 | 4 | 19, 21 | 43, 39 | 444 |
| 1 | 3 | 5 | 20, 23 | 41, 36 | 311 |
| 2 | 4 | 6 | 21, 25 | 39, 33 | 540 |
| 3 | 5 | 7 | 22, 27 | 37, 30 | 1839 |

All denominators are below \(\lfloor\sqrt{835}\rfloor=28\). There are
**eight indexed occurrences and seven distinct values**, because 21 occurs
twice. Neither step, drop, nor their ratio is fixed across rows. This
example establishes that the new certificate supports genuine variation;
it establishes no asymptotic coverage improvement.

## 4. The denominator array has a product geometry

Write

\[
d(r,j)=a+ur+hj+wrj.
\]

Over any commutative ring, the exact scaling identity is

\[
\boxed{wd(r,j)=(wr+h)(wj+u)+(wa-hu).}
\]

Over a domain with \(w\ne0\), two denominator values coincide exactly
when the corresponding shifted products coincide. The module proves
equality of the distinct-image cardinalities under this hypothesis; it
does not provide a closed formula or fast evaluator for that cardinality.

For unrestricted parameters, \(a=u=h=w=1\) gives
\(d(r,j)=(r+1)(j+1)\), so this general image problem includes ordinary
multiplication-table images. Ford's [primary paper on integers with a
divisor in \((y,2y]\)](https://www.ford126.web.illinois.edu/wwwpapers/hxy2y.pdf)
studies their asymptotic cardinality. It does not establish computational
hardness or solve exact arbitrary shifted-image counting. The unrestricted
example also does not establish a corresponding difficulty for the more
restricted class of valid exclusion certificates.

Distinct images and indexed products have different semantics. Removing a
duplicate preserves the set of primes dividing some represented value,
but can change the product and its prime-power valuations. The block
identity below keeps the original index multiplicity throughout, including
when distinct natural indices reduce to the same residue.

## 5. An unscaled block polynomial

Let the implicit rectangle have positive side lengths \(m\le n\), and
let \(K=mn\). If the supplied orientation has more rows than columns,
transpose the rectangle and exchange \(u\) and \(h\). These side lengths
are counts; in the inclusive certificate notation they are \(R+1\) and
\(L+1\), possibly transposed. They are not the quotient parameters \(A,B\).

For a natural block width \(s\), construct the polynomial

\[
P(X)=\prod_{0\le r<m}\prod_{0\le j<s}
\bigl(d(r,j)+s(h+wr)X\bigr).
\]

Each evaluation has the exact meaning

\[
P(k)=\prod_{r<m,j<s}d(r,sk+j),\qquad \deg P\le ms.
\]

Writing \(n=st+e\), the completed product theorem gives

\[
\boxed{
\prod_{r<m,j<n}d(r,j)
=\left(\prod_{k<t}P(k)\right)
\left(\prod_{r<m,j<e}d(r,st+j)\right).
}
\]

This identity holds over **every commutative ring**. It requires no inverse
of \(w\), no unit row step, and no invertible difference between evaluation
points. It applies when coefficients are zero divisors and when evaluation
points repeat after reduction. The more general Lean identity also supports
empty row sets, zero width, and zero full-block count. The size balance in
the next section separately assumes positive dimensions.

`bilinearBlockPolynomial` separates row indices from their values in the
coefficient ring. `bilinearBlockPolynomial_eval`,
`bilinearBlockPolynomial_natDegree_le`, and
`bilinearRectangle_block_product` establish the three displayed results.
The source also retains a scaled shared-column polynomial, with its scale
conditions explicitly recorded in the prime-support and unit corollaries.

## 6. Polynomial construction is included in the size bound

Choose, using natural division and integer square root,

\[
s=\left\lfloor\sqrt{\left\lfloor n/m\right\rfloor}\right\rfloor,
\qquad t=\lfloor n/s\rfloor,\qquad e=n\bmod s,\qquad D=ms.
\]

[BilinearBudget](BilinearBudget.lean) proves universally

\[
s>0,\quad n=st+e,\quad e<s,\quad D^2\le K,
\quad t^2<4K,\quad me<D,
\]

and, including the factors constructing the polynomial,

\[
\boxed{(D+t+me)^2<16K.}
\]

Here \(D\) counts its linear factors, \(t\) counts evaluations, and
\(me\) counts tail factors. Their sum is a size budget. It is not itself
the number of machine instructions or the bit complexity of polynomial
multiplication. The theorem holds for arbitrary positive aspect ratios
after ordering the dimensions; a square rectangle is not assumed.

### Cost deduction using established polynomial algorithms

Let \(\mathsf M_{\mathcal R}(q)\) be the cost of multiplying degree-\(q\)
polynomials over the coefficient ring \(\mathcal R\), with
\(\mathsf M_{\mathcal R}(q)/q\) nondecreasing and the usual constant-rescaling
assumption (or a suitable superadditive cost envelope). A product tree constructs
\(P\), and generic monic multipoint evaluation produces its \(t\) values.
[Bostan, Gaudry, and Schost](https://mathexp.eu/bostan/publications/BoGaSc04.pdf),
in their notation section and generic multipoint-evaluation statement,
give \(O(\mathsf M(q)\log q)\) ring operations and \(O(q\log q)\) space
over a commutative unital ring. Their subsequent faster shifting results
have additional unit hypotheses; those are not used here.

Combining that established backend with the proved identity and size
balance yields the mathematical deduction

\[
O\!\left(
\mathsf M_{\mathcal R}(\lceil\sqrt K\rceil+1)\log(K+2)
+\sqrt K+\log(K+2)
\right)
\]

ring operations for the scalar aggregate. With a polynomial multiplication
backend using \(O(q)\) temporary ring elements, ordinary full-tree storage
is \(O(\sqrt K\log(K+2))\) ring elements. This is a cost analysis, not a Lean
formalization or measured implementation of the fast backend.

| Work component | Charge and scope |
| --- | --- |
| Input | Four ring coefficients and two encoded side lengths for an implicit arithmetic rectangle. Reading an arbitrary explicit list of all entries has its own cost. |
| Parameter construction | Finding a useful valid certificate is separate and remains unbounded by this result. |
| Integer setup | Integer square root, Euclidean division, length bookkeeping, and conversion of encoded integers to ring scalars. |
| Factor construction | All \(D\) linear factors, including their coefficients. Arithmetic progressions allow incremental generation. |
| Polynomial construction | The product tree for those \(D\) factors; the dense coefficient vector is not a free input. |
| Evaluation | The monic point and remainder trees for \(t\) evaluations, with repeated points retained. |
| Output reduction | Multiplying the \(t\) evaluated values into one scalar. |
| Tail | Every one of the \(me<D\) remaining factors. |
| Index work | Enumerating factor, evaluation, and tail indices; their counters have \(O(\log K)\) bits. |
| Verification | Checking supplied certificate inequalities and the relevant output predicate; finite examples do not replace the general proof. |
| Peak space | Full polynomial trees and ring-element storage; coefficient bit sizes must also be charged in a bit model. |
| Global decision | Coverage, intersections, exceptional denominators, and any needed localization have separate obligations. |

The first answer pays setup and construction in full. If the same
polynomial is reused for \(Q\) genuinely compatible evaluation queries,
its construction may be charged once and amortized as construction divided
by \(Q\), while evaluation, reduction, verification, output, and query-index
work remain. Changing the polynomial's coefficients or block dimensions
generally requires construction again. No such amortization is assumed for
a first answer or for unrelated targets.

A ring-operation bound also needs an output convention. Over the integers,
the exact product can have a number of output bits proportional to the
number of factors. Over a fixed residue ring the scalar output is bounded
by the modulus size, but modular arithmetic and coefficient-storage costs
still need a bit analysis. This guide makes no unconditional bit-runtime
claim from a unit-cost ring-operation count.

## 7. An exclusion aggregate and a prime-support aggregate differ

For a prime \(p\), the formal product theorem gives

\[
p\mid\prod_i d_i\quad\Longleftrightarrow\quad
\exists i,\ p\mid d_i.
\]

A finite product is a unit exactly when every factor is a unit. These facts
are compatible with duplicated index values and hold for the unscaled
block aggregate. A composite target does not satisfy the same prime
predicate: \(6\mid2\cdot3\), although 6 divides neither factor.

An affine exclusion certificate proves \(d\nmid N\). It does not prove
that \(d\) is coprime to \(N\). The named Lean example
`affineBlock_example_shared_prime_support` proves

\[
\operatorname{AffineDivisorExclusionCertificate}(129,6,1,21,3,1),
\qquad \gcd(129,6\cdot7)=3.
\]

Its two denominators 6 and 7 lie below \(\sqrt{129}\), and both are
excluded as actual divisors. Their product still shares a prime factor
with 129. Consequently a zero paired-floor boundary cannot be replaced by
a claim that the denominator product is a unit modulo the target. The
appropriate predicate must be retained through any subsequent theorem.

## 8. Verification and relationship to existing work

| New module | Public theorems | Public declarations | Private helpers |
| --- | ---: | ---: | ---: |
| [VaryingAffineFamily](VaryingAffineFamily.lean) | 9 | 14 | 0 |
| [BilinearRectangle](BilinearRectangle.lean) | 15 | 20 | 1 |
| [BilinearBudget](BilinearBudget.lean) | 7 | 9 | 0 |
| Total added | 31 | 43 | 1 |

The whole package now contains **220 public theorems, 273 public named
declarations, and fifteen private helpers in twenty-three modules**. Counts
exclude generated auxiliaries and imported declarations. The pinned
Lean 4.35.0/Mathlib verifier builds the aggregate target with the strict
warning gate, inventories every explicit declaration, audits every public
declaration, and binds sources and receipts by hash. The only permitted
axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The retained [fixed checker](varying_checks.py) checks Bernstein identities,
the supplied varying family, bilinear products over small rings including
composite moduli and repeated residues, the natural size budget, and the
divisor/support distinction. Its exact populations and outcomes are in
[the receipt](receipts/varying-checks.json). It uses small exact arithmetic
and straightforward polynomial operations. It is not a fast-backend
benchmark, an arbitrary-target interface, or a factoring experiment.

The retained run passes **196,960 explicit checks across 71 labels**. Its
populations overlap across check categories; they are not distinct inputs
to a factoring algorithm.

| Finite check population | Cases |
| --- | ---: |
| Quartic/Bernstein expansions | 56,250 |
| Values from accepted nonnegative-control intervals | 5,764 |
| Varying-margin quartic expansions, including signed drift | 10,752 |
| Small block polynomials constructed | 1,080 |
| Individual block evaluations | 6,480 |
| Exact block/tail rectangle identities | 12,960 |
| Balanced positive dimension pairs through 128 | 8,256 |

The coefficient rings are the integers and moduli 1, 2, 3, 4, 6, 8, 9,
and 12. The rectangle cases include 7,200 over composite moduli, 1,800 with
repeated evaluation residues, and 3,840 with repeated row residues. Empty
rows, zero widths, zero block counts, and nonunit row steps are included.

Run `python3 verify.py` with the pinned dependencies prepared and Lean on
`PATH`. This is a targeted project replay, not a repository-wide build.

The repository's [geometric aggregation paper](../../../papers/geometric-aggregation/)
already develops balanced rectangle and box products, construction
accounting, and monic evaluation. Its factors are geometric expressions;
the present module makes the arithmetic-bilinear identity and its link to
varying-row certificates explicit. The underlying product-tree and
multipoint machinery is established. No algorithmic originality or new
factoring exponent is claimed.

## Paths forward

If an application simply uses a rectangle with \(K\) on the order of
\(\sqrt N\), the proved size scale \(\sqrt K\) is on the order of
\(N^{1/4}\). This substitution gives no polynomial bound in the input bit
length. A better global result needs an additional theorem; calling the
same aggregate on a full denominator prefix does not supply one. This is
an assessment of what the present upper bound proves, not a lower bound
on other possible algorithms.

1. Prove a construction theorem for useful varying-family certificates,
   including the work needed to find their parameters. Fast verification
   alone does not bound this search.
2. Prove a global coverage bound for the actual distinct denominators or
   for a complete zero-contribution partition, with intersections and the
   residual region accounted for.
3. Choose the terminal predicate explicitly: actual divisor boundary,
   prime-support existence, or unit testing. The proved counterexample
   prevents substituting one for another.
4. Combine the actual cover with construction, aggregation, verification,
   index, output, and peak-space costs. A smaller per-family aggregate
   becomes a general complexity result only after these global charges
   are controlled.

# Compressed affine blocks: exact counts and direct witnesses

By **Dom the Developer** · December 2, 2026

## Scope

This note proves exact algorithms for a specified affine modular graph

\[
v(u)=(A+Bu)\bmod M,\qquad M>0,
\]

inside a rectangle `left <= u < right`, `low <= v < high`, where
`0 <= low <= high <= M`. Coefficients and horizontal endpoints may be signed.
The algorithms count or extract graph points without enumerating the
horizontal interval. They do not choose an ordinary factor of an integer.

For the reverse-multiplication doubling rule, put

\[
A=p^{-1}c\bmod M,\qquad B=-p^{-1}q\bmod M,
\quad c=(N-pq)/M.
\]

An odd compatible prefix pair supplies these coefficients. When both
prefixes are odd, B is a unit modulo the power of two. Locally compatible
points still need the additional exact product and factor-range conditions.

## 1. Two floor sums count any rectangle

Define

\[
F(n,m,a,b)=\sum_{i=0}^{n-1}\left\lfloor\frac{ai+b}{m}\right\rfloor,
\quad n\ge0,\ m>0.
\]

For every integer x, let x=km+r with 0<=r<m. For 0<=s<=t<=m,

\[
\left\lfloor\frac{x+m-s}{m}\right\rfloor
-\left\lfloor\frac{x+m-t}{m}\right\rfloor
=\mathbf1_{s\le r<t}.
\]

Each floor differs from k by either zero or one. Their difference is one
exactly for the indicated residue interval. This includes empty intervals
and the endpoints s=0 and t=m.

Set n=right-left and x=A+B(left+i), and sum the identity. The exact count is

\[
\boxed{C=F(n,M,B,A+B\,left+M-low)
-F(n,M,B,A+B\,left+M-high).}
\]

Coefficient reduction modulo M is permitted because the counted residues
are unchanged. In particular the implementation first reduces B and the
shifted intercept, avoiding unnecessarily large operands.

## 2. Euclidean reduction of the floor sum

Write a=q m+a0 and b=r m+b0 with 0<=a0,b0<m. Termwise division gives

\[
F(n,m,a,b)=q\frac{n(n-1)}2+rn+F(n,m,a_0,b_0).
\]

This uses floor division, so it also holds for signed a,b. It remains to
handle 0<=a,b<m. Put

\[
Y=\lfloor(an+b)/m\rfloor,\qquad R=(an+b)\bmod m.
\]

If Y=0 the sum is zero. Otherwise a>0 and

\[
\boxed{F(n,m,a,b)=F(Y,a,m,R).}
\]

Proof: the original sum counts lattice pairs (i,j) with
`0<=i<n`, `1<=j`, `m*j<=a*i+b`. For j=1,...,Y, the number of admissible i is

\[
n-\left\lceil\frac{mj-b}{a}\right\rceil
=\left\lfloor\frac{an+b-mj}{a}\right\rfloor
=\left\lfloor\frac{m(Y-j)+R}{a}\right\rfloor.
\]

The expression is nonnegative because j<=Y; the threshold is positive
because j>=1 and b<m. Reindexing by Y-j gives the displayed floor sum.

After each swap, the new modulus is the previous reduced coefficient.
The subsequent coefficient reduction is Euclidean division. In any two
nonterminal swaps the modulus falls by at least a factor of two: either
a<=m/2 already, or m mod a=m-a<m/2. Thus there are O(log M) arithmetic rounds.
This is the classical Euclidean floor-sum method; the official AtCoder
Library documentation describes the sum and its O(log m) arithmetic bound
for its fixed-width interface [S1]. The code here uses arbitrary-precision
integers and the proof above supplies the exact, signed formulation.

## 3. A minimum-residue recurrence with guaranteed halving

Define, for n>0,

\[
H(n,m,a,b)=\min_{0\le i<n}(ai+b)\bmod m.
\]

Reduce a,b modulo m. If 2a>m, reflect the finite index interval:

\[
H(n,m,a,b)=H(n,m,m-a,(b+a(n-1))\bmod m).
\]

This is the substitution i=n-1-j; it preserves the set of residues.
Consequently we may assume 0<=a<=m/2. If a=0, the minimum is b.
Otherwise put

\[
Q=\left\lfloor\frac{a(n-1)+b}{m}\right\rfloor.
\]

If Q=0, the unreduced values do not wrap and the minimum is b. If Q>0,

\[
\boxed{H(n,m,a,b)=\min\bigl(b,H(Q,a,-m,b-m)\bigr).}
\]

To prove this, partition the increasing sequence ai+b into its quotient
blocks modulo m. Within one block its residues increase, so its minimum is
the first residue in that block. The initial block contributes b. For each
wrap j=1,...,Q, the first index is

\[
i_j=\left\lceil\frac{mj-b}{a}\right\rceil,
\]

which lies in [0,n), and its residue is

\[
a i_j+b-mj=(b-mj)\bmod a.
\]

The remaining minima therefore form the affine modular progression indexed
by j=1,...,Q. Setting j=h+1 gives the recurrence.

The recursive modulus is a<=m/2. Thus at most floor(log2 m) positive-modulus
descents occur. The numerical minimum is unchanged when descending, apart
from taking the minimum with b. An iterative implementation can retain the
smallest b encountered and needs no recursive call stack. Reaching zero
allows immediate termination.

## 4. Recovering an index attaining the minimum

Suppose z=H(n,m,a,b) and g=gcd(a,m). Some index attains z, so g divides z-b.
Set d=m/g. If d=1 the first index is zero. Otherwise the congruence reduces to

\[
i\equiv (a/g)^{-1}(z-b)/g\pmod d.
\]

Its least nonnegative representative is the first index attaining z. It
lies below n because an attaining index exists and all solutions differ by
d. This gives `minimum_witness` without reversing a stored recursion trace.

## 5. Direct least-horizontal-coordinate extraction

The previous minimum gives more than an arbitrary witness. It can select the
least u in a nonempty affine rectangle without count-guided bisection.

Reduce A,B modulo M and set

\[
g=\gcd(B,M),\quad d=M/g,\quad a_0=A\bmod g,\quad A_0=(A-a_0)/g.
\]

The reachable vertical residues are exactly a0+g*j, 0<=j<d. Those in
`low <= v < high` correspond to the contiguous interval

\[
j_0=\left\lceil\frac{low-a_0}{g}\right\rceil,
\qquad j_1=\left\lceil\frac{high-a_0}{g}\right\rceil.
\]

If this interval is empty, there is no witness. If d=1, the graph is
constant and the first horizontal coordinate is left whenever nonempty.
Otherwise let h=(B/g)^(-1) mod d. The complete inverse relation is

\[
u\equiv h(j-A_0)\pmod d.
\]

For a fixed j, the least representative at or above left is

\[
left+\bigl(h(j-A_0)-left\bmod d\bigr).
\]

Compute the minimum cyclic displacement over all allowed j:

\[
z=H(j_1-j_0,d,h,h(j_0-A_0)-left).
\]

Then the exact rule is

\[
\boxed{
\text{empty if }z\ge right-left;
\quad u_{\min}=left+z\text{ otherwise}.}
\]

Every qualifying u has displacement at least z: its residue class appears
in the allowed j interval, and any nonnegative displacement in that class
equals its canonical displacement plus a nonnegative multiple of d.
Conversely, a j attaining z supplies the point left+z. This proves both
existence and leastness, including signed horizontal endpoints and intervals
longer than one period. The partner v is recovered by one modular evaluation.

The implementation is `first_rectangle_witness` in `affine_minimum.py`.
It uses one gcd, at most one modular inverse, and a halving minimum descent.
It never calls the floor-sum counter. The independent floor-sum algorithm
checks its emptiness decisions and leastness in the large-width audit.

## 6. Bit complexity and memory scope

In the canonical model M<=2^b, 0<=left<=right<=M, and A,B are reduced
residues. Every integer stored by the algorithms has O(b) bits. A count uses
O(b) Euclidean rounds. Direct extraction uses O(b) halving rounds, plus gcd
and modular inversion. Charging O(b^2) per multiplication/division gives a
conservative **O(b^3)** bit-operation bound for each complete count or direct
extraction. This is a proved polynomial upper bound for these primitives;
no linear or quasi-linear bound is claimed here.

The reference prefix-count bisection requires O(b) counts, giving the looser
O(b^4) bound under the same accounting. The direct method removes that outer
bisection. The source keeps a constant number of big-integer variables,
plus library arithmetic workspace. Its affine descriptor takes O(b) bits.
Those variables are arithmetic workspace; this is not a construction of a
one-word autonomous factor decoder.

For noncanonical signed inputs, input reading/reduction and their larger
encoding lengths must also be counted. The O(b^3) statement above is for the
explicit canonical b-bit model, not arbitrary unbounded encodings of A,B.

## 7. What the 4096-bit evidence means

The largest benchmark sets M=2^4096. The graph coordinates therefore have
4096-bit precision. This is not the claim that a 4096-bit semiprime was
factored. The algorithms receive A,B and rectangle bounds. They establish
that an exponentially long affine progression can be counted and navigated
using polynomial-cost arithmetic and a compact description.

For the multiplication application, coefficients arise from a compatible
prefix pair. Constructing a small complete collection of such regions from
N alone, and imposing the exact ordinary product, remain separate tasks.
A polynomial primitive does not imply polynomial total work if exponentially
many regions must be constructed or inspected.

For a concrete warning about local selection, take N=143, M=4, p=1, q=3.
Then A=3 and B=1. In the rectangle 1<=u<4, 0<=v<4, the least compatible
point is (u,v)=(1,0), giving ordinary primes (P,Q)=(5,3) with product 15.
The correct pair (13,11) corresponds to the later point (3,2). Both products
have residue 15 modulo 16. Thus even exact extraction of the least compatible
prime pair does not select the exact factorization without further criteria.

## 8. Evidence files and reproduction

- `affine-count-audit.json`: exhaustive signed floor sums; all canonical
  rectangles and least witnesses for M=1,...,8; extra signed cases; 96
  large affine graphs through 4096-bit precision; count and bisection costs.
- `affine-minimum-audit.json`: exhaustive signed minimum tests, all small
  rectangles, additional signed interval tests, and 192 large direct
  extractions independently checked by floor-sum counts and direct arithmetic.
- `witness-method-comparison.json`: direct extraction on the same archived
  bisection cases. It reuses the original bisection measurements and records
  seven later direct measurements; it does not claim synchronized timings.

Run `audit_affine_count.py`, `audit_affine_minimum.py`, and
`compare_witness_methods.py` from their directory. Both audits accept
`--output PATH`; the comparison accepts `--reference PATH` and `--output PATH`.
All Python files use the standard library. Inputs, outputs, exact
operation counts, seeds, and source hashes are recorded. The direct proofs in
this note are written mathematical proofs; no Lean formalization is claimed
for the Euclidean algorithms by these files alone.

## Source

[S1] AtCoder Library, official math documentation, `floor_sum`:
https://atcoder.github.io/ac-library/production/document_en/math.html
and its implementation at
https://github.com/atcoder/ac-library/blob/master/atcoder/internal_math.hpp.
The fixed-width API has explicit input limits; this note's arbitrary-precision
domain and bit-cost proof are supplied separately. No novelty-priority claim
is made for Euclidean floor-sum or affine modular minimization methods.

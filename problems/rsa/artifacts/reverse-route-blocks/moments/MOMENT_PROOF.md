# Euclidean floor moments and singleton extraction

By **Dom the Developer** · December 2, 2026

This written proof covers `floor_moments.py`. The separately formalized
Lean identities connect mathematical moments to the actual affine graph.
The operational recurrence below is not yet formalized in Lean.

## Definitions and coefficient reduction

For `n>=0`, `m>0`, and signed `a,b`, write

\[
f_i=\left\lfloor\frac{ai+b}{m}\right\rfloor,\qquad
F=\sum_{i=0}^{n-1}f_i,\quad
G=\sum_{i=0}^{n-1}i f_i,\quad
J=\sum_{i=0}^{n-1}f_i^2.
\]

Let `I1=n(n-1)/2`, `I2=n(n-1)(2n-1)/6`. Divide
`a=q*m+a0`, `b=r*m+b0`, where `0<=a0,b0<m`, and let `F0,G0,J0` be the
moments for the reduced coefficients. Since `f_i=q*i+r+f0_i`, expansion gives

\[
F=qI_1+rn+F_0,
\]

\[
G=qI_2+rI_1+G_0,
\]

\[
J=q^2I_2+2qrI_1+r^2n+2qG_0+2rF_0+J_0.
\]

The formulas hold for signed quotients. Ordinary integer floor division with
positive modulus is essential.

## Reciprocal descent

It remains to handle `0<=a,b<m`. If `n=0` or `a*n+b<m`, all moments vanish.
Otherwise `a>0`. Put

\[
Y=\lfloor(an+b)/m\rfloor,\qquad R=(an+b)\bmod m.
\]

Compute `F',G',J'` for the smaller instance `(Y,a,m,R)`, that is,

\[
g_h=\left\lfloor\frac{mh+R}{a}\right\rfloor,
\quad 0\le h<Y.
\]

For threshold `j=Y-h`, `g_h` is the number of original indices with `f_i>=j`.
Indeed those indices are exactly

\[
\left\lceil\frac{mj-b}{a}\right\rceil\le i<n,
\]

whose cardinality is
`floor((an+b-mj)/a)=floor((m*h+R)/a)`. They form the final `g_h` indices of
the original interval. Consequently

\[
\boxed{F=F',\qquad
G=\frac{(2n-1)F'-J'}2,\qquad
J=(2Y-1)F'-2G'.}
\]

The first equality counts all threshold incidences. For the second, the
last `g` indices sum to `g(2n-g-1)/2`; summing this over thresholds gives
the displayed expression. For the third, use
`f_i^2=sum_{j=1}^{f_i}(2j-1)` and reindex `j=Y-h`. The numerator in the
formula for `G` is even because it is twice an integer sum.

Coefficient reduction followed by reciprocal descent is Euclidean: the
modulus falls by at least half in at most two reciprocal steps. The code
stores the frames explicitly and unwinds them iteratively, avoiding Python's
recursion-depth limit at large precisions.

## Rectangle moments

Require `M>0`, `l<=r`, and `0<=s<=t<=M`. Let `v(u)=(A+B*u) mod M`
and count `l<=u<r`, `s<=v<t`. Put `n=r-l`.
The exact count is

\[
C=F(n,M,B,A+Bl+M-s)-F(n,M,B,A+Bl+M-t).
\]

Multiply the pointwise residue-band indicator by `u=l+i` and sum. The
first-coordinate sum over the actual matching points is

\[
\boxed{S=lC+G(n,M,B,A+Bl+M-s)-G(n,M,B,A+Bl+M-t).}
\]

If `C=1`, the unique matching point has first coordinate `S`; its second
coordinate is `(A+B*S) mod M`. If `C=0`, no point exists. If `C>1`, the
moment is a sum and cannot be treated as a selected coordinate.

## Cost and evidence

For canonical `b`-bit graph parameters, each stored quantity has `O(b)`
bits: the sums may be polynomial in `M=2^b`, which still has `O(b)`-bit
encoding length. There are `O(b)` Euclidean frames, each involving a fixed
number of arithmetic operations. Schoolbook multiplication and division
give a conservative `O(b^3)` bit-work bound. This implementation stores
`O(b)` frames of `O(b)` bits, hence `O(b^2)` stack bits, in addition to
library arithmetic workspace.

The [final audit](floor-moments-audit.json) checks 82500 signed floor cases,
107406 complete rectangles, 21108 singleton extractions, and 112 large
checks across 28 cases through `M=2^4096`. Its source hash identifies the
exact kernel. An independent review derived the threshold formulas above
and checked simultaneous update semantics and the signed base cases.

This extracts a coordinate once an isolating rectangle is supplied. It
does not construct an isolating exact-factor rectangle from `N` alone.

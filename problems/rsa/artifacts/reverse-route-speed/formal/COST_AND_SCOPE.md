# Exact recovery certificates and traversal costs

By **Dom the Developer**.

This note distinguishes the proved arithmetic identities from written
search-completeness and bit-cost arguments. No polynomial-time global
factor selector is asserted. Numerical experiments in this iteration use
only the internally generated bounded domain below `2^32`.

## 1. Input model

Assume an odd product `N=p*q` with ordered odd factors `2<=q<=p` having
the same bit length `n`. Let `L=bit_length(N)`, so `n=ceil(L/2)`, and put

\[
M=2^{\lceil n/2\rceil},\qquad m=\log_2 M.
\]

There are `M/2` possible odd lower residues `a` for the smaller factor.
For each, the previously established multiplication-block equations give

\[
b=N a^{-1}\bmod M,\quad c=(N-ab)/M,\quad
A=a^{-1}c\bmod M,\quad B=-a^{-1}b\bmod M.
\]

The candidate operands are `q=a+M*u`, `p=b+M*v`, with canonical
`0<=u,v<M` and `v=(A+B*u) mod M`. Here `B` is odd, hence the graph is
a permutation. The true pair appears in exactly one prefix class and at
exactly one first coordinate. This statement concerns modular coverage;
each retained candidate still needs the exact ordinary-product test.

All following costs charge operations on `O(L)`-bit integers. A conservative
schoolbook division or multiplication costs `O(L^2)`, an addition or
comparison costs `O(L)`, and an ordinary Euclidean inverse or the published
direct-witness primitive costs at most `O(L^3)` under these charges.
These are upper bounds, not timing predictions or lower bounds.

## 2. The prior box-search bound is valid

Fix a prefix class and let `K<=M` be the number of affine points in its
initial rectangle. Every box has integer side lengths at most `M`.
The program bisects a longest side only when its exact affine count is
greater than one. Every root-to-leaf path has at most `2m` splits: each
coordinate interval can be halved at most `m` times before its length is
one.

At a fixed tree depth, the boxes are disjoint. Thus at most `K/2` boxes
at that depth can be expanded, because expansion requires at least two
points. The number of expanded boxes is at most `m*K`, and the number
of visited boxes is at most `1+2*m*K`. Empty or product-pruned boxes are
included in this accounting as children of expanded boxes. Singleton
witness queries occur at disjoint leaves, so there are at most `K` of them.

Consequently the conservative total bit cost for all `M/2` prefix classes is

\[
O(M L^3 + M^2 m L^3)
 =O(M^2 L^4)
 =O(2^{L/2}L^4).
\]

The last equality is a big-O relation: `M^2=2^(2*ceil(n/2))<=2^(n+1)`
and `n=ceil(L/2)`. The argument is an upper bound obtained by completing
the finite search. It does not imply that all these boxes are visited
before a particular first answer, nor does it claim that the bound is tight.

## 3. Direct least-witness traversal removes the subdivision factor

In a fixed rectangle `[l,r) x [s,t)`, call the direct least-witness
primitive. If it returns `(u,v)`, test the exact candidate product and
continue on `[u+1,r) x [s,t)`. If it reports empty, stop this class.

The maintained interval contains every unvisited point because the
primitive returns the least qualifying first coordinate. Each successful
call removes a distinct point. There are at most `K+1` calls and `K`
exact product checks. A true factor point is either returned or remains
in the unvisited interval; it cannot be skipped by this update.

The conservative all-prefix bound is therefore

\[
O(M L^3 + M^2 L^3)=O(2^{L/2}L^3).
\]

Adaptive interval tightening is sound only when its additional inequalities
preserve every possible exact factor point. The argument above needs only
the fixed initial rectangle and the update `l=u+1`.

## 4. Raw affine traversal and additive product updates

An alternative is to visit every allowed `u` once. Initialize
`v=(A+B*u) mod M`, then advance by

\[
e=\begin{cases}1,&v+B\ge M,\\0,&v+B<M,\end{cases}
\quad v'=v+B-eM,\quad q'=q+M,\quad p'=p+MB-eM^2.
\]

The residue step is exact because `0<=v,B<M`. Enforce the factor-size
bounds on `p` and use the exact product test. Each odd first operand has
a unique expression `a+M*u`, so prefix traversal does not duplicate it.
There are at most `M^2/2` rows across all prefix classes. The true pair's
prefix and row are included by the equal-width promise.

Using an ordinary product multiplication at each retained row gives the
simple conservative bound

\[
O(M L^3+M^2 L^2).
\]

The following optional recurrence avoids even that repeated product
multiplication. Maintain three exact integers

\[
F=pq,\qquad D=Mp+MBq+M^2B,\qquad W=M^2(q+M).
\]

Use the **old** values simultaneously in the updates

\[
\boxed{
F'=F+D-eW,\qquad
D'=D+2M^2B-eM^3,\qquad
W'=W+M^3.
}
\]

Then `F'=p'q'`, `D'=Mp'+MBq'+M^2B`, and `W'=M^2(q'+M)`.
The constant products are precomputed once per class; `e` is a Boolean
choice, so `eW` and `eM^3` are selections, not general multiplications.
All live values have `O(L)` bits on the canonical domain. Thus this
arithmetic design admits

\[
O(M L^3+M^2 L)
 =O(2^{L/4}L^3+2^{L/2}L)
\]

bit work. This is a bound for the explicitly described additive scan, not
a claimed measured speedup for a different implementation. Several Python
integer additions may cost more in practice than one small native integer
multiplication; implementation measurements must decide that separately.
No factoring exponent improvement follows from these polynomial factors.

`AffineScan.lean` formally proves the canonical residue step, operand
update, product update, accumulator updates, and their simultaneous
invariant. The whole scan loop and the written complexity bounds are not
formalized.

## 5. Fermat correctness, parity, and a safe finite stop

For the descending output convention `p>=q`, define

\[
x=(p+q)/2,\qquad y=(p-q)/2.
\]

Oddness makes both coordinates integers. Conversely, if

\[
y^2=x^2-N,\quad y\ge0,\quad x-y\ge2,
\]

then `q=x-y`, `p=x+y` are ordered nontrivial integer factors. These
identities and odd-pair coverage are formalized in `DifferenceSquares.lean`.
They do not assert primality of the factors.

Let `lo=2^(n-1)` and `hi=2^n-1`. Define `qlo` as the smallest odd integer
at least `max(lo,ceil(N/hi))`. Any promised smaller factor satisfies
`q>=qlo`: the size promise gives `q>=lo`, and `p<=hi` gives
`q=N/p>=N/hi`. Also `qlo>0`. The candidate midpoint lies between

\[
x_{\rm start}=\lceil\sqrt N\rceil,
\qquad
x_{\rm stop}=\left\lfloor
\frac{\lfloor N/q_{\rm lo}\rfloor+q_{\rm lo}}2
\right\rfloor.
\]

For the upper bound, the entirely integral identity

\[
N+q_{\rm lo}^2-q_{\rm lo}(p+q)
 =(p-q_{\rm lo})(q-q_{\rm lo})\ge0
\]

implies `p+q-qlo<=floor(N/qlo)`, and hence the asserted stop. The Lean
theorem `midpoint_stop_bound` checks this core bound. Derivation of `qlo`
from the size promise is the preceding written argument.

For odd `N`, the formal parity filter gives

\[
N\equiv1\pmod4\Rightarrow x\text{ odd},\ y\text{ even};\qquad
N\equiv3\pmod4\Rightarrow x\text{ even},\ y\text{ odd}.
\]

Round `x_start` up to that parity and advance by two. The exact gap update is

\[
(x+d)^2-N=(x^2-N)+2xd+d^2;
\quad d=2\Rightarrow \Delta'=\Delta+4x+4.
\]

For any positive wheel modulus `K`, an exact square gap has a square
residue modulo `K`. Rejecting a midpoint only when all residues
`0<=r<K` fail `(r*r)%K=(x*x-N)%K` cannot remove an exact factor midpoint.
The general soundness statement is formal; construction and indexing of a
particular finite wheel table remain implementation obligations.

The loop can still require exponentially many midpoint trials in the
product bit length. Close factors make the midpoint close to the square
root, but a same-bit-length promise does not imply a polynomial gap bound.

## 6. Formal scope

- `DifferenceSquares.lean`: 15 public theorems about exact factor
  certificates, odd midpoint coordinates, parity, incremental gaps,
  the safe stop inequality, and residue-filter exclusion.
- `AffineScan.lean`: 6 public theorems about exact local affine scan updates.
- Both import only `Std`; no prior reverse-route module is required.
- `lean-verification.json` records clean compilation, all 21 axiom audits,
  and the standalone project's ordinary Lake build.
- The mathematical search arguments and bit-cost bounds in this note are
  written proofs. The Python implementations, square-root routine,
  wheel-table construction, and full loops are not Lean verified here.

All stated bounds concern this explicit finite search and its chosen
representation. They imply no impossibility result for other implicit
graphs, no general factoring lower bound, and no large-target recovery.

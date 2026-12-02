# Euclidean Descent in Reverse Multiplication

By **Dom the Developer** · December 2, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Claim register](CLAIMS.md) ·
[Lean project](../../lean/projects/reverse-route-blocks/) ·
[Reproduction code](../../code/reverse-route-blocks/) ·
[Evidence](../../artifacts/reverse-route-blocks/) · [Web overview](index.html)

This paper supplies exact counting and direct selection algorithms for an
affine modular block of the reverse-multiplication graph. The algorithms
operate at **4096-bit coordinate precision** without enumerating the graph.
On one archived rectangle, direct selection returned the identical least
compatible point in **36.982 milliseconds**, compared with **142.252 seconds**
for count-guided bisection. A separate complete small-domain experiment
recovered all **4042** tested prime pairs from the product alone.

These results establish efficient local graph operations. A polynomial bound
on selecting the correct prefix block from `N` alone remains open. The
4096-bit measurements are local affine queries; no 4096-bit factor recovery
is reported. The [claim register](CLAIMS.md) distinguishes formal theorems,
written algorithm proofs, measurements, and open questions.

## Later implementation and bounded experiments

[Faster Bounded Factor Recovery](../../code/reverse-route-speed/) continues
this implementation work with faster affine-row traversal and a separately
evaluated classical Fermat residue-wheel control. Its fixed synthetic
experiments extend through **32 product bits**, with only `N` supplied to
each solver. See the [new experiments and receipts](../../artifacts/reverse-route-speed/)
and [21-theorem Lean project](../../lean/projects/reverse-route-speed/).
The formal additions certify arithmetic identities and local invariants;
no polynomial-time or cryptographic-scale factor recovery is claimed.

## The multiplication pattern

Let `M=2^m`, `m>=1`, and supply odd prefixes `a,b` with
`ab ≡ N (mod M)`. For canonical high blocks `0<=u,v<M`, write

\[
P=a+Mu,\qquad Q=b+Mv,\qquad c=(N-ab)/M.
\]

The previous [precision-doubling theorem](../reverse-route-scaling/) gives

\[
PQ\equiv N\pmod{M^2}
\iff av+bu\equiv c\pmod M
\iff v=(A+Bu)\bmod M,
\]

where `A=a^(-1)c mod M` and `B=-a^(-1)b mod M`. Both coefficients have a
compact description even though there are `M` possible first high blocks.
Here `B` is odd, so the affine graph is a permutation modulo `M`.

The new result allows us to count points in a supplied rectangle and obtain
its least first coordinate directly. These operations preserve modular
compatibility. Exact ordinary multiplication remains an additional condition.

There is also an exact information boundary: replacing `N` by `N+k*M^2`
while keeping the prefix and rectangle fixed leaves the affine graph
unchanged. The carry changes by `k*M`, so `A mod M` is unchanged, and `B`
never changes. Higher product information must therefore enter through the
region construction or an additional exact-product condition. This follows
directly from the displayed coefficients; it is not a lower bound on methods
that use the full input in their region selection.

## A direct selection rule that halves the modulus

Define, for `n>0` and `m>0`,

\[
H(n,m,a,b)=\min_{0\le i<n}(ai+b)\bmod m.
\]

Reduce `a,b` modulo `m`. If `2a>m`, reverse the index interval:

\[
H(n,m,a,b)=H\bigl(n,m,m-a,(b+a(n-1))\bmod m\bigr).
\]

Now `a<=m/2`. Set `Q=floor((a(n-1)+b)/m)`. If `a=0` or `Q=0`, the minimum
is `b`. Otherwise the exact recurrence is

\[
\boxed{H(n,m,a,b)=\min\bigl(b,H(Q,a,-m,b-m)\bigr).}
\]

Within each quotient block, the residues increase. Its minimum is therefore
the first residue after a wrap. Wrap `j` contributes `(b-mj) mod a`, giving
the smaller instance. Every nonterminal descent reduces the modulus by at
least half. The implementation retains the best residue and uses an
iterative loop rather than a recursive stack.

For the odd-slope multiplication graph, let `h=B^(-1) mod M` and supply
`l<=u<r`, `s<=v<t`, with `0<=s<t<=M`. Compute

\[
z=H(t-s,M,h,h(s-A)-l).
\]

Then

\[
\boxed{z\ge r-l\Rightarrow\text{empty};\qquad
z<r-l\Rightarrow u_{\min}=l+z.}
\]

The inverse graph lists all residue classes that enter the vertical band;
`z` is the least nonnegative displacement from `l` to one of them. Evaluating
`v=(A+B*u_min) mod M` completes the witness. The implementation also handles
nonunit and zero slopes by dividing out `gcd(B,M)` first; the complete proof
is in [COUNTING_PROOFS.md](../../artifacts/reverse-route-blocks/counting/COUNTING_PROOFS.md).

This is a written correctness proof and an extensively audited algorithm.
The Euclidean minimum algorithm itself is not yet formalized in Lean.
No novelty-priority claim is made for Euclidean modular minimization.

## Exact counts and coordinate sums

Define the mathematical floor sum

\[
F(n,m,a,b)=\sum_{i=0}^{n-1}\left\lfloor\frac{ai+b}{m}\right\rfloor.
\]

For `n=r-l`, the exact rectangle count is

\[
\boxed{C=F(n,M,B,A+Bl+M-s)-F(n,M,B,A+Bl+M-t).}
\]

It follows by summing the pointwise identity

\[
\mathbf1_{s\le x\bmod M<t}
=\left\lfloor\frac{x+M-s}{M}\right\rfloor
-\left\lfloor\frac{x+M-t}{M}\right\rfloor.
\]

The floor sum has a Euclidean algorithm with `O(log M)` arithmetic rounds.
This is an established method, also documented by the
[official AtCoder Library](https://atcoder.github.io/ac-library/production/document_en/math.html).
Our implementation uses arbitrary-precision integers and supplies a signed
proof and separate bit-cost accounting; it does not inherit the fixed-width
API's input limits or overflow behavior.

Let `G(n,m,a,b)=sum i*floor((ai+b)/m)`. The sum of the matching first
coordinates is exactly

\[
S=lC+G(n,M,B,A+Bl+M-s)-G(n,M,B,A+Bl+M-t).
\]

When `C=1`, `S` is the unique first coordinate. Lean proves these identities
against actual filtered-list counts and coordinate sums. The independently
implemented Euclidean moment recurrence is documented in
[MOMENT_PROOF.md](../../artifacts/reverse-route-blocks/moments/MOMENT_PROOF.md).

## Scaling and measured work

Write `M=2^b`. For canonical inputs bounded by `M`, a count or direct witness
uses `O(b)` arithmetic rounds on integers of `O(b)` bits. Charging a
conservative `O(b^2)` per multiplication or division yields **`O(b^3)` bit
work** for each primitive. Direct extraction removes the additional `O(b)`
outer bisection used by the reference witness method, whose corresponding
bound is `O(b^4)`. No linear-time bound is claimed.

| Coordinate precision | Count median | Direct least-witness median |
|---:|---:|---:|
| 1024 bits | 2.938 ms | 1.157 ms |
| 2048 bits | 14.881 ms | 5.803 ms |
| 4096 bits | 96.389 ms | 34.503 ms |

The columns summarize separately recorded workloads. The
[matched-input comparison](../../artifacts/reverse-route-blocks/counting/witness-method-comparison.json)
uses exactly the same archived rectangle for both witness methods. At 4096
bits, the earlier bisection made **8188 floor-sum calls** and **9,898,886
Euclidean rounds** in 142.252 seconds. Direct selection used **1656 modulus
descents**, one gcd, and one modular inverse, with a seven-run median of
36.982 milliseconds. The runs were not synchronized. The returned least
witness is identical; the operation counts independently explain the
elimination of the outer search.

The direct implementation holds a constant number of big-integer variables,
plus arithmetic-library workspace. The moment implementation stores a
descent stack with a conservative `O(b^2)` bit bound. These are software
workspace statements, not a new current-word-only factor-routing theorem.

## What the complete small `N`-only test establishes

The bounded recovery control receives only `N`. It derives the promised
equal factor width, enumerates compatible odd low prefixes, prunes product
boxes, uses exact modular counts, extracts singleton witnesses, and checks
the ordinary product. Every distinct pair of odd primes with equal bit
length from 3 through 10 is included: **4042/4042 recoveries pass**.

The largest row contains all **2775** pairs of ten-bit primes. Median time
is **50.797 microseconds** for the box search and **3.416 microseconds** for
the matched bounded trial baseline. The box search makes fewer final product
checks, but its complete measured running time is higher. The full evidence
is in [n-only-box-audit.json](../../artifacts/reverse-route-blocks/toy/n-only-box-audit.json).

For `n`-bit factors, the implemented block layout has

\[
2^{\lceil n/2\rceil-1}
\]

possible odd low-prefix classes. For a 4096-bit product with two 2048-bit
factors, this is **`2^1023`**. This is the explicit family's capacity and the
cost of constructing every member. It is not a proved tight lower bound on
the number visited before the lazy program's first answer. No polynomial
visited-class bound is established. The local `b=4096` benchmark is also
distinct from the `b=1024` prefix precision in that balanced-product example.

## Two precisely scoped obstructions

**Rounded quotient propagation.** On an `M`-spaced grid, choose the least
upper partner with `p*q>=N`, then round `floor(N/p)` down to the current
`q` residue class. If `M>0`, `q>0`, and `q^2<=N`, the actual update satisfies

\[
q_{\rm next}=\begin{cases}q,&pq=N,\\q-M,&pq\ne N.\end{cases}
\]

The Lean proof covers the concrete ceiling/floor definitions. A written
prime-family construction gives at least `2^(m-4)` nonterminal rounds for
`M=2^m`, even with the correct prefixes supplied. The construction uses
Bertrand's prime-existence theorem; details and the source are in
[GEOMETRY_NOTES.md](../../artifacts/reverse-route-blocks/geometry/GEOMETRY_NOTES.md).
This excludes a polynomial worst-case bound for that particular walk.

**Full corner-product windows.** If a nonnegative grid box starts at
`P0,Q0>=M`, its product diameter is

\[
M Q_0d_u+M P_0d_v+M^2d_ud_v.
\]

Requiring this diameter to be strictly below `M^2` forces `d_u=d_v=0`.
Thus this corner-based exactness certificate cannot aggregate multiple
full-grid rows or columns in that regime. It does not restrict sharper
certificates using only the occupied affine points.

Occupancy and primality also do not certify the correct branch. For
`N=27641=211*131`, `M=16`, and prefixes `a=b=3`, the graph is
`v=(5-u) mod 16`. The box `11<=u<12`, `8<=v<11` has exactly one compatible
point, producing the ordered eight-bit primes `179,163`. Its corner products
enclose `N`, but `179*163=29177=N+6*256`. The true blocks are `(13,8)`.
The complete bounded counterexample is archived with the geometry audit.

## Formal verification

The new Lean 4.35.0 project contains **43 public theorems**:

| Module | Theorems | Checked scope |
|---|---:|---|
| `AffineCount` | 12 | Residue indicators, exact counts, existence, exclusion, splitting |
| `AffineMoments` | 5 | Coordinate-sum identity and singleton extraction |
| `ProductWindows` | 7 | Exactness certificates and full-grid window collapse |
| `BlockRectangles` | 8 | Connection to actual multiplication blocks and conditional exact product |
| `ScanGeometry` | 11 | Concrete rounded-quotient update and fixed-point characterization |

All sources pass a clean rebuild, all 43 public declarations are axiom
audited, and the ordinary Lake build succeeds with zero warnings. Only
`propext`, `Classical.choice`, and `Quot.sound` occur. There are no unfinished
proofs, added axioms, `native_decide`, or `bv_decide` calls. See the
[integrated receipt](../../artifacts/reverse-route-blocks/lean-verification.json).

The Euclidean implementations, their machine-cost bounds, the asymptotic
prime-family argument, and the empirical timings have separate written or
computational evidence. They are not counted as Lean theorems.

## Reproduce the publication

The [code README](../../code/reverse-route-blocks/README.md) supplies commands
that preserve the archived measurements. The [Lean README](../../lean/projects/reverse-route-blocks/README.md)
documents the pinned build and complete audit. Build the standalone TeX with
two runs of `pdflatex -no-shell-escape -halt-on-error paper.tex` using a
complete TeX Live installation. All 11 pages were visually inspected, and
the final build has no warnings or unresolved references. The
[visual-review receipt](../../artifacts/reverse-route-blocks/paper-verification.json)
and [data check](../../artifacts/reverse-route-blocks/paper-data-verification.json)
record separate verification steps.

## Paths forward

The next scaling theorem must bound how many prefix families or exact-product
regions are visited from `N` alone. Useful targets are an exact count over
many prefixes at once, an occupied-point product certificate stronger than
corner bounds, and a canonical selection rule whose total visited-region
count is polynomial. A current-word routing claim additionally needs an
explicit encoding of its transition and stopping rule. The present local
counter, moment evaluator, and direct selector supply verified mathematical
interfaces and tested arbitrary-precision implementations for that work.

Prepared with AI assistance.

# PN endpoints, bounded estimates, and certified block recovery

By Dom the Developer.

This is a separate pinned Mathlib project in the main RSA Lean area. See the
[claim register](CLAIMS.md), [declaration catalogue](declarations.tsv), and
[integrated verification receipt](receipts/verification.json). The receipt binds
the results to exact sources, compiler, dependency revision, and axiom dependencies.

**Verified:** 26 proof modules, 306 public theorems, and 75 named definitions.
The final fresh Lake build and complete public theorem/definition axiom audit
passed with zero build warnings.

## The actual endpoint determines factors

Let `S_N(x)=N/x` when `1<x<N` and `x` divides `N`, and `S_N(x)=x` otherwise.
The actual map is `P_N(x)=S_N((x+1) mod N)`, and the endpoint is
`E(N)=P_N^[floor(sqrt N)](0)`. Its definition receives only `N` and a state.

For distinct primes `q<p`, Lean proves

\[
E(pq)=\lfloor\sqrt{pq}\rfloor+(p-q).
\]

It also proves, for every `N ≥ 2`,

\[
E(N)=\lfloor\sqrt N\rfloor+
\max\!\left(0,\frac{N}{\operatorname{minFac}(N)}-\operatorname{minFac}(N)\right).
\]

The maximum is natural-number subtraction. For composite `N`, put
`d=E(N)-floor(sqrt N)` and `r=floor(sqrt(d²+4N))`. The proved `recoverPair`
returns `((r+d)/2,(r-d)/2)`: the complementary factor and the least prime factor.
The complementary factor need not be prime. Prime inputs have `E(N)=floor(sqrt N)`.

These are theorems about the actual iterate. They do not give a fast `N`-only
endpoint evaluator: the closed form contains the least prime factor. Direct
iteration uses `floor(sqrt N)` applications of `P_N`. Polynomial cost in the
numeric value of `N` is not polynomial cost in its bit length. A general classical
polynomial-bit-time factoring theorem is not established here.

## Complete dynamics and interval representations

Write `d=p-q` and `L=pq-d`. The outer cycle is
`0,1,…,q-1,p,p+1,…,pq-1`, and the inner cycle is `q,q+1,…,p-1`. Their lengths
are `L` and `d`; the global order is `lcm(L,d)`. Lean proves the closed form for
every state and every nonnegative iterate, and the inverse
`P_N⁻¹(x)=(S_N(x)+N-1) mod N` on states below `N`.

Every power has a cover by at most **six intervals with constant integer
displacement**. Composing two powers uses at most **nine intermediate intervals**
in the specified refinement, and the composition has a canonical six-interval
representation. These proofs include coverage and translation behavior.

The interval coordinates use supplied `p,q`; the theorems do not acquire those
coordinates from `N` without recovering factors. Canonical composition is a
mathematical repartition theorem, not verification of a particular merge program.

| N | floor(sqrt N) | Actual endpoint | Gap | Factors |
| ---: | ---: | ---: | ---: | --- |
| 15 | 3 | 5 | 2 | 3, 5 |
| 77 | 8 | 12 | 4 | 7, 11 |
| 143 | 11 | 13 | 2 | 11, 13 |
| 2021 | 44 | 48 | 4 | 43, 47 |
| 906136522757 | 951912 | 1027348 | 75436 | 914941, 990377 |

For `N=15`, both outer-cycle directions are kernel checked:

- Forward: `0,1,2,5,6,7,8,9,10,11,12,13,14`.
- Backward: `0,14,13,12,11,10,9,8,7,6,5,2,1`.

The endpoints for `N=2,…,40` are checked too. A separate **98-row arithmetic
record** verifies products, factor order, square-root brackets, and gap/endpoint
arithmetic. That record alone does not establish primality or actual iteration
for every row; stronger endpoint certificates are identified separately.

## Bounded estimates from the actual residue predicate

The midpoint and half-gap satisfy `y²-t²=N`, with factors `y+t,y-t`. A positive
smaller-factor bound `a ≤ y-t` gives a proved bracket, for the stated nonsquare inputs:

\[
\left\lceil\sqrt{(s+1)^2-N}\right\rceil\le t\le
\left\lfloor\sqrt{Y_{\max}^2-N}\right\rfloor,
\quad
Y_{\max}=\left\lfloor\frac{N+a^2}{2a}\right\rfloor,
\quad s=\lfloor\sqrt N\rfloor.
\]

The filter checks the half-gap residue modulo 12 selected by `N mod 24`, and
whether `N+t²` is a square modulo `5,7,11,13`. For `gcd(N,6)=1`, every
genuine point in the requested bracket survives.
These exact lists are computed from that predicate in the kernel:

| N | Smaller-factor bound | Half-gap bracket | Survivors | Proved consequence |
| ---: | ---: | --- | --- | --- |
| 37399 | 147 | [16,51] | [51] | `t=51`, `y=200`, factors `251,149`, `193+2t=295` |
| 32743 | 129 | [5,61] | [9,51] | `abs(240-(180+2t)) ≤ 42` |
| 36391 | 143 | [10,53] | [33,45] | `abs(268-(190+2t)) ≤ 12` |

[FactorPromises](PNRecovery/FactorPromises.lean) derives all three bounds from
the larger-factor promise `y+t ≤ 255`. It also identifies `s+2t` with the actual
PN endpoint when the corresponding distinct factors are prime. The upper bound
255 remains an explicit promise. These examples do not provide a uniform
estimator for arbitrary semiprimes, and survivors can be false candidates.

Exact CRT extension, prefix counts, and next/previous representatives are proved.
The periodic-hull obstruction applies to its specified fixed-period hull
estimator, not to every modular method or to factoring in general.

## Certified geometry and constructive search

For `gcd(N,6)=1`, all integer hyperbola points lie in one affine rectangular grid
of determinant 24, selected from `N mod 24` before choosing solutions. Triangle
determinants are divisible by 24. A strict area certificate forces collinearity;
two distinct strip-grid points determine a primitive integer line. Substitution
into the hyperbola gives an explicit quadratic. A certified block contains at
most two genuine hyperbola points.

The modulus-24 affine index is sharp. For `N ≠ 0`, four explicit points also prove the local
no-proper-affine-line obstruction over fields of characteristic other than two
or three. The all-moduli statement still needs prime-power lifting and the
CRT/lattice-index argument.

`buildBlock N u h` computes integer square roots with `Q=32N`, computes a supporting
intercept, and checks the strict determinant-24 area inequality. A successful
output carries the enclosure proofs for every nonnegative hyperbola point in
`[u,u+h]`. The function can return `none`; successful scheduling is a distinct issue.

[StripSearch](PNRecovery/StripSearch.lean) connects the computational pieces:

1. A terminating signed Euclidean recursion computes exact floor sums.
2. Two sums give the exact prefix count of integer strip candidates.
3. Binary rank search selects a nonempty candidate column.
4. A computed ceiling supplies an actual ordinate satisfying the inequalities.
5. With at most one point per column, distinct ranks give distinct candidates
   for primitive-line reduction.

[ConstructionGuarantee](PNRecovery/ConstructionGuarantee.lean) proves that the
constructor **does return a certificate** whenever `N ≥ 64`, `k ≥ 1`,
`N ≤ 24k³`, `h ≥ 1`, `2(u+h) ≤ N-1`, and the computed rule
`40k(32N)h ≤ 63 scaledRoot(N,32N,u)` holds. Neither the area inequality nor
radicand nonnegativity is assumed. The latter is separately proved for every
natural input. This connects the adaptive-width theorem to the actual builder.

The grid-coordinate substitution is verified. These are strip candidates; the
hyperbola equation must still be checked or solved on the line. A complete
adaptive schedule, global coverage, quadratic-root extraction, and machine-level
bit-cost proof have not been assembled into one verified solver.

## Width bounds

The safe `5/4` tangent-width theorem derives its complete area estimate from
original domain, scale, square-witness, and rounding assumptions:

\[
\operatorname{area}\le\frac{1147}{2304}D<\frac D2.
\]

The proof includes the tangent defect, remainder, rounding contributions, lower
enclosure, and nonnegative area. It does not assume the component budgets it
proves. The tangent/chord trapezoid differs from the parallel strip of `buildBlock`.

The full **`63/40` parallel-width theorem**, including the executable natural
square-root construction, is also proved in
[ParallelWidth](PNRecovery/ParallelWidth.lean). Its final budget is:

\[
\frac{(63/40)^3}{8}+\frac1{160}+\frac1{1024}
=\frac{253747}{512000}<\frac12.
\]

Set `Q=32N`, `A=floor(sqrt(Q²(N+u²)))`, and
`B=floor(sqrt(Q²(N+(u+h)²)))`. Under

\[
N\ge64,\quad D\ge1,\quad k\ge1,\quad N\le k^3D,\quad h\ge1,
\quad 2(u+h)\le N-1,
\]

the **computed** width condition `40kQh ≤ 63A` implies the original exact
certificate `0 ≤ 2(J-C) < DQ`. Here `r=B-A`, `b=Qh`,
`C=floor(sqrt(N(b²-r²)))`, and `J=(A+1)h-ru`; nonnegativity of the radicand is
proved in the construction. Thus `Questions.AdaptiveParallelWidthStatement`
is now a theorem, rather than an outstanding obligation.

The proof derives the chord interpolation gap, constructs its contact point,
controls support perturbation, and proves the correlated rounding bound by
algebraic identities. It then connects the square witnesses to the actual
`Nat.sqrt` values. No analytic remainder or component budget is assumed.

## Reproduce verification

Pinned dependencies: Lean **4.35.0** and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

From this directory with the matching toolchain:

```sh
lake exe cache get
python3 verify.py --fresh
```

The verifier removes only this project's outputs with `--fresh`. It generates
the aggregate import, declaration catalogue, and full public axiom audit, runs
the ordinary Lake build, checks all audited declarations, and records source
hashes. The allowed dependencies are `propext`, `Classical.choice`, and `Quot.sound`.
The source scan rejects placeholders, native evaluation, custom axioms, and
unsafe declarations. Finite checks use kernel reduction, including
`decide +kernel` where necessary. Private helpers are compiled and source-scanned;
every public `theorem`/`lemma` and named `def`/`abbrev` is individually included
in `Audit.lean`.

[Questions](PNRecovery/Questions.lean) records research goals as proposition
definitions, never axioms. The endpoint-machine abstraction still needs concrete
computable bit-machine semantics. Neither a polynomial-time exact endpoint
program nor a uniform `N^(1/6) poly(log N)` error-window program is constructed.
The full external Python experiment loop and its timings are outside this proof.

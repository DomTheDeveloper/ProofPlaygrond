# The Exact Cancellation Principle: simultaneous residue ranks, dyadic reciprocal crossings, and modular hyperbola counts

December 1, 2026 · @domthedeveloper

Continuation of [Nonlinear residue rank](nonlinear-root-rank.md), [Exact polynomial floor sums](polyfloor.md), and [Higher-Order Sawtooth Cavities](extensions.md). Complete written proofs of the stated identities and exact algorithms follow. No claim of publication priority, Lean verification, a GNFS speedup, or factorization of RSA-280.

## 1. Simultaneous rectangular residue rank

For \(D=\ell^k\), \(\ell\) prime, \(P\in\mathbb Z[X]\), define
\[
J_P(L,U,A,B;D)=\#\{(x,y)\in\mathbb Z^2:L\le x\le U,\ A\le y\le B,\ P(x)\equiv y\bmod D\}.
\]
Empty intervals have rank zero. All interval endpoints are inclusive, and all floor and ceiling divisions are mathematical ones, including for negative endpoints.

**Theorem 1 (joint lifting).** On branch \(x=r+\ell t,\ 0\le r<\ell\), expand \(P(r+\ell t)=c+\ell^vQ(t)\), where \(v\) is the minimum of \(k\) and the valuations of all nonconstant coefficients (zero coefficients have infinite valuation). Let \(c_0=c\bmod\ell^v\) in the least nonnegative convention and \(P_r=Q+\lfloor c/\ell^v\rfloor\). Then the branch rank is
\[
J_{P_r}\left(\left\lceil\frac{L-r}{\ell}\right\rceil,
\left\lfloor\frac{U-r}{\ell}\right\rfloor,
\left\lceil\frac{A-c_0}{\ell^v}\right\rceil,
\left\lfloor\frac{B-c_0}{\ell^v}\right\rfloor;\ell^{k-v}\right).
\]
The original rank is the sum over the disjoint branches. At \(k=0\), the rank is the product of the two nonnegative interval lengths.

**Proof.** Every nonconstant coefficient after substitution is divisible by \(\ell\), so \(v\ge1\) for \(k>0\). The congruence forces \(y\equiv c_0\bmod\ell^v\). Write \(y=c_0+\ell^v z\); the transformed congruence is \(P_r(t)\equiv z\bmod\ell^{k-v}\) and the rounded endpoints are exactly the transformed integer intervals. Both coordinate substitutions are bijections on their branch classes. Induction on \(k\) proves termination and correctness. Coefficients may be reduced modulo \(D\) before normalization, since that does not change the original congruence. If \(v=k\), normalization and the modulus-one base case count all eligible pairs at once.

**Corollary (joint paired-floor cancellation).** For \(h\ge0\),
\[
\sum_{x=L}^{U}\left(\left\lfloor\frac{P(x)+h}{D}\right\rfloor-\left\lfloor\frac{P(x)}D\right\rfloor\right)=J_P(L,U,-h,-1;D).
\]
Indeed the pointwise difference counts multiples \(P(x)+j\) of \(D\) with \(1\le j\le h\), and the substitution \(y=-j\) is bijective. This eliminates the mandatory loop over \(h\) levels; it does not guarantee a small recursive tree.

The following exact shortcuts apply before branching.

- Every complete target interval of length \(D\) contains exactly one representative of each residue for each \(x\). Extract \(\lfloor(B-A+1)/D\rfloor\) target periods and add their contribution.
- The polynomial map repeats every \(D\) in the source coordinate. Extract full source periods and solve one full-period rank and one residual interval; if the polynomial is affine nonconstant modulo \(\ell\), it permutes every \(\ell^k\). To prove the latter, lift a unique root \(P(x)=y\bmod \ell^j\) using \(P(x+t\ell^j)\equiv P(x)+t\ell^jP'(x)\bmod\ell^{j+1}\); the derivative is a unit. A full source period then contributes exactly the residual target length.
- If \(P(x)\equiv ax+b\bmod D\), the rank is the difference of two Euclidean floor sums, \(\sum_{x=L}^U\lfloor(B-ax-b)/D\rfloor-\sum_{x=L}^U\lfloor(A-1-ax-b)/D\rfloor\). This follows by counting \(y=ax+b+Dj\). The previous paper's signed Euclidean floor-sum algorithm applies.
- **Reflection cancellation.** Suppose \(H\mid D\) is a period of \(P\bmod D\) and \(P(-x)\equiv P(x)\bmod D\). Put \(w(x)=\#\{y\in[A,B]:y\equiv P(x)\bmod D\}\), and \(T=\sum_{x=0}^{H-1}w(x)\). Then
\[
\sum_{x=0}^{\lfloor(H-1)/2\rfloor}w(x)=
\begin{cases}(T+w(0))/2,&H\text{ odd},\\
(T+w(0)-w(H/2))/2,&H\text{ even}.
\end{cases}
\]
Proof: pair \(x\) with \(H-x\); the fixed points are zero and, for even \(H\), \(H/2\). The half interval includes zero but excludes the other fixed point. A sufficient test for \(H=D/\ell\) when \(k\ge2\) is that every coefficient of \(P'\) is divisible by \(\ell\): the binomial expansion gives \(P(x+H)\equiv P(x)+HP'(x)\bmod D\), since \(D\mid H^2\). This proves the shorter period. In particular \(x^2\bmod 2^k\) has period \(2^{k-1}\) for \(k\ge2\), and the quarter-length source interval can be evaluated using one complete-period rank.

## 2. Exact same-shape dyadic cancellation

Let \(N\ge1,\ C=2^s\) for \(s\ge2,\ x=C-u\), and \(0\le u\le C/2\) integral. For \(d\ge0\), define
\[
A_d(u)=\sum_{j=0}^{d} C^{d+1-j}u^j+2u^{d+1},\qquad D=C^{d+2}.
\]
Assume \(N u^{d+1}<C^{d+1}\).

**Theorem 2.** The same polynomial \(A_d\) computes both reciprocal floors exactly:
\[
\lfloor NA_d(u)/D\rfloor=\lfloor N/x\rfloor,\qquad
\lfloor (N-1)A_d(u)/D\rfloor=\lfloor (N-1)/x\rfloor.
\]
Consequently,
\[
\mathbf 1_{x\mid N}
=\lfloor NA_d(u)/D\rfloor-\lfloor(N-1)A_d(u)/D\rfloor
=\mathbf 1_{\{NA_d(u)\bmod D<A_d(u)\}}.
\]

**Proof.** The finite geometric sum gives
\[
x A_d(u)=D+(C-2u)u^{d+1}.
\]
Write \(\delta=(C-2u)u^{d+1}\ge0\). The assumed inequality implies \(N\delta/D<1\), because \((C-2u)/C\le1\). For either \(m=N\) or \(m=N-1\), \(mA_d/D=m/x+m\delta/(xD)\), with added error in \([0,1/x)\). The fractional part of \(m/x\) is an integer multiple of \(1/x\) at most \(1-1/x\); hence the error does not alter its floor. Subtract the two exact quotient floors, which differ by one exactly when \(x\mid N\). Since \(x\ge2\) and \(\delta<D/N\le D\), \(0<A_d<D\). Write \(NA_d=Dq+r,\ 0\le r<D\). Then \((N-1)A_d=Dq+r-A_d\), so the floor difference is one exactly for \(r<A_d\). This proves all assertions including \(u=0\).

For a whole interval \(u\in[l,u_1]\) use \(N u_1^{d+1}<C^{d+1}\), a single integer inequality. Choosing \(d+1\ge\operatorname{bitlength}(N)\) suffices on the half-width domain. Binary search finds the smallest degree meeting this sufficient inequality; it need not be the smallest possible exact approximation. The denominator factorization is known without factoring any input endpoint.

**Variable-width band bounds.** Because \(A_d\) is nondecreasing for nonnegative \(u\), any interval \([a,b]\) satisfying the preceding hypotheses has exact divisor count \(Z\) bounded by
\[
J_{NA_d}(a,b,0,A_d(a)-1;D)\ \le Z\le\
J_{NA_d}(a,b,0,A_d(b)-1;D).
\]
Proof: the target interval in the crossing indicator is \([0,A_d(u)-1]\); pointwise containment proves both inequalities. Equal lower and upper counts certify an exact interval rank. Splitting and adding disjoint intervals remains exact when all subintervals are certified. This is a proposed adapter, not an implemented large-degree efficient counter; the prototype supports only degree at most 32 and exponent at most 4096.

## 3. True boundary-only cancellation under reindexing

Let \(F(P;L,U)=\sum_{x=L}^U\lfloor P(x)/D\rfloor\). Suppose \(Q(x)=P(x+t)+DR(x)\) identically for integer polynomials \(P,Q,R\) and integer \(t\). For \(t\ge0\),
\[
F(Q;L,U)-F(P;L,U)
=\sum_{x=L}^U R(x)+F(P;U+1,U+t)-F(P;L,L+t-1).
\]
For negative \(t\), the boundary difference is \(F(P;L+t,L-1)-F(P;U+t+1,U)\). If \(Q(x)=P(L+U-x)+DR(x)\), the difference is exactly \(\sum R(x)\) with no boundary evaluations.

**Proof.** Integer addition inside a floor extracts \(R(x)\) exactly. The translated source sum is \(F(P;L+t,U+t)\); subtract the original sum using prefix differences, which gives the displayed boundary expressions even if the two source intervals are disjoint. Reflection is a bijection of the original interval, so it cancels its entire interior. Compute \(\sum R(x)\) by Newton interpolation at \(L\) and the identity \(\sum_{i=0}^{n-1}\binom{i}{j}=\binom n{j+1}\). Thus the work is polynomial in degree and operand sizes plus \(O(|t|)\) polynomial evaluations, not in the interval width. The coefficient-wise congruence condition is sufficient, verifiable and does not presume it holds for arbitrary pairs.

**Obstruction for the RSA dyadic pair.** If \(C=2^s\) with \(s\ge2\), then \(A_d(u)\equiv 2u^{d+1}\bmod4\). For odd \(u\), \(NA_d(u)\equiv2\bmod4\) when \(N\) is odd, whereas \((N-1)A_d(u)\equiv0\bmod4\). Therefore no translation or reflection that maps odd inputs to odd inputs gives the required congruence modulo \(D\), even on that subset. Nor can a bijection of the full residue domain match these two multisets: the former takes residue two mod four, the latter never does. This rules out a particular simple exact cancellation for the shared polynomial pair, not every form of cancellation. More general signed decompositions or valuation-normalized correspondences remain open.

## 4. Direct dyadic modular hyperbola rank

A second route avoids large polynomial denominators entirely. For odd \(N>0\) and positive intervals \([L,U]\), \([A,B]\), count
\[
H_k=\#\{(x,y)\in[L,U]\times[A,B]: xy\equiv N\bmod 2^k\}.
\]
All solutions are odd in both coordinates. Fix a source prefix \(x=r+2^s u\), \(r\) odd and \(1\le s\le k\); then \(y=t+2^s v\) with unique \(t=Nr^{-1}\bmod 2^s\). Let \(c=(N-rt)/2^s\). The exact normalized congruence is
\[
rv+tu+2^suv\equiv c\bmod 2^{k-s}.
\]
If \(2s\ge k\), the cross term vanishes, so \(v\equiv r^{-1}(c-tu)\bmod2^{k-s}\); count over the transformed integer intervals by two signed Euclidean floor sums (or interval-length product at modulus one). If \(2s<k\), lift \(r\) to \(r\) or \(r+2^s\), and lift \(t\) uniquely to the corresponding solution modulo \(2^{s+1}\); prune if a transformed interval is empty.

**Proof.** The prefix classes are disjoint and exhaust the odd source residues. Multiplication by the odd prefix is invertible at every modulus; the unique target lift follows. Expand the product and divide by \(2^s\), proving the normalized congruence. Induction on the remaining bits proves the rank algorithm. Full source or target periods of length \(2^k\) can be extracted first, since \(x\mapsto Nx^{-1}\) permutes odd residues, counting one representative per odd coordinate on the opposite axis. The full prefix tree has at most \(2^{\lceil k/2\rceil}-1\) nodes before pruning; this is still exponential.

**Exactness.** Set \(A=\lceil N/U\rceil,\ B=\lfloor N/L\rfloor\). If \(A>B\) there is no divisor in the source interval. Otherwise choose \(2^k>\max(|LA-N|,|UB-N|)\). Every true divisor pair lies in the rectangle. Every pair in the rectangle has product between \(LA\) and \(UB\), so its absolute product defect is strictly below \(2^k\). If it satisfies the congruence, its defect is a multiple of \(2^k\); hence it is zero. Thus the modular rank at this sufficient modulus is exactly the divisor count. Any fully evaluated zero rank is a certified local exclusion; a recursion limit is unresolved.

## 5. Reproduced experimental evidence

AMD EPYC 9V74; C11/GMP compiled with gcc -O3 -Wall -Wextra -Werror; seeded independent Python comparisons. All counts were exact integers. Times are local wall times and include process startup for compiled counters, not GNFS comparisons.

- Joint rectangle: 2,600 random signed rectangles and polynomials, 600 reflection cases, 600 paired-floor comparisons: 3,800/3,800 passed. For \(D=2^{928}\), \(P=x^2\), target interval \([\lfloor D/7\rfloor,\lfloor D/3\rfloor]\), the complete source period used 2,759 nodes in 4.56 ms; the first quarter used 2,760 nodes in 4.30 ms; three periods plus a 250-position tail used 2,761 nodes in 5.39 ms. Independently checked using square valuation strata and the multiplicity of odd square roots modulo powers of two. For arbitrary incomplete source interval \([\lfloor D/13\rfloor,\lfloor D/13\rfloor+\lfloor D/7\rfloor]\), a 10,000-node cap returned LIMIT.
- Same-shape reciprocal: 2,753 small exact checks, including 625 divisor hits. All matched direct integer quotient differences. On actual RSA-280, 8 positions per half including endpoints, midpoint and seeded samples also matched; no divisor was found.
- Boundary-only cancellation: 1,600 random signed-polynomial translated/reflected cases passed. Degree-four example, modulus \(2^{928}\), source interval \([17-2^{510},123+2^{927}]\), shift 3, perturbation \(R(x)=19+x^3\): six boundary positions and a Newton sum, 0.116 ms (Python), independently checked using the sum-of-cubes antiderivative.
- Direct hyperbola: 1,800 signed random rectangles compared against an independent inverse-and-arithmetic-progression count, plus 385 exact-modulus positive rectangles compared against direct divisibility: 2,185/2,185 passed. Total small comparisons across these four families: 10,338. Structured large controls and 16 RSA samples are additional.

### RSA-280 actual challenge

Assume equal 464-bit prime widths. Set \(L=\lfloor\sqrt N\rfloor+1\), \(U=\min(2^{464}-1,\lfloor N/2^{463}\rfloor)\), \(R=\lfloor\sqrt{LU}\rfloor\), and use halves \([L,R]\), \([R+1,U]\). The shared reciprocal construction with \(C=2^{464}\) requires numerator degrees 294 and 226 by its sufficient inequality; denominator exponents 136880 and 105328. The source widths have base-two logarithms 459.793 and 459.879. Construction and direct polynomial sample checks took 0.404 and 0.238 seconds. These checks do not evaluate a whole half.

Both direct modular hyperbola rectangles have sufficient exact modulus \(2^{924}\). Small-modulus completed relaxations:

| modulus | lower half log2 rank | upper half log2 rank | nodes each |
|---|---:|---:|---:|
| 2^16 | 902.502 | 902.502 | 255 |
| 2^24 | 894.502 | 894.502 | 4,095 |
| 2^28 | 890.502 | 890.502 | 16,383 |

At the exact modulus, both halves hit a 100,000-node cap in 0.045 and 0.046 seconds, respectively. Neither yielded a verified factor or exclusion. The tree remains potentially exponential (up to \(2^{461}\) leaves at the exact modulus). The smaller exact modular counts are relaxations, not true-factor counts, and do not imply a practical HiLo result.

## 6. Cost and scope

No persistent index: \(T_{\rm build}=0,\ S_{\rm index}=0\). Setup includes parsing, coefficient and denominator construction, branch arithmetic and interval bounds. Joint rank charges every visited node, all \(\ell\) branches, polynomial expansions/valuation tests, each floor sum and the direct small-interval fallback (at most 256 positions per such node). With \(V\) visited nodes, degree \(d\), modulus exponent \(k\), a conservative arithmetic-operation bound is \(O(V\ell(d^2+dk+k+256d))\) plus input/output, with bit costs for all operands; \(V\) can be exponential. Stack space \(O(k(d+1))\) big integers up to arithmetic workspace, not constant bits. Hyperbola count charges every prefix, interval division, modular inversion and floor sum; with \(V\) nodes it uses \(O(V(k+1))\) conservative arithmetic operations and \(O(k)\) stack big integers, with operand-length costs. The full prefix count is exponential in \(k\) absent new compression. Boundary-only cancellation charges coefficient substitution, validation, Newton sum and all \(|t|\) boundary positions. Dyadic construction charges large coefficient powers and all direct polynomial evaluations; direct validation is not a fast interval-counting algorithm. \(T_{\rm verify}\) includes the independent direct comparisons and verified gcd/divisibility checks. No measured peak RSS or amortized GNFS comparison. Limits: joint prototype degree 32, prime at most 97 and exponent at most 4096; direct hyperbola exponent at most 4096. No high-degree broad dyadic interval was fully counted.

The next mathematical question is whether signed paired ranks with different valuation structures can cancel before the incomplete-period branch explosion, possibly using correspondences that are not one-to-one residue reindexings. RSA-280 remains unsolved by these experiments.

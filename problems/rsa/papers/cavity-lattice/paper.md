# The Geometry of Empty Cavities
## Weighted sawtooth compression and exact sheared-lattice certificates

@domthedeveloper — December 1, 2026

### Abstract

We extend local sawtooth comparison by counting lattice points between a tangent and a secant of \(xy=N\). A modular lift makes the admissible points an affine lattice on each unit branch modulo \(m\), including all lifts modulo \(m^2\) without enumerating them. Euclidean floor sums count the lattice exactly, and a fixed-strip prefix count permits ranked recovery. The method certifies empty intervals or returns verified divisors, but does not settle arbitrary broad comparisons. Weighted sums have classical antecedents; this is a local certificate and implementation, not a claim of priority or a new unconditional factoring exponent.

## 1. Weighted cavities and reflection

Let \(N>1\), \(2\le L\le U<N\), and let \(a,b>0\) be integers. Put \(F(x)=ax+bN/x\). Every divisor \(x\in[L,U]\) maps to an integer \(K\) satisfying \(ax^2-Kx+bN=0\), with square discriminant \(K^2-4abN=(ax-bN/x)^2\). Conversely, test both quadratic roots for integrality, the original interval and divisibility. Testing all integer targets in the exact range hull is complete; a finite cap is not exhaustion. Convexity gives the upper endpoint maximum and the lower minimum at the clamped stationary point \(\sqrt{bN/a}\). The fold \(x\mapsto bN/(ax)\) preserves \(F\) and explains the two roots. Endpoint equalization requires \(a/b=N/(LU)\).

**Proposition (local width).** Suppose \(L,U\asymp P=\sqrt N\) with fixed positive comparison constants and \(\Delta=U-L>0\). For integer \(Q\ge1\), Dirichlet approximation supplies \(1\le b\le Q\), \(|a-bN/(LU)|\le1/Q\). For sufficiently large \(Q\) the numerator is positive, and for the bounded remaining \(Q\) choose a positive bounded numerator and absorb a constant in the estimate. Then the real range width is \(O(\Delta/Q+Q\Delta^2/P)\).

Proof: at \(x_*=\sqrt{LU}\), \(|F'(x_*)|\le 1/Q\). Throughout the interval, \(F''(x)=2bN/x^3=O(Q/P)\). By the mean value theorem the derivative is \(O(1/Q+Q\Delta/P)\); multiplying by interval length proves the bound. With \(Q\) comparable to \(\max(1,\sqrt{P/\Delta})\), the integer target count is \(O(1+\Delta^{3/2}/N^{1/4})\). Continued-fraction convergents or the usual Dirichlet construction supply the weights; this is a local bound, not an inexpensive way to locate the containing interval. It complements, rather than replaces, the partial-stationarity and discrete source envelope in Locating the Sawtooth (November 30, 2026).

## 2. Chord–tangent enclosure

Set \(A=L+U\), \(B=LU\), \(D=A^2\). On \(L\le x\le U\), put \(h(x)=N(A-x)/B\) and \(\ell(x)=4N(A-x)/D\). The first is the secant through both endpoints of \(N/x\); the second is the tangent at \(A/2\). For \(L=U\) they coincide at the sole coordinate. Convexity, or the identities below, gives \(\ell(x)\le N/x\le h(x)\).

**Theorem 1 (exact strip count).** The number of integer pairs in the strip above an inclusive integer interval is
\[
 C=\sum_{x=L}^U [\lfloor h(x)\rfloor+\lfloor-\ell(x)\rfloor+1].
\]
Proof: the permitted integers \(y\) run from \(\lceil\ell(x)\rceil\) through \(\lfloor h(x)\rfloor\). Since \(\ell\le h\), the cardinality is nonnegative and equals the displayed summand. Every divisor pair is present. Thus \(C=0\) proves complete exclusion; \(C>0\) need not imply a divisor.

## 3. Euclidean floor sums

Write \(S(n,d,a,b)=\sum_{i=0}^{n-1}\lfloor(ai+b)/d\rfloor\) for integers \(a,b\), \(d>0,n\ge0\). Normalize signed \(a,b\) by Euclidean division; extract \(q_a n(n-1)/2+q_b n\) and reduce \(0\le a,b<d\). If \(a=0\) or \(J=\lfloor(a(n-1)+b)/d\rfloor=0\), the normalized sum is zero (also handle \(n=0\)). Otherwise count the pairs \(1\le j\le J,\ 0\le i<n,\ dj\le ai+b\), obtaining
\[
 S(n,d,a,b)=nJ-S(J,a,d,d-b+a-1).
\]
The identity follows because the first eligible \(i\) is \(\lceil(dj-b)/a\rceil\) for each \(j\). The modulus decreases from \(d\) to \(a\), followed by Euclidean normalization. Thus the number of steps is logarithmic in the modulus. The C code uses the equivalent nonnegative rectangle reciprocity with \(v=an+b\): \(S(n,d,a,b)=S(\lfloor v/d\rfloor,a,d,v\bmod d)\) when \(v\ge d\). To see this, let \(q=\lfloor v/d\rfloor,t=v\bmod d\); reversing the order of levels yields \(\sum_{j=0}^{q-1}\lfloor(dj+t)/a\rfloor\), where a possible level with zero points contributes zero. All operations are on exact integers. The count in Theorem 1 uses two such sums, not a loop over \(x\).

## 4. Sheared square-modulus lift

Assume \(\gcd(N,m)=1\), \(m\ge2\). Every pair with \(xy\equiv N\pmod{m^2}\) has unit \(x\bmod m\). For each such residue \(r\), take \(x_0=L+((r-L)\bmod m)\), omitting empty branches, and write \(x=x_0+mi\). Let \(s\equiv Nx_0^{-1}\pmod m\), \(0\le s<m\). Define
\[
 c\equiv ((N-x_0s)/m)x_0^{-1}\pmod m,\qquad d\equiv -sx_0^{-1}\pmod m.
\]
**Theorem 2 (exact affine lift).** For this branch the full set of lattice pairs satisfying \(xy\equiv N\pmod{m^2}\) is
\[
 (x,y)=(x_0+mi,\ s+mc+md\,i+m^2j),\quad i,j\in\mathbb Z.
\]
Proof: \(y=s+mk\) is necessary and sufficient for the product congruence modulo \(m\); multiplication modulo \(m^2\) reduces the stronger congruence to \(x_0 k+si\equiv(N-x_0s)/m\bmod m\). Since \(x_0\) is a unit, this is precisely \(k\equiv c+di\bmod m\). Both directions follow. Distinct branches are disjoint, and the parameterization is unique once representatives are chosen.

Let \(Y(i)=s+mc+md\,i\). The number of permitted \(j\) at index \(i\) equals
\[
 \left\lfloor\frac{h(x_0+mi)-Y(i)}{m^2}\right\rfloor+
 \left\lfloor\frac{Y(i)-\ell(x_0+mi)}{m^2}\right\rfloor+1.
\]
Both are linear rational floor sums. Sum them over \(0\le i\le\lfloor(U-x_0)/m\rfloor\) and over all unit branches. For the weaker modulus \(m\) use \(Y=s\), period \(m\); for \(m=1\) use the unrestricted lattice. The implementation checks \(\gcd(N,m)=1\); a nontrivial gcd should be separately checked as a potential factor. This avoids enumerating the \(m\) separate lifts per unit branch.

## 5. Exact divisor count and ranked decoding

**Theorem 3 (exactness condition).** Every point in the strip obeys
\[
 |xy-N|\le E=\frac{N(U-L)^2}{4LU}.
\]
Proof: \(xh(x)-N=N(x-L)(U-x)/(LU)\le E\). Also \(N-x\ell(x)=N(2x-A)^2/A^2\le N(U-L)^2/A^2\le E\). Hence if \(m^2>E\), each point surviving the square-modulus lift has \(xy=N\): the difference is divisible by \(m^2\) and has absolute value strictly less than that modulus. Consequently the lifted count equals the number of divisors in the interval. This is not a free oracle: all unit residues must be processed, and achieving the condition for a broad balanced interval can require \(m\) comparable to its width.

**Theorem 4 (prefix selection).** Fix the original \(L,U,h,\ell\) and modulus; evaluate the count restricted to \(x\le V\). It is a nondecreasing integer prefix count. For a positive total \(C\), the least prefix reaching rank \(k\), \(1\le k\le C\), is found by integer bisection in at most \(\lceil\log_2(U-L+1)\rceil\) calls. This finds the \(x\) coordinate of the \(k\)-th point ordered by \(x\), with ties arbitrarily ordered. Check \(N\bmod x=0\), \(1<x<N\). For any real factor present its coordinate occurs in this list. In particular a unique point in a promised containing window gives the factor without a traversal. Keeping the original strip fixed is essential for prefix monotonicity. The C query explicitly takes a prefix endpoint \(V\).

## 6. Complexity and decision semantics

Let \(B_N=\lceil\log_2(N+1)\rceil\), \(H=O(B_N+\log m)\) for operands (the interval lies in \([2,N-1]\)), and \(\mathsf D(H)\) be a conservative bit cost of exact division/multiplication on \(O(H)\)-bit operands. A unit branch uses modular inversion and two Euclidean sums in \(O(H\,\mathsf D(H))\) bit operations. The simple enumeration loops over all \(m\) residue labels, so a full query costs \(O(mH\,\mathsf D(H))\) and \(O(H)\) working bits up to fixed arithmetic scratch space; no stored index is needed. Rank selection multiplies the query bound by \(O(\log(U-L+1))\). Enumerating \(C\) ranks may cost \(C\) times this bound. With fixed \(m\), a zero-count certificate is polynomial in input bit length. A positive count is only a candidate count. On a promised semiprime, a fully excluded half or verified proper divisor settles the direction; if both halves have unresolved positive counts, abstain. Build and index cost zero; per-query setup includes branch enumeration and inversion; online cost includes floor sums and rank queries; verification is exact division. For \(m\) chosen from the input, charge its full numeric value, not merely its bit length.

## 7. Reproducible measurements

The accompanying C11/GMP code was compiled with gcc -O3 -Wall -Wextra -std=c11 and linked with -lgmp, on Intel Xeon Platinum 8573C (64-bit unsigned long). The program limits \(m\) to 1,000,000; queries with invalid parameters return INVALID. In 1,684 small random checks it matched direct strip enumeration exactly. On 60 fresh GMP nextprime products (20 each of nominal 512, 1024, 2048 bits), blind windows of width \(2^{\lfloor B/6\rfloor}\) were selected from the public equal-width factor domain; containing controls used the known factor to position the window. The plain counts excluded 18, 19, 13 blind windows respectively; modulus 900 (m=30, lift=2) excluded all 20 in each cohort. All 60 containing controls had one surviving lifted point. One supplied containing window per size was decoded by fixed-strip prefix selection with 85, 170, 341 queries and measured elapsed times 0.137, 0.330, 1.048 seconds respectively. These timings include subprocess launches. Batch timings for the 180 queries per size were 0.056, 0.144, 0.443 seconds; prime generation took 0.661 seconds. These are finite seeded samples, not a distribution-free success theorem. The test generator uses probable primes from GMP. Separate exploratory non-primality-tested products are not included in the reported GMP prime cohort.

The broad lower-half splits had zero exclusions in all three 20-case cohorts; median \(\log_2(C+1)\) after the square lift was 488.631, 999.849, 2024.734. Counting exponentially many false points quickly is not the same as finding the productive one. No global factorization, GNFS improvement, or RSA challenge solution is claimed. Classical Coppersmith methods already recover balanced factors from appropriately supplied high bits at the fourth-root scale; the present experiments use much narrower sixth-root windows and make no superiority claim. Earlier weighted-cavity experiment figures from conversation were not independently reproduced here; only the exact identities and new measured data are included.


## 8. A barrier to explicit zero-cell covering

For the midpoint tangent and endpoint secant in Section 2, their pointwise vertical separation is
\[
 h(x)-\ell(x)=\frac{N(A-x)(U-L)^2}{LU A^2}\ge \frac{N(U-L)^2}{U A^2}.
\]
The inequality uses \(A-x\ge L\). If \(L,U\asymp P=\sqrt N\), with uniform positive comparison constants, this lower bound is \(\Omega((U-L)^2/P)\).

**Theorem 5 (zero-cell covering cost).** Fix a balanced interval of integer width \(\Omega(P)\). Suppose it is covered by finitely many balanced subintervals, each certified empty by a zero square-modulus strip count as above, with possibly different positive integer moduli \(m_i\) coprime to \(N\). Then \(\sum_i m_i=\Omega(\sqrt P)=\Omega(N^{1/4})\). In particular the explicit implementation that loops over all \(m_i\) residue labels per cell cannot certify that entire side in fewer than \(\Omega(N^{1/4})\) residue-loop iterations by this method alone.

Proof: write \(\Delta_i=U_i-L_i\). If \(\Delta_i+1\ge m_i\), the cell contains an integer \(x\equiv1\bmod m_i\). For this \(x\), all permitted \(y\) form one arithmetic progression of spacing \(m_i^2\), by Theorem 2 (for \(m_i=1\), use the full integer lattice). A closed real interval of length at least \(m_i^2\) contains a member of that progression. A zero count therefore requires \(N\Delta_i^2/(U_i A_i^2)<m_i^2\), hence \(\Delta_i=O(m_i\sqrt P)\). If \(\Delta_i+1<m_i\), this same conclusion for integer width \(\Delta_i+1\) follows directly. With \(m_i\ge1\), in either case \(\Delta_i+1=O(m_i\sqrt P)\). The sum of integer widths of covering cells is at least the side width, even if the cells overlap. Dividing \(\Omega(P)\) by \(O(\sqrt P)\) proves the claim. The theorem restricts only the specific explicit zero-count certificates, not rank enumeration, improved envelopes, nonexplicit residue methods, or general factoring.

The exact sum of real vertical widths over a cell is
\[
 \sum_{x=L}^U(h(x)-\ell(x))=\frac{N(\Delta+1)\Delta^2}{2LU(L+U)}.
\]
Thus for balanced windows the real strip volume scales cubically in the width, and splitting into \(k\) equally sized cells reduces that volume on the order of \(k^2\). This explains the finite subdivision experiment below; the exact discrete count is separately evaluated, not inferred from volume.

### RSA-280 finite experiment

Using the stored public challenge number and the equal-width 464-bit-factor promise, the geometric midpoint divides the source interval into sides with log2 widths 459.793 and 459.879. For \(m=30\), counting modulo \(900\), the following exact integer counts are reported as rounded logarithms. No cell had zero count.

| Cells per side | Lower log2 total | Higher log2 total | Lower seconds | Higher seconds |
|---:|---:|---:|---:|---:|
| 1 | 901.702 | 901.702 | 0.0042 | 0.0033 |
| 4 | 897.703 | 897.703 | 0.0097 | 0.0104 |
| 16 | 893.703 | 893.703 | 0.0315 | 0.0260 |
| 64 | 889.703 | 889.703 | 0.1075 | 0.1144 |

The total counts sum over disjoint source cells, each with its own midpoint tangent and chord. Timings include launching the C program. The near-exact \(k^2\) reduction is not a factorization or direction decision. No rank traversal of these enormous sets was attempted. See challenge.py and challenge-results.json.

## References and related repository work

- R. Sherman Lehman, Factoring Large Integers, Math. Comp. 28 (1974), 637–646, https://doi.org/10.1090/S0025-5718-1974-0340163-2.
- Don Coppersmith, Finding a Small Root of a Bivariate Integer Equation; Factoring with High Bits Known (1996), https://doi.org/10.1007/3-540-68339-9_16.
- [Locating the Sawtooth](../candidate-location/) (Nov. 30, 2026).
- [Sawtooth comparator catalogue](../../sawtooth-search/).

Reproduction: compile count.c and primes.c with GCC and GMP; run verify.py, large.py, and challenge.py (Python standard library). Each input row to count is N L U V m lift, with V=U for a complete count; prefix counts use fixed L,U. No external key, service, or private data was used.

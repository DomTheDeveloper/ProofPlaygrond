# Residue-filtered geometric cavity certificates

December 1, 2026 · @domthedeveloper

Companion to [nonlinear residue rank](../nonlinear-root-rank.md). This is a complete local-exclusion theorem and tested C/GMP implementation: it combines the weighted image relaxation with geometric baby-step/giant-step products. It is not an unconditional improvement to the factoring exponent and does not locate a useful broad RSA-280 interval.

## 1. Weighted collision and admissible residue classes

Let \(N=pq\) for primes \(p,q\), \(a,b>0\), \(K_*=ap+bq\), and \(\gcd(g,N)=1\). Write \(E=a+bN\). Then
\[
 E-K_*=(p-1)(bq-a),\qquad g^{K_*}\equiv g^E\pmod p.
\]
Fermat's theorem proves the second identity. For any integer \(m\ge1\) coprime to \(N\), define
\[
 R_m=\{(au+bNu^{-1})\bmod m :u\in(\mathbb Z/m\mathbb Z)^\times\}.
\]
The case \(m=1\) is the single class \(0\). Taking \(u=p\bmod m\) proves \(K_*\bmod m\in R_m\).

**Filtered exclusion theorem.** For an inclusive nonnegative integer interval \([L,U]\), let \(P\) be the product modulo \(N\) of \(g^k-g^E\) over all \(k\in[L,U]\) with \(k\bmod m\in R_m\). If \(\gcd(P,N)=1\), the true weighted coordinate is not in \([L,U]\). A proper gcd is a verified factor, whether or not the associated collision corresponds to the true coordinate. A gcd equal to \(N\) is ambiguous and is never used for exclusion.

Proof: If \(K_*\) were in the interval it would be a retained position, and its term would be divisible by \(p\), contradicting the gcd. For multiple arithmetic progressions one can test their products separately. Extra padded positions are safe for exclusion (they can only introduce additional collisions); a found factor is always tested against \(N\). If \(m\) or the base is nonunit, use a proper gcd as a split or return unknown. An empty admissible set in the interval certifies exclusion without multiplication.

For each class \(r\), use \(k_r=L+(r-L\bmod m)\), where the inner remainder is nonnegative, and \(n_r=\max(0,1+\lfloor(U-k_r)/m\rfloor)\). The exact number of retained coordinates is \(\sum_r n_r\). These are candidates, not counts of true divisors.

## 2. Geometric product evaluation without scanning the interval

For a progression beginning \(K\) with step \(m\), choose a power of two \(B\) such that \(B^2\ge n_r\). Write \(h=g^m\), \(A=g^E\), \(t=h^B\), and define
\[
 F_d(X)=\prod_{j=0}^{d-1}(h^jX-A).
\]
The padded product of \(B^2\) terms equals
\[
 \prod_{i=0}^{B-1}F_B(g^K t^i).
\]
It suffices to construct the \(B+1\) values of \(F_B\) on \(1,t,\dots,t^B\). Start at degree one, where \(F_1(X)=X-A\). Use \(F_{2d}(X)=F_d(X)F_d(h^dX)\) to double the degree and extend the geometric grid. Evaluate the final \(F_B\) on the shifted grid beginning \(g^K\).

**Geometric interpolation lemma.** Given \(v_j=f(t^j)\), \(0\le j\le d\), for a polynomial of degree at most \(d\), assume all denominators below are units modulo \(N\). Define
\[
 \delta_j=\prod_{\ell\ne j}(t^j-t^\ell),\quad
 w_j=v_j/(\delta_jt^j),\quad D_s=z t^{s-d}-1.
\]
For \(0\le i<k\),
\[
 f(zt^i)=t^{d(d+1)/2}\left(\prod_{s=i}^{i+d}D_s\right)
 \sum_{j=0}^d w_j D_{d+i-j}^{-1}.
\]
Indeed Lagrange interpolation over the ring holds when all pairwise node differences are units: the Lagrange basis evaluates to the Kronecker delta, and the Vandermonde determinant is a unit, hence the coefficients are uniquely determined. Factor \(zt^i-t^j=t^jD_{d+i-j}\) in each denominator and \(zt^i-t^\ell=t^\ell D_{d+i-\ell}\) in the common numerator. This proves the formula. The inner sum is a convolution, and the outer product can be maintained with one incoming multiplication and one outgoing inverse per output. The differences themselves have the explicit formula
\[
 \delta_j=(-1)^{d-j}t^{jd-j(j+1)/2}
 \left(\prod_{\ell=1}^j(t^\ell-1)\right)
 \left(\prod_{\ell=1}^{d-j}(t^\ell-1)\right),
\]
obtained by separating nodes below and above \(j\). Thus computing all barycentric denominators requires only linear many ring operations. Batch inversion uses one inversion of a product and linear prefix/suffix operations. If a required inverse does not exist, a proper gcd is returned if recovered, or LIMIT; never EMPTY.

The supplied implementation computes convolution by Kronecker packing nonnegative modular representatives: choose chunk width at least \(2b_N+\lceil\log_2(\min(n_a,n_b)+1)\rceil\) bits, where \(b_N\) is the bit length of \(N\). Every coefficient of the ordinary product is strictly below the chunk base, so one integer multiplication gives the exact coefficient convolution. Reduce each extracted coefficient modulo \(N\). This proves exactness of the accelerated evaluation without assumptions about floating-point arithmetic.

For \(B\) a power of two, each doubling uses two interpolations of size \(O(d)\). A conservative bit complexity per progression is
\[
 O(\mathsf M(B(b_N+\log(2B)))\log(2B)+B\,\mathrm{poly}(b_N,\log B)+(\log(2K)+\log(2E)+\log(2m))\,\mathrm{poly}(b_N)),
\]
where \(\mathsf M\) is integer multiplication cost and the polynomial terms charge modular arithmetic, inversion, exponentiation and bounded collision diagnosis. Peak storage is \(O(B(b_N+\log(2B)))\) bits plus multiprecision arithmetic workspace. The implementation handles at most \(4B\) individual collision diagnoses after an all-factor gcd; if not resolved it returns LIMIT. These are local certificates, not a guarantee of finding the weighted coordinate.

## 3. Selecting the modulus for work, not density alone

For each modulus candidate enumerate unit residues, build the actual progression lengths and round each to a square block. Choose the modulus minimizing \(\sum_r B_r(1+\lfloor\log_2 B_r\rfloor)\), tie-breaking by \(\sum B_r\), branch count and modulus. The enumeration cost is charged. A simple model for long equal-sized branches gives cost proportional to \(|R_m|\sqrt{W/m}\), not \(W|R_m|/m\); a dense modulus can make baby-step/giant-step slower despite filtering out most positions. Padding and actual measured setup and runtime matter. The selection in this experiment is over all \(m=1,\ldots,288\); it is not an optimization over arbitrary moduli.

## 4. Measurements

Intel Xeon Platinum 8573C, C11/GMP, GCC -O3 -Wall -Wextra -Werror. See verify_stridegeo.py and measurements.json. The complete run took 22.15 wall seconds and peak reported RSS 128,868 KiB (whole harness/children, not isolated C workspace). There is no persistent precomputed index. Seed 202612012207.

- 600 fresh AP controls with independently generated small prime pairs, random strides and weights: 466 EMPTY with full product independently verified by direct modular multiplication, 134 FOUND with proper gcd independently verified, zero LIMIT.
- 120 fresh roughly 48-bit controls: 63 intervals contained the selected actual weighted coordinate and 57 did not. All 63 recovered a verified factor; all 57 were certified empty; zero LIMIT. The true coordinate was used only by the test generator for the containing cohort and to score coverage, not by the selector. These are local supplied intervals, not a localization experiment. Exact retained-coordinate counts were independently checked by enumerating interval positions.
- Six RSA-280 weighted intervals of width \(2^{28}\) each, beginning immediately after the previous geometric experiment's interval for each respective weight, were certified empty both with and without the modular filter. The full unfiltered baseline is measured on the same new windows to permit a fair comparison. This is not an estimate of full RSA-280 coverage.

| Weights | Selected m | Retained classes | Retained positions | Baseline CPU s | Filtered CPU s | Selection wall s |
|---|---:|---:|---:|---:|---:|---:|
| 1,1 | 288 | 4 | 3,728,270 | 2.247356 | 0.556714 | 0.021998 |
| 3,4 | 70 | 6 | 23,008,754 | 2.136913 | 1.338351 | 0.024916 |
| 5,6 | 4 | 2 | 134,217,728 | 2.148966 | 2.020010 | 0.025684 |
| 7,8 | 6 | 1 | 44,739,242 | 2.070442 | 1.347087 | 0.026459 |
| 13,17 | 256 | 8 | 8,388,608 | 2.090519 | 0.826931 | 0.026994 |
| 19,23 | 84 | 3 | 9,586,981 | 2.110517 | 0.642854 | 0.024452 |

Aggregate: 1,610,612,736 unfiltered weighted positions; 223,669,583 retained (7.20x reduction). CPU 12.804713 s versus 6.731947 s (1.90x); 0.150503 s extra selection wall time. The rows use different weighted coordinates and their counts must not be interpreted as a disjoint union of factor candidates. No factor was recovered. Padded counts and complete interval endpoints are reproducible from the script. The \(a=b=1\) row has 4 residue classes out of 288 and the measured CPU speedup is 4.04x before selection. No GNFS speedup is claimed.

Cost ledger: \(T_{\rm build}=0,S_{\rm index}=0\) for persistent indices; \(T_{\rm setup}\) is modulus selection, enumeration, planning and input preparation; \(T_{\rm online}\) includes all modular exponentiations, interpolation construction, inverses, multiplications, products and capped collision diagnosis; \(T_{\rm verify}\) includes independent direct controls and factor checks. Per-call interpolation grids are rebuilt, so no shared preparation is silently amortized. The stated CPU times include per-progression preparation, and the selection wall times are separately measured; wall and CPU are not interchangeable. The algorithm uses established baby-step/giant-step and fast polynomial evaluation ideas, akin to Pollard-Strassen and subsequent deterministic factoring work. This is an experimentally useful combination with the repository's weighted image relaxation, not a claim of novelty of those standard ingredients.

## 5. Reproduce

    gcc -O3 -Wall -Wextra -Werror -std=c11 stridegeo.c -lgmp -o stridegeo
    python3 verify_stridegeo.py

Input: N base a b K B step. B must be a power of two at most 65536, step at most 1000000, and weights positive. On LP64 systems these bounds keep the loop index products within unsigned-long range. Output: EMPTY/FOUND/LIMIT, modular product (when available), verified factor or zero, CPU seconds. The harness requires Python and SymPy for generating control primes. The target is the public RSA-280 challenge only. Public ledger: https://qarena.ai/b/rsaladder/files ; classical comparison: M. Hittmeir, A babystep-giantstep method for faster deterministic integer factorization, https://arxiv.org/abs/1608.08766 . No priority or Lean verification claim. 

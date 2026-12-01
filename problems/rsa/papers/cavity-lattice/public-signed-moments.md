# The Signed Moment Principle: public Fourier cancellation and compressed gcd-moment evaluation

December 1, 2026 · @domthedeveloper

Continuation of the exact cancellation and signed residue geometry papers in the RSA research collection (PRs #270 and #271). Complete mathematical proofs and reproducible experiments. The arithmetic progression evaluation is classical Strassen/Bostan–Gaudry–Schost machinery, not a claimed new factoring exponent. All tests against the RSA-280 challenge were bounded public mathematical experiments.

## 1. Public Fourier intensity and signed cancellation

For odd positive N, write e_N(t)=exp(2πit/N), g(a)=gcd(a,N), and Γ_N(a)=sum_{x mod N} e_N(ax²). In the squared magnitude expand over x,y, and set u=x−y, v=x+y. Because 2 is a unit modulo N, this is a bijection. The inner sum over v is N if N divides au, zero otherwise, by the geometric-series identity. Exactly g(a) residues u satisfy that divisibility condition. Thus |Γ_N(a)|²=N g(a), including a=0. The same algebra is valid as a product Γ_N(a)Γ_N(−a) in any field containing a primitive Nth root of unity and of characteristic not dividing N.

For an inclusive interval I=[L,U], define G=sum_I(g(a)−1), W=sum_I(g(a)²−1). Hence G=sum_I(|Γ|²−N)/N and W=sum_I(|Γ|⁴−N²)/N². Dedekind reciprocity for not necessarily coprime a,N (reduce both arguments by g(a)) gives s(a,N)+s(N,a)=−1/4+(a²+N²+g(a)²)/(12aN). This identifies W with the aggregate of the localized reciprocity expressions in PR #271. The Fourier identity does not supply a cheap incomplete-frequency sum.

**Theorem (balanced signed spectrum).** For N=pq, distinct odd primes p,q, put φ=(p−1)(q−1), S=p+q, f(a)=(g(a)−1)(N−g(a)). Define the unnormalized DFT with the positive exponent convention, F(r)=sum_{a mod N} f(a)e_N(ra). Then

    F(r)=φ[N(1_{p|r}+1_{q|r})−S].
    F(r)−F(1)=Nφ(1_{p|r}+1_{q|r}).

Proof: the four possible gcd values are 1,p,q,N. The function is zero at 1 and N; at g=p it equals pφ, at g=q it equals qφ. Therefore f(a)=φ[p·1_{p|a}+q·1_{q|a}−S·1_{N|a}]. The DFT of the multiples of p is q·1_{q|r}, by summing the qth roots; interchange p,q for the other term. The singleton residue zero has DFT 1. Substitution proves both equations. Also f=(N+1)(g−1)−(g²−1). For a unit frequency r the separate coefficients are φ and J₂(N)=(p²−1)(q²−1): expand the gcd moments as (p^j−1)1_{p|a}+(q^j−1)1_{q|a}+(p^j−1)(q^j−1)1_{N|a}, then apply the same orthogonality. In particular, the equal-amplitude spectral support is factoring-equivalent; an efficient coefficient evaluator has not been established. Taking a DFT is not free, and the elementary Gauss intensity formula itself already contains the gcd.

## 2. One modular signed moment suffices

**Theorem (local modular decoder).** Let N=pq with distinct odd primes q<p, and let 1≤L≤U≤floor(sqrt(N)). Define Z=Σ_{a=L}^U g(a)(g(a)−1) mod N, and c=floor(U/q)−floor((L−1)/q). Then Z≡cq(q−1) mod N, and gcd(N,Z)=q if c>0 and N if c=0.

Proof: since U<p, g(a) is either 1 or q. The zero terms correspond to g=1, all other terms equal q(q−1). When c>0 we have c≤floor(U/q)<p; also 0<q−1<p. Thus p does not divide c(q−1), and q divides Z. The gcd is exactly q. When c=0 the residue is zero, yielding gcd N, which signals an empty interval and is NOT a proper factor. This proves the result. More generally the same proof works for the signed moment Σ(g^j−g^{j−1}) mod N for every integer j≥2, because its nonzero contribution is c q^{j−1}(q−1). For j=2, Z=W−G modulo N, so the entire computation can be performed with a single residue rather than two full moments. No efficient implicit evaluator of this modular sum is asserted. In a nonempty interval G=c(q−1), W=c(q²−1), and the earlier ratio W/G−1=q also follows.

## 3. A deterministic compressed evaluator using interval products

For the same interval I, let P_I=∏_{a=L}^U a mod N. Because no multiple of p occurs, gcd(N,P_I)=q if c>0, otherwise 1. If a proper divisor is recovered from the product (or from a failed interpolation inverse), take q=min(f,N/f), compute c using two integer divisions, and obtain G,W,Z by the preceding formulas. If the product is evaluated and the gcd is 1, both moments are zero. This remains correct with multiple multiples of q. We assume distinct-prime semiprimes and the stated interval bounds; the prototype does not establish the prime-factor promise for arbitrary composite inputs.

**Exact fast interval product.** Write w=U−L+1 and take a power of two d with d²≤w<4d². Put B_m(X)=∏_{i=1}^m(X+i), and x0=L−1. Then B_{2m}(X)=B_m(X)B_m(X+m). Maintain samples of f_m(j)=B_m(x0+dj) for j=0,...,m. Extend them to j=0,...,2m, and evaluate f_m(j+m/d) on the same extended range, using modular interpolation. Pointwise multiplication yields all samples of f_{2m}; start at B_1(X)=X+1 and double until m=d. Evaluate any additional block samples up to floor(w/d)−1; multiplying all block values and the fewer than d tail entries gives exactly P_I. The argument works in Z/NZ provided the required denominators are units.

For completeness, the sample shift follows from Lagrange interpolation over Z/NZ. If f has degree at most m, define δ_i=(-1)^{m−i}i!(m−i)! and Δ_j=∏_{i=0}^m(a+j−i). Provided all differences and denominators are invertible,

    f(a+j)=Δ_j Σ_{i=0}^m [f(i)/δ_i]·[1/(a+j−i)].

Proof: the Lagrange basis polynomials take values 1 at their own sample node and 0 at the others. Their linear combination has the same samples as f. Uniqueness follows because the Vandermonde determinant ∏_{i<j}(j−i) is a unit when m! is a unit. The displayed rational expression is the Lagrange polynomial evaluated at a+j. Define arrays A_i=f(i)/δ_i and B_h=(a+h−m)^{-1}. Then the sum is the (m+j)th coefficient of the convolution A*B. Consecutive Δ_j values update by multiplication by (a+j+m+1−m)/(a+j−m)=(a+j+1)/(a+j−m). (Equivalently use B_h denominators at indices j and j+m+1.) A batch inverse uses prefix products, one inverse of their product, and a backward pass. If the product is a nonunit, gcd against N, and if needed individual gcds, can expose a proper divisor. Otherwise the prototype returns LIMIT instead of inferring anything from an unsuccessful shift. On a properly sized interval the integer differences are small; the implementation always checks inverses and never relies on a failed one. Any factor from an inverse is verified to divide N.

**Exact packed convolution.** Take b=bitlength(N). With all coefficients represented as least nonnegative residues, every ordinary convolution coefficient is <(m+1)N². Choose slots of at least 2b+bitlength(m+1) bits, rounded up to a byte boundary. Pack each array into a nonnegative integer with those slots, multiply using GMP, extract the slots, and reduce each modulo N. The coefficient bound prohibits carries between slots, so the resulting slice is exact. This evaluates polynomial products without a general polynomial arithmetic library. The classical arithmetic-progression shift and factorial algorithm are due to Bostan, Gaudry and Schost, and build on Strassen's deterministic factoring method.

## 4. Measured results

Hardware: AMD EPYC 9V74, x86-64, GCC C11 `-O3 -Wall -Wextra -Werror`, GMP; Python with SymPy for test-prime generation and independent verification. Times below are measured CPU seconds unless stated otherwise. No persistent index was used.

- 1,500 seeded random small semiprime intervals: exact moments matched direct gcd summation; every completed modular product matched Python's independently computed integer product modulo N. 22 tests recovered a proper divisor from a denominator before the interval product was completed; those report a missing product, not a false product certificate.
- 200 independent small semiprimes, 994 frequency evaluations, checked exact Gauss product identities, primitive-frequency moments and signed-spectrum cancellation in prime fields with roots of exact order N. Test setup uses known factors to construct the independent finite-field controls; it is not an efficient public-N spectral evaluator.
- 3,000 fresh modular signed-decoder tests: 1,136 nonempty, 1,864 empty, 218 with multiple multiples of the smaller prime. All passed. Thirty additional supplied-window checks up to 2,048 nominal bits passed; these are not blind large factorizations.
- 20/20 independent blind full-prefix control semiprimes, four at each of 24,32,40,48,56 nominal bits. Median CPU times 0.000210, 0.000663, 0.002586, 0.012722, 0.055038 seconds respectively. Every factor was verified by exact divisibility. Only N and the public prefix [1,floor(sqrt(N))] were supplied to the algorithm.

Actual RSA-280, same public interval for each pair of runs:

| Width | Compressed CPU s | Direct product CPU s | Speedup |
|---:|---:|---:|---:|
| 65,536 | 0.011947 | 0.018628 | 1.559x |
| 1,048,576 | 0.056822 | 0.298489 | 5.253x |
| 16,777,216 | 0.227046 | 4.879223 | 21.490x |

All three fast and direct products agreed exactly; both moments were zero. The direct baseline uses C/GMP modular multiplication at every position, not GNFS or an optimized sieve. Smaller benchmark intervals are nested in larger ones and must not be added as disjoint coverage.

Separate target experiment: assuming a 464-bit smaller prime, choose eight disjoint intervals of width 2^28 at public quantiles j/9, j=1,...,8, of [2^463,floor(sqrt(N))]. Each completed with gcd 1, certifying no smaller factor in those intervals. Total coverage 2,147,483,648 positions (2^31), 7.266649 CPU seconds, 28 convolutions and 57 inversions per window, no direct tail positions. The public domain has log2 width 462.6355, so the certified fraction is 1.1608206e−130. No factor recovered. These eight intervals are disjoint from each other; disjointness from every historical experiment is not asserted. All 20 blind controls, all 1,500 randomized interval checks, Fourier checks, direct benchmarks and target windows completed in 14.752 seconds total wall time, with peak child RSS 128,904 KiB. The separate decoder suite completed in 1.258 seconds wall time including prime generation. No GNFS comparison.

## 5. Complexity and limitations

Bit model: b=bitlength(N), w=interval width, d≈sqrt(w). The work per doubling stage is a constant number of polynomial convolutions with O(m) coefficients plus O(m) modular operations and O(1) inversions. A packed multiplication uses O(m(b+log m)) bits per operand. Conservative bound O(M_int(O(d(b+log d))) log d + d M_mod(b) + log d I_mod(b)), where M_int is integer multiplication cost, M_mod charges modular multiplication/reduction, and I_mod charges modular inversions/gcd; rare failed inverse recovery can add O(d) gcds. Space O(d(b+log d)) bits plus multiplication workspace. Thus soft-O(sqrt(w) poly(b)) bit cost. At w≈sqrt(N), this is the classical soft-O(N^(1/4)) factoring scale, not an improvement over GNFS or the best deterministic factoring literature. RSA-280's full promised smaller-prime range would require degree around 2^231.3, far beyond feasible memory. No efficient incomplete Fourier sum or signed modular moment evaluator independent of factoring has been found.

Cost ledger: T_build=0, S_index=0 (no persistent or reusable index). Per query T_setup includes the interval parsing, sample table creation, interpolation weights and inversions; T_online includes all packed multiplication, reductions, block and tail products and gcd; T_verify includes exact divisibility and independent direct comparison where performed. Setup and online are measured jointly by CPU clock; first-answer and amortized per independent query therefore use the same total, with no hidden amortization assumption. S_peak measured above is the maximum subprocess RSS over the main suite, not aggregate allocated bytes. Cap: 10^9 interval positions and a user-supplied degree bound (maximum 10^9 accepted by CLI; experiments ≤32,768). Oversized requests or unresolved nonunit denominators produce LIMIT, not an exclusion. The implementation is a research prototype and is not Lean-verified. Publication priority for the particular signed combinations is unverified; the orthogonality, gcd sums and interpolation technique are classical.

## 6. Reproduction

The tested source and measurement files are supplied in the companion research archive `rsa280_public_gcd_moments.zip`. This publication contains the complete written proofs and experimental accounting; the archive contains the C/GMP and Python sources.

    gcc -O3 -std=c11 -Wall -Wextra -Werror aggregate.c -lgmp -o aggregate
    python3 verify.py
    python3 decoder.py

`aggregate fast|direct N L U cap` assumes the distinct-odd-prime semiprime promise, and 1≤L≤U≤floor(sqrt(N)). `cap` is maximum degree (fast) or positions (direct). Output `OK G W factor product convolutions shifts inversions direct_positions packed_bytes cpu_s`, with factor 0 for a completed empty interval, and product −1 if an inverse yielded a factor before a full product was computed. `LIMIT` certifies nothing. The verification scripts write JSON results. `packed_bytes` counts total packed buffer bytes processed, not peak memory.

References: A. Bostan, P. Gaudry, É. Schost, *Linear recurrences with polynomial coefficients and application to integer factorization and Cartier-Manin operator*, SIAM J. Comput. 36(6), 1777–1806 (2007), https://specfun.inria.fr/bostan/publications/BoGaSc07.pdf ; M. Hittmeir, *A babystep-giantstep method for faster deterministic integer factorization*, Math. Comp. 87 (2018), 2915–2935, https://doi.org/10.1090/mcom/3313 . Classical Dedekind reciprocity and finite Fourier orthogonality.

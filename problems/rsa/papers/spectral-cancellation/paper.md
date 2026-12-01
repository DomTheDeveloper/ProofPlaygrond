# Spectral Cancellation and the Geometry of Sparse Nonunits

December 1, 2026 — continuation of the public RSA sawtooth/cavity program.

**Result:** exact public collision and spectral-prefix identities, and a C/GMP implementation of classical consecutive-product interpolation that certifies empty windows in sublinear arithmetic work. No factor of RSA-280 was obtained. No new general factoring exponent, publication-priority claim, or GNFS speedup is asserted. This is a local research package, not a Lean formalization.

## 1. Quadratic collision and Fourier reciprocity

Let N be an odd integer, e_N(z)=exp(2 pi i z/N), and G_N(a)=sum_{x mod N} e_N(a x^2). Since 2 is a unit modulo N, (x,y) -> (u,v)=(x-y,x+y) is bijective. Thus

    |G_N(a)|^2 = sum_{u,v mod N} e_N(a u v)
               = N #{u mod N : N divides a u}
               = N gcd(a,N).

The middle equality is finite-character orthogonality; the last follows by writing a=g a', N=g N' with gcd(a',N')=1. This proof includes a=0, where gcd(0,N)=N. Character orthogonality applied to the collision condition yields

    C(N) = #{(x,y) mod N : x^2=y^2 mod N}
         = (1/N) sum_a |G_N(a)|^2 = sum_a gcd(a,N).

The final expression is the classical Pillai gcd sum. If N=pq with distinct odd primes, the CRT gives C(N)=(2p-1)(2q-1)=4N-2(p+q)+1. A known C therefore recovers S=p+q and the factors by square roots.

For an integer h let R_N(h)=#{(x,y) mod N : x^2-y^2=h mod N}. The bijection above transforms this to uv=h mod N. For fixed u and g=gcd(u,N), the congruence has g solutions if g|h and zero otherwise (divide by g and lift each solution mod N/g). Hence

    R_N(h) = sum_{a mod N, gcd(a,N)|h} gcd(a,N)
           = sum_{a mod N} gcd(a,N)e_N(-ah),

where the second equality follows independently by Fourier orthogonality using |G|^2. In particular R_N(1)=phi(N). Thus a single nonzero Fourier coefficient of the publicly defined spectral energy gives phi(N), and for a semiprime S=N+1-R_N(1). This is an exact oracle identity, not a fast evaluation algorithm. Neither expression needs p or q as input; both outputs are factoring-equivalent.

A real sawtooth energy also has an exact formula. Write ((x))=x-floor(x)-1/2 for nonintegral x and 0 at integers. Multiplication by a modulo N has image {0,g,...,N-g}, and each of these N/g image residues has g preimages. With k=N/g,

    sum_{x mod N} ((a x/N))^2
        = g (k-1)(k-2)/(12k)
        = (N-3g+2g^2/N)/12.

The formula is obtained by expanding sum_{j=1}^{k-1}(j/k-1/2)^2; it remains valid at k=1. This is a second spectral signature of a nonunit. It adds no information beyond gcd(a,N), and a direct sum is not a speedup.

## 2. Exact HiLo from a prefix

For distinct primes q<p and 0<=t<=floor(sqrt N), only multiples of q can be nonunits in 1,...,t. Therefore

    A_N(t) = sum_{a=1}^t (gcd(a,N)-1) = (q-1) floor(t/q).

For 1<=L<=U<=floor(sqrt N), the corresponding interval excess is (q-1)(floor(U/q)-floor((L-1)/q)). In particular A_N(t)=0 iff t<q. For equal 464-bit primes, q>=2^463>sqrt(N)/2, so A_N(floor(sqrt N))=q-1. This is a direct N-only target, but it still requires evaluation of a long prefix.

Uniform individual spectral sampling cannot efficiently find anomalies in this model: among nonzero residues exactly p+q-2 are nonunits, so a uniform random probe has probability (p+q-2)/(N-1); by a union bound k independent uniform probes succeed with probability at most k times this. This is a restricted observation about uniform sampling, not a lower bound on arbitrary factoring algorithms.

## 3. Batched lattice/nonunit detection

Given an interval [L,L+m^2-1], m a power of two, let f_d(X)=product_{j=0}^{d-1}(L+mX+j) in Z/NZ[X]. Then

    f_{2d}(X)=f_d(X) f_d(X+d/m).

Here m is invertible for odd N. Start from f_1(0), f_1(1). To double degree, obtain f_d on the integer grid 0,...,2d and on the shifted grid d/m,...,2d+d/m. The products yield the 2d+1 samples for the next step. Once d=m, f_m(i), i=0,...,m-1, are the products of disjoint m-element consecutive blocks covering the entire interval. If gcd(f_m(i),N)=1, every position in that block is a unit. A proper gcd is a verified divisor; gcd=N is handled by direct per-position gcd in that block. If any gcd of an interpolation denominator is proper, return the factor immediately, even if it is outside the query window. A denominator equal to zero mod N without a proper gcd yields LIMIT, never EMPTY. A nonunit product can also give LIMIT if the interval contains N itself without a proper divisor.

The shift uses Lagrange interpolation over Z/NZ when the required differences are units. For samples f(i), i=0,...,d, put w_i=f(i)(-1)^{d-i}/(i!(d-i)!). At x=t+j,

    f(t+j) = product_{i=0}^d(t+j-i) * sum_{i=0}^d w_i/(t+j-i).

Proof: the usual cardinal Lagrange basis has values delta_{ij} at the distinct unit-separated sample points, and the Vandermonde determinant is a unit, so interpolation holds over this ring. With u_l=t+l-d, the inner sum is convolution coefficient j+d of w and (1/u_l). All inverses are obtained by prefix products, one inversion, and a reverse pass; nonunits trigger explicit gcd checks. The prefactor is a sliding product updated using the inverse of the departing term and the arriving term. Convolution is exact via GMP Kronecker substitution: use slots of at least 2 bitlen(N)+64 bits, sufficient for all coefficient sums under the explicit m<=65536 cap, multiply the packed nonnegative integers, extract carry-free coefficients, and reduce modulo N. No floating point arithmetic in the detector.

For an abstract scalable version use slot width 2 bitlen(N)+ceil(log2(d+1))+1. Each shift of size O(d) takes O(d) ring operations plus one length-O(d) convolution and inversions. Geometrically doubling to m costs softly O(m) ring operations at fixed modulus, or softly O(m*bitlen(N)) bit operations with fast integer arithmetic, charging inverse/GCD costs; storage O(m*(bitlen(N)+log m)) bits plus arithmetic workspace. This is the classical baby-step/giant-step consecutive-product principle, not a new factoring exponent. An arbitrary width W can be decomposed into at most three squares of powers of two at each base-four scale, giving softly O(sqrt W) total arithmetic. In the proper-divisor domain and for N>2m^2, integer shift differences and numerators of fractional shift differences are nonzero with absolute value <N: a failed inverse then exposes a proper factor rather than a zero denominator. Thus in that regime the interval algorithm always either excludes the interval or finds a factor (assuming 1<=L and L+m^2-1<N). A full interval below sqrt N costs softly O(N^(1/4)), not competitive with the best established general factoring algorithms. This is not a general subexponential or polynomial-time method.

## 4. Reusable polynomial setup

For fixed N and m, build samples of f_m(X)=product_{j=0}^{m-1}(1+mX+j) once. For query start L, the desired block products are f_m((L-1)/m+i), i=0,...,m-1. The same Lagrange shift evaluates them with one convolution instead of the entire degree-doubling process. The base samples occupy O(m log N) bits. This implementation does not cache the shift-specific reciprocals or factorial weights; query denominators are validated and a failure returns a proper factor or LIMIT. For aligned shifts where interpolation encounters a zero denominator, a future version could use overlapping known samples directly; the present code correctly reports LIMIT. No factor-location information is hidden in setup.

## 5. Reproducible measurements

Hardware: AMD EPYC 9V74; GCC C11, -O3 -Wall -Wextra -Werror, GMP. Timings are process CPU times unless marked wall. `verify.py` independently checked 105 collision histograms, 105 prefix identities, 105 sawtooth-energy identities, 240 windows (116 empty, 124 verified factors), and direct block values in check mode. `shifted.py` checks 630 shifted collision counts from independent square-residue histograms. `reuse.py` verifies 120 additional shifted queries against direct block values and gcd checks, with zero LIMIT outcomes. Total 1,305 test cases across those categories; these are not formal verification.

RSA-280 nested windows: 1,048,576 candidates (0.053659 s vs direct 0.299431 s); 4,194,304 (0.128019 vs 1.267729 s); 16,777,216 (0.248259 vs 4.901764 s, 19.74x); 67,108,864 (0.509220 s; no direct run). Smaller 262,144-position benchmark also included in results.json. Direct baseline batches modular multiplication, not individual full gcds. Counts of modmul omit packed big-integer convolution and factorial scalar multiplications; wall/CPU time includes them. No extrapolated speedup is labeled measured.

Four disjoint RSA-280 windows of 2^32 candidates, selected at 1/9,3/9,5/9,7/9 of the equal-464-bit domain [2^463,isqrt(N)], all returned EMPTY. Each used 2,097,264 counted modular multiplications, 32 shifts, 4.796–4.985 CPU seconds. Combined 17,179,869,184 consecutive candidate values, representing 9.28656e-130 of that domain. This is 4 disjoint windows plus separate nested windows near sqrt(N); it does not exclude broad halves. No factor. A repeat for memory measurement took 4.822461 s with 284848 KiB peak RSS.

Reuse on the same four windows: 5.056857 CPU s setup, 2.436745–2.504009 CPU s/query (786433 counted modular multiplications, one shift each). Total wall 14.978315 s for all four queries including setup; total CPU setup+queries 14.957012 s. Same exclusions, not additional coverage. CPU sum for four independent runs about 19.59 s; reuse including setup about 1.31x faster, online-only about 1.98x. Parallel wall times are not directly compared with sequential ones.

Cost ledger (C=(T_build,T_setup,T_online,T_verify,S_index,S_peak)): nonreused detector has no external index/build; setup consists of degree-doubling sample generation, online is the block gcd pass, both included in the reported total CPU. Reused detector builds an N-specific base polynomial in the stated 5.056857 s, no separate per-query setup beyond interpolation within measured online time, verification is gcd and divisibility within query time (not separately timed), index is 65537 residues plus metadata (~7.6 MB raw residue payload), and O(m log N) bits + GMP workspace; measured 284848 KiB peak RSS is for the standalone nonreused run only. Reuse peak was not separately measured. First query costs ~7.54 CPU s including setup, average of four ~3.74 CPU s each. All methods require no secret factors or precomputed answers.

## 6. Reproduction

    gcc -O3 -Wall -Wextra -Werror -std=c11 interval.c -lgmp -o interval
    python3 verify.py
    python3 shifted.py
    python3 large.py
    python3 reuse.py

Python tests require SymPy. `interval N L m fast|direct|check` runs one window. `interval N reuse m L1 L2 ...` constructs a reusable base. Output: status, verified divisor or 0, width, CPU seconds, counted modular multiplications, shifts. LIMIT is not an exclusion. See JSON files for exact target and endpoints (target constant in verify.py).

References for context: L. Tóth, A Survey of Gcd-Sum Functions, Journal of Integer Sequences 13 (2010), Article 10.8.1; A. Bostan, P. Gaudry, E. Schost, Linear recurrences with polynomial coefficients and application to integer factorization and Cartier–Manin operator, SIAM J. Comput. 36 (2007); D. Harvey and M. Hittmeir, A log-log speedup for exponent one-fifth deterministic integer factorisation, Math. Comp. 91 (2022), 1367–1379, DOI 10.1090/mcom/3708. The next bottleneck is locating a useful short interval, not certifying its emptiness.
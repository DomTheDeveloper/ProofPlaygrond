# From Cavity Geometry to Batched Collision Certificates

**Exact arithmetic and geometric-grid interpolation for local Sawtooth HiLo**  
@domthedeveloper · December 1, 2026

## Scope

We combine established factorial-product interpolation and exponent collisions with adaptive weighted sawtooth cavities. The complete local certificates below do not constitute a new unconditional factoring exponent, a priority claim, or a factorization of RSA-280.

## 1. Arithmetic-progression products

For an integer N and positive progression L+sj, let G be the product of its terms modulo N. If gcd(G,N)=1, no term is divisible by any prime divisor of N. A proper gcd is a global verified factor, even if recovered from an interpolation denominator. A gcd of N is not an exclusion.

Put W=B^2, with B a power of two, and F_d(t)=product_{0<=j<d}(L+s(Bt+j)). Then F_{2d}(t)=F_d(t)F_d(t+d/B) when B is a unit. For a degree-d polynomial f over Z/NZ with the required denominators units, Lagrange interpolation gives

    f(t+i) = D_i sum_{j=0}^d f(j)(-1)^(d-j)/(j!(d-j)!(t+i-j)),
    D_i=product_{j=0}^d(t+i-j).

The sum is a convolution, and D_i is updated by deleting its first factor and appending the next one. Batch inversion uses one inversion of a product and prefix/backward multiplications. Thus induction on doubling constructs the B+1 evaluations of F_B. The first B give the exact product of W terms. Nonunit denominators can reveal factors; otherwise return LIMIT. Nonnegative Kronecker packing with a chunk width exceeding twice the modulus bit length plus the logarithm of the number of summands ensures no coefficient carries, proving the exactness of the integer convolution.

For repeated queries prepare U_B(t)=product_{j<B}(Bt+j), evaluated at 0,...,B. For a unit sB, substitute t=L/(sB)+i and multiply each evaluation by s^B. This yields all block products for L+sj. Preparation is independent of L,s. Known grid points are copied when a denominator would be zero.

In the successful fast path the conservative cost of preparation is O(M(B) log B) ring operations, with M denoting polynomial multiplication cost, and O(B) ring elements of workspace. Each shifted query uses O(M(B)) ring operations plus modular powering and gcd. For arbitrary intervals, restrict to odd coordinates if N is odd; the base-four decomposition of their number gives at most three blocks of length 4^j per scale. Without a fixed implementation scale cap, the sum of square roots of these lengths is O(sqrt(W)), where W now denotes the original number of coordinates. The same bound holds for one preparation per scale. A budget stop is not exclusion.

For N=pq with distinct odd primes p>q and the promise p lies in [L,U], excluding every coordinate below the cut proves HIGHER, excluding every coordinate above the cut proves LOWER, and exact division at the cut proves equality. The unconditional larger-factor domain under the promise is [isqrt(N)+1,N//3]; equal-width bounds are an additional promise.

## 2. Weighted modular collisions

Let K*=ap+bq. Since p is 1 modulo p-1 and N is q modulo p-1, Fermat's theorem gives, for a unit base g,

    K* = a+bN mod (p-1),
    g^K* = A mod p,  A=g^(a+bN) mod N.

For an integer interval [K,K+W-1], let C=product_{j<W}(g^(K+j)-A) mod N. If it contains K*, then p divides C. Hence gcd(C,N)=1 excludes the complete weighted interval. A proper gcd splits N, while gcd=N requires further work.

For a simultaneous collision at coordinate k, test whether k^2-4abN is a square and both roots of ax^2-kx+bN=0 are integers, proper divisors, and multiply back with the exact quotient. Genuine weighted sums decode, but arbitrary simultaneous collisions need not. The geometric implementation caps individual fallback collision checks at 4B and abstains if unresolved.

## 3. Geometric-grid interpolation

Let t=g^B and v_j=f(t^j) for a polynomial of degree at most d. If interpolation differences are units, define

    delta_j=product_{k!=j}(t^j-t^k)
           =(-1)^(d-j) t^(jd-j(j+1)/2) P_j P_(d-j),
    P_h=product_{l=1}^h(t^l-1).

The identity follows by pulling out t^k for k<j and t^j for k>j. The successive power factors are updated by t^(d-j-1), so all weights require O(d) ring operations. Lagrange interpolation yields

    f(z t^i)=D_i sum_{j=0}^d (v_j t^(-j)/delta_j)/(z t^(i-j)-1),
    D_i=t^(d(d+1)/2) product_{h=i-d}^i(z t^h-1).

The sum is the convolution coefficient at index d+i, and adjacent D_i differ by a quotient of two kernel factors. This proves the geometric shifting procedure using O(M(d+k)) ring operations plus O(d+k) ring operations, batch inversion and logarithmic exponentiations for k output points. Nonunit differences are checked for proper gcds; otherwise abstain.

Now set F_d(X)=product_{j<d}(g^j X-A). The exact identity F_{2d}(X)=F_d(X)F_d(g^d X) constructs F_B on the t-grid by doubling. Shift to z=g^K. Then

    F_B(g^K t^i)=product_{j<B}(g^(K+Bi+j)-A).

The indices Bi+j partition 0,...,B^2-1, so multiplying the first B values produces C. This establishes square-root-scale successful block evaluation, with all modular operations and fallback charged. These standard algebraic techniques are combined here with the earlier weighted cavity bounds; no historical priority claim is made.

## 4. Adaptive weighted hull

For possible factors x in [L,U], F(x)=ax+bN/x is convex. Its minimum lies at sqrt(bN/a) clamped to the interval, and its maximum is at an endpoint. Its rounded integer hull contains every true weighted coordinate. Excluding a containing weighted block excludes that factor interval. Padding to a square block may introduce extra collisions, never false exclusion.

For a balanced interval near P~sqrt(N) of width Delta, Dirichlet approximation to N/(LU) chooses positive weights with b<=Q and |a-bN/(LU)|<=1/Q (bounded small Q may be treated with constant weights). At sqrt(LU), the derivative has magnitude <=1/Q; throughout the interval the second derivative is O(Q/P). Thus the hull width in integers is O(1+Delta/Q+Q Delta^2/P). Choosing Q~sqrt(P/Delta) gives O(1+Delta^(3/2)/N^(1/4)). Applying the geometric product backend gives the conditional local work scale

    soft-O(1+Delta^(3/4)/N^(1/8))

with polynomial bit overhead, when interpolation succeeds or exposes a proper factor. This is not a worst-case factoring bound. In particular the containing interval is unknown; Coppersmith already handles suitably supplied fourth-root windows. For the full balanced interval the scale is N^(1/4), asymptotically worse than GNFS.

## 5. Measured evidence

All measurements use C11/GMP on an Intel Xeon Platinum 8573C, GCC -O3 -Wall -Wextra -Werror. CPU times are local benchmarks, not GNFS work factors. The target is the checked 280-digit, 928-bit RSA-280 challenge. A malformed target in a preliminary benchmark was corrected before the measurements below.

- Direct interval products: 600 controls, 299 EMPTY, 301 FOUND, zero LIMIT. The 2^24-position target benchmark took 0.263137 CPU seconds, versus 5.769037 seconds direct (21.92x). Nine disjoint target windows (eight of 2^28, one of 2^30) excluded 3,221,225,472 integer positions.
- Reuse: 1,200 controls, 599 EMPTY, 451 FOUND, 150 LIMIT. Four target APs at B=8192 took 1.656 s elapsed with shared preparation versus 2.104 s independent. Six additional disjoint odd-coordinate blocks of B=32768 excluded 12,884,901,888 integer positions in 9.502 s elapsed. Across both experiments, all 15 intervals were disjoint: total 16,106,127,360 positions. This is negligible relative to the broad balanced domain.
- Bounded wrapper: 3,000 coverage/accounting checks; 240 HiLo controls, 69 HIGHER, 58 LOWER, 113 UNKNOWN, no false direction; 240 interval calls, 112 EMPTY, 36 FACTORED, 92 UNKNOWN.
- Geometric backend: 800 controls after simultaneous-collision decoding, 362 EMPTY, 428 FOUND, 10 LIMIT. Before decoding: 413 FOUND, 25 LIMIT. The 2^24-position target benchmark with weights (5,6), base 2, took 0.532847 CPU seconds versus 11.579394 direct (21.73x). An earlier pre-decoder run on the correct target measured 23.74x. Six distinct weighted-coordinate systems excluded 1,610,612,736 weighted values; they are not unique raw factor coordinates.
- Paired local controls: eight prime products per nominal size 48,64,80 bits, with independently selected blind and supplied containing windows of approximately N^(1/3) width. All 24 containing windows factored with both methods. The 24 blind calls agreed in status (one verified global factor, 23 EMPTY). Median raw/weighted CPU seconds in containing windows: 0.001083/0.0006045, 0.004585/0.0023875, 0.055453/0.0082875 respectively. The 80-bit blind medians were 0.0589695/0.005761. Setup is included. The containing window is supplied, not derived from N.
- Independent larger classical probes: 163,310,592 weighted-tip discriminants; 32 ECM curves B1=50,000 B2=1,000,000; p-1 bases 2,3 B1=5,000,000 B2=30,000,000; p+1 seeds 3,4,5 B1=100,000 B2=1,000,000; four rho walks of one million iterations. No factor. These are bounded standard-method probes, not new complexity results.

All returned factors were verified by divisibility; no wrong exclusions occurred on the controls. The complete test archive retains source, inputs, timings and logs. The standalone wrapper does not change the default solve portfolio. No Lean verification or RSA-280 factorization is claimed. Nonlinear Taylor floor-sum cancellation remains open.

## 6. Cost ledger

Let b=bitlength(N), W=B^2, R=number of queries at a fixed scale, and M_B(b) the bit cost of polynomial multiplication of O(B) degree. T_build=O(M_B(b) log B+B poly(b,log B)) for reusable preparation; T_setup includes weights, hulls, exponentiation and inversions; T_online=O(R(M_B(b)+B poly(b,log B))) for successful shifted queries, plus explicitly charged fallback; T_verify includes gcd and exact division/product; S_index=O(Bb) bits; S_peak=O(B(b+log B)) plus arithmetic scratch space. An additive gcd=N fallback can require W scalar tests, so it is outside the fast-path bound. The geometric backend limits individual fallback checks to 4B. A scale-unit budget is not a wall-clock or bit-operation bound. No paid compute used.

## References

- A. Bostan, P. Gaudry, É. Schost, Linear Recurrences with Polynomial Coefficients and Application to Integer Factorization and Cartier-Manin Operator, SIAM J. Comput. 36 (2007), 1777–1806. https://specfun.inria.fr/bostan/publications/BoGaSc07.pdf
- Harvey–Hittmeir weighted modular collision methods.
- [The Geometry of Empty Cavities](../cavity-lattice/paper.md), [Higher-Order Sawtooth Cavities](../cavity-lattice/extensions.md), and [Polynomial floor strides](../cavity-lattice/polyfloor.md).

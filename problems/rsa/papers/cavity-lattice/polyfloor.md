# Beyond linear floor sums: exact polynomial strides and the Taylor-denominator barrier

@domthedeveloper · December 1, 2026

This continuation of [Higher-Order Sawtooth Cavities](extensions.md) establishes a complete, exact polynomial floor-sum algorithm under a verifiable stride condition, and a restricted lower bound explaining why it does not yet resolve RSA-280.

## 1. Exact stride characterization

Let \(P\in\mathbb Z[X]\) have degree \(d\), let \(D,H\) be positive integers, and define \(\Delta_H P(x)=P(x+H)-P(x)\).

**Theorem.** Every sequence \(P(r+Hi)\bmod D\), for \(0\le r<H\), is affine in \(i\) modulo \(D\) if and only if \(D\mid \Delta_H^2 P(x)\) for all integers \(x\). For \(d\ge2\), it suffices to check \(x=0,\ldots,d-2\); for \(d\le1\) the condition is automatic.

**Proof.** An affine sequence has zero second difference; conversely zero second difference makes consecutive first differences equal, so induction gives \(P(r+Hi)\equiv P(r)+i(P(r+H)-P(r))\pmod D\) on each branch, for all integer \(i\). Each integer lies in a unique branch. The polynomial \(Q=\Delta_H^2P\) has degree at most \(d-2\). If its first \(d-1\) values are multiples of \(D\), so are all forward differences at zero. The Newton representation \(Q(x)=\sum_{j=0}^{d-2}\binom{x}{j}\Delta_1^jQ(0)\), whose binomial coefficients are integral for every integer \(x\), proves the sufficient condition. Necessity follows by evaluation. For \(D\mid H^2\), the binomial expansion directly yields \(P(r+Hi)\equiv P(r)+HiP'(r)\pmod D\), a sufficient but not necessary condition. For example \(P(x)=x^2,D=2,H=1\) satisfies the exact condition despite \(2\nmid1\). The actual finite difference, rather than the formal derivative, is used for the more general case.

## 2. Exact polynomial floor-sum evaluation

For \(n\ge0\) define \(S=\sum_{x=0}^{n-1}\lfloor P(x)/D\rfloor\). Compute
\[
T=\sum_{j=0}^d \Delta_1^jP(0)\binom{n}{j+1}.
\]
By Newton interpolation and the hockey-stick identity, \(T=\sum_{x<n}P(x)\). For each \(r<\min(n,H)\), put \(k_r=1+\lfloor(n-1-r)/H\rfloor\), \(A_r=P(r)\bmod D\) and \(B_r=(P(r+H)-P(r))\bmod D\), taking least nonnegative residues. With the stride condition satisfied, the sum of least residues in the branch is
\[
R_r=k_r A_r+B_r k_r(k_r-1)/2-D F(k_r,D,B_r,A_r),
\quad F(k,D,b,a)=\sum_{i=0}^{k-1}\left\lfloor (bi+a)/D\right\rfloor.
\]
The formula follows by subtracting \(D\) times the quotient of each affine expression. Therefore
\[
\boxed{S=(T-\sum_r R_r)/D.}
\]
This holds for signed coefficients and arbitrary nonnegative prefix lengths. The division is exact by construction. Euclidean floor-sum reciprocity from the preceding paper evaluates each \(F\) using \(O(\log D)\) division steps (one step for \(D=1\)). The algorithm needs \(O(d^2)\) polynomial coefficient/finite difference operations for validation and setup, plus \(O(\min(n,H)(d+\log(2D)))\) arithmetic operations; the arithmetic includes arbitrary-precision binomial values and modular Horner evaluation. Bit costs must charge operand lengths, which can grow as \(O(B+d\log(2n)+d\log(2H)+d\log(2d)+\log(2D))\), where \(B\) bounds coefficient bit lengths. Space is \(O(d)\) big integers plus arithmetic workspace. No reusable index or precomputation is assumed. Stride selection is not free; the stated cost is for a supplied, validated \(H\).

## 3. Restricted affine-stride barrier

**Theorem.** If \(d\ge2\), \(c_d\ne0\) is the leading coefficient of \(P\), and \(H\) satisfies the exact global stride condition, then \(D\mid d!c_dH^2\).

**Proof.** The leading coefficient of \(\Delta_H^2P\), of degree \(d-2\), is \(d(d-1)c_dH^2\). Applying \(d-2\) successive unit forward differences gives the constant \(d!c_dH^2\). All original polynomial values are multiples of \(D\), so every integer linear combination of these values, including that constant, is a multiple of \(D\).

For the Taylor envelope \(T_d(u)=P_d(u)/L^{d+1}\) around the left endpoint \(L\), \(P_d(u)=N\sum_{j=0}^d(-1)^j L^{d-j}u^j\). When \(\gcd(N,L)=1\), the necessary condition becomes
\[
\frac{L^{d+1}}{\gcd(L^{d+1},d!)}\mid H^2.
\]
Thus even the improved exact stride test cannot generally compress a broad Taylor cavity. For RSA-280's lower half under the equal 464-bit factor-width promise, \(L=\lfloor\sqrt N\rfloor+1\), the midpoint is \(\lfloor\sqrt{LU}\rfloor\), and the interval has \(\log_2\) width 459.793. The necessary lower bounds on \(\log_2 H\), for degrees 2, 4, 6 and 928, are 695.244, 1158.073, 1621.402 and 214986.679 respectively. In each case \(H\) exceeds the prefix length, and this particular branch algorithm scans all source positions. This is a lower bound on globally affine stride decompositions of these specific polynomials, not on all polynomial floor-sum algorithms or integer factoring. A different counter, a signed cancellation exploiting both envelopes together, or a nonaffine recurrence remains open.

## 4. Reproducible measurements

Intel Xeon Platinum 8573C; GCC C11/GMP, -O3 -Wall -Wextra -Werror. See polyfloor.c, polyfloor_direct.c, verify_poly.py and check_stride.py.

- 2,500 signed-polynomial exact small-prefix comparisons and 100 independently checked huge-prefix cases passed.
- 2,000 independent global-stride predicate checks passed; 985 accepted, 853 of those with \(D\nmid H^2\).
- Degree six, polynomial coefficients [19,-21,3,4,-9,16,1] in ascending order, \(D=10^6,H=1000\): for ten million positions direct C/GMP took 1.2532 s and the final finite-difference evaluator took 0.00360 s (348.3x in that run). A preliminary sufficient-condition-only implementation measured 358.7x. Prefix length \(10^{100}\) took 0.00521 s in the final implementation (preliminary version 0.0217 s). Timings include process startup and vary by run. These are fixed-modulus arithmetic comparisons, not speedups over GNFS.
- A separate actual RSA-280 probe used weighted tip scans for 9,975 primitive coefficient pairs \(1\le b\le256,\lceil b/2\rceil\le a\le b\), checking 256 consecutive \(K\) beginning at \(\lceil2\sqrt{abN}\rceil\) per row. All 2,553,600 discriminants were nonsquares. CPU time 0.0856 s. Pollard p-1 stage one and two at \(B_1=10^6,B_2=3\cdot10^6\), bases 2 and 3, each processed 78,498 stage-one primes and 138,318 stage-two primes, taking 1.85 and 1.86 CPU seconds. Neither recovered a factor. These classical bounded probes do not exclude the broad factor interval or establish a new factoring complexity.

Costs: no index for the floor-sum evaluator; setup includes stride validation and exact Newton summation, online work all branches and Euclidean recursions, verification independent direct or full-period comparisons, space \(O(d)\) big integers. The challenge probe separately charges sieve setup and every modular power and discriminant check, with a byte-array sieve of \(B_2+1\) bytes and a fixed batch of 128 GMP integers. The code caps the supplied stride at \(10^6\) and degree at 64; the degree-928 bound is arithmetic only, not an attempted enumeration. No claim of publication priority, Lean verification, or new unconditional factoring exponent is made.

## Build and reproduce

    gcc -O3 -Wall -Wextra -Werror -std=c11 polyfloor.c -lgmp -o polyfloor
    gcc -O3 -Wall -Wextra -Werror -std=c11 polyfloor_direct.c -lgmp -o polyfloor_direct
    gcc -O3 -Wall -Wextra -Werror -std=c11 target_probe.c -lgmp -o target_probe
    python3 verify_poly.py
    python3 check_stride.py
    ./target_probe

Input for the floor-sum binary: n D H degree c0 ... cd. It returns sum and branch count or INVALID. Reference: companion [The Geometry of Empty Cavities](paper.md) and [Higher-Order Sawtooth Cavities](extensions.md). Newton interpolation, Euclidean division and Pollard p-1 are classical.

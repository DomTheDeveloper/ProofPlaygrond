# Exact paired-floor cancellation and the wide-band symmetry theorem

December 1, 2026. Research continuation of DomTheDeveloper/math PRs 264 and 265. All results are restricted theorems, not claims of general fast factoring, priority, or Lean verification. No repository changes were made by this run.

## A. Carry crossing identity (arbitrary integer polynomial)

Let D>0, n>=0 and let P(x) and E(x) be integer-valued on x=0,...,n-1, with 0<=E(x)<D. Write C=sum_x(floor((P(x)+E(x))/D)-floor(P(x)/D)). Then

    C = sum_{j=1}^{Emax} #{x in [0,n): P(x)=-j (mod D), E(x)>=j}.

Proof: write P(x)=Dq+r, 0<=r<D. The floor difference is one iff r+E(x)>=D. Since E(x)<D, this is equivalent to the unique j=D-r in [1,E(x)] (r=0 never contributes). Sum over x and interchange the finite sums. This proof allows signed P. If E is nondecreasing, each j has a suffix threshold t_j=min{x:E(x)>=j}, or the suffix is empty. For constant E one can alternatively count its complementary band: C(P,E)=n-C(P+E,D-E) when 0<E<D. For larger nonnegative E, split E=Dq+r and sum q plus the remaining carries. These transformations need not make the residual band small.

## B. Exact quadratic congruence compression

Suppose P(x)=a x^2+b x+c, D=l^k for a known odd prime l, and gcd(a,l)=1. For each j set delta=b^2-4a(c+j) mod D. The invertible change of variable z=2ax+b converts the congruence to z^2=delta mod D.

If delta=0, z=0 mod l^ceil(k/2) exactly. Otherwise write delta=l^v u with u a unit. Any solution requires v=2t even, and z=l^t w with w^2=u mod l^(k-2t). If u is a nonresidue mod l, there is no solution. If it is a residue, there are exactly two simple roots mod l, and each has a unique lift to mod l^(k-2t) by Hensel's lemma. Hence the entire solution set is two disjoint cosets z=+/- l^t w mod l^(k-t). This includes all singular lifts without enumerating their members. The inverse affine map gives corresponding cosets in x. A coset x=r mod m contains exactly floor((n-1-r)/m)-floor((t_j-1-r)/m) integers in [t_j,n). Sum the counts for each j. Distinct j in [1,D-1] cannot double count a source position. This proves the algorithm. For any nonempty coset, its first position is t_j+((r-t_j) mod m). The minimum of these positions across the nonempty cosets is the first crossing; prefix counts also support exact binary rank selection. The supplied C binary implements counting, not the rank/select interface.

For a factored odd composite D, one can combine prime-power cosets using CRT when gcd(a,D)=1. The number of combined cosets is at most 2^omega(D) per offset. This extension is a written consequence, not implemented here. Primality/factorization of a general D must be charged; it is not a free oracle. In paired.c the machine-word prime is verified by trial division and the Tonelli-Shanks nonresidue is found by deterministic search. A Newton step z'=z-(z^2-u)/(2z) mod l^min(2e,k-2t) doubles the precision of a unit root of precision e. No D-sized table or sqrt(D) stride list is used.

## C. Wide-band reflection theorem (quadratics)

Assume constant 0<=E<D, l=3 mod 4, and write B=b^2-4ac, A=4a, j0=B/A mod D. If 2j0=E+1 mod D, then delta_{E+1-j}=-delta_j mod D. Let V_s=#{j in [1,E]: j=j0 mod l^s}, with V_0=E. The valuation-exact class has size V_s-V_{s+1}. For valuation 2t<k, delta and -delta have opposite unit quadratic-residue status because -1 is a nonresidue; by Section B their root counts sum to 2*l^t. Odd valuation gives zero roots, and zero discriminant gives l^floor(k/2) roots. The reflection preserves each class and is a bijection; its fixed points have delta=0 (since D is odd). Averaging the paired root counts therefore yields the exact full-period count

    S = sum_{0<=2t<k} l^t (V_{2t}-V_{2t+1}) + l^floor(k/2) V_k.

V_s is evaluated by two floor divisions of interval endpoints. If n=qD, periodicity gives C=qS. If b=0 mod D, the carry set is invariant under x -> -x mod D, and the prefix of length (D+1)/2 contains exactly one representative of each nonzero pair plus zero. Consequently for n=qD+(D+1)/2, C=qS+(S+I_0)/2, where I_0 is the carry indicator at zero. This proves wide.c. The complete-period count is O(k) arithmetic operations, independent of E as a loop bound. Other arbitrary prefix remainders are not handled by wide.c. No general incomplete character-sum evaluator is claimed.

## D. Wide-band theorem in arbitrary admissible even degree

Take P(x)=a x^m+c with l=3 mod 4, gcd(m,l-1)=2, l not dividing m, gcd(a,l)=1, m>=2 and constant E<D. In particular m is even. Let j0=-c mod D and require 2j0=E+1 mod D. The roots satisfy x^m=delta_j=-(c+j)/a mod D, and reflection sends delta to -delta. If delta has finite valuation s<k, roots require s=mt. Write x=l^t w; the unit equation w^m=u mod l^(k-mt) has kernel of size 2 because the odd-prime-power unit group is cyclic of order l^(k-mt-1)*(l-1) and gcd(m,order)=2. Its image is precisely the unit squares. Exactly one of u and -u is in that image. Each of its two roots lifts to l^((m-1)t) choices of w mod l^(k-t), so the paired total is 2*l^((m-1)t). For delta=0 the roots are all x divisible by l^ceil(k/m), numbering l^(k-ceil(k/m)). Therefore

    S_m = sum_{0<=mt<k} l^((m-1)t)(V_{mt}-V_{mt+1})
          + l^(k-ceil(k/m)) V_k.

The same period/half-period argument gives C. This is a complete proof for this monomial family. powerwide.c tests the hypotheses and uses the displayed formula. It is NOT an algorithm for arbitrary degree-m polynomials. There are O(k) valuation-class counts and O(k/m+1) integer exponentiations; powers can be updated incrementally to make this O(k) arithmetic operations when charged with appropriate operand bit sizes. The code uses GMP exponentiation, whose operations are charged separately. For D=3^1000, E=3^999-1, c=-2*3^999, a=1 and m=928, V_s=3^(999-s)-1 for s<=999, V_1000=0. Substitution gives S=3^999-3^997, which is an independent closed form for the huge test. Both the quadratic and high-degree methods use fixed prime powers and special reflected bands; they are not general polynomial-floor-sum solvers.

## E. Why the RSA-280 Taylor envelope remains open

For even degree d and x=L+u, use common denominator D=L^(d+2) for adjacent reciprocal Taylor bounds. The upper numerator Q=N sum_{j=0}^d (-1)^j L^(d+1-j)u^j, and lower numerator P=Q-Nu^(d+1). Their width numerator is E(u)=Nu^(d+1), not a small constant. For RSA-280's lower half under the equal-464-bit-width promise, the degree-928 denominator is 431362 bits, Emax is 428076 bits, even though the real width Emax/D is about 2^-3285.4. Since gcd(N,L)=1 and the lower polynomial has leading coefficient -N, the shared coefficient/denominator gcd is one. Thus simply dividing by common content cannot normalize Emax. Also the quadratic and monomial symmetry theorems above do not apply to this variable offset and mixed-degree polynomial.

A restricted obstruction to perfect affine-reflection residue pairing: suppose Q(u)=P(su+t) mod D for all integers u, with gcd(s,D)=1. The difference has degree d+1 and leading coefficient of absolute value N*s^(d+1). Applying d+1 forward differences implies D divides (d+1)!*N*s^(d+1). Here gcd(Ns,D)=1, so D must divide (d+1)!, impossible at tested degrees 2,4,6,928 because D>(d+1)!. This rules out that global reflection/translation/permutation mechanism, not all possible cancellation identities. A general algorithm for joint floor differences of these specific mixed-degree, variable-offset Taylor polynomials remains open.

## F. Weighted RSA-280 sieve and exact coverage

For candidate factors x,y with xy=N and positive integer weights a,b, K=ax+by and K^2-4abN=(ax-by)^2. Every true K must pass square-residue filters modulo 64,3,5,7,11,13,17,19,23,29,31,37,41,43,47. tip_sieve.c builds a cached base wheel modulo 6720=64*3*5*7, checks remaining primes, tests every survivor for being a perfect square in GMP, and verifies both integer roots by exact division. This is a standard necessary modular filter, not a new general factoring algorithm.

For each row it searches K0=ceil(sqrt(4abN)) through Kmax=K0+steps-1, and the corresponding exact integer x interval is determined by (2ax-Kmax)^2 <= Kmax^2-4abN. For a true pair this is equivalent to ax+bN/x<=Kmax. Both roots are checked. Thus a completed row with no split excludes all factor positions in that row's interval. target.py clips to [isqrt(N)+1,2^464-1] and merges intervals, recording exact coverage under the stated promise. A raw count of coordinates in different rows is not a distinct-factor-domain count. Early success stops a run; its raw counter charges the scheduled positions for that final row, not necessarily all visited; both RSA runs completed with no split. 200 independent toy comparisons with unsieved weighted scans passed.

## G. Measured results and costs

AMD EPYC 9V74, GCC 14.2.0, GMP, -O3 -Wall -Wextra -Werror -std=c11. Python scripts use seeded independent arithmetic checks. Reported process times include process startup; weighted sweep timings are CPU seconds. Single-run speedups are machine-specific. No Lean toolchain was used. No general literature-priority claim is made; square roots, Hensel lifting, cyclic groups, CRT and modular wheels are classical.

- paired.c: 5000 direct comparisons, 120 huge prefix full-period checks, 72 independently solved huge-modulus checks. Ten million positions counted exactly (39 crossings), 0.714394s direct vs 0.001121s compressed. 10^1000-term example 0.001450s.
- wide.c: 1500 direct full/half-period checks plus an independently checked huge band. 791-bit E and 1239-digit n in 0.001315s. Same-input benchmark D=3^13, E=3^12-1, n=D: 530712 crossings, 0.000957s wide symmetry, 0.236405s offset enumeration, 0.128960s direct.
- powerwide.c: 1500 randomized independent checks plus independently checked degree-928, 1584-bit E, 1478-digit n in 0.001996s.
- RSA-280 sweep, W=1024 and 32768 K positions per primitive pair: 159483 rows, 5225938944 raw positions, 749532403 base-wheel survivors, 846864 final survivors, 0 square discriminants, 0 factors. 13.264590 CPU seconds. 67238 distinct disjoint clipped factor intervals, union approximately 2^251.991 integer positions vs 2^460.837 in balanced factor domain. The W=512 run is a subset of the expanded run; do not add the two coverage totals.

Cost ledger: for paired/wide/power, T_build=0 (no persistent index); T_setup includes deterministic machine-word primality trial division O(sqrt(l)), computation of D, validation, modular inverses and in paired.c nonresidue search; T_online includes every enumerated j for paired.c and its valuation/root lifts, O(k) valuation-class divisions plus integer arithmetic for wide.c/powerwide.c, not constant-time arbitrary precision; T_verify includes direct/reference calculations and exact comparisons; S_index=0; S_peak is a fixed number of big integers of bit length depending on log n, k log l, coefficients and intermediate products. For the wheel, setup builds cached residue lists and QR masks: at most M distinct c rows and M tests each, with a fixed M=6720; the C allocation uses 2*M bytes per populated row, at most ~90.3 MB under an all-row bound, fewer for c divisible by 4. T_online charges row square roots, modular reductions, base-wheel enumeration, extra filters, every final square test and all coverage outputs; T_verify includes exact factor division and toy comparisons; S_index is the cached wheel (not persisted); S_peak additionally includes scratch GMP values and separate Python interval list/merging memory. Neither reported time nor coverage establishes a factoring exponent or GNFS advantage.

## Reproduction

Run `bash run.sh` in this directory (requires GCC, GMP headers/library, Python 3). The script reproduces all counters and both RSA scans, and generates raw interval TSVs locally. Results JSON and captured sieve summary are included. The large TSVs are omitted from the downloadable source bundle because they are generated deterministically. Source code is the artifact; the original GitHub repository was not modified.
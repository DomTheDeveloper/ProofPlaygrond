# The Reciprocity of the Hidden Gap: direct shifted-collision evaluation through norm-one conics

@domthedeveloper · December 1, 2026

Continuation of Spectral Cancellation and the Geometry of Sparse Nonunits. Complete written proofs for the statements below; these use classical quadratic character sums, CRT and group-order search. No priority claim, new unconditional factoring exponent or GNFS improvement. RSA-280 remains unsplit.

## 1. Public conic count and exact transfer to R_N(1)

Let N=pq be a product of distinct odd primes and chi_l the Legendre character, extended by chi_l(0)=0. Let a be a unit modulo N. For an odd prime l and b nonzero in F_l,
sum_x chi_l(x^2-b)=-1: the number of pairs (x,y) with x^2-y^2=b is both l+sum_x chi_l(x^2-b) and l-1, using the bijection (x,y)->(x-y,x+y) and counting uv=b. Hence sum_y chi_l(1+a*y^2)=-chi_l(a), by factoring a and using b=-a^{-1}. The number of points on x^2-a*y^2=1 over F_l is l-chi_l(a). By CRT the corresponding count K_N(a) is (p-chi_p(a))(q-chi_q(a)).

Choose a with Jacobi(a,N)=-1. Such units form exactly half the units by CRT. Random uniform samples, with a gcd check and rejection of nonunits, find one in expected constant trials for odd semiprimes (or discover a proper divisor). Deterministic small-parameter search is bounded in the implementation, not asserted to terminate in polynomial time for all N.

The local characters have opposite signs. Consequently K_N(a)=N-1+d, where d=+/- (p-q). Since (p+q)^2=d^2+4N,
   
    R_N(1)=N+1-sqrt((K_N(a)-N+1)^2+4N).

Here R_N(1) counts solutions of x^2-y^2=1 mod N; the same linear change gives one pair for each unit, so R_N(1)=phi(N)=(p-1)(q-1). A supplied conic cardinality gives an exact factorization via integer square root and division; evaluating the conic count remains factoring-equivalent.

## 2. Jacobi-zero cancellation and its boundary

Let J_N(a)=sum_{x mod N} Jacobi(x^2-a,N), and Z_N(a)=sum_{x mod N}(1-Jacobi(x^2-a,N)^2). For unit a, CRT and the preceding prime identity show J_N(a)=(-1)*(-1)=1, regardless of p,q. If Jacobi(a,N)=-1, exactly one prime, say p, has two roots of x^2=a, and q has none. Precisely 2q residues have character zero. Thus Z_N(a)=2q and

    R_N(1)=N+1-Z_N(a)/2-2N/Z_N(a).

This is a public-only zero-count oracle; neither factor appears in its input. Both the signed and absolute character counts have the same domain, but the complete signed sum has canceled exactly to 1. More generally for f(x)=Ax^2+Bx+C with A and discriminant B^2-4AC units modulo N, completing the square over each field gives sum_x Jacobi(f(x),N)=Jacobi(A,N). Hence nondegenerate complete quadratic character sums of this form do not expose the zero counts via their signed value. If one of those public parameters is a nonunit, its gcd with N can directly expose a divisor. This is a restricted identity, not a lower bound on all character-sum algorithms.

## 3. Exact direct bounded evaluator (no enumeration of conic points)

The conic points are the norm-one group in (Z/NZ)[T]/(T^2-a), with product (x,y)*(u,v)=(xu+a*yv,xv+yu) mod N and inverse (x,-y). Norm multiplicativity and CRT show this finite group has cardinality K_N(a). For unit 1-a*t^2, the public point

    g=((1+a*t^2)/(1-a*t^2), 2*t/(1-a*t^2))

has norm one by expansion. A nonunit denominator is checked for a proper divisor before rejecting it. Lagrange's theorem gives g^(N-1+d)=1 for the true signed gap d. Thus g^d=g^(-(N-1)).

For a public signed gap interval [L,L+W-1], choose m=ceil(sqrt(W)). Store every baby point g^j, 0<=j<m, including duplicate exponents. Starting at h=g^(-(N-1+L)), repeatedly multiply h by g^(-m). At giant index i, an equality h*g^(-mi)=g^j implies d=L+mi+j. Check bounds, then test s^2=d^2+4N for a square, parity, and 1<(s+d)/2<N with exact divisibility. A proper divisor gives R_N(1) directly via (p-1)(q-1). The true signed gap, if in the interval, necessarily matches some baby and giant points; therefore complete enumeration of matching exponents with no verified split excludes the true signed gap. If setup or hit budget fails, return LIMIT, never EMPTY. The C implementation uses full-residue mergesort and binary search rather than probabilistic hashes; repeated values are retained. A proper gcd discovered in setup is a legitimate split even outside the gap interval.

Complexity: O(sqrt(W)+log(N+|L|)) group operations, O(sqrt(W) log W) deterministic point comparisons, plus O(H) exact candidate verifications for H matches (cap H at one million in the code). Bit costs include modular multiplication and arithmetic on b=bitlen(N) bits, and the bit lengths of signed endpoints. O(sqrt(W)*b) bits plus scratch space and exponent-index storage. No persistent build/index. Setup includes Jacobi/gcd searches, inverses, and all baby powers/sorting; online includes all giant powers, comparisons and matches; verification includes every exact square/division check. Timings include all stages. A full balanced semiprime gap interval W=O(sqrt(N)) would cost softly O(N^(1/4)) before the match bound. This is classical BSGS order search, not a new general exponent; the code is bounded at W<=2^36 and does not claim to solve the full domain.

## 4. Exact prime-power survivor counts for the factor sum

Let l be an odd prime not dividing N, k>=1, and M=l^k. Define the admissible sum residues as x+N/x mod M for unit x. A residue S is admissible exactly when S^2-4N has a square root mod M, since 2 is a unit and the roots of X^2-SX+N are then units.

If chi_l(N)=-1 there are (l-1)/2 admissible residues modulo l, each nonsingular and with l^(k-1) lifts, giving (l-1)l^(k-1)/2. If chi_l(N)=1, there are (l-3)/2 nonsingular admissible residues modulo l and two singular residues +/-2r, r^2=N mod M (Hensel). In each singular class, the other linear factor of S^2-4N is a unit; hence the map from S to the discriminant is a bijection from that class onto the multiples of l, by simple-root lifting for each prescribed discriminant. A square in this class is either zero or has valuation 2j<k with a square unit part. Their count is 1+(l-1)/2 * sum_{j=1}^{floor((k-1)/2)} l^(k-2j-1). The total exact count is

    2+(l-3)*l^(k-1)/2+(l-1)*sum_{j=1}^{floor((k-1)/2)} l^(k-2j-1).

For k=1 this is (l+chi_l(N))/2 in both cases. The limiting densities are (l-1)/(2l) in the nonresidue case and (l-3)/(2l)+1/(l(l+1)) in the residue case. Prime-power lifting can strengthen a small-prime sieve, but does not isolate the true factor sum from N alone. Translate S to R_N(1)=N+1-S to obtain the same admissible residue counts for the desired coefficient.

## 5. Generalized Dedekind reciprocity

The usual sawtooth is zero at integers. Write g=gcd(a,b), A=a/g, B=b/g for positive a,b. Grouping j mod b by j=r+tB and using the sawtooth multiplication identity sum_{t=0}^{g-1} (( (x+t)/g ))=((x)), we obtain s(a,b)=s(A,B). The multiplication identity follows by summing the fractional parts for x in [0,1), including the zero discontinuity, and periodicity. Apply classical coprime Dedekind reciprocity to A,B:

    12*a*b*(s(a,b)+s(b,a)) = a^2+b^2+g^2-3*a*b.

In particular a=public frequency and b=N gives a public exact gcd-square energy. For 1<=T<=floor(sqrt(N)), the sum of its excess over 1 is (q^2-1)*floor(T/q), where q is the smaller factor. This provides another exact prefix HiLo, but not a fast aggregate evaluator; evaluating individual Dedekind sums by Euclid does not eliminate the nonunit-location problem.

## 6. Local measurements

The exact checks (conic.py): 2,375 conic counts, 2,375 complete Jacobi sums/zero counts, 1,127 negative-Jacobi gap decodes, 1,127 zero-count decodes, 942 prime-power survivor counts, and 4,225 generalized Dedekind reciprocity checks: 12,171 independent categories of checks, no mismatches. The script took 2.14 wall seconds. Counts may reuse underlying instances; no formal verification is inferred.

C/GMP direct torus evaluator (torus.c; verify_torus.py): 60 randomized containing controls nominally 16--56 bits, 60 blind intervals, five supplied narrow-gap controls at 128,256,512,1024,2048 bits: 65 verified splits, 60 complete exclusions, zero LIMITs. The large controls intentionally supply the containing gap interval, not a method for locating an arbitrary large key.

RSA-280: a=2 (Jacobi -1), seed 11; W=2^36. One interval starts at -2^35; for j=1,2,3,4 use L_j=floor(j*2^463/5) and both [L_j,L_j+W-1] and its negative reflection. These nine disjoint signed intervals completed with zero matching exponents, zero factors. Total 618,475,290,624 signed exponents, ~525,656--525,699 group operations per interval, 1.196903--1.496572 CPU s per interval; repeat near-zero window peak RSS 78,720 KiB. Signed coverage is conditional on the equal-464-bit prime-width promise, and tiny relative to the full range. Both signs were checked for separated intervals. Do not confuse raw signed exponent positions with distinct factor candidates. No improvement over GNFS.

Reproduce with GCC/GMP and Python/SymPy:
    gcc -O3 -Wall -Wextra -Werror -std=c11 torus.c -lgmp -o torus
    python3 conic.py
    python3 verify_torus.py

The earlier spectral and paired-floor papers contain separate cost ledgers and benchmark receipts. The Lean companion addresses the finite-ring bijection and algebraic decoders; the conic counting, Fourier orthogonality, general reflected bands and C implementation are written proofs/tested code, not automatically implied by those Lean lemmas. The eight named core theorems passed the Lean 4.35.0 kernel audit; see the [verification receipt](lean/README.md) for exact axiom reports and scope.

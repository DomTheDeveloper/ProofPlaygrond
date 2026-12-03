# Certified divisor regions: correction to the finite Coppersmith cutoff

December 3, 2026 · Dom the Developer

The earlier finite region oracle treated recovery failure below the nominal
N^(1/4) width as an empty interval. That inference was unsound: an asymptotic
small-root theorem does not guarantee that a particular finite lattice,
parameter choice, or root-extraction implementation succeeds.

## Exact counterexample

At parent commit a9310c8d6d311f8f84271fc707476f9b36ab3069, call the region oracle
with m=1, N=781254085156725114137057, L=981145134907, U=981146075058.
The width 940152 equals floor(N^(1/4)). Yet
N=796266916699 * 981145981043, and the larger factor lies inside [L,U].
The finite recovery path returned None and the old wrapper therefore reported
empty. The exact reduced polynomials have coefficient lists (ascending):

* [981145604982, 1, 0]
* [-339931238921, 69972606, -926]
* [137918908235, -822797702, -491]

The linear root lies outside the radius 470076. The quadratic discriminants
3637060281467852 and 677266931152254344 are nonsquares. Thus trying every root of
these particular polynomials cannot recover the factor. This is a failure of
the finite implementation, not a counterexample to Coppersmith's theorem.

## Exact replacement

`certified_regions.py` supports a single region or a finite union of equal-radius
integer regions. Let the centers be c_1,...,c_d, radius X>=1, and
B=min(c_i)-X>=2. All windows must be contained in [2,N-1]. Define
f(z)=product_i(z+c_i). If D is a divisor of N in a window centered at c_i,
then z=D-c_i is an integer with |z|<=X, and D divides f(z).

For integers m,t>=1 construct the coefficient lattice of

    N^(m-i) f(z)^i z^j,   0<=i<m, 0<=j<d
    f(z)^m z^j,           0<=j<t.

Its dimension is dm+t; coefficient column k is multiplied by X^k.
Every lattice polynomial P vanishes at the offset modulo D^m. Consequently
any nonzero integer lattice combination with

    sum_k |P_k| X^k < B^m

satisfies |P(z)|<B^m<=D^m, hence P(z)=0 over the integers. This is a
sufficient certificate, independent of whether LLL finishes or is optimal.
The implementation verifies the lattice combination by exact triangular
back-substitution and checks scaling divisibility and the strict norm bound.

For the root step take the squarefree part of P and use an exact Sturm chain.
Variations at half-integer boundaries count real roots in each bin (left
endpoint excluded, right included, by the usual zero-skipping convention
for a squarefree Sturm chain). An integer root belongs to exactly one bin.
Subdivide any bin with a nonzero count until its integer range is a singleton;
check that integer by exact evaluation. Roots outside the integer set are
harmless. This terminates with all integer roots in [-X,X], or abstains on
the node budget. For each root and center, check properness and exact division.
If none divides N, no divisor occurs in the union by the norm implication.

The public statuses are FOUND (verified divisor in the requested region),
EMPTY (direct exhaustive scan or a complete exact certificate), UNKNOWN
(no conclusion). A symmetric enclosure may include one extra endpoint;
an outside hit yields UNKNOWN. No absence claim is based on heuristic failure.

## Measurements and scope

Fresh seeded checks compared exact integer-root isolation against direct
evaluation on 1,200 random polynomials plus six explicit boundary cases.
Two hundred random small windows had 104 certified empty, 95 unknown, and
one verified divisor, all compared against direct division. The above
counterexample abstains rather than falsely excluding its known divisor.

A bounded RSA-280 control, under the equal-464-bit-factor assumption used
only to choose the public center, certified a window of radius 2^192 using
m=3,t=4. The center was chosen as L+floor(73*(U-L)/101), where
L=floor(sqrt(N))+1 and U=min(2^464-1,floor(N/2^463)).
This is an application of classical small-root techniques, not a new
factoring exponent, a global candidate selector, or a GNFS speedup.
Batching windows with a higher-degree polynomial was slower than independent
linear certificates in the tested cases. No RSA-280 factor was found.

The residue-class helper remains conditional: the substitution D=r+Mz can
expand a physical window by M for a supplied correct residue (when M is a
unit modulo N). It does not recover secret residue bits from N, and a failure
is not a certified exclusion. The prior finite experiments are historical
recovery observations, not a sharp cutoff theorem.

References: Coppersmith, J. Cryptology (1997); Howgrave-Graham (1997);
Sturm's theorem. Reproduce the correction with
`python3 test_certified_regions.py` in this directory.

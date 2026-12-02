# Compressed block geometry and the exact cost of quotient propagation

By **Dom the Developer** · December 2, 2026

## 1. What the affine block descriptor compresses

For a fixed odd low-prefix pair a,b modulo M=2^m, with ab=N modulo M,
write P=a+Mu and Q=b+Mv. At doubled modular precision,

    v = a^(-1)((N-ab)/M - bu) mod M.

Thus the M compatible pairs have a descriptor with O(m) bits. A Euclidean
floor-sum algorithm can count graph points in an axis-aligned high-block
rectangle without enumerating the M choices. Binary subdivision with those
exact counts can extract a modular-compatible point in polynomial bit cost.

The descriptor and count are conditional on a particular low prefix a. The
other prefix b is then determined by N modulo M. In the N-only problem, there
are M/2 possible odd a values before further information is used. Efficient
navigation inside one specified row does not by itself choose the row.

Further, finding a point in the affine graph does not make its ordinary
product equal N. This remains true if both coordinates are prime.

## 2. A small counterexample to greedy nonempty-box selection

Take N=27641=211*131, M=16, and a=b=3. The carry is1727 and the high-block
equation is v=(5-u) mod16. Both actual factors have eight bits, and their
actual high blocks are (13,8).

The rectangle u in[11,12), v in[8,11) contains exactly one compatible point:

| u | v | P | Q | PQ |
|---:|---:|---:|---:|---:|
|11|10|179|163|29177|

Both179 and163 are prime; they obey P>Q and the expected eight-bit ranges.
The rectangle's corner-product interval is[23449,29177], which contains N.
Nevertheless, its one compatible product is N+6*M^2, so this branch contains
no exact factorization of N.

Therefore modular occupancy, primality, and corner-product overlap do not
justify greedily retaining just that branch. A correct algorithm must
establish a stronger invariant or retain alternatives.

## 3. A resolution limit of narrow product-window rectangles

Suppose a nonempty grid rectangle has endpoint ranges

    P0 <= P <= P0+M*du,
    Q0 <= Q <= Q0+M*dv,

where du,dv are nonnegative integers and P0,Q0>=M. Its product diameter is

    M*Q0*du + M*P0*dv + M^2*du*dv.

This is at least M^2*(du+dv+du*dv). Hence if its product diameter is strictly
less than M^2, then du=dv=0.

Consequently, at large balanced-factor scales a certificate based only on
the rectangle's corner-product interval being narrower than the modular
precision M^2 cannot certify a multi-point grid rectangle. It collapses to
one grid coordinate in each direction. This is a limitation of that
certificate, not of all geometric or arithmetic representations.

More generally, if P0>=rho*M and Q0>=sigma*M, the normalized diameter is
at least sigma*du+rho*dv+du*dv. A larger factor scale demands finer rectangles
for the same modular product window. Better certificates would need to use
the actual compatible-point geometry rather than only all rectangle corners.

## 4. An exact all-width pattern in quotient-envelope tightening

It is natural to propagate the constraints P*Q=N through interval bounds:
raise the lower P bound to the allowed-grid ceiling of N/Q, then lower the
upper Q bound to the allowed-grid floor of N/P. A fully stabilized nonempty
boundary looks decisive because it is already a factor certificate.

The iteration cost cannot be omitted. In fact, on equal-step residue grids
below the square root, a nonterminal round removes exactly one candidate.

Let M>0 and q>0 with q^2<=N. Let p be the least number on its prescribed
residue grid, of step M, satisfying p*q>=N. Its exact rounding certificate is

    N <= pq < N+Mq.

It follows that p>=q. If pq!=N, then

    0 < pq-N < Mq <= Mp.

Rearrange:

    p(q-M) < N < pq.

Since p>0, integer division gives

    q-M <= floor(N/p) < q.

The greatest integer on q's own M-step residue grid below floor(N/p) is
therefore exactly q-M. If pq=N, it is q.

**Equal-grid boundary-walk law:**

    q_next = q       if the current rounded product is exact;
    q_next = q-M     otherwise.

The formulas are valid even if the next signed grid value is nonpositive;
a positive-domain implementation must then stop because its candidate range
is exhausted. No hidden wrapping to an unsigned word is permitted.

For M=1, this is ordinary descending candidate-by-candidate trial division.
For arbitrary M, it is the same scan restricted to one arithmetic progression.
The theorem is proved for the actual executable ceiling/floor definitions in
ScanGeometry.lean, with no unproved algorithmic correspondence.

In particular, a nonempty fixed point of the update is equivalent to an
exact product. Running until that fixed point can already be doing the
factor search. This explains why an interval-propagation routine may appear
to isolate a factor while its iteration count is exponential in bit length.

## 5. A rigorous slow family for that particular walk

Let M=2^m, m>=4. Bertrand's postulate supplies primes

    M^2/16 < q < M^2/8,
    M^2/2  < p < M^2.

Then p>4q, so sqrt(pq)>2q. Give the boundary walk the correct residues of
p and q modulo M. Start q0 at the largest permitted q-grid value not above
floor(sqrt(N)). Since N is a product of two distinct primes, no candidate
strictly between q and sqrt(N) divides N. Every such round is nonterminal.

The exact number of nonterminal rounds is

    floor((floor(sqrt(N))-q)/M).

Because floor(sqrt(N))>=2q and q>M^2/16, this is at least M/16=2^(m-4).
Meanwhile 2^(4m-5)<N<2^(4m-3), so the input bit length is Theta(m).
This gives an exponential family for this specified update even when the
correct low prefixes are supplied.

The argument uses a standard prime-existence theorem and is a written
complexity result. ScanGeometry.lean proves the update identity; it does not
formalize Bertrand's postulate or this entire asymptotic family. The fixed
small family controls check the exact step count at m=4 through10. This is
not a lower bound for all prefix-completion methods or all factoring methods.

## 6. Positive use and the next proof obligation

Exact affine rectangle counts are useful for certifying that a region has
no modular-compatible point, extracting a witness without storing all M
pairs, and navigating a supplied region hierarchy. If a complete hierarchy
has B visited regions and each count costs C(m), then the query work is
O(B*C(m)), with construction, final exact multiplication checks, descriptor
storage, and workspace counted separately.

The missing theorem must bound B or provide a stronger predicate that
selects the exact-product branch. Neither a compact affine descriptor nor
the exact floor-sum counter establishes such a bound. Repeated quotient
tightening cannot supply it for free: its exact walk law above exposes the
candidate-by-candidate cost.

There is also an established partial-information benchmark. Coppersmith's
1997 paper, Theorems4 and5, gives polynomial-time factor completion when
sufficiently many high or low factor bits are supplied. This is relevant
because a fixed halfway factor prefix is already substantial side
information. It reinforces the need to distinguish completing a supplied
prefix from choosing the correct prefix using N alone. No implementation of
that method or cryptographic target recovery is part of these controls.

## Evidence

- ScanGeometry.lean: complete Std-only proof of the actual equal-grid update.
- scan-geometry-results.json: exhaustive fixed small arithmetic controls,
  synthetic prime-family step counts, and the prime-valued greedy counterexample.
- verify_scan_geometry.py: reproduces those fixed bounded controls.
- scan-lean-verification.json and ScanAudit.log: exact-source formal audit.

Primary references for existing background:

1. J. Barkley Rosser and Lowell Schoenfeld, *Approximate formulas for some
   functions of prime numbers* (1962), Corollary3, equation3.9 (Bertrand).
   https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf
2. Don Coppersmith, *Small Solutions to Polynomial Equations, and Low
   Exponent RSA Vulnerabilities*, Journal of Cryptology10 (1997),233–260,
   Theorems4 and5.
   https://link.springer.com/content/pdf/10.1007/s001459900030.pdf

The floor-sum query primitive is a separate component of the iteration. The
new contribution here is the exact connection between quotient propagation
and its scan cost, together with the scope of the geometric certificates.

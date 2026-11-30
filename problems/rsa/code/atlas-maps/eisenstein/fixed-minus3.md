# Fixed −3 residuosity for a semiprime

The input promise is N=pq for distinct primes p,q>3. The primary program receives only N. It uses Python 3 integer arithmetic. Run `python minus3.py 91 --all`, `python minus3.py 55`, or `python minus3.py 8051`. The default stops after the first representation. The --all option completes the search and recovers the prime divisors in the two-representation case. The promise is supplied by the caller.

## Decision criterion

If N is 2 modulo 3, the prime residues are opposite and their sum is 0 modulo 3. If N is 1 modulo 3, both prime residues agree. The both-1 case has four roots of X²+X+1 modulo N and the both-2 case has none, by cyclicity of the prime-field unit groups and CRT. Completing the square converts the roots to square roots of −3. The Jacobi symbol alone equals +1 in both cases.

Write Q(a,b)=a²+ab+b². The classical representation formula is r_Q(n)=6 sum_{d|n} chi_3(d), where chi_3 takes values 0,1,-1 at residues 0,1,2. For the promised N with N=1 mod 3 this gives 24 ordered, signed representations in the both-1 case and zero in the both-2 case. The six unit rotations and reflection of the Eisenstein lattice give twelve equivalent descriptions per interior point in the chamber a>b>0. Its boundary would require N to be a square or three times a square. Hence the chamber contains exactly two representations or none.

## Exact arc enumeration

Set z=2a+b. In the chamber, 1 ≤ b ≤ floor(sqrt(N/3)) and z=f(b)=sqrt(4N−3b²). Partition the integer b-interval into consecutive blocks of H=floor(N^(1/6)) coordinates. For the left endpoint u of a block choose j/k as the last continued-fraction convergent to 3u/floor(f(u)) having denominator k≤H. All coordinates on the ellipse lie on one of the integer lines kz+jb=c. On each block find the entire range of c by taking the minimum at an endpoint and the maximum either at an endpoint or at the stationary point. The code compares the square of the stationary point, 4Nj²/[3(j²+3k²)], to the squares of the endpoints. All lower bounds are rounded up and all upper bounds down using integer square roots.

Put A=j²+3k². For each surviving c the only possible b are

    b = (cj ± k sqrt(4NA−3c²))/A.

A rational square root of an integer is integral. Check the radicand for squareness, the division remainder, the block bounds, the parity of z−b, and the norm equality. This covers every lattice point in the chamber, even if it is exactly on a line or a block endpoint.

### Cost

On the chamber, |f'|≤1, f≥sqrt(3N), and |f''|=12N/f³≤3/sqrt(N). The chosen convergent satisfies |k·3u/floor(f(u))−j|≤1/H, by the approximation inequality for successive convergents or exact termination. Replacing floor(f(u)) with f(u) adds at most k/floor(f(u)). Across H consecutive coordinates the total variation relative to the left endpoint of kf(b)+jb is therefore at most

    1 + H²/floor(f(u)) + 3H³/(2sqrt(N)).

This is bounded uniformly. Each block tests O(1) candidate lines and uses poly(log N) bit operations, including its continued fraction and exact integer square roots. The deterministic bit bound is O(N^(1/3) poly(log N)) and the bit workspace is poly(log N). The estimate is an upper bound for this method. An independent direct enumeration uses O(sqrt(N)) candidate coordinates. General integer factoring already has a better deterministic exponent.

## Recovering the factors from both witnesses

For two distinct canonical representations (a,b),(c,d), b and d are units modulo N. Any common prime factor of b and N would divide a as well, impossible since N is squarefree. Thus a/b and c/d are modular roots. At each prime the two roots are either equal or conjugate (their sum is −1). They cannot agree at both primes because 0<|ad−bc|<N. The nonzero inequality follows from distinct representations with the same positive norm. They cannot be conjugate at both primes either, since 0<ad+bc+bd<N. For the latter inequality the positive definite form gives 2ac+ad+bc+2bd ≤ 2sqrt(Q(a,b)Q(c,d))=2N and 2ac>ad+bc since a>b and c>d. Therefore gcd(ad−bc,N) returns exactly one factor. For 91 the two pairs are (9,1) and (6,5), with determinant 39 and gcd 13.

## Fast one-sided experiment

The certificate method tests bases 2 through 33 coprime to N. Write N−1=3^v u with u coprime to 3. Repeated cubing starting at a^u can find a nonidentity third root of unity. Such a root suffices even if it equals 1 in one component, because at least one prime must be 1 mod 3 and the residues agree. Absence of a witness is inconclusive.

For a uniformly random unit, the exact success probability is (g²−g0²)/phi(N), with g=gcd(p−1,q−1) and g0=g/3^v3(g). Indeed the relevant subgroup is a^(N−1)=1, which contains g² units because gcd(N−1,p−1)=gcd(N−1,q−1)=g. Among these the elements with a^u=1 number g0². This probability is for random units, while the experiment uses 32 fixed bases and skips nonunits. It can be very small when the gcd is small. The formula was checked against all units for the eligible prime pairs below 40.

## Experiments

Reproduce with `python benchmark.py`, then `python check_arcs.py`, then `python compare.py` (Python 3.12 and SymPy 1.14.0). Costs and raw per-case observations are supplied in the CSV and JSON files. The norm decision methods take N only. The harness generates or retains factors separately for independent labels. The 96 seeded larger inputs use 12 positive and 12 negative cases at each prime bit length. The remaining 2,215 cases exhaust the eligible pairs with both primes below 512. The arc enumerator was also compared against every unsieved chamber scan for n=7,13,…,49999. The comparison with SymPy clears its factor cache on each input and alternates the order of the two calls. Timings depend on the machine.

## References

- Classical representation formula and its reference to Dickson. https://mathoverflow.net/questions/78361/which-integers-take-the-form-x2-xy-y2
- Quadratic residuosity for composite moduli, Appendix N. https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-2.pdf
- D. Harvey, An exponent one-fifth algorithm for deterministic integer factorisation. https://arxiv.org/abs/2010.05450

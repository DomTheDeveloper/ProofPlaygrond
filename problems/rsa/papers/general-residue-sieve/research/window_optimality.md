# The cost of locating an order discrepancy

Write N=pq with distinct odd primes p<q. The width-w power sieve compares the marks 0,...,w−1,w,2w,...,w² on an orbit of a unit. Their positive differences cover exactly 1,...,D for D=w². A separating exponent exists precisely when the two local periods differ and the smaller is at most D. DifferenceCover.lean proves this at the level of arbitrary positive local periods. Actual selection uses residues modulo N.

## An exact finite-budget probability

Take a uniformly random unit a and any public positive integer L. Put b=a^L modulo N. The two local projections of b are independent uniform elements of cyclic groups of sizes m=(p−1)/gcd(p−1,L) and n=(q−1)/gcd(q−1,L). Put A=Σ φ(d) over d|m with d≤D, and B=Σ φ(d) over d|n with d≤D. Put C=Σ φ(d)^2 over d|gcd(m,n) with d≤D. The exact probability of a separating exponent is (A n + B m − A B − C)/(m n).

Indeed the local orders are at most D on A/m and B/n of their respective groups. Inclusion–exclusion gives the probability that at least one is small. The subtracted C counts pairs with equal small orders. We verified this identity by literal modular exponentiation and gcds in 192 settings. The function evaluating the probability uses labels. The solver receives only N and public configuration.

## Sharp exponent for plain random power windows

For L=1 we have A≤D τ(m), where τ counts divisors. For every ε>0, τ(k)≤C_ε k^ε for all k. In the product over prime powers r^j∥k, bound j+1≤2^j≤r^(εj) for r≥2^(1/ε). For each of the finitely many smaller r, the supremum of (j+1)/r^(εj) is finite. Multiplying establishes the uniform claim.

For p<q≤2p we therefore get Pr(hit in width w) ≤ w² N^(−1/2+o(1)), uniformly over inputs. Suppose each width w_i is selected before drawing its fresh uniform unit, possibly using earlier outcomes. For a pathwise total budget Σw_i≤W, the conditional union bound gives Pr(any hit) ≤ N^(−1/2+o(1)) E[Σw_i²] ≤ W² N^(−1/2+o(1)). The same estimate holds for fixed widths with arbitrary dependence among bases that each have a uniform marginal.

In particular W≤N^(1/4−η) gives probability at most N^(−2η+o(1)) for every fixed η>0. Conversely, W=ceil(sqrt(floor(sqrt(N)))) suffices to attain the complete-window probability, at least 31/36 on balanced inputs N>15. The exponent 1/4 is sharp for constant success probability in this model. It is a bound on the total number of width units budgeted by this particular design. Other generators, nonuniform base selection, and arbitrary exponents with larger spans are outside the lower bound.

For a 16,384-bit generated control, a width-1,024 unprojected power sieve has exact probability between 2^-8170 (inclusive) and 2^-8169 (exclusive), even though full-window failure probability is below 2^-16382. At the same short width, preconditioning by lcm(1,...,4096) gives success between 2^-8153 and 2^-8152. orbit_law_results.json stores full fractions and directed bounds for the ten controls. These probabilities are conditional on the semiprime labels.

## A public exponent that always separates the two local order groups

Let g=gcd(p−1,q−1), u=(p−1)/g, v=(q−1)/g. Then gcd(u,v)=1 and u<v. Since pq−1=(p−1)q+(q−1), and by symmetry, gcd(N−1,p−1)=gcd(N−1,q−1)=g. Choose L=N−1. Now b=a^L lives in local image groups of sizes precisely u and v. Their possible orders can agree only at 1. Thus the observable condition b≠1 modulo N guarantees unequal local periods. The fraction of units with b≠1 is exactly 1−1/(uv)≥1/2, since their two projections are independent uniform elements of the images. A nonunit base with proper gcd factors N immediately.

Pick random a in 1,...,N−1 until a nonunit returns a factor or the projected b is nonidentity. With that same b try widths 1,2,4,... up to the full-width fallback. The period on the p side divides u. Hence by the first tested width at least ceil(sqrt(u)), a public difference mark is divisible by exactly one local period, and the collision solver recovers both coordinates. The public fallback cap is always sufficient. Neither selecting b nor deciding whether a candidate worked requires knowledge of p, q or g. The expected number of base draws is at most 2. The sum of dyadic widths is at most a constant times the last width.

With quasi-linear polynomial arithmetic, the expected cost consists of O(log N) modular multiplications for powering and quasi-linear work in sqrt(u), up to logarithms, over the residue ring. In bit operations the costs include the bit lengths of coefficients. In particular the algorithm is polynomial in the input bit length on every family with u bounded by a polynomial in that length. The algorithm need never factor g. Balanced products with small g still have sqrt(u) of fourth-root scale. This is an instance-dependent mathematical algorithm, without a claim of priority or improved worst-case general factoring complexity.


## Matched-width controls

On all ten ordinary products, the projected search missed at width 128, the attained width on the 8,873-bit common-odd-divisor example. There were 60 literal finite checks of the following success law for the actual algorithm's accepted uniform draw. Write A,B for the bounded totient sums with groups u,v after the N−1 projection. Small equal orders can only coincide at 1. Of N−1 possible nonzero bases, g² units project to the global identity and are resampled. There are p+q−2 nonunit bases that immediately split the product. Each projected unit has g² preimages. The exact chance of a proper factor by this width, conditional on acceptance, is therefore

    [p+q−2 + g²(Av+Bu−AB−1)] / [N−1−g²].

The complete rational numbers are in matched_projection.json. On the 16,384-bit control this probability is at least 2^-8177 and below 2^-8176. The uncapped dyadic search still terminates almost surely on the semiprime promise.

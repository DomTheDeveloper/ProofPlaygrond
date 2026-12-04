# A uniform projection in arbitrary finite dimension

Fix distinct odd primes p<q, N=pq, and d≥1. Put h_d=gcd(p^d−1,q^d−1) and U_d=(p^d−1)/h_d. There is a product-only randomized construction with expected bit work bounded by (1+sqrt(U_d)) times a polynomial in d and log N, using fast polynomial arithmetic. For a finite public menu of degrees up to k the same statement holds with min U_d over the menu and a polynomial overhead in k and log N. This is a family parameter, which the algorithm need not know. The theorem has a written mathematical proof. Its finite demonstration is separate from the Lean proofs of the scalar-order and difference-cover arithmetic.

## The construction

At each width w=1,2,4,..., sample a uniform monic degree-d polynomial F modulo N and a uniformly random residue z in the algebra (Z/NZ)[T]/F. Represent z by its d coefficients. Compute b=z^(N^d−1). Generate b raised to the 2w difference-cover marks and apply the scalar collision decoder to each of the d coefficient coordinates. Validate every factor by multiplication. One can also compare full vectors as in vector_collision.py. Repeat 32d² independent trials before doubling the width. All polynomial reductions in this construction use a monic divisor and all operations can be performed without access to p or q.

If F is irreducible at both primes, the algebra is the product of fields of sizes p^d and q^d by CRT. In their unit groups, the public exponent removes precisely the common factor from each ambient order, since

    gcd((pq)^d−1, p^d−1) = gcd(q^d−1, p^d−1)

and symmetrically at q. The resulting cyclic group sizes are distinct and coprime. A nonidentity projected unit therefore has distinct local periods, the smaller at most U_d. For w²≥U_d, two marks have equal full coordinates modulo one prime and unequal coordinates modulo the other. At least one of the d coefficient differences has a proper gcd. A trial in a reducible algebra can also yield a valid factor. The guaranteed success probability only uses the simultaneous irreducible event.

## Uniform success and cost

A random monic polynomial is irreducible over F_r with probability at least 1/(2d), for any prime r≥3. For d≥2 all elements in the degree-d extension which have smaller degree lie in subfields of degrees j≤floor(d/2). Their union has size at most Σ_{j=1}^{floor(d/2)} r^j ≤ r^d/2. Each degree-d irreducible contributes d remaining elements, its distinct conjugates. The degree-one case has probability one. Independent CRT projections make the two-polynomial event at least 1/(4d²). On this event z is a unit on both sides with probability at least (1−1/p^d)(1−1/q^d)≥1/2. Conditional on being a unit its local components are independent and uniform. The projected pair is a nonidentity with probability at least 1/2 since the two reduced ambient group sizes are distinct. One trial at a sufficient width thus succeeds with probability at least 1/(16d²). Trials on fresh independent coefficients give level failure at most exp(−2) after 32d² draws.

The work at a level is w times a polynomial in d, log N and log w, including powering (the public exponent has O(d log N) bits), ring multiplication and d monic multipoint searches. Dyadic costs before sqrt(U_d) form a geometric sum up to logarithms. Beyond that width, survival drops by a factor at most exp(−2) per level, so the expected tail sum, including its logarithmic factors, converges. Interleave the listed degrees at every width to obtain the finite-menu claim.

## What additional dimensions measure

If successful local field extensions of degrees d then e are stacked, the resulting field has size p^(de) on the first side and q^(de) on the second. For this particular multiplicative-group measurement the cost parameter depends on the total field degree. For a product algebra or unrelated multidimensional signatures the local group structure must be analyzed separately.

For N=2911=41·71 the best of the four degree-one signed parameters is 3. The degree-two parameter is 1 because 41²−1=1680 divides 71²−1=5040. Thus a nonidentity projected unit in simultaneous quadratic fields reveals a factor at the first width. The finite demonstration fixes T²−7 and z=2+T for this illustrative pair. Its projected element is 1313+410T modulo 2911. Both gcd(1312,2911) and gcd(410,2911) give 41. The example polynomial was selected to have the simultaneous irreducibility hypothesis; the proved random construction removes the need for this selection. No improvement with d on general balanced inputs follows. In an exhaustive census over pairs p<q≤2p with primes below 1000, the largest ratio of the best signed degree-one parameter to U_d was 3 at d=2, and below 1 at d=3,4,5,6.

The executable extension_sieve.py implements the randomized construction for any public positive degree. extension_checks.py verified all 24 degree/input combinations (degrees 1 through 4, six small semiprimes, width cap 8), including the polynomial power and each returned coordinate gcd. These are finite correctness checks and provide no extrapolation to arbitrary large inputs.

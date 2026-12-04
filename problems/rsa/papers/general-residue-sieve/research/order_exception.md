# Removing the exceptional cases from the universal order sieve

For distinct odd primes p<q let h=gcd(p−1,q−1), u=(p−1)/h and v=(q−1)/h. Given a uniform random unit x mod N, the full power-comparison sieve misses precisely when its two local multiplicative orders agree. Its failure probability is S(h)/[(p−1)(q−1)] where S(h)=Σ_{d|h} φ(d)². Since h is even, φ(d)≤h/2 for every divisor d; using Σ_{d|h}φ(d)=h gives

    Pr(miss) ≤ 1/(2uv).

This implies the universal lower bound 3/4, attained by N=15. If q<2p−1, then 1<v/u<2 and u≥2, v≥3, so the stronger success bound 11/12 holds. N=35 attains equality. For any positive integer k, q−p≤(p−1)/k implies u≥k, v≥k+1, hence success≥1−1/[2k(k+1)]. Indeed (q−p)/(p−1)=(v−u)/u with v−u≥1.

**N-only preprocessing theorem.** Fix K≥1. Before attempting the order sieve, enumerate coprime 1≤a<b with ab≤K. Compute the integer square root of D=(a−b)²+4abN. If that square root is exact, test whether H=(√D−a−b)/(2ab) is a positive integer. Return aH+1 and bH+1 when their product verifies. The true pair is returned whenever uv≤K: with a=u and b=v the identity D=(2uvh+u+v)² proves the test succeeds. Conversely every returned factor pair must coincide with the promised two primes; coprimality of a,b forces H=h and (a,b)=(u,v). The test therefore decides exactly the exceptional family uv≤K and factors every member.

There are O(K log(2K)) ratio trials. Arithmetic uses O(log N+log K) bits, so K polynomial in the input bit length gives polynomial preprocessing. A miss certifies uv≥K+1. The subsequent full comparison sieve on one uniform unit therefore succeeds with probability at least 1−1/[2(K+1)]. The guarantee applies to every distinct-odd-prime product and presumes that the complete exponent or difference-cover search is performed. It does not make the search polynomial: even when the actual local orders are overwhelmingly likely to differ, finding that difference still has its separate cost.

On balanced products with q≤2p and odd p<q, checking the single pair (a,b)=(1,2) first removes the boundary q=2p−1. The unconditional success probability of the combined procedure is then at least 11/12. For ordinary large products the preprocessing gives a certificate about the sampling probability even when it finds no factor.

order_exception.py verifies 11,730 cap/input combinations on 2,346 prime pairs, including both sharp examples, by comparing against exact order-collision probabilities. order_exception_fixture.py generates three balanced Proth-certified examples with (u,v)=(2,3); the finite prefilter with cap six decodes all three from N alone. Their 514-, 1,022- and 2,054-bit products illustrate the required structural promise.

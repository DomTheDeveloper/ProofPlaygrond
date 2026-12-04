# Local orders after exponentiation by N−1

Dom the Developer · December 2026

For N=pq with p,q>1, set A=p−1, B=q−1 and g=gcd(A,B). Since N−1=qA+B=pB+A, Euclidean reduction gives gcd(N−1,A)=gcd(N−1,B)=g. Consequently the two quotients R=A/g and S=B/g are coprime. Any D dividing R and E dividing S must be coprime too. If D=E then both are 1. These arithmetic claims, including the example p=101, q=151 with (g,R,S)=(50,2,3), are checked in ProjectedOrders.lean.

For distinct primes p,q and a uniform unit a modulo N, the CRT components a modulo p and q are independent uniform elements of cyclic groups of sizes A,B. Raising to N−1 sends them uniformly to image groups of sizes R,S. Their projected orders therefore divide the two quotients. The only equal order pair is (1,1), with probability 1/(RS). The chance that exactly one projected component equals the identity is (R+S−2)/(RS), the success probability of a single gcd with a^(N−1)−1. Distinct nontrivial projected orders can require additional tests to distinguish. The Lean file proves the arithmetic divisibility and coprimality implications; the image-size and distribution claims here use cyclicity, CRT and the stated sampling law.

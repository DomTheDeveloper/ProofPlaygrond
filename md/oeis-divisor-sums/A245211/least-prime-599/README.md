# A245211 through least prime 599

For every positive integer $n$ having a prime divisor at most 599,
$$
\sum_{d\mid n,\ d<n} d\,\tau(d)=n \quad\Longleftrightarrow\quad n=21.
$$
There is no upper bound on $n$. Any other fixed point has least prime at least 601.

This computer-assisted partial result extends the previous all-support certificate through least prime 593. At least prime 599 both exact programs exhaust 39,591 ordered exponent patterns. The integer search visits 53,270 nodes after its exact filters. Both searches return an empty list. Together with the previous 1,337,379 patterns this gives 1,376,970 ordered exponent patterns through 599. The unrestricted conjecture remains open.

## Arithmetic certificate

Put $T_e(p)=\sum_{j=0}^e(j+1)p^j$. At a fixed point, the full divisor moment is $n(\tau(n)+1)$. Therefore a prime factor of a local moment whose multiplicity cannot be absorbed by the known prime powers or $\tau(n)+1$ must occur in a remaining prime-power component.

Only the initial exponents 13 and 72 require new arithmetic. The exact divisibilities are
$$
5173513034761\mid T_{13}(599),
\qquad
216957586676184019\mid T_{72}(599).
$$
Both displayed divisors are proved prime by complete recursive Lucas certificates. The only large auxiliary prime is
$$
3995094219353,
$$
which is also proved by a complete Lucas certificate; every remaining leaf is below one million and is checked by deterministic trial division. The integer checker uses order tests, while the rational checker independently uses gcd-form Lucas tests.

The first certified divisor immediately closes every expensive ordering in the exponent-13 family. The sole remaining pattern is $(72,1,1,1)$. Put
$$
q=216957586676184019,
\quad A=T_{72}(599)(2q+1),
\quad \Delta=585\cdot599^{72}q-4A.
$$
The prime $q$ must be one of the three remaining prime components. Exact rearrangement of the fixed-point identity for the other two primes $x<y$ gives
$$
y=\frac{A(2x+1)}{\Delta x-2A}.
$$
Positivity of the denominator and $y>x$ prove
$$
7946\le x\le15890<q.
$$
Thus $q$ is necessarily the largest component. There are exactly 849 primes in the interval. Both checkers enumerate all of them independently, and exact integer division finds no prime partner $y$.

The search methods remain independent: the integer checker uses integer inequalities, congruence filters and ordered prime search, while the rational checker uses exact fractions and places forced factors directly. Both enumerate the same exponent budget but traverse prime choices differently. The retained `ecpp_587.py` verifies the earlier p587 certificate during every strict replay. [Previous certificate through 593](https://github.com/DomTheDeveloper/ProofPlaygrond/tree/f13d992aaad7706b6d8193fb6bc208e30a0d183a/proofs/oeis-divisor-sums/A245211/least-prime-593) · [Merged Lean reduction #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841)

## Reproduction

Run the strict verifier from the repository root with Python 3.10 or later.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-599/verify_599.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-599/output.txt)

```text
599 39591 53270 [] 39591 []
1,376,970 ordered exponent patterns through least prime 599. The sole fixed point is 21.
```

Jaroslav Křížek posed the original conjecture. Exact computation and continuation by @DomTheDeveloper. Research priority is unestablished. [OEIS A245211](https://oeis.org/A245211)

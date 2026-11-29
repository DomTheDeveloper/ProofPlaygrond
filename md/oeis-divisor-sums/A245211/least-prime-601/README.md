# A245211 through least prime 601

For every positive integer $n$ having a prime divisor at most 601,
$$
\sum_{d\mid n,\ d<n} d\,\tau(d)=n \quad\Longleftrightarrow\quad n=21.
$$
There is no upper bound on $n$. Any other fixed point has least prime at least 607.

This computer-assisted partial result extends the previous all-support certificate through least prime 599. At least prime 601 both exact programs exhaust 40,799 ordered exponent patterns. The integer search visits 1,673 nodes after its exact filters. Both searches return an empty list. Together with the previous 1,376,970 patterns this gives 1,417,769 ordered exponent patterns through 601. The unrestricted conjecture remains open.

## Arithmetic certificate

Put $T_e(p)=\sum_{j=0}^e(j+1)p^j$. At a fixed point, the full divisor moment is $n(\tau(n)+1)$. Therefore a prime factor of a local moment whose multiplicity cannot be absorbed by the known prime powers or $\tau(n)+1$ must occur in a remaining prime-power component.

Only the exponent shapes $(12,24,1)$ and $(72,1,1,1)$ require new arithmetic. The exact divisibilities are
$$
4130536988696710470936799258502413\mid T_{12}(601),
$$
$$
1781057884390097\mid T_{72}(601).
$$
Both displayed divisors are proved prime by complete recursive Lucas certificates. Their two large auxiliary primes are
$$
63149845357482823036703
\quad\text{and}\quad
276218654527,
$$
which are also proved by complete Lucas certificates; every remaining leaf is at most $175857674659$ and is checked by deterministic trial division. The integer checker uses order tests, while the rational checker independently uses gcd-form Lucas tests.

For $(12,24,1)$, the first forced prime must occupy one of the two remaining components. If it has exponent 24, exact solution of the final linear factor lies below the forced prime. If it has exponent 1, the normalized exponent-24 factor is already below the required value at the least possible next integer, and it decreases thereafter. Thus neither ordering is possible.

For $(72,1,1,1)$ put
$$
q=1781057884390097,
\quad A=T_{72}(601)(2q+1),
\quad \Delta=585\cdot601^{72}q-4A.
$$
The prime $q$ must be one of the three remaining prime components. Exact rearrangement of the fixed-point identity for the other two primes $x<y$ gives
$$
y=\frac{A(2x+1)}{\Delta x-2A}.
$$
Positivity of the denominator and $y>x$ prove
$$
7308\le x\le14616<q.
$$
There are exactly 779 primes in the interval. Both checkers enumerate all of them independently, and exact integer division finds no prime partner $y$.

The search methods remain independent: the integer checker uses integer inequalities, congruence filters and ordered prime search, while the rational checker uses exact fractions and places forced factors directly. Both enumerate the same exponent budget but traverse prime choices differently. The retained `ecpp_587.py` verifies the earlier p587 certificate during every strict replay. [Previous certificate through 599](https://github.com/DomTheDeveloper/ProofPlaygrond/tree/3719c15045dc27e4abdf2581c9e51018ac64e86d/proofs/oeis-divisor-sums/A245211/least-prime-599) · [Merged Lean reduction #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841)

## Reproduction

Run the strict verifier from the repository root with Python 3.10 or later.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-601/verify_601.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-601/output.txt)

```text
601 40799 1673 [] 40799 []
1,417,769 ordered exponent patterns through least prime 601. The sole fixed point is 21.
```

Jaroslav Křížek posed the original conjecture. Exact computation and continuation by @DomTheDeveloper. Research priority is unestablished. [OEIS A245211](https://oeis.org/A245211)

# A245211 through least prime 593

For every positive integer $n$ having a prime divisor at most 593,
$$
\sum_{d\mid n,\ d<n} d\,\tau(d)=n \quad\Longleftrightarrow\quad n=21.
$$
There is no upper bound on $n$. Any other fixed point has least prime at least 599.

This computer-assisted partial result extends the previous all-support certificate through least prime 587. At least prime 593 both exact programs exhaust 39,257 ordered exponent patterns. The integer search visits 735,756 nodes after its exact filters. Both searches return an empty list. Together with the previous 1,298,122 patterns this gives 1,337,379 ordered exponent patterns through 593. The unrestricted conjecture remains open.

## Arithmetic certificate

Put $T_e(p)=\sum_{j=0}^e(j+1)p^j$. At a fixed point, the full divisor moment is $n(\tau(n)+1)$. Therefore a prime factor of a local moment whose multiplicity cannot be absorbed by the known prime powers or $\tau(n)+1$ must occur in a remaining prime-power component.

The difficult initial exponents are 1, 8, 9, 12, 28, 33, 37, 69 and 148. The following exact prime divisors close the six indicated moment families:

| Local moment | Certified prime divisor |
|---|---:|
| $T_8(593)$ | 8737 |
| $T_9(593)$ | 6343 |
| $T_{12}(593)$ | 600833 |
| $T_{28}(593)$ | 14627 |
| $T_{33}(593)$ | 798737 |
| $T_{37}(593)$ | 5647 |

When the exponent of 593 is one, $T_1(593)=1187$ is prime and is forced into a later component. Four further exact prime divisors close every expensive branch created at that forced prime:

| Successor moment | Certified prime divisor |
|---|---:|
| $T_4(1187)$ | 8467 |
| $T_{13}(1187)$ | 16741 |
| $T_{25}(1187)$ | 585771093493 |
| $T_{28}(1187)$ | 8020577 |

Every displayed divisor is proved prime by deterministic trial division, and both programs independently verify its exact divisibility before using it. The exponent-69 family is closed directly by the exact ordered-prime search.

The sole remaining exceptional pattern is $(148,1,1)$. Write $A=T_{148}(593)$, $B=593^{148}$ and $\Delta=597B-4A$. If the other primes are $593<x<y$, exact rearrangement of the fixed-point identity gives
$$
y=\frac{A(2x+1)}{\Delta x-2A}.
$$
Positivity of the denominator and $y>x$ prove the finite bound
$$
26153376\le x\le52306751.
$$
The integer checker uses a complete Eratosthenes sieve on this interval; the rational checker uses a separate segmented sieve. Each obtains exactly 1,497,507 candidate primes, and exact integer division finds no integral $y$.

The search methods remain independent: the integer checker uses integer inequalities, congruence filters and ordered prime search, while the rational checker uses exact fractions and places forced factors directly. Both enumerate the same exponent budget but traverse prime choices differently. Leaves are checked by exact trial division. The retained `ecpp_587.py` verifies the prior p587 certificate on every strict replay. [Previous certificate through 587](https://github.com/DomTheDeveloper/ProofPlaygrond/tree/56579b424dff85b8df97c07d04b6dccf1bae1282/proofs/oeis-divisor-sums/A245211/least-prime-587) · [Merged Lean reduction #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841)

## Reproduction

Run the strict verifier from the repository root with Python 3.10 or later.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-593/verify_593.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-593/output.txt)

```text
593 39257 735756 [] 39257 []
1,337,379 ordered exponent patterns through least prime 593. The sole fixed point is 21.
```

Jaroslav Křížek posed the original conjecture. Exact computation and continuation by @DomTheDeveloper. Research priority is unestablished. [OEIS A245211](https://oeis.org/A245211)

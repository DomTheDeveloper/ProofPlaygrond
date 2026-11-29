# A245211 through least prime 617

For every positive integer $n$ having a prime divisor at most 617,
$$
\sum_{d\mid n,\ d<n} d\,\tau(d)=n \quad\Longleftrightarrow\quad n=21.
$$
There is no upper bound on $n$. Any other fixed point has least prime at least 619.

This computer-assisted partial result extends the previous all-support certificate through least prime 613. At least prime 617 both exact programs exhaust 41,819 ordered exponent patterns. The integer search visits 361,516 nodes after its exact filters. Both searches return an empty list. Together with the previous 1,500,189 patterns this gives 1,542,008 ordered exponent patterns through 617. The unrestricted conjecture remains open.

## Arithmetic certificate

Put $T_e(p)=\sum_{j=0}^e(j+1)p^j$. At a fixed point, the full divisor moment is $n(\tau(n)+1)$. Therefore a prime factor of a local moment whose multiplicity cannot be absorbed by the known prime powers or $\tau(n)+1$ must occur in a remaining prime-power component.

The only expensive p617 shape is $(28,1,1,1,1)$. The complete exact factorization is
$$
T_{28}(617)=3\cdot2731\cdot506507\cdot10922267
\cdot150253518034577022433
\cdot5726600489151456796611803659540348795551707.
$$
The five displayed factors above 617 are distinct primes, but the exponent shape has only four remaining prime components. Hence the fixed-point identity is impossible for this shape.

Complete recursive Lucas certificates prove the two large primes and all large auxiliaries. Every certificate leaf is at most $7250331701$ and is checked by deterministic trial division. The integer engine uses order-form Lucas tests; the independent rational engine uses gcd-form Lucas tests.

The search methods remain independent: the integer checker uses integer inequalities, congruence filters and ordered prime search, while the rational checker uses exact fractions and places forced factors directly. Both enumerate the same exponent budget but traverse prime choices differently. The retained recursive Lucas and ECPP certificates verify arithmetic inherited from earlier layers during every strict replay. [Previous certificate through 613](https://github.com/DomTheDeveloper/ProofPlaygrond/tree/4673d348d15376cf2e68a1b2f1078b28be4b4dcd/proofs/oeis-divisor-sums/A245211/least-prime-613) · [Merged Lean reduction #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841)

## Reproduction

Run the strict verifier from the repository root with Python 3.10 or later.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-617/verify_617.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-617/output.txt)

```text
617 41819 361516 [] 41819 []
1,542,008 ordered exponent patterns through least prime 617. The sole fixed point is 21.
```

Jaroslav Křížek posed the original conjecture. Exact computation and continuation by @DomTheDeveloper. Research priority is unestablished. [OEIS A245211](https://oeis.org/A245211)

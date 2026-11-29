# A245211 through least prime 613

For every positive integer $n$ having a prime divisor at most 613,
$$
\sum_{d\mid n,\ d<n} d\,\tau(d)=n \quad\Longleftrightarrow\quad n=21.
$$
There is no upper bound on $n$. Any other fixed point has least prime at least 617.

This computer-assisted partial result extends the previous all-support certificate through least prime 607. At least prime 613 both exact programs exhaust 41,525 ordered exponent patterns. The integer search visits 1,974,416 nodes after its exact filters. Both searches return an empty list. Together with the previous 1,458,664 patterns this gives 1,500,189 ordered exponent patterns through 613. The unrestricted conjecture remains open.

## Certificate

Put $T_e(p)=\sum_{j=0}^e(j+1)p^j$. At a fixed point, the full divisor moment is $n(\tau(n)+1)$. Therefore a prime factor of a local moment whose multiplicity cannot be absorbed by the known prime powers or $\tau(n)+1$ must occur in a remaining prime-power component.

No p613 branch requires a new large-prime certificate or exceptional-shape lemma. The integer checker closes all 41,525 ordered exponent patterns using exact divisibility, congruence, monotonicity and ordered-prime bounds; it visits 1,974,416 post-filter nodes. The independent checker uses exact rational inequalities and a different prime traversal and also returns no hit.

The search methods remain independent: the integer checker uses integer inequalities, congruence filters and ordered prime search, while the rational checker uses exact fractions and places forced factors directly. Both enumerate the same exponent budget but traverse prime choices differently. The retained recursive Lucas and ECPP certificates verify arithmetic inherited from earlier layers during every strict replay. [Previous certificate through 607](https://github.com/DomTheDeveloper/ProofPlaygrond/tree/5ee230d4207d55a59c484f0b61d527107e0fcdca/proofs/oeis-divisor-sums/A245211/least-prime-607) · [Merged Lean reduction #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841)

## Reproduction

Run the strict verifier from the repository root with Python 3.10 or later.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-613/verify_613.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-613/output.txt)

```text
613 41525 1974416 [] 41525 []
1,500,189 ordered exponent patterns through least prime 613. The sole fixed point is 21.
```

Jaroslav Křížek posed the original conjecture. Exact computation and continuation by @DomTheDeveloper. Research priority is unestablished. [OEIS A245211](https://oeis.org/A245211)

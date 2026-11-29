# A245211 through least prime 607

For every positive integer $n$ having a prime divisor at most 607,
$$
\sum_{d\mid n,\ d<n} d\,\tau(d)=n \quad\Longleftrightarrow\quad n=21.
$$
There is no upper bound on $n$. Any other fixed point has least prime at least 613.

This computer-assisted partial result extends the previous all-support certificate through least prime 601. At least prime 607 both exact programs exhaust 40,895 ordered exponent patterns. The integer search visits 596,793 nodes after its exact filters. Both searches return an empty list. Together with the previous 1,417,769 patterns this gives 1,458,664 ordered exponent patterns through 607. The unrestricted conjecture remains open.

## Certificate

Put $T_e(p)=\sum_{j=0}^e(j+1)p^j$. At a fixed point, the full divisor moment is $n(\tau(n)+1)$. Therefore a prime factor of a local moment whose multiplicity cannot be absorbed by the known prime powers or $\tau(n)+1$ must occur in a remaining prime-power component.

No p607 branch requires a new large-prime certificate or exceptional-shape lemma. The integer checker closes all 40,895 ordered exponent patterns using exact divisibility, congruence, monotonicity and ordered-prime bounds; it visits 596,793 post-filter nodes. The independent checker uses exact rational inequalities and a different prime traversal and also returns no hit.

The search methods remain independent: the integer checker uses integer inequalities, congruence filters and ordered prime search, while the rational checker uses exact fractions and places forced factors directly. Both enumerate the same exponent budget but traverse prime choices differently. The retained recursive Lucas and ECPP certificates verify arithmetic inherited from earlier layers during every strict replay. [Previous certificate through 601](https://github.com/DomTheDeveloper/ProofPlaygrond/tree/e6df932756be3976580fbc7797cc6c5a0ff4d615/proofs/oeis-divisor-sums/A245211/least-prime-601) · [Merged Lean reduction #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841)

## Reproduction

Run the strict verifier from the repository root with Python 3.10 or later.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-607/verify_607.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-607/output.txt)

```text
607 40895 596793 [] 40895 []
1,458,664 ordered exponent patterns through least prime 607. The sole fixed point is 21.
```

Jaroslav Křížek posed the original conjecture. Exact computation and continuation by @DomTheDeveloper. Research priority is unestablished. [OEIS A245211](https://oeis.org/A245211)

# A245211 through least prime 631

For every positive integer $n$ having a prime divisor at most 631,
$$
\sum_{d\mid n,\ d<n} d\,\tau(d)=n \quad\Longleftrightarrow\quad n=21.
$$
There is no upper bound on $n$. Any other fixed point has least prime at least 641.

This computer-assisted partial result extends the previous all-support certificate through least prime 619. At least prime 631 both exact programs exhaust 43,397 ordered exponent patterns. The integer search visits 1,722,814 nodes after its exact filters. Both searches return an empty list. Together with the previous 1,583,853 patterns this gives 1,627,250 ordered exponent patterns through 631. The unrestricted conjecture remains open.

## Arithmetic certificate

Put $T_e(p)=\sum_{j=0}^e(j+1)p^j$. At a fixed point, the full divisor moment is $n(\tau(n)+1)$. The integer program enumerates every admissible ordered exponent pattern, applies exact rational abundance bounds, forces prime divisors of the local moments into the remaining prime-power components, and searches the resulting ordered prime intervals using integer divisibility and congruence tests. The independent program performs the same classification with exact `Fraction` arithmetic and places forced factors directly.

No p631 exponent pattern requires a new primality or factorization certificate. Every branch closes using the generic exact filters and the recursive Lucas/ECPP certificates inherited from the earlier layers. The two programs share the statement and certified arithmetic but implement the search and consistency tests independently.

[Previous certificate through 619](https://github.com/DomTheDeveloper/ProofPlaygrond/tree/64c72c3d828e2e1aa9c363e471797841b30fd472/proofs/oeis-divisor-sums/A245211/least-prime-619) · [Merged Lean two-prime reduction #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841)

## Reproduction

Run the strict verifier with Python 3.10 or later from the repository root.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-631/verify_631.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-631/output.txt)

```text
631 43397 1722814 [] 43397 []
1,627,250 ordered exponent patterns through least prime 631. The sole fixed point is 21.
```

Jaroslav Křížek posed the original conjecture. Exact computation and continuation by @DomTheDeveloper. Research priority is unestablished.

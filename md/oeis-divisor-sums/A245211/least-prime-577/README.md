# A245211 through least prime 577

For every positive integer $n$ having a prime divisor at most 577,
$$
\sum_{d\mid n,\ d<n} d\,\tau(d)=n \quad\Longleftrightarrow\quad n=21.
$$
There is no upper bound on $n$. Any other fixed point has least prime at least 587.

This computer-assisted partial result extends the previous all-support certificate through least prime 571. At least prime 577 both exact programs exhaust 38,501 ordered exponent patterns. The integer search visits 1,992 nodes after its exact filters. Both searches return an empty list. Together with the previous 1,220,846 patterns this gives 1,259,347 ordered exponent patterns through 577. The unrestricted conjecture remains open.

## Arithmetic certificate

Put $T_e(p)=\sum_{j=0}^{e}(j+1)p^j$. At a fixed point, the full divisor moment is $n(\tau(n)+1)$. Therefore a prime factor of a local moment whose multiplicity cannot be absorbed by the known prime powers or $\tau(n)+1$ must occur in a remaining prime-power component.

Only initial exponent 69 needs a new divisor. The exact identity used is
$$
T_{69}(577)=240631\cdot9674312910145840462832651989362509745074796892857468463026878169648679865132019759486986846814848013432615364573759156654848795055021801468079242985706447540476504938877039842153014551347.
$$

Both programs verify by trial division that 240631 is prime and verify the displayed integer identity. The large cofactor is retained only as an exact positive cofactor: neither checker assumes or tests that it is prime. The prime divisor 240631 already forces every exponent-69 branch closed.

The search methods remain independent: the integer checker uses integer inequalities, congruence filters and ordered prime search, while the rational checker uses exact fractions and places forced factors directly. Both enumerate the same exponent budget but traverse prime choices differently. Leaves are checked by exact trial division. [Previous certificate through 571](https://github.com/DomTheDeveloper/ProofPlaygrond/tree/d0df7dd9abc3b09cb65485e87902227cb2652016/proofs/oeis-divisor-sums/A245211/least-prime-571) · [Merged Lean reduction #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841)

## Reproduction

Run the strict verifier from the repository root with Python 3.10 or later.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-577/verify_577.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-577/output.txt)

```text
577 38501 1992 [] 38501 []
1,259,347 ordered exponent patterns through least prime 577. The sole fixed point is 21.
```

Jaroslav Křížek posed the original conjecture. Exact computation and continuation by @DomTheDeveloper. Research priority is unestablished. [OEIS A245211](https://oeis.org/A245211)

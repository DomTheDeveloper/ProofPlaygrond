# A245211 through least prime 571

For every positive integer $n$ having a prime divisor at most 571,
$$
\sum_{d\mid n,\ d<n} d\,\tau(d)=n \quad\Longleftrightarrow\quad n=21.
$$
There is no upper bound on $n$. Any other fixed point has least prime at least 577.

This computer-assisted partial result extends the previous all-support certificate through least prime 569. At least prime 571 both exact programs exhaust 35,617 ordered exponent patterns. The integer search visits 32 nodes after its exact filters. Both searches return an empty list. Together with the previous 1,185,229 patterns this gives 1,220,846 ordered exponent patterns through 571. The unrestricted conjecture remains open.

## Arithmetic certificate

Put $T_e(p)=\sum_{j=0}^{e}(j+1)p^j$. At a fixed point, the full divisor moment is $n(\tau(n)+1)$. Therefore a prime factor of a local moment whose multiplicity cannot be absorbed by the known prime powers or $\tau(n)+1$ must occur in a remaining prime-power component.

Only the initial exponents 12 and 60 require new certified divisors. The exact identities used are
$$
T_{12}(571)=5044158557\cdot9479483053\cdot327119102881631
$$
and
$$
\begin{aligned}
T_{60}(571)={}&1317397\cdot527179\cdot527273\cdot2326898243\cdot40090577831\\
&\cdot4474196760447555292741470972699264376723850740100584249093867375916605943237224378673518812265283011203754661879129669076489056573.
\end{aligned}
$$

Complete recursive Lucas certificates establish every prime divisor actually used by the searches. The final 136-digit cofactor in the second identity is retained only as an exact positive cofactor: neither checker assumes or tests that it is prime. The five smaller certified divisors already force all exponent-60 branches closed.

The search methods remain independent: the integer checker uses integer inequalities, congruence filters and ordered prime search, while the rational checker uses exact fractions and places forced factors directly. Both enumerate the same exponent budget but traverse prime choices differently. Leaves are checked by exact trial division. [Previous certificate through 569](https://github.com/DomTheDeveloper/ProofPlaygrond/tree/d66001ea70f265ce22097cad0a2d9dc1733ada6a/proofs/oeis-divisor-sums/A245211/least-prime-569) · [Merged Lean reduction #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841)

## Reproduction

Run the strict verifier from the repository root with Python 3.10 or later.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-571/verify_571.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-571/output.txt)

```text
571 35617 32 [] 35617 []
1,220,846 ordered exponent patterns through least prime 571. The sole fixed point is 21.
```

Jaroslav Křížek posed the original conjecture. Exact computation and continuation by @DomTheDeveloper. Research priority is unestablished. [OEIS A245211](https://oeis.org/A245211)

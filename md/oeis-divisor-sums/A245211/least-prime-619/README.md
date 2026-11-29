# A245211 through least prime 619

For every positive integer $n$ having a prime divisor at most 619,
$$
\sum_{d\mid n,\ d<n} d\,\tau(d)=n \quad\Longleftrightarrow\quad n=21.
$$
There is no upper bound on $n$. Any other fixed point has least prime at least 631.

This computer-assisted partial result extends the previous all-support certificate through least prime 617. At least prime 619 both exact programs exhaust 41,845 ordered exponent patterns. The integer search visits 229,341 nodes after its exact filters. Both searches return an empty list. Together with the previous 1,542,008 patterns this gives 1,583,853 ordered exponent patterns through 619. The unrestricted conjecture remains open.

## Arithmetic certificate

Put $T_e(p)=\sum_{j=0}^e(j+1)p^j$. At a fixed point, the full divisor moment is $n(\tau(n)+1)$. Therefore a prime factor of a local moment whose multiplicity cannot be absorbed by the known prime powers or $\tau(n)+1$ must occur in a remaining prime-power component.

The only expensive p619 shape is $(37,1,1,1,1)$. Its first local moment factors as
$$
T_{37}(619)=3\cdot13331\cdot Q,
$$
where
$$
Q=18665400268389674375413924228984726546034085789854466240731438578086330456976218714724202413129393597.
$$
The embedded Pocklington certificate proves $Q$ prime. Its certified part of $Q-1$ contains
$$
2239699825894194698999\cdot201798136827869910916421490384473
$$
and the small factors $2^2\cdot3\cdot29\cdot601\cdot4657$; their product exceeds $\sqrt Q$. Complete recursive Lucas certificates prove the two large certified factors and all their large auxiliaries. Every certificate leaf is at most $787361638433$ and is checked by deterministic trial division.

Thus $13331$ and $Q$ occupy two of the four exponent-one components. Writing the other two primes as $x<y$, the fixed-point identity becomes
$$
y=\frac{A(2x+1)}{\Delta x-2A},
$$
with $A=T_{37}(619)(2\cdot13331+1)(2Q+1)$ and
$\Delta=609\cdot619^{37}\cdot13331\cdot Q-4A$. Positivity and $y>x$ give the exact interval
$$
15799\le x\le31597.
$$
Both programs test the 1,556 primes in this interval by exact division and find no prime $y>x$ satisfying the identity.

The search methods remain independent: the integer checker uses integer inequalities, congruence filters and ordered prime search, while the rational checker uses exact fractions and places forced factors directly. Their certificate checks use the same claimed arithmetic in different order-form and gcd-form tests. The retained recursive Lucas and ECPP certificates verify arithmetic inherited from earlier layers during every strict replay. [Previous certificate through 617](https://github.com/DomTheDeveloper/ProofPlaygrond/tree/3a0b28627c79d7258b9868762dd97573d96b6d2e/proofs/oeis-divisor-sums/A245211/least-prime-617) · [Merged Lean reduction #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841)

## Reproduction

Run the strict verifier from the repository root with Python 3.10 or later.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-619/verify_619.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-619/output.txt)

```text
619 41845 229341 [] 41845 []
1,583,853 ordered exponent patterns through least prime 619. The sole fixed point is 21.
```

Jaroslav Křížek posed the original conjecture. Exact computation and continuation by @DomTheDeveloper. Research priority is unestablished. [OEIS A245211](https://oeis.org/A245211)

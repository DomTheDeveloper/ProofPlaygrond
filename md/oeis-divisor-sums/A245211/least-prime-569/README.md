# A245211 through least prime 569

For every positive integer $n$ having a prime divisor at most 569,
$$
\sum_{d\mid n,\ d<n} d\,\tau(d)=n \quad\Longleftrightarrow\quad n=21.
$$
There is no upper bound on $n$. Any other fixed point has least prime at least 571.

This computer-assisted partial result extends the previous all-support certificate through least prime 563. At least prime 569 both exact programs exhaust 35,467 ordered exponent patterns. The integer search visits 279,414 nodes after its exact filters. Both searches return an empty list. Together with the previous 1,149,762 patterns this gives 1,185,229 ordered exponent patterns through 569. The unrestricted conjecture remains open.

## Arithmetic certificate

Put $T_e(p)=\sum_{j=0}^{e}(j+1)p^j$. At a fixed point, the full divisor moment is $n(\tau(n)+1)$. Therefore a prime factor of a local moment whose multiplicity cannot be absorbed by the known prime powers or $\tau(n)+1$ must occur in a remaining prime-power component.

The difficult local moments have the complete factorizations
$$T_4(569)=3\cdot11\cdot15904356911,$$
$$T_{12}(569)=14996698493686494202853496055988827,$$
$$T_{13}(569)=6384812017\cdot1439291287154001687669156809,$$
$$T_{33}(569)=282439315214152624301023399905904521304418572169716822557020128301797530481188219612157819843.$$

The three slow orderings of $(4,13,1,1,1)$ close after the forced prime $q=15904356911$ is placed: its exponent-one local moment factors as $T_1(q)=2q+1=49477\cdot642899$, and exact prime placement makes every ordering impossible. The two expensive orderings of $(4,33,1,1)$ reduce to an exact bilinear equation. If both exponent-one primes exceed $q$, positivity fails. In the remaining ordering the intermediate prime is below 15,957; exact division over that finite interval gives no prime solution.

Complete recursive Lucas certificates establish every new large prime before it is used. The search methods remain independent: the integer checker uses integer inequalities, congruence filters and ordered prime search, while the rational checker uses exact fractions and places forced factors directly. Both enumerate the same exponent budget but traverse prime choices differently. Leaves are checked by exact trial division. [Previous certificate through 563](https://github.com/DomTheDeveloper/ProofPlaygrond/tree/50694bc403de7bccd77d63dba83971c9dd2df36d/proofs/oeis-divisor-sums/A245211/least-prime-563) · [Merged Lean reduction #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841)

## Reproduction

Run the strict verifier from the repository root with Python 3.10 or later.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-569/verify_569.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-569/output.txt)

```text
569 35467 279414 [] 35467 []
1,185,229 ordered exponent patterns through least prime 569. The sole fixed point is 21.
```

Jaroslav Křížek posed the original conjecture. Exact computation and continuation by @DomTheDeveloper. Research priority is unestablished. [OEIS A245211](https://oeis.org/A245211)

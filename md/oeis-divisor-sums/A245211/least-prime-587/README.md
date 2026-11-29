# A245211 through least prime 587

For every positive integer $n$ having a prime divisor at most 587,
$$
\sum_{d\mid n,\ d<n} d\,\tau(d)=n \quad\Longleftrightarrow\quad n=21.
$$
There is no upper bound on $n$. Any other fixed point has least prime at least 593.

This computer-assisted partial result extends the previous all-support certificate through least prime 577. At least prime 587 both exact programs exhaust 38,775 ordered exponent patterns. The integer search visits 70,499 nodes after its exact filters. Both searches return an empty list. Together with the previous 1,259,347 patterns this gives 1,298,122 ordered exponent patterns through 587. The unrestricted conjecture remains open.

## Arithmetic certificate

Put $T_e(p)=\sum_{j=0}^e(j+1)p^j$. At a fixed point, the full divisor moment is $n(\tau(n)+1)$. Therefore a prime factor of a local moment whose multiplicity cannot be absorbed by the known prime powers or $\tau(n)+1$ must occur in a remaining prime-power component.

The difficult initial exponents are 24, 33, 57 and 72. The exact factorizations used are
$$
\begin{aligned}
T_{24}(587)&=98364135917\,C_{24},\\
T_{33}(587)&=1488737\cdot2762951\cdot3915311311\,C_{33},\\
T_{57}(587)&=4597\cdot555437471\,C_{57},\\
T_{72}(587)&=5Q,
\end{aligned}
$$
where every displayed non-cofactor is proved prime by a complete Lucas certificate and
$$
Q=321385647782004715581544169010738204914883288630660333302141351152572875172160918548594305191065860952002059007239604346302916961527195371891500797731935839683980753574940177730607921427644179622606369.
$$
The file `ecpp_587.py` contains a 31-step PARI-format ECPP certificate for $Q$ and an independent pure-Python verifier. It checks every exact chain relation, Hasse bound, large-prime bound, elliptic-curve scalar multiplication and final deterministic 64-bit primality test; no PARI installation is needed to replay it.

The new prime divisors close exponents 24, 33 and 57 immediately. The sole remaining exponent pattern is $(72,1,1,1)$. Since $585=5\cdot117$, its fixed-point equation implies $Q\mid qrs$ for the three distinct remaining primes. The certified primality of $Q$ forces it to be one of them. After fixing that component, exact algebra reduces the other two primes $x<y$ to
$$
17117\le x\le34233,
\qquad
y=\frac{A(2x+1)}{\Delta x-2A},
$$
where $A=T_{72}(587)(2Q+1)$ and $\Delta=585\cdot587^{72}Q-4A$. The strict integer checker tests every prime in that interval and finds no integral prime $y$; the same bounds show both are below $Q$, so all possible placements of $Q$ are covered.

The search methods remain independent: the integer checker uses integer inequalities, congruence filters and ordered prime search, while the rational checker uses exact fractions and places forced factors directly. Both enumerate the same exponent budget but traverse prime choices differently. Leaves are checked by exact trial division. [Previous certificate through 577](https://github.com/DomTheDeveloper/ProofPlaygrond/tree/049ed4f2ec4aa5b5e72a1e94cbc0373a3dbe0c82/proofs/oeis-divisor-sums/A245211/least-prime-577) · [Merged Lean reduction #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841)

## Reproduction

Run the strict verifier from the repository root with Python 3.10 or later.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-587/verify_587.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-587/output.txt)

```text
587 38775 70499 [] 38775 []
1,298,122 ordered exponent patterns through least prime 587. The sole fixed point is 21.
```

Jaroslav Křížek posed the original conjecture. Exact computation and continuation by @DomTheDeveloper. Research priority is unestablished. [OEIS A245211](https://oeis.org/A245211)

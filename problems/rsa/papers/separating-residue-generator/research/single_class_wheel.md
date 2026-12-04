# The largest single congruence for a primitive weighted sum

Dom the Developer · December 2026

Take an odd semiprime $N=pq$ coprime to 6. The preliminary screen handles factors 2 and 3. Let $a,b$ be positive coprime weights and let $u=aq+bp$. Fix a modulus $M$ coprime to $N$. If all that is known locally is that $p$ is a unit and $pq\equiv N\pmod M$, the complete set of possible traces is the image of
$$
 t\longmapsto aN t^{-1}+bt,\qquad t\in(\mathbb Z/M\mathbb Z)^\times .
$$
When this image consists of one class, its value is $aN+b$ by evaluating at $t=1$.

**Theorem.** The image consists of one class exactly when $M$ divides
$$
 W=\gcd(8,2(3b-aN))\,3^{[3\mid aN+b]}.
$$
In particular $W$ divides 24. Stronger local information about $p$ or allowing multiple trace classes changes the problem.

**Proof.** Multiplying the difference from $aN+b$ by $t$ gives $(t-1)(bt-aN)$. The Chinese remainder theorem reduces the test for its vanishing on every unit to prime powers. At a prime $\ell\ge5$ at least three nonzero residues would have to be roots of a polynomial of degree at most two. The polynomial is nonzero because $\ell\nmid N$ and $a,b$ are coprime.

At 3 the only nontrivial unit to check is 2. Vanishing there is equivalent to $3\mid aN+b$. If this holds, $b$ is a unit modulo 3. At $t=4$, the value $3(4b-aN)$ is divisible by 3 only once, so 9 cannot occur. For $t=1+2k$, the polynomial equals
$$
 2(3b-aN)k+8b\binom{k}{2}.
$$
The gcd of all values is the gcd of these two coefficients, as the evaluations at $k=1,2$ show. When $b$ is odd the resulting 2-part is $\gcd(8,2(3b-aN))$. When $b$ is even, $aN$ is odd and the 2-part is exactly 2, giving the same formula. These necessary conditions are sufficient by the displayed identity and the Chinese remainder theorem.

For primitive classes modulo 24 (meaning $\gcd(a,b,24)=1$), the counts of $W=2,4,6,8,12,24$ respectively are $192,48,64,48,16,16$, independent of the residue of $N$ among units modulo 24. Indeed, among the three primitive parity patterns, two have opposite parities and give the 2-part 2. For the remaining odd-odd pattern the 2-part is equally often 4 and 8. At 3 precisely two of eight primitive pairs give $3\mid aN+b$. These factors are independent by CRT. The exact mean reciprocal modulus is $95/288$ for these classes. It describes the thinning of continuous trace lengths. The integral count of giant marks pays for at least one giant in each nonempty row.

## Sharing the baby marks

Let $D=\lfloor\sqrt{(N-1)/r}\rfloor$, $C=\lceil\sqrt{4abN}\rceil$ and $U=\lfloor\sqrt{4abN+D^2}\rfloor$. The oriented primitive construction guarantees a true row with $|aq-bp|\le D$, hence $C\le u\le U$. Compute the smallest $C'\ge C$ that equals $aN+b\bmod W$. A row with $C'>U$ is empty. Otherwise write
$$
 u=C'+W(jm+i), \quad 0\le i<m,
 \quad 0\le j\le \lfloor(U-C')/(Wm)\rfloor .
$$

For a public unit $\beta$, use the same $m$ baby marks $B_i=\beta^{24i}\bmod N$ for every row. The giant marks are
$$
 V_{a,b,j}=\beta^{(24/W)(aN+b-C')-24jm}\bmod N.
$$
At the true slot the exponent difference is $(24/W)(aN+b-u)$. Since $aN+b-u=(p-1)(aq-b)$, the two marks agree modulo $p$. A proper difference gcd is a valid factor. For global matches check $u^2-4abN$ and verify any resulting divisor. Raising a row base to a small power can turn a previous partial match into a global one; the discriminant case remains necessary.

Check $\gcd(N,(\beta^{24})^e-1)$ for $1\le e\le m$. A proper gcd gives a split. If a global identity occurs in these checks, the full driver falls back to the primitive search with its previously certified base. Otherwise the babies are pairwise distinct modulo each hidden prime, so unmatched giants may be processed in the original batched polynomial search. The number of extra multiplications and the power-of-24 factor are bounded constants for this construction. The complete deterministic complexity remains $\widetilde O(N^{1/5})$.

## Reproduction and related work

Run `python wheel_checks.py` with the primitive `collision_generator.py` and its companion modules in the same directory. Run `python single_class_wheel.py 319` for an N-only complete split. In the full 72-bit candidate menu with $r=m=19961$ and the original smaller-prime lower bound, the classic exact-clipped primitive menu has 72,494 giant marks and the congruence menu 68,379. Both retain 67,937 primitive slope labels. Solver timings and factor-stage counts can differ due to base-order probes, early witness discovery and memory allocation.

Harvey's [original weighted search](https://arxiv.org/abs/2010.05450) establishes the coverage lemma. [Harvey and Hittmeir](https://doi.org/10.1090/mcom/3708) use known residue classes and lattices to improve logarithmic factors. [Stănică's preprint](https://arxiv.org/abs/2611.06580) studies quadratic-image sieving with multiple classes. The maximality proved above concerns one congruence per original primitive weight pair, with the factor residue unconstrained among units. It gives no obstruction to sieving a union of classes or using additional arithmetic information.

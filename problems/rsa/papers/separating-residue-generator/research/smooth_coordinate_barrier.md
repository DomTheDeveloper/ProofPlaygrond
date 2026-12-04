# A fourth-root lower bound for the signed checkpoint and coordinate-window experiment

Dom the Developer · 3 December 2026

The measured generator uses two kinds of candidates. Its checkpoints emit the two coordinates of a norm-one point minus the identity. Its window tests equality in each scalar coordinate across fixed exponent marks. For this particular generator the probability of *every* kind of coordinate hit can be bounded, including accidental scalar coincidences.

**Theorem.** Fix $K>0$ and $\epsilon>0$. Take distinct primes $p,q$ uniformly in $[X,2X]$, let $N=pq$, and allow a public envelope whose prime divisors are at most $(\log X)^K$. Outside a set of prime pairs of density tending to zero, a fixed-$D=-1$ or fresh uniform-$D$ trial at any width $w\le N^{1/4-\epsilon}$ has success probability at most $N^{-2\epsilon+o(1)}+O(1/X)$. This includes setup gcds, checkpoints and full scalar-window tests. A polynomial in $\log N$ number of the stated trials still has success probability tending to zero. The result applies to these candidate streams and uniform point draws.

**Local coordinate lemma.** Work at an odd prime $r\nmid D$ in a quadratic splitting field. Choose $d$ with $d^2=D$. The map taking a norm-one $x+yT$ to $u=x+dy$ is injective on the norm-one group, since $x-dy=u^{-1}$. It gives
\[
 x_i=(u^i+u^{-i})/2,\qquad y_i=(u^i-u^{-i})/(2d).
\]
For distinct marks $0\le i<j\le w^2$, set $a=u^i$, $b=u^j$. Equality of the first scalar coordinates implies $(a-b)(1-1/(ab))=0$. Equality of the second implies $(a-b)(1+1/(ab))=0$. Thus $u^{j-i}=1$ or $u^{i+j}=\pm1$. In each case $\operatorname{ord}(u)\le4w^2$. A zero checkpoint coordinate means $x_i=1$ or $y_i=0$ relative to the identity. These force $u_i=1$ or $u_i=\pm1$, respectively. After the remaining prime-power blocks, the final local order is still at most two. If the computation stops when the global point becomes identity, the conceptual remaining blocks preserve that identity. Consequently *any* proper gcd during the checkpoint and window stages requires a local final order at most $4w^2$ on at least one side. The lemma also covers smaller widths that reuse that same point.

**Probability proof.** The [smooth-part and shifted-gcd density argument](smooth_signed_theorem.md) supplies, simultaneously for every sign and each prime on a density-one population, reduced ambient group sizes $A',C'\ge X^{1-o(1)}$. The upper bounds $A',C'\le 2X+1$ are immediate. One can also exclude twin-prime inputs from this population. There are at most two twin partners for each prime sampled, so their fraction is $O(\log X/X)$.

Before rejection of a global projected identity, uniform local norm-one components map under the public exponent and smooth envelope to uniform components in the two final cyclic images. Conditioning on a nonidentity before the smooth blocks multiplies event probabilities by at most two because the original projected ambient orders are unequal before dividing by their gcd and their reduced product is at least two. In a cyclic group of order $M$ the number of elements of order at most $T$ is
\[
 \sum_{h\mid M,\ h\le T}\varphi(h)\le T\tau(M).
\]
The standard bound $\tau(M)=M^{o(1)}$ is uniform here. Indeed for any $\delta>0$, $a+1\le\ell^{a\delta}$ for primes $\ell\ge 2^{1/\delta}$. For each of the finitely many smaller primes choose a finite constant bounding $(a+1)/\ell^{a\delta}$ for all exponents $a$. Multiplying yields $\tau(M)\le C_\delta M^\delta$.

Apply this bound to $M=A',C'$ with $T=4w^2$. The union over both primes after conditioning gives $O(w^2 X^{-1+o(1)})$. A uniform discriminant can give a proper gcd with probability $O(1/X)$, while $D=-1$ is a unit. At each uniform pair used in norm sampling the probability of a zero norm at a given local prime is at most $2/r$, by the two linear factors in the split case and the single zero vector in the field case. The expected number of trials before either an accepted projected point or a setup factor is bounded by an absolute constant, as in the original signed theorem. Thus all setup factors contribute $O(1/X)$. The uniform sampling law of a successful unit draw follows by restriction to the admissible units. Finally $N\asymp X^2$ and $w\le N^{1/4-\epsilon}$ give the displayed probability. A union bound handles polynomially many fresh draws, as well as each point tested repeatedly at smaller widths.

This argument bounds actual success probabilities. Polynomial evaluation and gcd aggregation can compress the scalar tests without changing which coordinate differences split. Alternative ways of creating residues, selecting the points, or testing other algebraic expressions require their own analysis.

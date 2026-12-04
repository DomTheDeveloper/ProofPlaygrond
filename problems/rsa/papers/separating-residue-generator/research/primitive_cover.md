# Coprime weighted slopes and an early complete phase for balanced inputs

Dom the Developer · 3 December 2026

Let $N=pq$ with primes $p<q$, and suppose the small-factor screen has established $p^2 r\ge N$. The public parameters $r,m$ are positive integers. The previous implementation enumerated every positive ordered pair $a,b$ with $ab\le r$. The new `primitive=True` option retains oriented coprime approximants and clips their giant-step ranges. The new `balanced_first=True` option tries a smaller first phase, then resumes with every eligible remaining denominator if needed. Both options retain a complete factor-or-prime decision through the ordinary driver. Full and capped searches can return different witnesses.

## Coverage theorem

Put $B=\sqrt{qr/p}$ and $t=p/q$. Dirichlet approximation with denominator at most $\lfloor B\rfloor$ gives $0\le a\le b\le B$ and $|a-bt|<1/B$. Positivity follows from $t\ge1/B$, so $a\ge1$. Also $ab < (p/q)B^2+1 = r+1$, so $ab\le r$, and $|aq-bp|<q/B=\sqrt{N/r}$. This is the approximant constructed in Harvey's proof of [Lemma 3.3](https://arxiv.org/pdf/2010.05450). Division of both weights by their gcd only decreases the denominator, product and absolute difference. Thus an oriented coprime true witness satisfies all three bounds.

Write $D=\lfloor\sqrt{\lfloor (N-1)/r\rfloor}\rfloor$. The strict inequality above gives $|aq-bp|\le D$. If the least factor belongs to a certified interval $P\le p\le Q$, evaluate the decreasing function $aN/x-bx$ at its endpoints. It follows that
$$
 \max\!\left(a,\left\lceil\frac{aN-DQ}{Q^2}\right\rceil\right)
 \le b\le
 \min\!\left(\lfloor r/a\rfloor,\left\lfloor\frac{aN+DP}{P^2}\right\rfloor\right).
$$
The public primitive-window default is $P=\lceil\sqrt{N/r}\rceil$ and $Q=\lfloor\sqrt{N-1}\rfloor$. The complete driver also uses the lower bound one beyond the integers exhausted by its small-factor block. Direct callers that supply a stronger lower bound must establish it separately for the same completeness guarantee.

For a remaining slope write $k=ab$, $C=\lceil\sqrt{4kN}\rceil$ and $U=\lfloor\sqrt{4kN+D^2}\rfloor$. The first equality below bounds the true integer mark, and the second gives a useful parity:
$$
 (aq+bp)^2=4kN+(aq-bp)^2,\qquad aq+bp\equiv a+b\pmod 2\quad(N\text{ odd}).
$$
Restrict $[C,U]$ to the required parity when testing whether the interval is empty. Retain giant marks $j=0,\ldots,\lfloor(U'-C)/m\rfloor$, using the parity-adjusted upper endpoint $U'$. The original lower origin $C$ and public baby marks $0,\ldots,m-1$ are preserved. The true mark is covered. Every retained giant also meets Harvey's original strict bound: the difference between the real square roots is at most $D^2/(4\sqrt{kN}) < \sqrt{N}/(4r\sqrt k)$. The upper trace bound does not test every baby index's parity individually. Incidental collisions may occur outside the smaller menu.

## Balanced-first coverage and cost

When $q\le2p$, the guaranteed reduced denominator satisfies $b\le\lfloor\sqrt{2r}\rfloor$. Search all primitive slopes in this first denominator range before working on its disjoint complement. An input label or a predicted factor ratio is unnecessary. A miss in the first phase simply triggers the second. Since $a\le b\le\sqrt{2r}$ in phase one, the number of candidate weights is $O(r)$. The number of giant marks is at most
$$
 O\!\left(r+\frac{\sqrt N}{rm}
 (\sum_{j\le\sqrt{2r}}j^{-1/2})^2\right)
 =O\!\left(r+\frac{\sqrt N}{m\sqrt r}\right).
$$
This is $O(r)$ when $r=m=\lceil N^{1/5}\rceil$. The unrestricted ordered menu has $\Theta(r\log r)$ weight pairs before any early return. Search work includes modular arithmetic, preprocessing, product-tree costs, baby-order guards and the additional setup on a fallback. The general complete bit-cost exponent remains one fifth.

## Replay

The [coverage checks](primitive_cover_checks.py) use an independent nearest-numerator construction, then verify the public endpoints and canonical giant indices. There are 35,745 eligible $(p,q,r)$ cases at $p,q\le157$, $r\le60$, including 15,871 balanced cases. For every integer from 2 through 20,000 the balanced-first driver gives the correct factor-or-prime decision with routing enabled and disabled. The run on $1003=17\times59$ enters the second phase and splits it, while the prime $37$ requires both phases for a decision. The counts and full settings are in [primitive_cover_checks.json](primitive_cover_checks.json).

# Primitive slopes, balanced windows and a sharp real-cover bound

Dom the Developer · 3 December 2026

## A smaller complete dictionary

For positive primes $p<q$ with $N=pq$ and $p\ge\sqrt{N/r}$, let $\xi=p/q$, $B=\sqrt{rq/p}$ and $n=\lfloor B\rfloor$. The Dirichlet approximation used in [Harvey's proof of Lemma 3.3](https://arxiv.org/pdf/2010.05450) supplies $1\le b\le n$ and $0\le a\le b$ with $|b\xi-a|\le1/(n+1)<1/B$. Because $\xi\ge1/B$, $a$ is positive. The proof gives $ab<r+1$ and $|aq-bp|<\sqrt{N/r}$. Dividing $a,b$ by their gcd preserves this last strict inequality, orientation and denominator cap. The reduced pair thus has
\[
1\le a\le b,\quad \gcd(a,b)=1,\quad ab\le r,\quad b\le \sqrt{rq/p}.
\]
Its weighted sum $u=aq+bp$ obeys
\[
0\le u-2\sqrt{abN}
=\frac{(aq-bp)^2}{u+2\sqrt{abN}}
<\frac{\sqrt N}{4r\sqrt{ab}}.
\]
The integer sum lies in the original baby–giant window for the reduced weights. Checking the full oriented primitive dictionary preserves a true witness even when other rows have been removed. A restricted run can lose incidental collisions on the removed rows.

For the full dictionary, write $D(X)=\sum_{k\le X}\tau(k)$. For $X\ge1$ the oriented primitive count is exactly
\[
 P(X)=\tfrac12\left(1+\sum_{k\le X}2^{\omega(k)}\right).
\]
In a coprime ordered factorization each prime power of $k$ goes wholly into one side, and $(1,1)$ is the only fixed pair under interchange. Equivalently the full ordered coprime count is $\sum_{d\le\sqrt X}\mu(d)D(X/d^2)$. The elementary divisor estimate $D(X)=X\log X+O(X)$ follows by summing $\lfloor X/j\rfloor$. Absolute convergence of $\sum d^{-2}\log(2d)$ and $\sum\mu(d)/d^2=1/\zeta(2)$ gives $P(X)=3X\log X/\pi^2+O(X)$. Partial summation yields
\[
 \sum_{ab\le r}(ab)^{-1/2}=2\sqrt r\log r+O(\sqrt r)
\]
and the leading coefficient is multiplied by $3/\pi^2$ for oriented primitive pairs.

For the actual, rounded giant count, set $K_0=r$ and $K_j=\min(r,\lfloor(N-1)/(16r^2m^2j^2)\rfloor)$ for $j\ge1$. The all-pair count is $\sum_jD(K_j)$, and the oriented primitive count is $\sum_jP(K_j)$ with $P(0)=0$. As $r=m=\lceil N^{1/5}\rceil\to\infty$, $K_j/r\to1/(16j^2)$ for fixed $j\ge1$. The normalized summands are dominated by $O(1/j^2)$, so the leading constants multiplying $r\log r$ are respectively $1+\pi^2/96$ and $3/\pi^2+1/32$. The retained fraction of both row and giant counts tends to $3/\pi^2$, approximately 0.30396. These counts describe the menus before early termination, optional routing, or residue-class optimizations.

## A first phase for balanced inputs

Given $r,m$ and a chosen ratio cap $C\ge1$, consider only $b\le B_C=\lfloor\sqrt{Cr}\rfloor$ first. For $q\le Cp$, every surviving semiprime has a true witness in this phase. If it misses, continuing with the omitted oriented primitive pairs restores universality without knowing the ratio. At fixed $C$ the first phase uses at most $B_C(B_C+1)/2=O_C(r)$ rows and at most
\[
 B_C(B_C+1)/2+\sqrt N B_C/(2rm)
\]
giant marks. Indeed $\sum_{1\le a\le b\le B_C}1/\sqrt{ab}\le2B_C$. With $m=r\asymp N^{1/5}$ the mark count is $O_C(N^{1/5})$, in comparison to $\Theta(r\log r)$ in the exhaustive all-pair menu. This is a count of explicitly constructed marks; bit costs also include the arithmetic on the marks.

A sharper first pass applies for every integer $C>1$ without an extra restriction on $r$. Put $R=q/p$; the screen gives $R\le r$. The approximation $|a-b/R|<1/\sqrt{rR}$ implies $b<aR+\sqrt{R/r}\le Ca+1$ whenever $R\le C$. Thus $b\le Ca$ by integrality, and division by a common gcd preserves the inequality. The reduced witness lies in the wedge $a\le b\le Ca$. Within $ab\le r$ this already implies $b\le\sqrt{Cr}$. Enumerate the wedge first and retain the complementary primitive oriented slopes as the fallback. Alternatively, use the successive dyadic wedges $C=2,4,8,\ldots$, generating only the new rows in each round. For an actual ratio $R$ the search reaches at most $C<2\max(2,R)$; the cumulative row and giant counts are $O(r(1+\log R))$. For this estimate, for any product cap $Y$, the wedge count is $O(Y(1+\log C))$ uniformly in $C$: for $a\le\sqrt{Y/C}$ sum $Ca$, and then sum $Y/a$ up to $\sqrt Y$. If $C>Y$ the full $O(Y\log(2Y))$ count suffices. Sum over the giant-index product caps $K_j$ below to get the same bound for giants. The original all-pair menu has $\Theta(r\log r)$ giant marks at the default parameters.

The number of primitive wedge pairs with $ab\le X$ is $W_C(X)\sim (3\log C/\pi^2)X$. Before imposing coprimality the scaled lattice region $0<u\le v\le Cu$, $uv\le1$ is bounded and Jordan measurable; its area is $\log(C)/2$ by integrating over $v/u$ (Jacobian $u$). The count is bounded by a constant times $X$ for $X\ge1$. Möbius inversion and dominated convergence give the primitive lattice density $1/\zeta(2)$. The sum $\sum_jW_C(K_j)$ consequently has leading term $(3\log C/\pi^2)(1+\pi^2/96)r$ at default parameters. For $C=2$ these constants are about $0.21069r$ rows and $0.23235r$ giant marks. This is an asymptotic logarithmic improvement in the explicitly required first-phase marks for the balanced family. It does not establish a smaller power exponent for general factoring.

## Arbitrary public dictionaries and arbitrary offsets

Fix $N>0$. Parameterize the real balanced arc by $t=\log(p/q)\in[-\log2,0]$ with $pq=N$. For positive integer $(a,b)$,
\[
 f_{a,b}(t)=aq+bp=2A\cosh((t-s)/2),\quad A=\sqrt{abN},\quad s=\log(a/b).
\]
A menu may depend on $N$. Give each distinct positive weight pair $k_{a,b}\ge1$ giant labels; each label tests at most $m$ weighted-sum bins of length one, at arbitrary real positions. Write $K=\sum k_{a,b}$, $S$ for number of distinct pairs and $W=m+K$. Duplicate intervals only decrease coverage. For a single row's union of length $H$, the full-line inverse density is $4/\sqrt{u^2-4A^2}$ on $u>2A$. It decreases. Integrating it over the lowest possible interval of length $H$ therefore maximizes preimage measure and gives $4\operatorname{arcosh}(1+H/(2A))\le4\sqrt{H/A}$.

Split near rows by $1/4\le a/b\le2$. A near pair contributes at most $2/b$ to $\sum(ab)^{-1/2}$. Each $b$ admits at most $2b$ choices of $a$, so denominators $b\le\sqrt S$ contribute at most $4\sqrt S$. The remaining at most $S$ rows contribute at most $2\sqrt S$. By Cauchy–Schwarz, the total near preimage length is bounded by $4\sqrt6 N^{-1/4}\sqrt m K^{3/4}$. For a far row, $|t-s|\ge\log2$ on the arc, so $|f'|\ge\sqrt N/(2\sqrt2)$ and the row is monotone. All far rows contribute at most $2\sqrt2 mK/\sqrt N$. Consequently
\[
 |\mathrm{covered}|\le 4\sqrt6 N^{-1/4}\sqrt m K^{3/4}
                   +2\sqrt2 N^{-1/2}mK.
\]
Covering a fixed positive length entails $W=\Omega(N^{1/5})$. This lower bound concerns coverage of the full continuum in the stated dictionary model. It leaves room for a public-input selector that only hits prime pairs, an accidental modular collision or a different cost model.

This order is attainable in the continuum model. Apply the same Dirichlet argument pointwise to positive real $p,q$ with $pq=N$ and $q\le2p$, handling $p=q$ by $a=b=1$. It uses the same integer weights and the proof of $ab\le r$ is unchanged. Start each row's bins at $\lfloor2\sqrt{abN}\rfloor$, and cover through the original upper endpoint, allowing one extra unit for rounding. With $C=2$, $r=m=\lceil N^{1/5}\rceil$ and $N$ large enough to ensure $r\ge2$, the preceding first-phase count is $O(r)$. Each consecutive group of $m$ bins costs one giant label. Thus the optimal scale for covering the entire balanced real arc in this model is $\Theta(N^{1/5})$. The original integer search can round the center upward because its desired sum is an integer.

## Fixed small dictionaries on ordinary prime pairs

For comparison fix a single dictionary of $K$ distinct oriented pairs for an entire prime-size band, independent of the actual product. Take $p,q\in[X,2X]$ and $R=X^{2/5}$, so the default $r,m$ are within constant factors of $R$. If a true integer sum occurs in a full block, the excess over $2\sqrt{abN}$ is $O(X/(R\sqrt{ab})+m)=O(X/(R\sqrt{ab}))$ since $ab\le r$. The predecessor identity now gives $|aq-bp|=O(X/\sqrt R)$ even including padding of the last baby block. For fixed $q$, the number of possible integer $p$ is $O(X/(b\sqrt R)+1)$. There are at most $b$ numerators per denominator, whence $\sum 1/b=O(\sqrt K)$. Summing and dividing by the $\asymp X^2/(\log X)^2$ distinct prime pairs in the band gives a true-sum hit probability
\[
 O((\log X)^2(\sqrt{K/R}+K/X)).
\]
This rules out a fixed polylogarithmic dictionary as a high-coverage true-sum method in this distribution. A dictionary chosen separately for each $N$ is outside this prime-pair counting argument.

# Prime-Product Rows, Square Forms, and Exact Midpoint Counts

Dom the Developer · November 2026

**Abstract.** A horizontal slice of the prime-product triangle contains exact vertices and rational crossings. We derive their regional erasure formulas, relate the true half-sum to a divisor prefix, and count levels that pass a fixed family of local square tests on RSA-2048. Under a 1,024-bit factor-width hypothesis, the lower half contains between 49.999996 and 50.000004 percent of the surviving levels. A single residue class supplies witnesses in every cell through 42 midpoint splits. Three structured 2,048-bit controls and square-form experiments illustrate the distinction between recognizing a productive level and locating it.

## Two orders on the same products

Write $P_j$ for the $j$-th prime, starting with $P_1=2$. The $r$-th prime labels the row containing its products with $P_1,\ldots,P_{r-1}$. Each rising row is a tooth. A segment joining the end of one row to the beginning of the next would introduce crossings with no interpretation as interpolated prime products. We use only within-row edges. The first term in our indexing is $f(1)=6$. The catalogue offset for A339116 is 2, so its OEIS argument is $i+1$ [1].

$$
\begin{aligned} H_j&=j(j+1)/2, & i(r,c)&=H_{r-2}+c,\\ f(i(r,c))&=P_rP_c, &1&\le c<r.\end{aligned}
$$

Row $r$ ends at $H_{r-1}$ and at height $P_rP_{r-1}$. Subtracting the column rank from $r-1$ gives its depth below the tip. At $N=91$ the coordinates are $(6,4)$, giving $i=14$. At $187$ they are $(7,5)$, giving $i=20$. For a squarefree semiprime with smaller factor $q$ and larger factor $p$, the exact inverse uses $r=\pi(p)$ and $c=\pi(q)$. The fundamental theorem of arithmetic makes this inverse single-valued on the integer vertices. An interpolated horizontal slice can have several rational indices.

$$
\#\{P_jP_r\le x:j<r\}=\sum_{P_j^2<x}\bigl(\pi(\lfloor x/P_j\rfloor)-j\bigr).
$$

For each smaller prime $P_j$, admissible partners have ranks $j+1,\ldots,\pi(\lfloor x/P_j\rfloor)$. This counts the elements of A006881 through $x$, giving their rank in increasing numerical order. Row order and numerical order first disagree on the placements of 14 and 15. A006094 gives the tips, A090076 the preceding diagonal, and A339194 the row sums. The fixed-column, indexing and factor-rank sequences are catalogued in the companion OEIS table [1].

## Erasing intervals of white crossings

Fix a row prime $P$ and adjacent smaller primes $a<b$. In three coordinates the product surface has $z=Pq$. Fixing $z=N$ gives the hyperbola $q=N/P$. On a single edge write $q=a+t(b-a)$. A white crossing lies in its open interior. A black vertex lies at an endpoint and is recorded once using $(0,0)$. Earlier slots in the array may have no crossing at this height.

$$
\begin{aligned} L&=N-Pa,& R&=Pb-N,\\ L+R&=P(b-a),&t&=\frac{L}{L+R}.\end{aligned}
$$

The crossing index is its starting slot plus $t$. When $N$ rises by $h$ without crossing an endpoint, the distances become $(L+h,R-h)$. If $j=\lfloor N/P\rfloor$, the formula $L=(N\bmod P)+P(j-a)$ includes skipped composite columns. For $N=187,\ P=19$, division gives $j=9$, remainder 16 and $a=7$. The extra two steps give $L=54$.

$$
\max\{b+1,\lfloor N/b\rfloor+1\}\le P\le\lfloor(N-1)/a\rfloor.
$$

This integer wedge follows by solving $Pa<N<Pb$ with $P>b$. It erases that entire range of eligible row primes at a fixed height. For an entire vertical strip $N_0\le N\le N_1$, the sufficient and necessary open-edge test is $Pa<N_0$ and $N_1<Pb$. On a row the total number of integer crossing heights is $P(P_{r-1}-2)+1$. Across the first $j$ rising rows, subtract $H_j$ black vertices from the sum of the row totals to obtain the white count.

| Row prime | Slot | $187:(L,R)$ | $191:(L,R)$ |
| --- | --- | --- | --- |
| 17 | 20 | (0,0) | (4,30) |
| 19 | 25 | (54,22) | (58,18) |
| 23 | 32 | (26,66) | (30,62) |
| 29 | 39 | (42,16) | (46,12) |
| 31 | 48 | (32,30) | (36,26) |

The table reproduces all crossings in the pictured ten teeth. Extending the range gives eighteen crossings at each height. The complete CSV enumerates every eligible tooth, with exact rational indices. The rise of tip heights permits a binary search for the first eligible row. Locating the integer vertex among all eligible rows requires another predicate.

## The half-sum parabola and weighted levels

In the remaining sections take $p<q$ distinct odd primes, $N=pq,\ m=(p+q)/2,\ d=(q-p)/2$, and $s=\lfloor\sqrt N\rfloor$. The sign convention makes $d>0$. Rotating the factor coordinates gives $m^2-d^2=N$. At level $x$, the depth is $D(x)=x^2-N$. A true half-sum gives the integer square $d^2$.

$$
m-\sqrt N=\frac{d^2}{m+\sqrt N}=\frac{(\sqrt q-\sqrt p)^2}{2}.
$$

Fermat probes the integers $s+1,\ldots,m$, so the number of probes is $m-s$. The first probe works precisely when $d^2\le 2s$. Indeed $d^2\le2s$ places $m^2=N+d^2$ strictly between $s^2$ and $(s+2)^2$. Conversely $m=s+1$ gives $d^2\le2s$. More generally, for integer $H\ge1$ it takes at most $H$ probes exactly when $d<H+\sqrt{2Hp}$, by squaring $p+d-H<\sqrt{p(p+2d)}$ on the range where its left side is nonnegative.

$$
(ap+bq)^2-4abN=(ap-bq)^2.
$$

This identity moves close ratios to a weighted level. Its hypotheses include the choice of useful weights and the cost of finding that level. A band $[a,b]$ known to contain a factor yields the ratio estimate $\max(ab/N,N/(ab))$ within multiplicative factor $b/a$. Indeed centering the factor at $\sqrt{ab}$ incurs at most half the log-band width, doubling gives the log-ratio error, and taking absolute values cannot increase it. A learned band supplies information about the generator. Its width and transfer rate must be measured on independent products.

Three full-width constructed inputs ending in 64683011, 44921911 and 42526509 reach their true center on the first probe. In base $M=2^{1024}$ put $p=M-a,\ q=M-b,\ N=Mu+v,\ ab=Mj+v$. Expansion gives $a+b=M-u+j$ and $j=M+u-2m$. When $0\le j\le M+u-2\lceil\sqrt N\rceil=0$, the sum and product of $a,b$ are known. These examples obey that condition. The fixed data file records exact integers for multiplication checks. Case 21 and the published challenge are distinct integers.

## Square forms and square congruences

A square form supplies a different use for the parabola [2]. Write $D=kN,\ s=\lfloor\sqrt D\rfloor$. With adjacent denominators $U,Q$, numerator $P$ and $b=\lfloor(s+P)/Q\rfloor$, one update gives $P'=bQ-P$ and $Q'=U+2bP-b^2Q$. Thus $QQ'=D-(P')^2$ when $UQ=D-P^2$. After a tested square $Q=t^2$, the reverse seed is $h=s-((s-P)\bmod t),\ V=(D-h^2)/t$.

$$
\begin{aligned} F(X,Y)&=QX^2+2PXY-UY^2,\\ F'(y,x+by)&=-F(x,y).\end{aligned}
$$

On a productive unweighted reverse walk with $p<q<2p$, the terminal lines have $P=p$, $Q=cp$, $c\in\{1,2\}$. At symmetry $Q\mid2P$, and a proper common divisor forces $p\mid P$. The range $0<P\le s<2p,\ s<q$ forces $P=p$. If the preceding denominator contained $p$ and $Q$ did not, its preceding numerator would already have equalled $p$ at symmetry. The small initial square root $t<p$ excludes this at the first state. The reverse notebook supplies the full argument, the weighted case and the boundary conditions.

$$
p(y+cx)^2-qy^2=(-1)^jct.
$$

Here $j$ counts the terminal reverse update and $(x,y)$ starts at $(0,1)$ and changes to $(y,x+by)$ on an ordinary move. The signed relative error of $(1+cx/y)^2$ as an estimate of $q/p$ is $(-1)^jct/(qy^2)$. In particular $L=y+cx$ and $L^2>2ct$ suffice for $y\sqrt N/L$ to round to $p$ on that productive occurrence. At $19897=101\cdot197$ the identity reads $49\cdot101-25\cdot197=24$, and $49>48$. An unproductive square can have the same public next digit. The notebooks exhibit both outcomes at $703$.

![Prime ratios in the depth-two study](../../artifacts/tooth-midpoint/reverse-strips.png)

Prime ratios in the finite depth-two census. The two curves have ordinates $(1+c/b)^2$, with $c=1,2$. The observed one-sided errors use the terminal state of a productive walk.

The unit-multiplier first-forward, first-reverse shortcut has the stricter balanced-pair criterion $d^2\le s$. It succeeds on 17,810 of the 340,302 pairs with $q\le10{,}000$ and $p<q<2p$. The first Fermat probe alone succeeds on 7,491 more. At any productive first reverse step the necessary band is $0<\sqrt{kN}-h<t$, where $h$ is a multiple of a factor $f$. Equivalently, writing $h=jf$, it gives $0<1-jf/\sqrt{kN}<\sqrt2/(kN)^{1/4}$. The 21-multiplier probability bounds in the notebooks condition on independent uniform 1,024-bit primes of distinct value and a 2,048-bit product.

The quadratic sieve collects smooth values of $x^2-kN$ [3]. An even sum of exponent vectors modulo two gives a square product. Matching two partials with the same leftover $\ell$ contributes $\ell^2 uv$. Multiplying the congruences gives $X^2\equiv Y^2\bmod N$, and $\gcd(X-Y,N)$ is informative when it is strictly between 1 and $N$. Producing a useful dependency and verifying a supplied dependency have separate costs. The recorded classroom timing table measures specific integer inputs. For example, take $N=77$. The values at 10 and 13 are $23$ and $92=4\cdot23$. Their product is $46^2$, so $130^2\equiv46^2\bmod77$ and $\gcd(130-46,77)=7$.

## An exact prefix for binary search

Assume $T\ge\lceil\sqrt N\rceil$, and set $A=\max(2,T-\lfloor\sqrt{T^2-N}\rfloor)$, $B=\lfloor\sqrt N\rfloor$. A proper divisor $u\le B$ satisfies $u+N/u\le2T$ exactly when $(T-u)^2\le T^2-N$. The smaller prime is the only proper divisor up to $B$ for a product of two distinct primes.

$$
C_N(T)=\sum_{u=A}^{B}\left(\left\lfloor\frac Nu\right\rfloor-\left\lfloor\frac{N-1}{u}\right\rfloor\right).
$$

For an integer $T\ge0$ with $T^2<N$, set $C_N(T)=0$. This extends the formula to every nonnegative threshold with the same half-sum indicator. The summand counts a multiple in the singleton interval $(N-1,N]$. Consequently $C_N(T)=[p+q\le2T]$. Repeated midpoint queries recover the half-sum in at most $k$ queries on an interval with $2^k$ levels. Producing one exact answer is the unpriced operation in that query bound. At the first RSA-2048 midpoint, direct evaluation has $1.3376119655\times10^{307}$ terms. The Python script evaluates this identity at 4,907 thresholds on 45 small labeled semiprimes.

## Prime-power tests and their finite-interval error

For the published RSA-2048 modulus [4], $N\equiv5\bmod32$. Testing $x^2-N$ at every power of 2 leaves precisely $x\equiv3,13\bmod16$. The finite test modulo 32 gives necessity. For sufficiency write $x^2-N=4+32v$. The substitution $y=2(1+4u)$ reduces the problem to $u+2u^2=v$ over the 2-adic integers. Its odd derivative yields one lift at each exponent. The Lean development proves this by induction.

At an odd prime $r\nmid N$, put $\chi=(N\mid r)$. The congruence $(x-y)(x+y)=N\bmod r$ has $r-1$ solutions because its first factor may be any unit. Of these, $1+\chi$ have $y=0$, and the remaining solutions pair $y$ with $-y$. Thus $u_r=(r-2-\chi)/2$ row residues give nonzero squares. Each lifts at every exponent by the unit derivative [5]. The first-power filter also accepts the $1+\chi$ zeros.

$$
\delta_r=\begin{cases}(r-1)/(2r), &\chi=-1,\\ (r-3)/(2r)+1/[r(r+1)], &\chi=1.\end{cases}
$$

For $\chi=1$ there are two simple roots of $x^2=N\bmod r$. At either root the derivative $2x$ is invertible, so each prescribed multiple of $r$ has one preimage in that root class at any finite precision. For each $j\ge1$, exactly $r-1$ classes modulo $r^{2j+1}$ have valuation $2j$ and nonzero square leading unit. Summing their densities gives $1/[r(r+1)]$. This denominator matters when estimating how much extra information comes from higher powers.

Cut the series after $K$ layers. The retained singular classes have total density $(1-r^{-2K})/[r(r+1)]$. Adding both roots modulo $r^{2K+2}$ gives a covering superset with an additional density $2/r^{2K+2}$. A progression of modulus $M$ contributes between $L/M-1$ and $L/M+1$ integer points to an interval of length $L$. Products of local progressions combine by the Chinese remainder theorem. Group by the number of singular primes, take the strongest lower and upper endpoints for each group over $K=0,1,2,3,4$, then sum. This controls the endpoint error on the actual finite interval.

## The published 2,048-bit midpoint

Assume the two odd factors have 1,024 bits and set $U=2^{1024}-1$. The larger factor is at most $U$, and $z+N/z$ increases for $z\ge\sqrt N$. Hence the candidate half-sums are bounded by $\lfloor\sqrt N\rfloor+1$ and $\lfloor(U^2+N)/(2U)\rfloor$. The interval has approximately $1.2309123059\times10^{306}$ integer levels. Both halves were counted in integer arithmetic. Of 125 odd primes through 701, 58 split and 67 have $\chi=-1$.

| Quantity | Certified bound or value |
| --- | --- |
| Lower half survivors | $[1.41567049,1.41567073]\,10^{266}$ |
| Upper half survivors | $[1.41567049,1.41567073]\,10^{266}$ |
| Lower share | $[49.999996,50.000004]%$ |
| Occupied equal-bisection cells | All $2^{42}$ at depth 42 |
| False witness depths mod 709 | 440 and 101 |

One common regular residue modulo $W=16\prod_{3\le r\le701,\ r\ {\rm prime}}r$ recurs in every block of $W$ integers. The period has 974 bits. Every interval after 42 midpoint splits has at least that length. One false witness on either side of the initial midpoint passes every prime power through base 701. The next prime 709 rejects both. The artifact records their full integers and the exact bounds. The reported share measures the sizes of the candidate sets. It does not assign a probability to the position of the genuine half-sum.

## What would constitute a faster result

A uniform classical prefix theorem must specify a bit-machine, a single program and a polynomial budget in the input bit length that covers every admissible product and threshold. A weighted version must bound the cost of producing its list, the list length and the distance from each predicted starting level to a useful hit. The Lean file declares both properties as open propositions. Verifying a supplied factor, a square dependency or a fitted line can be cheap even when obtaining it dominates the calculation. No bound on finding the prime pair of RSA-2048 follows from the finite counts.

The companion claim register gives Lean names, exact finite witnesses and the conditions of the statistical observations. Its entries distinguish an algebraic identity, a certified arithmetic evaluation, a sampling-law bound and an empirical observation. In particular, the reported AUCs and the original runtime table are retained as historical measurements. The claimed exact square-root correction from the Riemann hypothesis supplies no premise to the formulas above.

## References

1. OEIS Foundation, “A339116, triangle of squarefree semiprimes,” and “A006881, squarefree semiprimes.” [Source](https://oeis.org/A339116).
2. J. E. Gower and S. S. Wagstaff, Jr., “Square form factorization,” Mathematics of Computation, vol. 77, pp. 551–588, 2008. [Source](https://doi.org/10.1090/S0025-5718-07-02010-8).
3. C. Pomerance, “The quadratic sieve factoring algorithm,” Advances in Cryptology — EUROCRYPT ’84, LNCS 209, pp. 169–182, 1985. [Source](https://math.dartmouth.edu/~carlp/PDF/paper52.pdf).
4. RSA Laboratories, “RSA-2048,” RSA Factoring Challenge, public challenge integer, reproduced by MysteryTwister. [Source](https://dev.mysterytwister.org/media/challenges/pdf/mtc3-rsa-38-en.pdf).
5. K. Conrad, “Hensel’s Lemma,” Theorems 2.1 and 4.5. [Source](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf).
6. J. B. Rosser and L. Schoenfeld, “Approximate formulas for some functions of prime numbers,” Illinois Journal of Mathematics, vol. 6, pp. 64–94, 1962. [Source](https://doi.org/10.1215/ijm/1255631807).

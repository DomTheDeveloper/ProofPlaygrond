# What the product and one observation determine

Let $N=pq$ with ordered distinct primes $p>q$. The original catalogue asks whether the value $v=f(p,q)$ identifies the pair by itself. In a factoring problem the decoder already has $N$. The computational question is whether a uniform algorithm can recover the pair efficiently from $(N,v)$, and the cost of obtaining $v$ from $N$. Every product already identifies its pair by unique factorization, so counting distinct $(N,v)$ on a finite sample cannot answer this question.

For example, $(37,29)$ and $(41,23)$ both give $p^2+q^2=2210$. Their products are $1073$ and $943$. Since $p+q=\sqrt{2210+2N}$, the corresponding sums are $66$ and $64$. Taking the roots of $X^2-(p+q)X+N$ recovers each pair. This is how a visibly lossy column can make recovery easy when its exact value is supplied.

## Which polynomial observations suffice?

**Theorem 1.** Fix $F\in\mathbb Z[X,Y]$. If $F\in\mathbb Z[XY]$, its value is an ordinary polynomial in the product. Otherwise, on ordered distinct-prime semiprimes, obtaining the exact integer $F(p,q)$ from $N$ is equivalent under deterministic polynomial-time reductions to factoring $N$. This holds without a balance assumption.

**Proof.** Collect like monomials, write $F=\sum c_{ij}X^iY^j$, and let $d$ be its total degree. Restrict $F$ to the curve $XY=T$ and collect terms of equal exponent of $X$:

$$
F(X,T/X)=\sum_k A_k(T)X^k,\qquad A_k(T)=\sum_{i-j=k}c_{ij}T^j .
$$

If every off-diagonal $A_k$ vanishes identically, all surviving monomials have $i=j$, which gives the first case. Otherwise fix $k\ne0$ with $A_k\ne0$. For an input $N$ with $A_k(N)\ne0$ and a supplied $v=F(p,q)$, form

$$
H(X)=X^d\bigl(F(X,N/X)-v\bigr)\in\mathbb Z[X].
$$

The off-diagonal coefficient makes $H$ nonzero for every $v$, and $H(p)=0$. Its degree is at most $2d$. Its coefficients, including $v$, have $O_F(1+\log N)$ bits. Factor $H$ over the rationals and inspect its linear factors. At least one integer root $x$ satisfies $1<x<N$ and divides $N$. The ordered factors follow from $x$ and $N/x$. Rational polynomial factorization has deterministic polynomial bit complexity. [Lenstra, Lenstra and Lovász, 1982](https://doi.org/10.1007/BF01457454)

There are only finitely many remaining positive $N$. Indeed, if $A_k(T)=T^j(c+TB(T))$ with $c\ne0$, any positive integer zero divides $c$. For these inputs trial division costs a constant depending only on the fixed $F$. For example, $(XY-35)(X-Y)$ is identically zero on the curve $XY=35$. Conversely, once the factors are given, evaluating the fixed polynomial is polynomial-time. This proves both reductions. The theorem makes no uniform complexity assertion for increasing degrees encoded by short circuits.

The same argument covers a fixed rational function $A/B$ at inputs where it is defined and its exact rational value is supplied. After substitution and a common clearing of powers of $X$, write its numerator and denominator as polynomials in $X$ with coefficients in $\mathbb Q[T]$. If their coefficient vectors are proportional over $\mathbb Q(T)$, the ratio depends on the product alone. Otherwise a nonzero two-by-two minor stays nonzero away from finitely many $T$. At such $N$, the cleared numerator minus the supplied ratio times the denominator gives a nonzero polynomial with root $p$. This applies to the exact ratio $p/q$.

There is also a normal form using the hidden sum $S=p+q$. Divide $F(X,S-X)$ by the monic quadratic $X^2-SX+N$ over $\mathbb Z[S,N]$. The remainder has degree at most one in $X$, giving $F(p,q)=A(S,N)+pB(S,N)$. For instance $p^2q=Np$, and $p^3+q^3=S^3-3NS$. The power sums obey $T_0=2$, $T_1=S$, $T_k=ST_{k-1}-NT_{k-2}$. For an arbitrary function the substitution $p,q=(S\pm\sqrt{S^2-4N})/2$ expresses it in terms of $S,N$. Computing $S$ from $N$ already recovers the pair.

### Four families in the generator

In the table $v$ is the displayed value and the two inputs to the decoder are $N,v$. Each equation has $X=p$ as a root. Its nonzero leading coefficient removes the need to handle exceptional products for these families.

| Observation | Equation or recovery | Lossless from $v$ alone on the 20,095 pairs |
| --- | --- | ---: |
| $ap+bq$ | $aX^2-vX+bN=0$ | 0 / 1,000 |
| $ap^2+bq^2$ | $aX^4-vX^2+bN^2=0$ | 0 / 1,000 |
| $aN+b(p-q)$ | $h=(v-aN)/b$, then $X^2-hX-N=0$ | 179 / 1,000 |
| $ap^2+bq$ | $aX^3-vX+bN=0$ | 1,000 / 1,000 |

Thus the 1,000 mixed rows all give exactly the gap once the known product term is subtracted. The wider collision witnesses disprove recovery from the value alone for all 179 initially lossless mixed rows. With $N$ supplied, every mixed row still gives the gap. The 1,000 square packings also decode from the value alone under the generator's coefficient condition. Their square-shell geometry has a classical analogue in the Rosenberg–Strong pairing function. [Collision witnesses](../../artifacts/pq-function-map/wider-checks.csv) · [Szudzik, Corollary 3.4](https://arxiv.org/abs/1706.04129)

## How much precision survives rounding?

**Theorem 2.** Fix positive integers $a,b$ and suppose $q<p\le2q$. If $N$ and the single integer $r=\lfloor\sqrt{ap^2+bq^2}\rfloor$ are given, the factors can be recovered in deterministic time polynomial in $\log N$.

**Proof.** Put $T=ap^2+bq^2$, $U=(r+1)^2$ and $K=2\sqrt{ab}\,N$. Then $T\ge K$ and $0<U-T\le2r+1$. Since $\sqrt{T+K}=\sqrt a\,p+\sqrt b\,q$ and $\sqrt{T-K}=|\sqrt a\,p-\sqrt b\,q|$, one of the two signs gives

$$
p=x_\pm(T),\qquad x_\pm(t)=
\frac{\sqrt{t+K}\ \pm\sqrt{t-K}}{2\sqrt a}.
$$

For $y\ge x\ge0$, $\sqrt y-\sqrt x\le\sqrt{y-x}$. Apply this to both radicals with the chosen sign. Thus the larger prime lies within $\sqrt{(2r+1)/a}$ of one of the two computable centers $x_\pm(U)$. Balance gives $r^2\le (2a+b)N$, so each interval has width $O_{a,b}(N^{1/4})$. The floors of the centers can be computed exactly using

$$
x_\pm(U)=\sqrt{\frac{U\pm\sqrt{U^2-4abN^2}}{2a}}.
$$

Cover each interval by dyadic blocks of length $2^{\lfloor(\log_2N)/4\rfloor-2}$ for sufficiently large $N$. The number of blocks depends only on $a,b$. Within each block the high bits of $p$ are fixed. Since $p\ge\sqrt N$, the prefix has at least $\lceil(\log_2N)/4\rceil$ bits. Try the possible prefixes and verify the returned factors by multiplication. Coppersmith's known-high-bits theorem applies to the correct prefix. The finitely many small inputs can be handled directly. [Coppersmith, 1997, §11, Theorem 4](https://doi.org/10.1007/s001459900030)

**When $a>b$, exact rounding leaves only constantly many integer candidates.** For fixed $N$ define $g(x)=\sqrt{ax^2+bN^2/x^2}$. On $\sqrt N\le x\le\sqrt{2N}$,

$$
g'(x)=\frac{a-b(N/x^2)^2}{\sqrt{a+b(N/x^2)^2}}
\ \ge\ \frac{a-b}{\sqrt{a+b}}.
$$

Hence the interval where $r\le g(x)<r+1$ has width at most $\sqrt{a+b}/(a-b)$. The monotone inequalities can be tested by squaring and clearing the positive denominator. This case covers **724** of the 1,000 generated rounded norms. The other **276** have $a<b$, allowing a stationary point where $p/q=\sqrt{b/a}$. The two-interval proof covers that case as well. Every rounded row has collisions as a standalone observation on the original sample. The integer-center enclosure was checked on all **20,095,000** coefficient/pair combinations. These checks use the known factors to validate the geometric bound. The computational complexity conclusion uses Coppersmith's published theorem. [Per-coefficient audit](../../artifacts/pq-function-map/rounded-hints.csv)

For the concrete choice $(a,b)=(3,2)$, the exact floor leaves an interval of width at most $\sqrt5$, hence at most three integers. More generally an estimate of the norm with a certified additive error $O(N^{1/4})$ gives a factor interval of width $O(N^{1/4})$ by the same derivative bound. The preceding high-bits result then applies. An analogous precision target for a ratio estimate $\hat R>0$ follows from

$$
\left|p-\sqrt{N\hat R}\right|
=\frac{\sqrt N\,|p/q-\hat R|}{\sqrt{p/q}+\sqrt{\hat R}} .
$$

Absolute ratio error $O(N^{-1/4})$ therefore suffices on balanced inputs. Fixed six-decimal rounding has a fixed absolute-error guarantee, which does not imply that decreasing bound as $N$ grows. Sica previously used an approximation to a different symmetric observable, $\sigma_{1/2}(N)$, to estimate a prime factor. His stated information source is the factorization of neighboring integers. [Sica, 2021, §§3 and 7](https://doi.org/10.1515/jmc-2020-0078)

## What can we predict from the product alone?

For $(a,b)=(3,2)$, balance alone puts the norm between $\sqrt{5N}$ and $\sqrt{7N}$. This follows by writing its square as $N(3t+2/t)$ for $1\le t=p/q\le2$. We tested the integer midpoint $m=(\lfloor\sqrt{5N}\rfloor+\lfloor\sqrt{7N}\rfloor)\mathbin{\mathrm{div}}2$. Only the scoring step sees $p,q$. The four disjoint bands together contain every balanced pair with $q\ge5$ and $p<10{,}000$.

| Larger prime $p$ | Pairs | $\lvert m-r\rvert\le\lfloor N^{1/4}\rfloor$ | Share |
| --- | ---: | ---: | ---: |
| $p<500$ | 1,882 | 522 | 27.74% |
| $500\le p<2000$ | 18,213 | 2,208 | 12.12% |
| $2000\le p<5000$ | 79,575 | 5,598 | 7.03% |
| $5000\le p<10{,}000$ | 240,631 | 11,797 | 4.90% |

**A sharp limit for magnitude-based estimates.** Suppose a public estimate $H(N)$ satisfies $H(N)/\sqrt N\to c$ along all balanced distinct-prime semiprimes. For the rounded $(3,2)$ norm,

$$
\limsup_{\substack{N=pq\to\infty\\q<p\le2q}}
\frac{|H(N)-r|}{\sqrt N}
\ \ge\ \max\{\,|c-\sqrt5|,\ |c-\sqrt7|\,\}
\ \ge\ \frac{\sqrt7-\sqrt5}{2}.
$$

To see that both endpoints occur in the limit, let $q$ run through primes. For the first sequence take the next prime above $q$. For the second take the largest prime at most $2q$. The prime number theorem gives $p/q\to1$ and $p/q\to2$, respectively, since every fixed relative interval has primes for sufficiently large endpoints. Now $r/\sqrt N=\sqrt{3(p/q)+2/(p/q)}+O(N^{-1/2})$. Along the two sequences it tends to $\sqrt5$ and $\sqrt7$. Taking the larger error proves the bound. The tested integer midpoint attains equality for the optimal $c=(\sqrt5+\sqrt7)/2$, since the normalized target always lies between the endpoints up to rounding. This excludes every estimator with a single limiting normalized value from attaining a uniform $O(N^{1/4})$ error. An estimate that uses finer arithmetic structure of the individual product can fall outside this class. [Prime number theorem, NIST DLMF §27.12](https://dlmf.nist.gov/27.12)

The measured percentages concern this particular midpoint at the unit-constant threshold. They give no success-rate bound for other estimators or larger prime distributions. [Baseline data](../../artifacts/pq-function-map/hint-baseline.csv)

## What this contributes to factoring research

Of 10,000 expressions, 4,000 exact polynomial rows and 1,000 rounded norms now have proofs of recovery given the product and the observation. Another 1,000 rows are public remainders of $N$ and add no computational capability. The remaining 4,000 bitwise, digit-sum and predecessor-gcd rows retain their original measured statistics. Their general known-product recovery complexity is unclassified here. [Classification by template](../../artifacts/pq-function-map/hint-classes.csv)

The sum $p+q$ already gives the classical quadratic decoder. In particular $\varphi(N)=N+1-(p+q)$ and $\sigma(N)=N+1+(p+q)$ give immediate deterministic reductions on distinct-prime semiprimes. Bach, Miller and Shallit proved a broader randomized reduction for divisor sums of general integers. The polynomial and rounded-norm results here organize the generated observations by what they reveal and give a specific accuracy target. The polynomial root algorithm, the high-bits theorem and the general idea of using arithmetic hints are established prior work. [Bach, Miller and Shallit, 1986](https://doi.org/10.1137/0215083) · [Lenstra, Lenstra and Lovász](https://doi.org/10.1007/BF01457454) · [Coppersmith](https://doi.org/10.1007/s001459900030) · [Sica](https://doi.org/10.1515/jmc-2020-0078)

The remaining mathematical question is whether one can obtain such an estimate of $\sqrt{3p^2+2q^2}$ solely from $N$ in polynomial bit time on every balanced input. A factorer can evaluate the norm, and an estimator meeting the proved tolerance would give a factorer. We have supplied a reduction, a precision threshold and a measured baseline. No faster factoring algorithm from $N$ follows from the census. [Paper](paper.pdf) · [Reproduction instructions](../../code/pq-function-map/README.md) · [Formally checked algebra](../../lean/RSA/FunctionMap.lean)

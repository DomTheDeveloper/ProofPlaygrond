# Certified sawtooth decisions for balanced semiprimes

**Dom the Developer**  
Research conducted November 2026

**Abstract.** A prime-product sawtooth assigns one row to each possible larger prime factor. Bisection recovers that row if one can certify its presence in a specified half. We give the exact character-parity bit, show how independent analytic and algebraic regulator intervals can certify an integer relation, and give independently checkable certificates for three very wide empty intervals on a particular 2048-bit integer. A second test excludes that integer from eight reconstructed product curves at every rational parameter. We report which results used only the public product, which also used auxiliary products or a proposed residue, and how the experiments can be replayed. A first direction for the supplied integer remains open.

## The question posed by a tooth

Let $N=pq$ for distinct odd primes $q<p$ with the same bit length $b$. The row with larger prime $p_i$ lists its products with the preceding primes in increasing order. Its tip has height $p_i p_{i-1}$. Those tips increase with $i$, while products in different rows can cross the same height. The tip first reaching $N$ gives a lower bound on the true row. On an integer factor axis an initial bracket is

$$
L=\lfloor\sqrt N\rfloor+1,\qquad U=2^b-1.
$$

At $M=\lfloor(L+U)/2\rfloor$ a left answer means $p\in[L,M]$. The right child starts at $M+1$. Ordinal prime-row bisection uses a different midpoint. All numerical band centers below use integer factor values. An exact half-membership oracle takes at most $k$ calls when $U-L<2^k$. Induction proves the statement because each inclusive child has width less than $2^{k-1}$. An evaluator must charge the work of deciding the bit on every adaptive interval it visits.

Write $O(I)$ for the number of odd integers in $I\subseteq[L,U]$, and $\chi(n)=(4N/n)$ for the Kronecker symbol. For an odd $n$ the symbol is a Jacobi symbol, and it vanishes on even $n$. The whole bracket lies strictly between $q$ and $2q$. The only possible multiple of either prime in it is $p$. Each odd term is thus $1$ modulo two except for the possible zero at $p$. This proves

$$
{\bf1}_{p\in I}\equiv O(I)-\sum_{n\in I}\chi(n)\pmod 2.
$$

The same argument with integer weights $w(n)$ recovers $w(p){\bf1}_{p\in I}$ modulo two. The constant choice already suffices for search. A branch computed by exact interval products or a binomial residue is another implementation of the decision problem. None of these identities assigns a cheap cost to a query.

The signed Pascal residue $A_N(t)=[(-1)^t\binom{N-1}{t}]_N$ gives a second exact bit. Here $[\,]_N$ denotes the least nonnegative residue. For $t<q$, $q\le t<p$, and $p\le t<2q$, respectively, its values are $1$, $N+1-p$, and $N+1-p-q$. To see this, reduce row $N$ of Pascal’s triangle separately modulo $p$ and $q$. Lucas’s theorem leaves just the possible nonzero interior entries at columns $q$ and $p$ below $2q$. The Chinese remainder theorem gives their values $p$ and $q$ in row $N$ modulo $N$. Summing the signed recurrence for row $N-1$ subtracts these values at their respective odd columns. Consequently $A_N(t)$ is odd exactly when $t<p$.

In the archived membership study, four-way and two-way folded-binomial proxies predicted 4,006 and 4,163 first directions among 8,192 full-width examples. Always choosing the upper half scored 4,138. These counts concern those particular predictors and cohorts. The parity study also constructed all sixteen four-turn paths with matching specified observations, including the first 1,028 and last 448 product bits, the two recorded square-root floors, and the character signs at 30,720 selected arguments. A rule given just those shared observations attains at most one correct four-turn path on the uniform sixteen-member family. It can still examine other information in $N$.

## Evaluating the class number times the regulator

Let $d=mN>1$ be squarefree with $d\equiv3\pmod4$, and let $D=4d$. The ordinary class number $h$ and positive fundamental regulator $R$ satisfy

$$
T=hR=\frac{\sqrt D}{2}L(1,\chi_D)=\sqrt d\,L(1,\chi_D).
$$

Here $\chi_D$ is the primitive even quadratic character of fundamental discriminant $D$. Distinguish this field assumption from the parity formula, which directly uses the symbol $(4N/n)$. The field has two real places, no complex places, and two roots of unity. Substituting these invariants in the class number formula and using $\zeta_K(s)=\zeta(s)L(s,\chi_D)$ gives this normalization. The Lean specialization uses mathlib’s Dedekind residue formula and states the residue identification explicitly.

Set $z=\pi x^2/D$. Splitting the even theta transformation at its self-dual point yields $T=\sum_{n\ge1}\chi_D(n)w(n)$, where

$$
\begin{aligned}
w(x)&=\tfrac12\left[\frac{\sqrt D}{x}\operatorname{erfc}(\sqrt z)+E_1(z)\right]\\
    &=\int_1^\infty(1+v^{-1})e^{-zv^2}\,dv .
\end{aligned}
$$

The exponential integral is $E_1(z)=\int_z^\infty e^{-t}\,dt/t$. The Gaussian majorants of both special functions and $(M+j)^2\ge M^2+2Mj$ give a tail bounded by $\sqrt D\,e^{-z_M}/(2\sqrt\pi\,z_M^{3/2})$, with $z_M=\pi M^2/D$. For fixed absolute tolerance the implementation uses $O(\sqrt{D\log D})$ indices. The kernel count can be much smaller.

For a block $[a,a+H)$ and integer moment order $j$, compute

$$
S_j(a,H)=\sum_{a\le n<a+H}\chi_D(n)(n-a)^j.
$$

If $P(n)=\sum_{j<k}c_j(n-a)^j$, its signed block contribution is exactly $\sum_{j<k}c_j S_j$. In particular the coefficients of the two endpoint weights for a linear interpolant are $(HS_0-S_1)/H$ and $S_1/H$. Cauchy’s estimate on a disk of radius $x/4$ bounds the degree-$k-1$ interpolation remainder by $(2\sqrt D/a)(4H/a)^k$ per term. Summing these absolute errors and adding truncation and outward-rounding errors gives a rigorous interval. The alternative curvature bound $|w''(x)|\le8\sqrt D/x^3$ permits a certified early stop. Exact character work over the prescribed blocks remains a cost even when the number of weight evaluations is polynomial in the bit lengths.

For $N=667=23\cdot29$, the evaluator encloses $38.365198020146497\ldots$ and a midpoint gcd gives 23. For $N=16{,}080{,}091$, block interpolation changed the recorded runtime from 0.7445 s to 0.0701 s at the same requested tolerance. For $N=215{,}291{,}560{,}049{,}347$, 4,547 weight calls covered 66,226,033 character indices in 3.69 s, giving radius below 0.251. The independent small-input suite contained 156 comparisons. Historical timings refer to the original machine.

## Certifying the ratio and saturating a unit

Suppose independent certificates give $T=hR\in[A,B]$ and $U=kR\in[C,D']$ with positive integers $h,k$, and $0<r\le R$. For nonnegative integers $i,j$ with $j>0$, check the two strict inequalities

$$
-r<iA-jD',\qquad iB-jC<r.
$$

These imply $|(ih-jk)R|<R$. Since $ih-jk$ is an integer, $iT=jU$. This proof also explains why a numerical near-equality, by itself, does not certify a ratio. For the 48-bit example $|3T-U|<1<R$, so the narrow certified interval for $U/3$ transfers to $T$. Its initial width was $4.47\times10^{-139}$, and

$$
T=19{,}247{,}267.774627606447752905765798003\ldots .
$$

A later independent determination gave $h=2$, $k=6$ and the factors 13,156,357 and 16,364,071. For $N=53{,}554{,}836{,}153{,}536{,}339$, it gave $h=6$, $k=17{,}375{,}796$, thus $T/U=1/2{,}895{,}966$. This denominator exceeds the earlier search cutoff of 4,096. The newly regenerated endpoint differences give $-0.7500<3T-U<0.7501$ by outward decimal rounding. Both inputs to this check were recomputed from the integer. [Exact rational endpoints](../../artifacts/sawtooth-regulator/results/ratio-48.json). The first fresh eight-input 80-bit relation experiment certified a regulator multiple on seven and split four from their first relation. The later jump campaign certified all 21 recorded cases through 112 bits. The two campaigns used different budgets and methods.

A reduced principal ideal is represented by $(Q,P+\sqrt d)$. For a forward neighbor, put $a=\lfloor(\lfloor\sqrt d\rfloor+P)/Q\rfloor$, $P'=aQ-P$, and $QQ'=d-P'^2$. A multiplier $z+\sqrt d$ has normalized distance $\tfrac12\log|(z+\sqrt d)/(z-\sqrt d)|$. A baby table covers an arc of length $L_0$. When every giant stride is positive and shorter than $L_0$, the first stride crossing a period ends in $[R,R+L_0)$. Matching its reduced ideal to the baby table gives the period by subtracting the baby distance [11]. For compact relations $U=kR,V=lR$, certify $sU=rV$ with $\gcd(r,s)=1$. Bézout makes $U/r=V/s$ an integer multiple of $R$. Given a strict lower bound $b_0<R$, excluding every prime index up to the upper endpoint of $(U/r)/b_0$ certifies the fundamental unit. Norm $-1$ is impossible modulo four for these radicands.

Once $R\in[l,u]$ with $l>0$, the inequalities $A/u\le h\le B/l$ can isolate $h$. A further class-group witness can discard many candidates together. If an ideal class $x$ has $x^E\ne1$, its class number cannot divide $E$. Choosing $E$ as a common multiple of all surviving candidates missing a proposed divisor eliminates those candidates. The archive records an 80-bit case in which 93 candidates were reduced to $h=250$.

## Coarse analytic estimates, twists, and descent

The unconditional smoothing route uses
$V_X=\sum_{n\le X}(\chi_D(n)/n)(1-n/X)^2$. With
$C_s=\sum_{n<s}(1-n/s)\chi_D(n)$, the character Fourier transform and positivity of the Fejér kernel give $|C_s|\le\sqrt D/4$. The residual weights are $f_n=2/X-n/X^2$ through $X$ and $1/n$ above $X$. Their second differences are nonnegative, and $\sum_s s\,\Delta^2 f_s=2/X$. Two summations by parts give $|L(1,\chi_D)-V_X|\le\sqrt D/(2X)$. Exact finite triangle-inequality and scaling steps are part of the Lean project. The original derivation and directed grid implementation are in the regulator release.

For $X\le B^2$, an integer at most $X$ contains at most one prime factor larger than $B$, counted with multiplicity. Smooth contributions use the truncated generating series $\prod_{p\le B}(1-\chi_D(p)z^{k_p}/p)^{-1}$ with $k_p=\lfloor s\log_2 p\rfloor$. Grid distortion, recurrence rounding, the rough-prime term and the analytic tail each contribute a separate error. Balancing $B$ with $X/B$ at $X$ of order $\sqrt D$ gives a coarse prime range of order $D^{1/4}$, with logarithmic factors and precision requirements still to be charged.

A second route uses the explicit Belabas–Friedman prime-power approximation under its stated zero-location hypotheses [1]. Write $r=p^a$ and $f=\sum_{r<X}\chi_D(p)^a w_X(r)$. Below $X/9$ the weight is $1/(ar)$. Above it, the weight is $3(\log X-\sqrt{r/X}\log r)/(2ar\log(3X))$. Their explicit error $E(D,X)$ gives
$\sqrt d\,\exp(f-E)\le T\le\sqrt d\,\exp(f+E)$. With archived regulator intervals, cutoffs 4,096 and 65,536 identified 13 and 22 of 23 class numbers; the remaining case closed at 8,388,608. On number 15, $X=2^{20}$ gave an interval contained in $[7.48\times10^{307},1.42\times10^{308}]$ under the same hypotheses. An absolute width-one enclosure of $T$ requires an absolute $L$-width below $1/\sqrt d$, about $2^{-1024}/\sqrt m$ at this scale. High precision for a fixed character [2] does not supply a uniform bound in its growing conductor.

For odd squarefree $m$ coprime to a product of two distinct odd primes with $d=mN\equiv3\pmod4$, genus theory gives $g=2^{1+\omega(m)}\mid h$. Thus $T/g$ lies in the positive regulator lattice. Searching an interval of width $W$ for this period with babies and probes on a grid of comparable spacing costs on the order of $\sqrt W$ probes before navigation factors. Combining a prime cutoff cost $X$ and a probe scale $d^{1/4}X^{-1/4}$ gives the balance $X^5=d$ up to logarithmic factors [3]. In the separate twist-template route the classes of the auxiliary primes and their quadratic symbols impose local obstructions to unsuccessful midpoint norms. Ten unordered mod-eight classes suffice to organize the cases. For representative fields the Lean kernel checks 68 signed norm obstructions and ten proper midpoint gcds. The general small-auxiliary-prime bound uses the ERH hypothesis in Bach–Sorenson [4]. The width-one scalar remains a separate input to that reduction.

For fixed-field descent, if $s^2\equiv d\pmod r$, use the form

$$
\frac{\operatorname{Norm}(ru+(s-\sqrt d)v)}r
=ru^2+2suv+\frac{s^2-d}{r}v^2 .
$$

Its discriminant is $4d$ at every level. Partial-relation methods in real quadratic fields provide the computational setting [10]. For a quadratic defining polynomial $f=AX^2+BX+C$, one has $f'(t)^2=B^2-4AC+4Af(t)$. When $N$ is squarefree and divides both the discriminant and $f(t)$, it divides $f'(t)$ as well. This obstructs directly importing a simple-root construction at that modulus. Projecting higher-degree polynomials into $\mathbb Z[\sqrt d]$ preserves the two coefficients and the derivative congruence recorded in the proof catalogue. The examined 2026 multilevel-descent preprint estimates adaptive relation incidence while varying its defining polynomials [5]. Its stated expected $L_N[1/3,2.97]$ bound under Dirichlet GRH refers to its algorithm. A fixed prescribed field needs its own conditional incidence argument after each reachable history.

In the fixed-field experiments, 19 recorded descent runs include seven successful factor certificates on controls. Across the recorded large-input convergent and offset runs, 935 completed rows normalized to the same signed square class and root up to sign. A completed row can therefore supply no new split. The related continued-fraction test uses $pv^2-qa^2=s$, $s\in\{-2,-1,1,2\}$. The norm of a convergent $H_i/K_i$ satisfies $H_i^2-dK_i^2=(-1)^{i+1}Q_{i+1}$, which relates the numerator gcd to the next denominator gcd at primes dividing $N$. Nine deliberately structured 2048-bit products split within 66–276 ordinary convergent positions. Three independent controls and number 15 did not split in that study. Those nine witnesses are listed separately from the recovery cohorts below.

## Three unconditional interval certificates

For the particular number 15, take a midpoint $M$, a candidate divisor $p>0$ with $p^2\ge N$, and put $x=p-M$. Choose a polynomial $P(X)=\sum a_iX^i$ and an integer $e\ge1$. Expand $P(Y-M)=\sum b_jY^j$ and check $N^{e-j}\mid b_j$ for every $j<e$. It follows that $p^e\mid P(p-M)$, since each lower-degree term acquires the missing power of $p$ and each higher-degree term already contains it. For a proposed radius $B$, a second integer check is

$$
\left(\sum_i|a_i|B^i\right)^2<N^e .
$$

If $|x|\le B$, this gives $|P(x)|<p^e$. Therefore $P(x)=0$. Several qualifying polynomials can share this obligation. If their reductions have no common root modulo a small integer, every divisor in the band is excluded. Lattice reduction was used to discover the coefficients. A verifier only needs exact integer arithmetic [6].

At the first midpoint the exponent is 24 and one polynomial has degree 48. Its residues at $0,\ldots,12$ modulo 13 are $12,2,5,2,4,3,3,1,2,11,1,10,3$. None is zero. At the two child midpoints the polynomials have degree 24 and the common-root check uses modulus two. With all the original coefficients the three Lean theorems give

$$
\begin{aligned}
|p-M_{\rm root}|&>2^{500},\\
\min(|p-M_{\rm L}|,|p-M_{\rm R}|)&>2^{489}.
\end{aligned}
$$

The closed bands contain $2^{501}+1$, $2^{490}+1$ and $2^{490}+1$ integers. Both branches outside each band can survive. The hypotheses about $p$ in these three theorems are just positivity, divisibility and $N\le p^2$. Checking the coefficients requires neither the primality of $p$ nor a supplied factorization.

An exact short-window test works at any factor-value midpoint above the diagonal. Put $k(x)=ux+vN/x$. For $t=p-M$ the exact remainder is

$$
k(p)-k(M)=t(u-vN/M^2)+\frac{vN}{pM^2}\,t^2 .
$$

With $V=\lfloor N^{1/6}\rfloor$, an appropriate continued-fraction approximant has $v\le V$ and $|u-vN/M^2|\le1/V$. On $p,M\ge\sqrt N$ the quadratic coefficient is at most $1/V^2$. For $|t|\le V/2$ the total is at most $3/4$, so at most two consecutive integers can occur. Each level with $u>0$ reduces to a square test. The short interval is a genuine certified decision region; covering an arbitrary wide child requires many such regions at these widths.

## Weighted sums and residue information

For positive odd weights $u,v$, let $A=(up+vq)/2$ and $B=(up-vq)/2$. Then $A^2-uvN=B^2$, and $A-\sqrt{uvN}=(\sqrt{up}-\sqrt{vq})^2/2$. A successful level recovers $up=A+B$ and $vq=A-B$ up to sign choice. In a tangency range, $up^2-2Kp+vN\le0$ is equivalent to $(up-K)^2\le K^2-uvN$. This translates a tested range of levels into actual intervals of possible factor values [7].

A separate congruence applies if a residue $p\equiv a\pmod K$ is supplied, where $a$ is invertible modulo $K$. Put $G=\gcd(K,ua^2-vN)$. Expansion and multiplication by the units $p$ and $a$ give

$$
up+vq\equiv ua+vNa^{-1}\pmod {KG}.
$$

Three earlier examples yielded $K=3{,}936{,}092{,}160$ and $a=3{,}301$. This rule recovered 13 held-out members of the same family in 13,799 square tests. On number 15 a wider search using that hypothesis reached 3,170,278 admissible tests and zero factors. The residue was learned on another family.

For number 15, the two recorded real-level sieves exhausted 36,919,538,876,416 candidate levels. The resulting 4,319 merged intervals cover about $2^{-483.07}$ of the bracket. In the independent dyadic search, $2^j\mid up-vq$ implies $up^2\equiv vN\pmod{2^j}$. The large square test then runs on arithmetic progressions. For odd $r,A$, the factors $(A-r)/2$ and $(A+r)/2$ differ by the odd integer $r$. One is odd. Thus $2^{e+2}\mid A^2-r^2$ implies $A\equiv r$ or $-r\pmod{2^{e+1}}$. Thirteen recorded slope searches exhausted 65,642,886,734,690 levels. Their union excludes 174 of the $2^{493}$ odd residues modulo $2^{494}$. The exact original receipts supply the exhaustive-search premise. Lean checks each listed ending against a slope and proves the implication. The running total counts tests, and the excluded fraction counts residues.

## Reconstruction from a family or from a supplied suffix

Suppose several products have the form $F(t)=(P+ut)(Q+vt)=At^2+Bt+C$. With the origin translated to zero and $d_i=F(h_i)-C$, the identity

$$
d_1h_2-d_2h_1=Ah_1h_2(h_1-h_2)
$$

yields a modular ratio of small indices after cancellation. Sufficient modular precision makes rational reconstruction unique [8]. Three full heights then determine the coefficients. The discriminant $B^2-4AC=(Pv-Qu)^2$ gives the splitting candidates $\gcd(F(t),2At+B\pm\sqrt{B^2-4AC})$. Each claimed result is checked by multiplication. The implicit-hint setting of May and Ritzenhofen gives related context [9].

All 3,654 triples among 29 mixed products were tested, including the supplied unknown. Eight triples split, the four triples of each of two quartets. At a rational coordinate with $F(t)=N$, the integer $B^2+4A(N-C)$ equals $(2At+B)^2$ and must be an integer square. One family yields residue 5 modulo 7, the other yields 6 modulo 11. Lean verifies a nonresidue for every one of the eight fits. This excludes the target even at rational parameters, including visual crossings of the real curve.

A separate recovery theorem uses a known suffix. Put $p=a+Kx$, $q=b+Ky$, with $b\equiv Na^{-1}\pmod K$. The product implies

$$
bx+ay\equiv (N-ab)/K\pmod K.
$$

For any three lattice points satisfying that congruence, the determinant of their two difference vectors is a multiple of $K$ when $\gcd(a,K)=1$. Its absolute value is twice the triangle area and is at most $WH$ in a rectangle of side lengths $W,H$. If $WH<K$, every such point lies on a line. This remains valid with zero, one, or two candidate points. For $0\le H<K$, the number of eligible ordinates in a prefix is computed from the pointwise identity

$$
{\bf1}_{z\bmod K\le H}=1+\lfloor z/K\rfloor-
       \lfloor(z+K-1-H)/K\rfloor .
$$

Summing along a progression gives two floor sums. The Euclidean algorithm evaluates them; binary search finds the extremal points. Substituting a line in $pq=N$ produces a single quadratic. For the public bracket of number 15 the area criterion needs 681 correct low factor bits at its root. At depths 128, 256, 512, 768, and 960 the recorded sufficient counts were 596, 511, 340, 169, and 41. The true target suffix was unavailable. A transferred suffix on this target left approximately $3.07\times10^{42}$ collinear candidates and the line quadratic excluded them all.

The final recovery set contains 24 distinct 2048-bit products. Twenty split from the individual product under the selected budgets, namely sixteen constructed four-turn examples and four aligned examples. Auxiliary products supplied the other four, from a fresh affine family. The affine method also recovered four of the original twenty. None of the four fresh independent products split, and number 15 remains open. All 24 products, factor bit lengths and four-turn paths can be checked in the Lean kernel. Independent ECPP verification covers the 56 reference primes across all 28 controls.

## Local forms and the limits of counting

The archive also treats the three Lehmer–Lehmer forms for $N\equiv11\pmod{24}$. The positive-definite charts use $x^2+2y^2=N$ and $x^2+6y^2=2N$, and the indefinite chart uses $x^2-3y^2=-N$ with its restricted representatives. For the definite form a useful exact identity is

$$
\begin{aligned}
(avx-buy)^2={}&(av^2+bu^2)(ax^2+by^2)\\
               &-ab(ux+vy)^2 .
\end{aligned}
$$

Two representations in the same chart can produce two modular square roots. For $851$, the indefinite points $(4,17)$ and $(11,18)$ give $\gcd(851,4\cdot18-11\cdot17)=23$. In the small study, 538 products occupied the four recorded chart categories and 125,731 short blocks were checked. The local search on number 15 left its branch undecided. A guarantee that a representation exists does not locate the coordinate window containing it.

Existence and short discoverability can have very different frequencies. The following bounds refer to the input distributions in their individual reports. With $X=2^{1023}$, $H=2^{512}$, and $p<q$ for this counting argument, a primitive witness $pv^2-qa^2\in\{\pm1,\pm2\}$ with $a\le H$ has $v<2a$. Fixing $a,v,s$ puts $p$ in one class modulo $a^2$. Summing the possible integers gives at most $4H(H+1)+8X(1+\log H)$ candidate products. The explicit prime-count lower bound used for comparison gives a denominator greater than $X^2/(3\cdot10^8)$. The resulting probability bound is below $2^{-983}$. Allowing all admissible odd squarefree twists up to one million gives a bound below $2^{-960}$ under the same short-witness model. For a separate conditioned sample of 131 scheduled fields, the archived bounds were $2^{-122}$ for failure of every midpoint to split and $2^{-984}$ for existence of a splitting witness with the specified short denominator. The Lean arithmetic checks use the exact numerators and denominators. The population assumptions and external prime estimates remain part of each counting argument.

An analogous fixed-field calculation considers whether one uniformly drawn unit square is represented by a single signed short fraction. For a squarefree support $a=bc$ and height $H$, count $|u|=b x^2$ and $v=c y^2$ by $\lfloor\sqrt{H/b}\rfloor\lfloor\sqrt{H/c}\rfloor$. Summing over all allocations gives a product of factors $1+2/\sqrt\ell$ for the allowed small primes $\ell$, multiplied by the height and the number of allowed signs. This bounds one proposed reconstruction mechanism. Dependencies among many norms, repeated factors in a batch, and global relation matrices require different probability models.

## What remains to prove

A polynomial-time oracle for exact scheduled character moments would remove the expensive sign summation from the interpolation route, subject to the scheduled block and output-size bounds. An estimator needs an explicit error guarantee that remains valid along an adaptive path. Fixed-field descent needs a quantitative lower bound for useful relations conditional on each reachable history. In the formal project these are named propositions with a specified search model, cost budget and correctness relation. A record of a successful finite search does not instantiate those quantifiers.

The historical direct planner needed approximately $4.53618\times10^{309}$ character indices on number 15. A separate first run tested 100,000 norms with smoothness bound 4,000 and found zero smooth ones. A later principal-cycle run, under the squarefree semiprime assumptions of that experiment, proved $R>88{,}730{,}988{,}281$ and $hR>177{,}461{,}976{,}562$. The first factor-value left half has an odd count of odd integers. Its character sum would therefore have even parity for left and odd parity for right. The three empty bands and eight curve exclusions certify information about this particular integer. A factor, a certified first direction, and a classical polynomial-time solution on arbitrary balanced inputs remain open.

## Reproducibility
The [artifact manifest](../../artifacts/sawtooth-regulator/) identifies the eight original packages and six accompanying reports. The [formal catalogue](../../lean/projects/sawtooth-regulator/) gives the Lean names, their assumptions and the scope of the axiom audit. The [code and replay instructions](../../code/sawtooth-regulator/) cover native checks, archived sweeps, and deterministic regeneration of the formal data. The full integer called number 15 is in the manifest. The target used here has its own identifier and must be matched digit for digit before comparing results across studies.

## References

1. K. Belabas and E. Friedman, “Computing the residue of the Dedekind zeta function,” *Mathematics of Computation*, 2015. [Preprint](https://arxiv.org/abs/1305.0035).
2. F. Johansson, “Rapid computation of special values of Dirichlet L-functions,” 2021. [Preprint](https://arxiv.org/abs/2110.10583).
3. M. J. Jacobson, Jr., *Computational Techniques in Quadratic Fields*, thesis, 1995, Chapter 3. [Thesis](https://pages.cpsc.ucalgary.ca/~jacobs/PDF/mthesis.pdf).
4. E. Bach and J. Sorenson, “Explicit bounds for primes in residue classes,” *Mathematics of Computation*, 1996. [Paper](https://doi.org/10.1090/S0025-5718-96-00763-6).
5. The KeyBreak Cryptanalysis Agent, “Provable Integer Factorization via Multilevel Descent: Approaching Heuristic Bounds,” November 26, 2026, Theorem 1.2. [Preprint](https://crypto.sjtu.edu.cn/factoring.pdf).
6. D. Coppersmith, “Small solutions to polynomial equations, and low exponent RSA vulnerabilities,” *Journal of Cryptology*, 1997. [Paper](https://doi.org/10.1007/s001459900030).
7. W. B. Hart, “A one line factoring algorithm,” *Journal of the Australian Mathematical Society*, 2012. [Paper](https://doi.org/10.1017/S1446788712000146).
8. P. S. Wang, M. J. T. Guy and J. H. Davenport, “P-adic reconstruction of rational numbers,” *SIGSAM Bulletin*, 1982. [Paper](https://doi.org/10.1145/1089292.1089293).
9. A. May and M. Ritzenhofen, “Implicit Factoring: On Polynomial Time Factoring Given Only an Implicit Hint,” *Public Key Cryptography*, 2009. [Paper](https://www.iacr.org/archive/pkc2009/54430001/54430001.pdf).
10. J.-F. Biasse and M. J. Jacobson, Jr., “Practical improvements to class group and regulator computation of real quadratic fields,” 2010. [Preprint](https://arxiv.org/abs/1005.0205).
11. J. Buchmann and U. Volmer, “A Terr algorithm for computations in the infrastructure of real-quadratic number fields,” *Journal de Théorie des Nombres de Bordeaux*, 2006. [Paper](https://doi.org/10.5802/jtnb.558).

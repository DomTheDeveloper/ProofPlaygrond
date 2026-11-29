# The error curve of a semiprime factor estimate

**Exact geometry, minimax grids, and a 2,048-bit case study**

Dom the Developer

## Abstract

A geometric factor band estimates the ratio of the factors of a semiprime. We derive the signed error of that estimate and locate its two zeros. For a smaller factor known only to lie in a positive real interval, we determine the exact minimax error of any collection of $M$ guesses. Harmonic centers achieve the bound. A pigeonhole argument on $M+1$ boundary points proves optimality against arbitrary placements. On the supplied 2,048-bit case, 2,048 guesses guarantee a relative miss below 0.003219% under the stated factor-length promise. Their absolute tolerance still exceeds $5\times10^{303}$. An independent Lean calculation proves compositeness and verifies four asymmetric intervals around predictions that contain no divisors. The smaller factor and its direction at the geometric midpoint remain unknown.

## 1. What is observed

Let $N=pq$, $0<p\le q$, $r=\sqrt N$, and $G>0$. Distinguish the probe $G$, the estimate of the ratio, and the unknown true factor ratio. Define

$$\widehat\rho(G)=\max\{G^2/N,N/G^2\},\qquad E(G)=\log\frac{\widehat\rho(G)}{q/p}.$$

All logarithms are natural. In logarithmic coordinates $x=\log G$, $c=\log r$ and $h=\log(q/p)$, monotonicity of the logarithm gives

$$E(G)=2|x-c|-h.$$

The two branches have slopes $-2$ and $+2$. The unique minimum is $-h$ at $r$. The roots are $x=c\pm h/2$, corresponding to $G=p,q$. For a square these coincide. Subtracting the outputs at two probes leaves $2(|x-c|-|y-c|)$, independent of $h$. One independently observed *signed* error recovers $h=2|x-c|-E(G)$. An unsigned magnitude alone can leave two candidate heights. The identical-differences statement applies to these probe differences. It places no restriction on other arithmetic information in $N$.

On the left branch, the ratio estimate divided by the true ratio equals $(p/G)^2$. Its signed percentage error is $100((p/G)^2-1)$ and is positive precisely when $G<p$. This is a comparison oracle if an independent observation supplies its sign. Given an integer interval containing at most $2^k$ positions, $k$ correct adaptive comparisons recover the hidden integer by bisection. A failed divisibility test at an interior point removes that point and can leave candidates on both sides.

![Original ratio-error contours and the measured smaller-factor errors.](../../artifacts/factor-error/factor-percentage-error.png)

The original figure displays ordinary signed percentage error. On the right the blue points are an enumeration of eligible 28-bit products, the orange points are the reported 2,048-bit sample, and the envelope is the one-center interval guarantee. The straight V describes the signed logarithmic error.

## 2. The sharp grid theorem

Suppose that both factors have $b$ bits and that $N$ has $2b$ bits. Put $B=2^b$, $L=N/B$ and $U=\sqrt N$. Since $q<B$ and $p\le q$, $L<p\le U$. Full width gives $N\ge B^2/2$, hence $U/L=B/\sqrt N\le\sqrt2$. The tighter integer lower end is the larger of $B/2$ and $\lceil N/(B-1)\rceil$. For the minimax problem we use the entire closed **real** interval $[L,U]$.

For one cell $0<l\le u$ define

$$C(l,u)=\frac{2lu}{l+u},\qquad d(l,u)=\frac{u-l}{u+l}.$$

Then $C/l-1=1-C/u=d(l,u)$. The error at an intermediate $x$ lies between the signed endpoint errors. Conversely, a center $c$ covering both endpoints with relative radius $d$ must satisfy $u(1-d)\le c\le l(1+d)$. Thus $d\ge d(l,u)$, with equality forcing $c=C(l,u)$. For the full band $C(L,U)=2N/(B+\sqrt N)$.

For $M\ge1$, let $R=\exp(\log(U/L)/M)$. Partition the band at $x_i=LR^i$, $0\le i\le M$, and use $C(x_i,x_{i+1})$ for $0\le i<M$. Every cell has the same worst ordinary relative error,

$$\delta_M=\frac{R-1}{R+1}=\tanh\!\left(\frac{\log(U/L)}{2M}\right).$$

Every point belongs to a cell, so one of the guesses achieves the bound. At any strictly smaller radius, a center cannot cover two adjacent boundary points. It also cannot cover two more widely separated ones, since its set of covered positive points is an interval at such a radius. The $M+1$ boundary points would therefore require $M+1$ distinct guesses. This proves sharpness for arbitrary centers, including lists chosen using the endpoints. Divisibility or a discrete sampling law can supply additional information beyond this minimax model.

For an idealized model, draw two independent continuous uniform factors on their common interval and condition on their product using the conditional density. Changing variables from $(p,q)$ to $(p,N)$ contributes the Jacobian $1/p$. After ordering the pair, $\log p$ is uniform on its feasible interval. For a fixed positive center $C$ the signed estimate error $e=C/p-1$ has support $[C/U-1,C/L-1]$. In the interior,

$$F(e)=\frac{\log U-\log C+\log(1+e)}{\log(U/L)},\qquad f(e)=\frac{1}{(1+e)\log(U/L)}.$$

This follows by rewriting the event as $p\ge C/(1+e)$ and differentiating. For the harmonic center the endpoints are $\pm\delta_1$. The finite prime samples have a different generating law.

## 3. What the measurements establish

Table I gives percentages of the smaller factor. Within each product the scoring factor identifies the closest guess. The first pair of empirical columns transcribes the original 192-product report. The second uses rows 1 through 192 of the archived held-out batch 4, scoring every center again. Each row of the second sample can be recovered from the evidence bundle. The first sample is preserved as its figure and summary. Its original per-product rows were unavailable for an independent rescore.

| Guesses | Worst bound | Original median | Original max. | Replay median | Replay max. |
|---:|---:|---:|---:|---:|---:|
| 1 | 17.15729 | 4.3685 | 15.4127 | 4.19283 | 16.32001 |
| 18 | 0.96267 | 0.2367 | 0.9056 | 0.26680 | 0.81027 |
| 100 | 0.17329 | 0.0555 | 0.1671 | 0.04534 | 0.15869 |
| 2,048 | 0.0084613 | 0.00210 | 0.00723 | 0.0021084 | 0.0077489 |

The small examples give exact replay controls. For $43{,}811$, the 26th of 43 guesses rounds to $193$ and $193\cdot227=43{,}811$. For $2{,}466{,}988{,}879$, the 12,010th of 13,770 guesses rounds to $47{,}939$ and $47{,}939\cdot51{,}461=2{,}466{,}988{,}879$. The indices start at one.

The supplied larger controls #19 and #20 multiply back exactly. Their harmonic estimates are $1.554997872\times10^{308}$ and $1.703639404\times10^{308}$, with signed errors $-0.1006471934\%$ and $-0.5362180660\%$. The corresponding #21 estimate is $1.471935213\times10^{308}$ and $N/C=1.686671226\times10^{308}$. Correcting it by either control gives $C(N)p_i/C(N_i)$ before rounding. Both rounded corrections have gcd one with #21. The control products also have gcd one with #21.

The archive contains 1,000 additional held-out 2,048-bit labels. Logistic regression, boosted trees and extremely randomized trees scored 501, 493 and 480 correct, respectively. The majority class had 507 cases. A separate constructed set of 2,048 products covers all 2,048 log cells while matching #21 on the observed 724 leading bits, 128 trailing bits and 28 auxiliary residues. The matching products have different complete values. The construction determines exactly which observation failed to distinguish directions.

## 4. Absolute accuracy and the cost of coverage

A relative guarantee $|C/p-1|\le d$ yields $|C-p|\le dU$. If $dU<1/2$, the nearest integer to that center is uniquely $p$. A sufficient dense-grid size is any integer satisfying

$$M>\frac{\log(U/L)}{\log((1+1/(2U))/(1-1/(2U)))}.$$

This sufficient condition uses the same $U$ at every cell. The smallest integer satisfying it can be obtained by rounding the threshold down and adding one. On #21 the 2,048-center guarantee is $0.003218671857\%$, or up to $5.071498112\times10^{303}$ in absolute value. Across the full-width product range the worst absolute tolerance is of order $2^{1010}$. Checking all 2,048 rounded centers on #21 gave zero hits. The historical 12.6 ms figure is the median time for that pass over 15 runs on the original machine.

| Full-coverage calculation for #21 | Checks | Years at $10^9$ checks/s |
|---|---:|---:|
| Every odd integer in the tight band | $9.73089\times10^{306}$ | $3.08353\times10^{290}$ |
| Sufficient harmonic grid for rounding | $2.07729\times10^{307}$ | $6.58252\times10^{290}$ |

For integers $l\le u$ the odd count is $\lfloor(u+1)/2\rfloor-\lfloor l/2\rfloor$. A year here has 31,557,600 seconds. Both figures price full coverage at an assumed rate. Neither measures time to the first factor. The equal-bit promise underlies the band. Compositeness alone does not imply that promise.

## 5. From factor space to an integer height

For odd factors let $H=(p+q)/2$ and $v=(q-p)/2$. The identity $H^2-N=v^2$ yields $p=H-\sqrt{H^2-N}$. Writing $u=\log(r/p)$ gives $H=r\cosh u$ and $h=2\operatorname{arcosh}(H/r)$. The factor midpoint $G=\sqrt{Lr}$ has $G^4B^2=N^3$ on the full-width band, so the true side label is the exact integer comparison $p^4B^2>N^3$.

Let $D=\log(r/L)>0$ and let $s$ be the fraction of log distance traveled from $r$ to $L$. The fraction of the half-sum range traversed is

$$F_D(s)=\frac{\cosh(sD)-1}{\cosh D-1}=\left(\frac{\sinh(sD/2)}{\sinh(D/2)}\right)^2.$$

With $a=D/2$ and $0\le s\le1$, convexity gives $sa\le\sinh(sa)\le s\sinh a$. Thus $(a/\sinh a)^2s^2\le F_D(s)\le s^2$. In particular $F_D(1/2)=1/(4\cosh^2(D/4))\le1/4$. On #21 the lower coefficient exceeds 0.9985528 and the midpoint occurs at 24.97286% of the half-sum span. These numbers use the product and the band promise. Neither determines the location of the true $H$.

A weighted version uses $F(x)=ax+bN/x$ with $a,b>0$ and $G=\sqrt{bN/a}$. Then

$$F(x)-2\sqrt{abN}=a(x-G)^2/x.$$

For $x=p$ the height $t=ap+bq$ is integral and $t^2-4abN=(ap-bq)^2$. Once every eligible height below $t_*$ has been eliminated, the strict inequality $(2ax-t_*)^2<t_*^2-4abN$ certifies an empty region. It is equivalent to $F(x)<t_*$ for $x>0$. Strict endpoints matter when a discriminant is square. For the small control $a=6,b=5$, the true height is 2,293 and the discriminant is 529. Allocating 65,536 height tests over 2,048 cells in #21 excluded about $7.27406\times10^{157}$ odd positions.

## 6. What is certified for case 21

The Lean checker establishes that the supplied integer has 2,048 bits and is composite. It verifies a base-two Fermat witness by modular exponentiation. Direct replay tested all 148,933 primes through 2,000,000 and the first 1,000,000 consecutive integer heights beginning at $\lceil\sqrt N\rceil$. It found no prime divisor in that range and no square discriminant in those heights. The latter gives $q-p>3.55\times10^{157}$ for any nontrivial odd factor pair. A Lean certificate tiles the million offsets with local square-residue masks and verifies that their intersection is empty. A separate kernel computation excludes every integer divisor from 2 through 2,000,000. A third proof brackets the common grid ratio at 1,217 fractional bits, propagates outward-rounded bounds through every cell, and verifies that both sides of each bracket give one and the same rounded candidate. All 2,048 candidates fail division. A separate two-list check in the archive gives $q-p>1.02734\times10^{164}$ under the distinct-odd-prime semiprime promise.

For a proposed integer center $P$, write $h(x)=\sum c_i x^i$ and expand $h(y-P)=\sum A_j y^j$. If $N^{m-j}\mid A_j$ for $0\le j<m$, then $d^m\mid h(x)$ for every positive divisor $d=P+x$ of $N$. This follows term by term in the shifted expansion. If there is no zero modulo a small modulus and $|h(x)|<d^m$, that divisor cannot exist. The original witness construction is an application of short-interval divisor polynomials [2].

The archive used a homogeneous polynomial transformation to prove the two inequalities $(P+x)^m\pm h(x)>0$. Our Lean checker evaluates translated polynomials independently. For $0\le t\le W$, a valid lower bound on $c+tH(t)$ is $c+\min(0,Wb)$ whenever $b$ lower-bounds $H$. The checker tries both interval orientations and subdivides when needed. All eight one-sided certificates passed with exact integer arithmetic. The decimal radii below are truncated down; the Lean file contains the exact endpoints.

| Integer center | Left exclusion radius | Right exclusion radius |
|---|---:|---:|
| Geometric midpoint, floored | $1.6480\times10^{144}$ | $1.5453\times10^{144}$ |
| Whole-band harmonic, rounded | $1.9412\times10^{136}$ | $1.9024\times10^{136}$ |
| Harmonic corrected using #19 | $2.2240\times10^{136}$ | $1.9183\times10^{136}$ |
| Harmonic corrected using #20 | $1.3825\times10^{136}$ | $1.3931\times10^{136}$ |

The first row checks the advertised integer center against the defining fourth power. The other centers are identified by independently bracketed arithmetic in the archived verifier. Across 4,100 distinct harmonic, geometric and control-derived predictions, the archived verifier checks exclusions of radius $2^{358}$. Its residues cover 83,126,009,089 parity-eligible heights using 304 explicit integer-root checks in the independent implementation. The separate scan through denominators 8,192 considered 6,155,242 reduced ratios and 98,483,872 eligible heights. After subtracting overlaps with earlier evidence, the added intervals cover over $1.41562\times10^{160}$ odd positions. A hole around a proposed root does not orient the V.

## 7. Prime-power filters and proof boundaries

For distinct odd primes, $(N+1)/2-H=(p-1)(q-1)/2$ is divisible by both $p-1$ and $q-1$. Fermat's theorem and CRT give $a^{(N+1)/2}\equiv a^H\pmod N$ for any base coprime to $N$. For a half-sum guess $A$, the residue or its inverse reveals a literal power of two when $|H-A|\le\lfloor\log_2 N\rfloor$. For the larger small control, guesses 49,669 and 49,710 give offsets $+31$ and $-10$ from the residues $2^{31}$ and $2^{10}$ respectively. The discriminant confirms the pair in both cases.

For coprime periods $U,V$, suppose the two lists contain $a,b$ classes before making $K,L$ copies. The archive covers $(KL-1)UV$ consecutive heights with at most $Ka+Lb$ table insertions and lookups, before arithmetic and verification costs. A CRT representative lies in $[0,2UV)$. Its signed period correction can begin at $-1$; Euclidean division of the correction plus one indexes the two copies. The archives check every quadratic residue class used by each plan and all 64 profiles of the six small odd primes.

| Entry cap | Minimum consecutive heights | Equal bits, exact / side | Bit gap at most one, exact / side |
|---:|---:|---:|---:|
| 65,536 | 4,260,181,445,520 | 92 / 96 | 87 / 91 |
| 1,048,576 | 4,034,966,516,140,560 | 112 / 116 | 107 / 111 |

The paired numbers in this table are product bit lengths. Earlier fixed plans reached 90 / 94 and 110 / 114 in the equal-bit case. For odd prime $s\nmid N$, let $\chi=(N/s)$. Including zero among square discriminants, the count modulo $s^e$ equals $(s-1)s^{e-1}/2$ if $\chi=-1$. For $\chi=1$ it equals $(s+1)/2$ at $e=1$ and $(s-3)s^{e-1}/2+2S_s(e-2)$ thereafter, where $S_s(t)$ counts square residues including zero. Its value is one plus the sum of $(s^j-s^{j-1})/2$ over positive $j=t,t-2,\dots$. Unit pairing and lifting explain this published modular-hyperbola cardinality [1]. Lean checks the formulas by exhaustive reduction at all odd prime powers used here. The unbounded literature statement is identified separately in the formal register.

For the local-survivor calculation the arithmetic progression count has main term $LR/M$ and discrepancy bounded by $(1+\log M)\prod_s(c_s+sB_s)/M$. Here $M$ is the product of the local periods, $R$ the product of the retained class counts $c_s$, and $B_s$ bounds nonconstant Fourier coefficients. The source combines a Kloosterman bound [3] with the sixteenth-moment bound $2\max_{k\ne0}|\widehat f(k)|^{16}\le s\sum_t(f^{*8}(t))^2-c_s^{16}$. The retained subset still has at least $2.13\times10^{245}$ and $1.08\times10^{246}$ local survivors in the two halves for primes through 1,129. The Fourier analysis uses an external analytic estimate. The numerical certificate is reproducible from integer moment counts.

The archived order checks set $E_C=\prod_{\ell\le C}\ell^{\lfloor\log_\ell 2^{2048}\rfloor}$ over primes. The reported gcds imply that, for every prime divisor $r$ of #21, either $r-1$ has a prime factor above $10^8$ or it has at least two above $10^5$, counted with multiplicity. A norm-one calculation with $2+\sqrt3$ gives the corresponding disjunction for $r-(3/r)$ at thresholds $2\times10^6$ and $2\times10^4$. The Jacobi symbol implies that at least one divisor is covered on the $r+1$ side. These are archived modular computations. Forty elliptic-curve trials returned no factor at the recorded settings.

## 8. The outstanding decision

Given only a promised semiprime and an integer threshold, can one determine in polynomial bit time whether the smaller factor exceeds that threshold? Bisection proves one direction of equivalence with exact factor recovery. Comparing a recovered factor with the threshold proves the other. Correctly predicting just the first midpoint on average has a different quantifier. For #21, a direct cover of the smaller midpoint side with radius $N^{1/4}$ would still take roughly $3.75\times10^{152}$ windows. The exact factors and the side of that midpoint remain open for this study. The formal register identifies the proved reductions, finite records, literature statements and this open question by declaration name.

## References

[1] A. Bower, R. Evans, V. Luo, and S. J. Miller, “Coordinate sum and difference sets of $d$-dimensional modular hyperbolas,” arXiv:1212.2930, 2012. <https://arxiv.org/abs/1212.2930>

[2] D. Harvey and M. Hittmeir, “A deterministic algorithm for finding $r$-power divisors,” *Research in Number Theory*, vol. 8, art. 94, 2022. <https://doi.org/10.1007/s40993-022-00387-w>

[3] G. Harcos, “Weil’s bound for Kloosterman sums,” mathematical notes, Theorem 1. <https://users.renyi.hu/~gharcos/weil.pdf>

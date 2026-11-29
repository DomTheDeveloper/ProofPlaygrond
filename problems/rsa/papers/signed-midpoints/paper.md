# Certified Midpoint Exclusions and Signed Measurements for Semiprime Search

Dom the Developer | Experiments of November 28–29, 2026

## Abstract

Can the product of two primes determine which half of the larger-prime interval to retain? We distinguish three outputs: a distance from the midpoint, a direction, and a factorization. We give integer polynomial certificates excluding radii $2^{151}$ and $2^{338}$ around specified midpoints of RSA-280 and RSA-2048. The certificates are small enough to check by exact integer arithmetic in Lean. The signs of the offsets remain unknown. Experiments with rounded character derivatives show that several individually ambiguous observations can decide a common branch. On ordinary full-size inputs, decisive observations generally required access to the withheld factors. We report the input to each measurement.

## The row and the two cutoffs

Write $N=pq$ with odd primes $p>q$. In the triangular prime-product sequence A339116, the row of a product is indexed by its larger prime. A neighboring tip height gives a lower bound on this row. For example, 26 lies between the tip heights 15 and 35, yet its row is 13, with tip 143. The monotone numeric coordinate for a row is $p$. For equal factor widths $k$, set $R=\lfloor\sqrt N\rfloor$, $U=2^k-1$, $t=\lfloor(R+1+U)/2\rfloor$ and $g=R+\lfloor\sqrt{U-R}\rfloor$. Arithmetic bisection cuts at $t$. Logarithmic bisection of the distance $p-R$ cuts at $g$.

The increasing coordinate $h(x)=(x+N/x)/2$ maps the larger factor to the integer $H=(p+q)/2$. Then $H^2-N=((p-q)/2)^2$. At $t>q$ the sign of $t(p+q)-(t^2+N)$ agrees with $p-t$ because the difference equals $(p-t)(t-q)$. If $g^2+N<2g(R+1)$, then $p\le g$ would imply $H\le R$, contradicting $H^2\ge N>R^2$. The explicit challenge integers satisfy this inequality. For RSA-280 the next distance cutoff includes roughly $2^{226.43}$ additional integer half-sums. For RSA-2048 the corresponding count is roughly $2^{506.54}$.

## An integer certificate at the arithmetic midpoint

Let $x=p-t$ and take integers $a,b,c,K$ such that

$$a t^2-bt+c=KN.$$

For $Q(x)=ax^2+bx+c$, subtraction at $-t$ gives $Q(x)=(x+t)(a(x-t)+b)+KN$. At $x=p-t$ this is divisible by $p$. Suppose that $|a|B^2+|b|B+|c|\le R<p$. Then $|x|\le B$ would imply $Q(x)=0$. At any integer root, $(2ax+b)^2=b^2-4ac$. A negative discriminant or a discriminant strictly between consecutive squares therefore excludes the whole interval.

To find a certificate, apply lattice reduction to rows $(N,0,0)$, $(t,B,0)$ and $(0,tB,B^2)$. Read a reduced row as $(c,bB,aB^2)$. The exact checks above suffice regardless of how the row was found. The full coefficients, integer square bounds and decimal inputs are in the accompanying Lean source. For RSA-280 take $B=2^{151}$; for RSA-2048 take $B=2^{338}$. These conclusions hold for any integer divisor $p>R$ of the specified product. Using $2^k-1$ as the upper endpoint of the initial search assumes balanced widths. Neither exclusion determines a side.

More generally the higher-dimensional basis uses $e_i=\min(i,m)$ and $N^{m-e_i}x^{i-e_i}(x+t)^{e_i}$. Its triangular determinant after column scaling is $N^{m(m+1)/2}X^{d(d-1)/2}$ with $d=2m+1$. Every basis polynomial at the true offset is divisible by $p^m$. Any reduced polynomial whose coefficient norm on the candidate interval is smaller than $p^m$ must vanish there. The radius exponent $m/(4m+2)$ equals $1/6,1/5,3/14$ at $m=1,2,3$. Its gap to $1/4$ is $1/(8m+4)$. These exponents describe allowable error in a supplied factor approximation. They do not give running times for locating that approximation.

## What finite searches established

For each published challenge, two windows each covered $2^{34}$ consecutive half-sums, one near $h(t)$ and one above $R$. A nonsquare residue of $H^2-N$ modulo any modulus eliminates that half-sum. Inverting the surviving interval endpoints via $p=H+\sqrt{H^2-N}$ excluded 299,474,643,298 integer positions around the RSA-280 midpoint and 285,301,112,939 around the RSA-2048 midpoint. Neither run found a factor. The challenge archive records the raw scans separately from the polynomial proofs.

On 4,608 generated 2048-bit products, narrower windows of $2^{20}$ positions at each location yielded zero pairs. On eight deliberately placed controls the same product-only search recovered all eight. Five placed the larger prime near the arithmetic midpoint. Three placed it near the first logarithmic cutoff. The full $N,p,q$ are preserved and Lean checks every multiplication. Primality was established separately by FLINT. Five further pairs of constructed products differ in exactly one public bit (1, 511, 1024, 1536 or 2000) and require opposite arithmetic directions. Three pairs share an identical integer midpoint.

On RSA-280, a separate search tested the first 256 integers $A$ above or equal to $\sqrt{4jN}$ for every $1\le j\le 2^{20}$. None of the 268,435,456 values $A^2-4jN$ was square. For $M=\operatorname{lcm}(1,\ldots,10^6)$ the exact computation gave $\gcd(2^M-1,N)=1$. For each prime divisor $r$ of this odd $N$, Fermat's little theorem then implies $r-1\nmid M$. Thus at least one prime power in $r-1$ exceeds the bound. A 64-curve ECM trial at bounds 5,000 and 50,000 returned no factor. These are finite results for this particular input.

## Spectral measurements and the cost of reading them

For $z=\log_2(p/q)$, a principal character omits two Euler factors, giving $F(s)=(1-p^{-s})(1-q^{-s})$. At $s_m=4\pi i m/\ln N$, the real reading is $D_m=4\sin^2(2\pi m\ln p/\ln N)$. It obeys $D_{2m}=4D_m-D_m^2$. The signs of $\cos(\pi 2^jz)$ encode consecutive binary digits by XOR. Computing the next value by doubling a previous measurement carries forward its error. In the archived adaptive experiment, new readings were supplied at each step. The certified interval width contracted by a factor of eight. After 205 supplied readings a five-dimensional lattice recovered all 30 calibration pairs. With the product alone it recovered four constructed controls and zero of the 30 ordinary pairs.

In the separate 4,096-product first-harmonic cohort, the size enclosure certified two first readings to tolerance $1/256$. Both recorded decision fields are undecided. The historical report's opening sentence claiming two decisions conflicts with the saved records for holdout-00146 and holdout-01913. Their revealed factors lie on opposite sides. The 48 smaller test inputs through 96 bits were actually factored by the product-only calculation. Interval divisibility tests account for the dominant work at larger widths.

For distinct primes the individual coefficient of $\zeta''/\zeta$ is $\Lambda_2(pq)=2\ln p\ln q$. This follows by the mixed second difference of the square of the logarithm. At the cut,

$$2\ln t\ln(N/t)-\Lambda_2(N)=2\ln(t/q)\ln(p/t).$$

The size-only enclosure uses $(\ln N)^2-2\Lambda_2(N)=\ln^2(p/q)$. Parameterizing by the half-sum yields $-d\Lambda_2/dH=4\ln(p/q)/(p-q)$. Its reciprocal is a quarter of the logarithmic mean. Thus a coefficient interval of width $W$ restricts the half-sum to an interval of width less than $W2^{k-2}$. Under the balanced promise, 1,022 fractional bits identify one integer half-sum and 1,002 leave at most $2^{20}$. Those high-precision full-size coefficients were supplied from the known factors. The archived Gaussian filter gives a second description of the coefficient as a smoothed Dirichlet-series reading and records its frequency cost.

## Combining signed readings

Choose a quadratic character with $\chi_D(N)=-1$. Let $r$ denote the factor with positive character, $u$ the other, and $c=L(0,\chi_D)$. The induced function is $L(s,\chi_D)(1-r^{-s})(1+u^{-s})$. Its derivative at zero equals $2c\ln r$. Amplifying the derivative by omitting additional negative-character primes narrows the possible interval for $\ln r$ if the amplified value is available.

For $N=2279$ the four directly evaluated nearest integers were 8, 16, 15 and 16 at discriminants $-8,-15,-20,-24$. At or beyond $t=55$ the forced signs would be $+,+,-,+$. Their product would be negative although the discriminants multiply to $240^2$. Multiplicativity therefore forces a left decision. Indeed $2279=53\cdot43$. The direct numerical evaluation enumerated gcds and already encountered the small factors.

For the full-size sample, combining calibrated characters with $|D|\le64$ certified 2,978 arithmetic branches compared with 2,916 by individual readings. In contrast, 11,890 rounded derivatives obtained from size bounds alone yielded zero arithmetic directions. On RSA-280 the analogous calculation yielded twelve rounded readings. On RSA-2048 the $D=-3$ derivative lies between 473.02253 and 473.18848 under the balanced promise. It does not settle the arithmetic comparison. Whether a sufficient reading can be computed efficiently from a general product remains open.

## Verification and sources

The accompanying Lean project separates algebraic identities and concrete certificates from numerical evaluations. The original archives contain the interval calculations, synthetic data, cohort construction, and bibliographies. Floating-point timings, primality-prover records, the full modular sieves, analytic tail estimates and observational counts have independent verification paths outside the Lean kernel. No general complexity breakthrough or factorization of either public challenge is asserted.

1. R. Erra and C. Grenier, *The Fermat factorization method revisited*, IACR ePrint 2009/318.
2. A. Bower, R. Evans, V. Luo and S. J. Miller, *Coordinate sum and difference sets of d-dimensional modular hyperbolas*, arXiv:1212.2930.
3. F. Johansson, *Rapid computation of special values of Dirichlet L-functions*, arXiv:2110.10583. Its high-precision theorem fixes the character.
4. H. Cohn and N. Heninger, *Approximate common divisors via lattices*, arXiv:1108.2714. The small-root application presupposes sufficiently close side information.

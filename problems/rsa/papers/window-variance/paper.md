# The Geometry of Arithmetic Fluctuations
## Exact Window Variance and Its Asymptotic Constant

Dom the Developer (@domthedeveloper) — December 1, 2026.

The [complete LaTeX proof](paper.tex) proves exact window variance, its limiting constant, and the phase ambiguity of translation-invariant statistics. Compile with pdflatex paper.tex. The [verification program](verify.py) independently checks 108 complete-period window identities and bounds the constant by integer arithmetic.

Let \(P=\operatorname{lcm}(1,\ldots,m)\), take \(x\) uniform modulo \(P\), and write
\[
G_m(x)=\sum_{a\le m}a\mathbf 1_{a\mid x},\qquad Y_{m,H}(x)=\sum_{j=1}^H(G_m(x+j)-m).
\]
For \(g=\gcd(a,b)\) and \(r=H\bmod g\), the exact variance is \(\sum_{a,b\le m}r(g-r)\). The conditional means of the centered contributions given \(x\bmod g\) are identical, with values \(-r,g-r\) of probabilities \(1-r/g,r/g\). The conditional covariance vanishes by CRT independence; the total covariance is \(r(g-r)\).

For \(H=m\), set \(A(j)=2\sum_{k\le j}\varphi(k)-1\). Grouping pairs by gcd and taking Riemann sums on each quotient interval yields
\[
\lim_{m\to\infty}\frac{\operatorname{Var}(Y_{m,m})}{m^3}
=C=\frac16\sum_{j\ge1}\frac{A(j)}{j^2(j+1)^2}.
\]
The omitted quotient contribution is uniformly bounded by \(1/[4(J+1)]\), and the series tail by \(1/[6(J+1)]\). At \(J=200000\), exact fixed-point rounding gives \(0.088385431441<C<0.088386264771\).

The function and its cyclic shift have identical translation-invariant statistics but different values at zero. This is a phase ambiguity for observations, not a lower bound on evaluating the known arithmetic function. No efficient pointwise evaluation, new factoring exponent, or publication priority is claimed.

## Selected context
- Richard Sladkey, [A Successive Approximation Algorithm for Computing the Divisor Summatory Function](https://arxiv.org/abs/1206.3369), 2012.
- Matomäki et al., [Higher uniformity of arithmetic functions in short intervals I](https://arxiv.org/abs/2204.03754), 2022; [II](https://arxiv.org/abs/2411.05770), 2024.
- Youness Lamzouri, [On the distribution of the error terms in the divisor and circle problems](https://arxiv.org/abs/2410.03652), 2024.
- Bach, Miller and Shallit, [Sums of Divisors, Perfect Numbers and Factoring](https://doi.org/10.1137/0215083), 1986.

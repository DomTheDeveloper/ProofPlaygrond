---
title: "How many weighted sums cover the balanced hyperbola?"
author: "Dom the Developer"
date: "3 December 2026"
geometry: margin=0.85in
fontsize: 11pt
colorlinks: true
---

# A smaller complete search

For $N=pq$ with unknown primes $p<q$, the previous paper searched for a true weighted sum $u=aq+bp$. We give a smaller set of sums, a matching geometric lower bound on its search scale, and comparisons on identical inputs. The program accepts $N$ alone. It tries the region $q\le2p$ first and uses a complete fallback on a miss.

Set $B=\max(2,\lceil N^{1/10}\rceil)$ and $m=\lceil N^{1/5}\rceil$. List the reduced fractions $a/b$ in $[1/2,1]$ with $b\le B$. Consecutive fractions $a/b,c/d$ satisfy $bc-ad=1$ and $b+d>B$. Their shared cell boundary is the mediant $(a+c)/(b+d)$. The outside boundaries are $1/2$ and $1$.

Write $\rho=p/q$. The weighted sum $f_{a,b}(\rho)=\sqrt N(a/\sqrt\rho+b\sqrt\rho)$ reaches its minimum at $a/b$ and is monotone on either side. For the two rational cell endpoints $e/f$, all possible integer sums lie in the public interval
$$
 C=\left\lceil\sqrt{4abN}\right\rceil,\qquad
 U=\max_{e/f\text{ endpoint}}\left\lfloor\sqrt{\frac{N(af+be)^2}{ef}}\right\rfloor .
$$
Skip empty intervals. Use baby marks $x^i$ for $0\le i<m$ and giant marks $x^{aN+b-C-jm}$ through $j=\lfloor(U-C)/m\rfloor$. At a true tuple $aN+b-u=(p-1)(aq-b)$, so the two marks coincide modulo $p$. Partial agreement yields a proper gcd. A global match gives the exact discriminant $u^2-4abN=(aq-bp)^2$. The algorithm verifies the base and the returned divisor.

**Theorem.** On every balanced semiprime that reaches this phase, the cell search succeeds with $O(N^{1/5})$ total baby and giant marks. The earlier exhaustive hyperbolic menu uses $\Theta(N^{1/5}\log N)$ giant marks before early termination. Mark counts and bit operations have different costs.

**Proof.** The cell containing $\rho$ contains a true weighted sum. At a boundary adjoining denominator $d$, the distance from $a/b$ is $1/[b(b+d)]<1/(bB)$. Throughout the cell,
$$
 f_{a,b}(\rho)-2\sqrt{abN}=
 \frac{\sqrt N\,b(\rho-a/b)^2}{\sqrt\rho(\sqrt\rho+\sqrt{a/b})^2}
 =O\!\left(\frac{\sqrt N}{b B^2}\right).
$$
There are $O(B^2)$ rows and at most $b$ rows of denominator $b$. Summation gives $O(B^2+\sqrt N/(mB))$ giant marks. The parameters balance this quantity with $m$.

\newpage
# How small can the geometric search be?

Fix $N$ and the real interval $I=[-\log 2,0]$ in $t=\log(p/q)$. A menu can depend on $N$. It has $m\ge1$ baby marks and assigns each distinct positive weight pair $s=(a,b)$ a number $k_s\ge1$ of giant marks. A giant mark may cover any $m$ weighted-sum intervals of length one, at arbitrary positions. Put $K=\sum_s k_s$ and charge $W=m+K$. This definition allows even placements that modular powers cannot realize.

**Theorem.** Covering any fixed positive fraction of $I$ requires $W=\Omega(N^{1/5})$. The Farey construction attains that order for the whole interval if its real windows are rounded outward. For actual integer sums the executable uses the tighter inward rounding on page 1.

**Proof.** Write $A=\sqrt{abN}$ and $t_s=\log(a/b)$. The weighted sum is $2A\cosh((t-t_s)/2)$. On the full line its inverse density at height $v>2A$ is $4/\sqrt{v^2-4A^2}$. This density decreases. A set of heights of total length $H$ covers the greatest length in $t$ when it starts at $2A$. That length is at most
$$
 4\operatorname{arcosh}(1+H/(2A))\le4\sqrt{H/A}.
$$
Let $S$ be the number of distinct rows, so $S\le K$. Where $1/4\le a/b\le2$, we have $1/\sqrt{ab}\le2/b$. For $b\le\sqrt S$, at most $2b$ numerators occur per denominator. These contribute at most $4\sqrt S$ to the sum of $1/\sqrt{ab}$. The others contribute at most $2\sqrt S$. Cauchy--Schwarz with $H\le mk_s$ bounds the covered length from these rows by $4\sqrt6\,N^{-1/4}\sqrt m K^{3/4}$.

Every other row has its center at distance at least $\log 2$ from $I$. Its weighted sum is monotone there and its derivative has absolute value at least $\sqrt N/(2\sqrt2)$. These rows contribute at most $2\sqrt2\,mK/\sqrt N$. Thus
$$
 |I_{\rm covered}|\le4\sqrt6\,\frac{\sqrt m K^{3/4}}{N^{1/4}}
                 +2\sqrt2\,\frac{mK}{\sqrt N}.
$$
For $W\le cN^{1/5}$ the first term is at most $4\sqrt6\,c^{5/4}$, and the second tends to zero. Covering a fixed positive length forces $c$ to be bounded below.

A semiprime has a single true rational ratio. Arithmetic information from $N$ might identify a much narrower set containing it. A modular comparison can also reveal a divisor without hitting a true weighted sum. Both possibilities fall outside the continuous coverage requirement in this theorem.

## Related reductions

Reducing weights by their gcd and using their correct orientation retains a true tuple in Harvey's menu. Before other pruning, the oriented coprime pairs retain an asymptotic fraction $3/\pi^2$ of its rows and giant marks at the original default parameters. A separate experimental wheel uses the fixed congruence of the true sum on a primitive row. When $N$ is coprime to 6 the universal single-class stride divides 24. The supporting notes give the hypotheses, base-order checks and cost of the wheel.

\newpage
# Measured performance and verification

The comparisons below give the elapsed time of the complete driver in fresh processes. Inputs were held fixed across methods. Each successful run supplied a residue whose gcd with $N$ was independently verified. Peak memory includes the Python process and FLINT.

| Test | Earlier fifth-root implementation | Farey-first implementation |
|:---|:---|:---|
| Four fresh balanced 64-bit products, median | 2.407 s; 108.9 MiB | 0.293 s; 33.5 MiB |
| One completed matched pair on the same 72-bit product | 10.191 s; 427.0 MiB | 1.001 s; 60.1 MiB |
| Fresh 76-bit balanced product | Process interrupted | 6.265 s; verified factor |
| Nine ordinary 512–8,192-bit products, capped searches | 0/9 | 0/9 |

The ratio of the two 64-bit medians was 8.21. On the 72-bit input the earlier window generated 213,380 giant marks; the Farey window generated 3,794. The count is useful independently of machine speed. One baseline/Farey pair completed in the first comparison. Signal 9 interrupted later baseline runs, and the 76-bit baseline also did not finish. No speed ratio is inferred from the interrupted runs. On the 76-bit input a different complete balanced-first mode in this release finished in 2.398 seconds.

The large ordinary controls used fixed small budgets, recorded per mode. Their independent check covered a superset of 277,632 differences. They establish the outcome of those bounded runs and give no timing for a complete search at cryptographic bit lengths.

**Correctness checks.** The complete Farey-first driver returned a proper factor on every one of the 17,737 composites through 20,000 and identified all 2,262 primes. A direct window check recovered all 1,252 eligible balanced prime pairs in its separate census. Geometry checks covered 5,400 cell boundaries/centers and 31,056 integer-ratio cases. For $N=2911$ the Farey window produced $2788$, whose gcd with the input is $41$. The complementary factor is $71$. For $N=1037$ the Farey phase missed and the complete fallback recovered $17$ and $61$.

**Paths forward.** A better exponent requires reducing the search on arithmetic inputs. A sufficient target would be a low-cost $N$-dependent filter with a proof that at least one surviving cell contains $p/q$, together with a sub-fifth-root bound on all candidate-generation and verification work. Alternatively, a construction may exploit partial modular matches that do not come from a true weighted sum. The real-interval lower bound leaves both avenues open.

[Harvey, *An exponent one-fifth algorithm for deterministic integer factorisation*](https://arxiv.org/abs/2010.05450), especially Lemma 3.3 and Algorithm 4.2. [Dummit, *Farey sequences*](https://dummit.cos.northeastern.edu/teaching_sp21_4527/4527_lecture_03_farey_sequences.pdf), for the adjacent-fraction identities. The research directory contains the full experimental settings, verification code and analysis of the signed and modular restrictions.

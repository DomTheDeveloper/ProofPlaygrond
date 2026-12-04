---
title: "Generating a separating residue from the product"
author: "Dom the Developer"
date: "3 December 2026"
geometry: margin=0.88in
fontsize: 11pt
colorlinks: true
---

# A generator using only the product

Given any $N\ge2$, the complete algorithm returns a prime decision or a residue $z$ with $1<\gcd(z,N)<N$. On a semiprime this recovers both factors. Its deterministic work bound with fast polynomial arithmetic is $\widetilde O(N^{1/5})$, improving the fourth-root scale of the earlier complete implementation. Harvey established the fifth-root exponent in 2020. This implementation adapts his weighted collision window and gives a separate deterministic routine for obtaining its inputs. The tilde suppresses powers of $\log N$.

Let $N=pq$ with primes $p<q$. For positive public weights $a,b$, the hidden weighted sum $u=aq+bp$ satisfies
$$
u^2-4abN=(aq-bp)^2,\qquad aN+b-u=(p-1)(aq-b).
$$
The second identity means $x^{aN+b}$ and $x^u$ agree modulo $p$ for any unit $x$. From $C=\lceil\sqrt{4abN}\rceil$, write a guess for $u$ as $C+jm+i$ with $0\le i<m$. The two public marks are
$$
 B_i=x^i\bmod N,\qquad V_{a,b,j}=x^{aN+b-C-jm}\bmod N .
$$
At the correct tuple the marks agree modulo $p$. If they differ modulo $q$, their difference splits $N$. If they coincide modulo $N$, the first identity gives a square-discriminant test and exact division verifies the factor.

**Example.** Given $N=319$ with $r=8,m=4,x=2$, the public row $a=1,b=2,j=i=0$ yields $C=51$ and marks $100$ and $1$. Its separating residue is $99$. Thus $\gcd(99,319)=11$, the other factor is $29$, and the green and orange coordinates are $(20,9)$ and $(9,20)$.

## Why the complete search terminates

The block screen tests integers through the larger of $\lfloor N^{1/3}\rfloor$ and $\lceil\sqrt{N/r}\rceil$, stopping sooner if the entire least-factor range is covered. A surviving composite can only have two prime factors, and squares are handled directly. An elementary order-refinement procedure either finds a divisor, settles primality by exhausting one progression, or supplies a suitable base.

Harvey's covering lemma then guarantees a true tuple among $ab\le r$ and $0\le j<\sqrt N/(4rm\sqrt{ab})$. Set $r=m=\lceil N^{1/5}\rceil$. The number of giant marks is $O((r+\sqrt N/(m\sqrt r))\log(2r))$. A monic polynomial product and a remainder tree test their differences against the baby marks in batches. Expanding all pairs would lose the work bound. The accompanying preprocessing note proves the order and progression bounds.

\newpage

# Using the gap between the weights

Let $h=|a-b|$, $y=x^{N-1}\bmod N$ and $G_h=\gcd(y^h-1,N)$. For the true weighted sum $u$, the exponent difference $aN+b-u$ is congruent to $(N-1)(a-b)$ modulo $q-1$. This identity gives the following optional routing rule from the public input.

| Value | Action |
|:---|:---|
| $1<G_h<N$ | Emit $y^h-1$ as a separating residue. |
| $G_h=N$ | Check exact matches by the discriminant. Omit the slope's unmatched giants from batched polynomial evaluation. |
| $G_h=1$ | Keep the slope's unmatched giants. A true weighted match for this orientation is partial. |

The true-tuple cover is preserved. In a capped search an incidental collision on a different tuple may disappear. Both modes recovered all 2,404 eligible prime pairs in the small census. Routing found 478 factors directly and omitted 4,081 unmatched giant marks from polynomial evaluation. It spent 9,346 additional fingerprint gcds across the cohort.

## Signed prime-power checkpoints

A second generator starts with a public quadratic projection whose two local orders are coprime. Apply public prime-power exponents in succession. Record both coordinates of the point minus one before and after each step. If a block $\ell^v$ first makes the point globally one, both previous local orders divided $\ell^v$. They were coprime and the point was nonidentity. Exactly one local point was one, so a previous coordinate separates the factors. This argument also covers an entire batch of checkpoints decoded with one gcd.

If the point survives, an exponent $E$ reduces the two ambient orders $A,B$ to $A/\gcd(A,E)$ and $B/\gcd(B,E)$. A width whose square covers the smaller remaining order suffices. The test uses a $2^{\mathrm{bitlength}(N)}$ exponent block followed by odd prime powers through 31. The computation includes the cost of applying these blocks.

Four deliberately constructed products split with the signed parameter $D=-1$ and width cap 256. On the 240-bit example both constituent methods used separately missed at that cap. On the 8,192-bit example the four original shifted gcds were $4,2,2,6$. The composed method split it with 24 checkpoint residues in 0.832 seconds on the test machine. On all nine ordinary controls at 512 through 8,192 bits the same budget missed.

\newpage

# Benchmarks and scope of the guarantee

| Test | Result |
|:---|:---|
| Complete, all integers from 2 through 20,000 | 17,737 verified proper factors and 2,262 prime decisions |
| Complete, one independently generated product at each of 32, 40, 48, 56 and 64 bits | 5/5 split by partial modular collisions |
| Complete, identical 72-bit input in fresh processes | Fifth-root 7.35 s, fourth-root 11.84 s |
| Capped weighted search on nine ordinary controls, 512 through 8,192 bits | 0/9 at $r=16$, $m=32$, at most two giant steps per slope |
| Capped signed smooth search on the same nine controls | 0/9 at width 256 |

The 72-bit run produced the following independently checked certificate.
$$
\gcd(2324139550664498314991,3168138414521164122221)=55991841533.
$$
The complementary prime is $56582143537$. Peak resident memory was approximately 425 MiB for the fifth-root run and 472 MiB for the fourth-root run. This is a single run of each method on one input. The nine ordinary controls had zero local collisions across 28,800 implicit differences checked independently in the weighted search.

For $b$-bit inputs, the complete construction has a cost bound on the scale $2^{b/5}$ up to polynomial factors in $b$. At 2,048 bits that is a scale of $2^{409.6}$. The large constructed successes exercise the signed generator on special families. The complete fifth-root search was not run at those bit sizes.

## What the proofs establish

The Lean modules prove the agreement and divisibility tests for weighted marks and the existence of a separating checkpoint before global annihilation. The full algorithm, its runtime, and the density estimate have written proofs. The replay scripts check the returned residues, factors and numerical records.

The signed method also has a restriction under random sampling. For distinct primes selected uniformly in $[X,2X]$, the accompanying coordinate-barrier note bounds the probability of an early scalar coincidence at the chosen marks. On a density-one set of balanced prime pairs and for polynomially many independent projected points, any fixed saving $\varepsilon>0$ below width $N^{1/4-\varepsilon}$ leaves a success probability tending to zero, under the note's smooth-support and sampling assumptions. This result concerns this signed generator. The weighted generator uses a different set of marks.

## Paths forward

For every composite, a generator that produces a separating residue in polynomial total bit time would imply polynomial-time factoring. The missing step is a proof that a sufficiently small menu still covers a correct weighted tuple or produces a different verified separator for every input. The public slope rule prunes some work while preserving coverage; the full cover used here still has fifth-root scale.

[Harvey, *An exponent one-fifth algorithm for deterministic integer factorisation*](https://arxiv.org/abs/2010.05450), Algorithm 4.2. [Harvey and Hittmeir, *A log-log speedup for exponent one-fifth deterministic integer factorisation*](https://doi.org/10.1090/mcom/3708). [Previous general residue sieve theorem and signed projection results](https://github.com/DomTheDeveloper/math/pull/363).

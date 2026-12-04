# The general local signature sieve and a sharp exponent family

Dom the Developer · December 2026

## The finite signature theorem

Let N=pq for distinct odd primes p<q. Consider a finite list of tests Tᵢ with values in ℤ/Nℤ that commute with reduction to either prime. Each test may use the same random vector x in (ℤ/Nℤ)^k. A proper factor is found in the list precisely when the two local bit vectors σᵣ(x)=(1[Tᵢ(x)=0 mod r])ᵢ differ. Indeed gcd(Tᵢ(x),N) has four possibilities: 1 for (0,0), p for (1,0), q for (0,1), and N for (1,1). A separating coordinate gives one factor directly and divides N to recover the other.

If x is uniform, the two local vectors of inputs are independent uniform, by CRT. For the signature distribution μᵣ on {0,1}ᵗ, exact success is

    1 − Σ_s μₚ(s) μ_q(s).

This covers tests correlated within the same layer and across coordinates at a given prime. If a test is added, write a_s,b_s for its two local zero probabilities conditional on current local signature s. The exact increase in success is

    Σ_s μₚ(s) μ_q(s) [a_s(1−b_s)+(1−a_s)b_s].

Zero-weight cells contribute zero irrespective of their conditional laws. This follows by splitting each matching cell into its two children. An extra copy of an existing test yields zero gain. Distributing signatures uniformly on L common values at both primes gives success 1−1/L. A shared external random choice of tests can be conditioned on before applying these formulas. Without the CRT-independent sampling hypothesis, the correct expression is one minus the mass of the diagonal under the actual joint distribution.

For a general nonadaptive polynomial list, suppose every polynomial has nonzero formal reduction in both prime fields. If D is the sum of their total degrees, success for uniform field samples is at most min(1,D/p+D/q), independently of the number of variables. A hit requires a local zero, so this is the union bound and the finite-field polynomial root bound. The latter follows by induction on variables: condition on the leading coefficient of the polynomial in its last variable, and use the univariate root bound when this coefficient is nonzero. An individual polynomial that vanishes formally modulo only one prime already has coefficient content with a nontrivial gcd with N. In an expanded polynomial representation this gcd is accessible. A small arithmetic circuit can encode enormous formal degree through repeated squaring. The degree bound therefore limits one particular route, not every small circuit or algebraic factoring algorithm.

## A public, universal family which does separate

Sample a uniform unit x modulo N. Sampling from all residues and taking gcd(x,N) first either gives a factor immediately, rejects x=0, or supplies such a unit. Use all tests xᵉ−1 for 1≤e≤W=⌊√N⌋. Put a=ordₚ(x) and b=ord_q(x). The first positive exponent at which either local residue vanishes is min(a,b). This exponent is at most p−1≤W by Lagrange's theorem. If a≠b, precisely the smaller-order side vanishes there. If a=b, divisibility by the local order is the same at every exponent and every gcd is 1 or N. Thus the family succeeds exactly when a≠b. This uses every integer exponent in the interval.

Write m=p−1, n=q−1 and h=gcd(m,n). A cyclic group of size m contains φ(d) elements of order d if d divides m and none otherwise. This follows by writing its elements as powers of a generator. The common orders of the two local unit groups are the divisors of h. CRT independence gives the exact miss probability

    Pr(miss) = [Σ_{d|h} φ(d)²]/(mn).

Define F(h)=h⁻² Σ_{d|h}φ(d)². Every φ(d)≤h/2 for h even and d|h. If d<h, use d≤h/2. If d=h, any unit is odd. Since Σ_{d|h}φ(d)=h, F(h)≤1/2. Write m=uh,n=vh, where 1≤u<v are coprime. The denominator is uvh²≥2h². Hence one random unit succeeds with probability at least 3/4 on **every** distinct odd semiprime. N=15 attains equality. Independent random units have failure probability at most 4⁻ᵗ after t attempts.

### Stronger sharp constants

The function F is multiplicative on coprime products. For a prime ℓ and e≥1, summing the squares of the totients of 1,ℓ,…,ℓᵉ gives

    F(ℓᵉ)=(ℓ−1)/(ℓ+1)+2/[(ℓ+1)ℓ²ᵉ].

All factors are ≤1. For 6|h, F(h)≤F(2)F(3)=5/18. If uv=2, the primes are h+1 and 2h+1. When neither prime equals 3, h must be divisible by 3: either nonzero residue of h modulo 3 makes one of the primes divisible by 3. The exceptional prime pair gives N=15.

| Uniform single-unit guarantee | Proof | Sharp example |
|---|---|---|
| All distinct odd primes, ≥3/4 | uv≥2 and F(h)≤1/2 | 15=3·5 |
| N>15, ≥5/6 | uv≥3, or uv=2 and F(h)≤5/18 | 21=3·7 |
| N>15 and q≤2p, ≥31/36 | uv=2 gives ≤5/36 misses; otherwise u≥2 and v≥3, giving ≤1/12 misses | 91=7·13 |
| q<2p−1, ≥11/12 | v/u<2 forces u≥2 and v≥3 | 35=5·7 |

For the third row, u=1 and q≤2p implies (v−2)h≤1 and h≥2, hence v=2. Also h|q−p gives the quantitative bound Pr(miss)≤(q−p)²/[2(p−1)(q−1)]. A close factor ratio makes this full-window sieve especially reliable per base.

## Exact partial windows and the cost of truncation

For T≥0 define A_m(T)=Σ_{d|m, d≤T}φ(d) and C_h(T)=Σ_{d|h, d≤T}φ(d)². For the first T positive exponents, success holds iff min(a,b)≤T and a≠b. Its exact probability is

    1 − [1−A_m(T)/m][1−A_n(T)/n] − C_h(T)/(mn).

The product term counts pairs with both local orders too large; the last term counts equal orders that fit. These two sets are disjoint. This classifies every cutoff, including T=0.

In particular success ≤ T[τ(m)/m+τ(n)/n], since A_m(T)≤Tτ(m), where τ counts positive divisors. For any fixed ε>0, τ(k)≤C_ε k^ε. Indeed, for primes ℓ≥2^(1/ε), every exponent satisfies e+1≤2^e≤ℓ^(εe). For the finitely many smaller primes, the supremum of (e+1)/ℓ^(εe) over e≥0 is finite. Multiplying proves the bound.

For balanced p,q of comparable size, success is therefore at most T N^(−1/2+o(1)) on each fixed N under uniform sampling of x. A constant hit probability requires T≥N^(1/2−o(1)). Polynomially many uniform bases in the input bit length cannot change this exponent, by the union bound. In particular a balanced rectangular difference cover of T exponents still needs width N^(1/4−o(1)) if this is its only source of separating tests. This is a bound on the tested window or grid width under the specified random-input model. It gives no general factoring time lower bound and imposes no comparable restriction on isolated huge exponents or nonuniformly selected small-order bases.

## One separator versus a strict zero product

Recovering factors from a proper gcd is weaker than demanding separate nonzero residues on both local sides before taking any gcd. There is an exact classification for the exponent family. Across *all* positive exponents a proper gcd exists precisely when a≠b. A strict off-axis product of two retained probe values exists precisely when a does not divide b and b does not divide a. Indeed a value divisible only by p needs an exponent divisible by a and not by b, possible precisely when b does not divide a; e=a then works. The other side exchanges a,b. Under the finite window bound W, strict recovery additionally requires max(a,b)≤W.

For unrestricted exponents let C=Σ_{d|h}φ(d)². With independent uniform local units the exact probability of that stricter success is

    1 − [Σ_{e|n} φ(e)gcd(e,m) + Σ_{d|m} φ(d)gcd(d,n) − C]/(mn).

For a fixed order e on the q side, a cyclic group of order m has gcd(e,m) elements whose order divides e. Apply inclusion-exclusion to a|b and b|a. At N=15 the possible local orders are 1,2 on the first side and 1,2,4 on the second. Every pair is comparable, so the strict success rate is zero even with every exponent, while the proper-gcd success rate is exactly 3/4.

## Cost of finding the exponent

A guarantee of a separating exponent does not locate it in polynomial time in log N. Directly scanning exponents costs W multiplications and gcd tests. To group those tests, take B=ceil(√W), J=ceil(W/B), and P(T)=∏_{j=0}^{B−1}(T−xʲ) over ℤ/Nℤ. Evaluate P at giant steps xⁱᴮ for i=1,…,J. Each factor in the i-th block is a unit times x^(iB−j)−1. Find the earliest block for which gcd(P(xⁱᴮ),N)>1 and scan that block in increasing exponent order. The first non-unit gcd inside the block occurs at min(a,b). If it equals N, both orders equal that exponent and this base cannot separate. A final block extending past W leaves the first event unchanged because min(a,b)≤W. Padding is optional.

Fast polynomial multiplication and monic remainder-tree multipoint evaluation over the composite ring give Õ(B+J)=Õ(N^{1/4}) ring operations per full attempt and Õ(N^{1/4}) residue storage. Intermediate polynomial inversions of leading coefficients are unnecessary for monic divisors. With a constant expected number of random bases, this yields the same expected asymptotic factoring cost, up to factors polynomial in log N. This complexity remains exponential in input bits. Classical baby-step giant-step collision and fast polynomial arithmetic are the relevant algorithmic tools.

## Why one cheap exponent can behave differently

Use only the public exponent N−1. Its local zero probabilities on units are h/(p−1) and h/(q−1), since gcd(N−1,p−1)=gcd(N−1,q−1)=h. Modular powering uses O(log N) multiplications. At 97·193, this one test succeeds with probability 1/2. At 101·107 it succeeds with probability 101/2650. In terms of u and v the exact success is (u+v−2)/(uv), between 1/(2u) and min(1,2/u). For u≥2 the lower bound strengthens to 1/u; for u=1 the success is 1−1/v≥1/2. Consequently the repeated single-exponent method has polynomially bounded expected trial count on a family if and only if (p−1)/gcd(p−1,q−1) is polynomially bounded in bitlength(N) throughout that family. The solver does not require this coindex as input. This gives an exact criterion for a genuinely inexpensive specialization; the worst-case general exponent window still incurs search cost.

## Validation

order_census.py independently enumerates the local orders for all 300 distinct pairs of odd primes up to 101. Across 606,128 unit pairs, the counts agree with the divisor formula. For all primes through 31 it also evaluates successive public exponents for all 9,428 units and verifies the first separator, including exhaustively checking every earlier exponent. The computed extremizers for the four bounds are 15, 21, 91 and 35 respectively. The census also cross-checks the partial-window formula at every integer cutoff through ⌊√N⌋ against counts from the separately enumerated local periods. Complete records are in order_census.json.

OrderStrict.lean proves the two-sided incomparability and window criterion. The core Lean module OrderWindow.lean proves the first-event and complete-window equivalences, the arithmetic sum-of-squares bound, and the numerical extremal cases. OrderGroups.lean uses mathlib to verify the exact cyclic census, its finite prime-field specialization, the complete exponent window, the Chinese-remainder equivalence on global units, and the unconditional 3/4 count bound. The arithmetic probability refinements beyond 3/4 are proved in prose above.

References: The cyclic structure of a finite field's multiplicative group is treated in [Rudnick, The multiplicative group of a finite field is cyclic](https://www.math.tau.ac.il/~rudnick/courses/undergradsem2018/primroot.pdf). The polynomial identity bound appears in [Thaler, Proofs, Arguments, and Zero-Knowledge, §3.4](https://people.cs.georgetown.edu/jthaler/ProofsArgsAndZK.pdf). Modern classical collision and order-finding context appears in [Harvey and Hittmeir, Deterministic methods for finding elements of large multiplicative order](https://arxiv.org/abs/2601.11131).

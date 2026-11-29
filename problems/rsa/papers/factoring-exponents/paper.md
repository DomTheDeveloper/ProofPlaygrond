# Reciprocal exponents in semiprime factoring

Dom the Developer · 28 November 2026

**Abstract.** The cost of factoring a product depends on the input model, the geometry of its factors and the unit of work. We derive an integer certificate for the cost of a small-multiplier Fermat search, compare it with deterministic factorial blocks, and recover both factors from a single weighted divisor count. These arguments yield sixth-root bounds for two explicit promises. For an unrestricted input we give the separate uniformity condition under which a family of reciprocal-exponent bounds would imply polynomial bit time.

# Factoring by size and by ratio

## The two sixth-root promises

Write $N=pq$ with $p\le q$ and let $b$ denote its binary length. A block of degree $m$ tests $m$ consecutive odd candidates at once by taking a gcd of their product with $N$. Evaluating $m$ blocks covers quadratically many candidates. The first useful degree is $O(\sqrt p)$ and fast polynomial arithmetic costs $\widetilde O(\sqrt p\,b)$ bit operations. Thus $p^3\le N$ suffices for sixth-root time. The algebraic certificate is $m^2\le p\Rightarrow m^6\le p^3\le N$. This promise allows unbalanced products.

A different promise applies even when both primes have the same bit length. Choose coprime positive $u,v$ with $uv\le6$, coprime to $N$. Let $P=up$, $Q=vq$, $s=\sqrt{PQ}$, and start the appropriate parity stream at $x\ge 2s$. At the target $P+Q=x+2j$ the discriminant is $(P-Q)^2$. Using $(P+Q-2s)^2\ge0$ gives $8sj\le(P-Q)^2$. The target therefore occurs within $1+(P-Q)^2/(8s)$ tests. Among the two integers $(P+Q\pm|P-Q|)/2$ are the two scaled factors. Their gcds with $N$ recover the prime divisors for distinct primes. Prime squares admit a direct integer-square-root test.

Set $D=|P-Q|$. For fixed $h>0$, the condition $D=O(N^{1/4+1/(2h)})$ gives $O(1+N^{1/h})$ tests on the successful stream. Doubling-stage scheduling charges only a constant number of streams, and the block work and bounded collision work are softly linear in the final stage size. In particular, $D=O(N^{1/3})$ gives a sixth-root guarantee. If $D\le N^{1/4}b^d$ with fixed $d$, the squared gap contributes at most $b^{2d}$ and the algorithm uses polynomial bit time on those inputs. These are sufficient conditions on an input family.

## What converging to zero establishes

A time bound of the form $N^{a(N)}$ has logarithm $a(N)\ln N$. Polynomial growth in the binary input length requires $a(N)\ln N=O(\ln\ln N)$. One machine satisfying $C_hN^{1/h}$ for every fixed $h$ has subpower growth. If the same constants satisfy $C_h\le B h^d$ uniformly, one may take $h=\lceil\ln N\rceil$ and obtain polynomial bit time. The converse follows by bounding $b^d$ by a constant times $h^d2^{b/h}$. The quantifier order is part of the statement.

A reported deterministic envelope $\exp(3(\ln N)^{3/4})$ illustrates the distinction. With $y=(\ln N)^{1/4}$ the sharp continuous inequality is $3y^3-y^4/h\le (2187/256)h^3$, with equality at $y=9h/4$. This produces an explicit superpolynomial root prefactor. Establishing a polynomial prefactor for one unconditional classical algorithm on all semiprimes remains open. Source references and the different randomized expected-time comparison appear below.

## Witnesses and scope

The benchmark contains 47 independent-label products between 40 and 120 bits and three deliberately constructed 2,048-bit inputs. The two balanced large examples satisfy $q-p=34\cdot2^{512}$ and $3p-2q=79\cdot2^{512}+1$, respectively. All four large factors are individually certified Proth primes. On the second product $q-p$ has 1,023 bits. Multiplier six reaches the scaled relation on candidate 417. The unscaled search needs approximately $2.84\times10^{306}$ candidates. Lean verifies the certified primality of all six factors across the three large fixtures. The executable reads only the integer product. The exact input construction is essential to interpreting these counts.

The Lean catalogue identifies each theorem and its hypotheses. Timings describe one machine. The unrestricted polynomial-time problem remains open.

# Implementation, measurements and derivations

## Measured performance

| Product bits | Distinct inputs | Hybrid (s) | Blocks alone (s) | GNU factor (s) |
|---:|---:|---:|---:|---:|
| 40 | 5 | 0.001595 | 0.00327 | 0.00118 |
| 48 | 5 | 0.001871 | 0.008765 | 0.001074 |
| 56 | 5 | 0.002877 | 0.035048 | 0.001316 |
| 64 | 7 | 0.004372 | 0.147482 | 0.002013 |
| 72 | 7 | 0.019662 | 0.898311 | 0.006251 |
| 80 | 5 | 0.062959 | 4.668335 | 0.02277 |
| 88 | 3 | 0.150759 | — | 0.057843 |
| 96 | 3 | 1.033271 | — | 0.350616 |
| 104 | 3 | 4.408175 | — | 1.054978 |
| 112 | 3 | 9.035074 | — | 3.320422 |
| 120 | 1 | 26.185987 | — | 29.692344 |

All reported times are wall seconds from starting a process to obtaining its factors, including startup for GNU coreutils 9.7 and both C++ modes. Each input was timed once per method. The table gives the median across distinct inputs in each row, on a Linux AMD EPYC 9V74 host with GCC 14.2 and GMP. Ratios apply only to these implementations and fixtures. The raw file also records internal C++ times. Above 80 bits the ordinary balanced tests used the hybrid and GNU. The two constructed gap cases used the hybrid and a direct independent check of the successful multiplier. Block-only and general-purpose comparison timings were omitted for the gap cases.

The balanced fixtures used two different primes of equal bit length. SHA-256 labels select starting points in the top quarter of each input range, and the generator takes the next prime. The factors are below 2⁶⁴ and were checked independently. The test data for choosing the collision budget used separate labels. Each solver received only the product, and every returned pair was checked against the generated primes.

## Three 2,048-bit tests with known structure

| Prime lengths and construction | Successful search | Checks on winning multiplier | Checks over all six multipliers | Hybrid wall (s) |
|---|---|---:|---:|---:|
| 31 + 2,017, small prime | Brent collision | — | 11,904 | 0.139254 |
| 1,024 + 1,024, small q−p | Multiplier 1 | 193 | 1,153 | 0.038501 |
| 1,024 + 1,024, small 3p−2q | Multiplier 6 | 417 | 2,657 | 0.034449 |

The two balanced cases contain two certified 1,024-bit primes each. The generator deliberately made p close to q in the first case and 3p close to 2q in the second. The executable receives neither relation. The first satisfies q−p = 34 · 2⁵¹². The second satisfies 3p−2q = 79 · 2⁵¹² + 1. Its ordinary gap has 1,023 bits and its scaled gap has 519 bits. Its unscaled Fermat search would take 2.8375607 × 10^306 candidates, exactly (p+q)/2−⌊√N⌋ before rounding the displayed scientific notation. Its successful multiplier is 6. The reported tests on a winning stream exclude the other five streams and the bounded collision search. The table and raw file include total counts and wall time.

The unbalanced case used the 31-bit prime 1,913,917,751 and the 2,017-bit Proth prime q = 99,801 · 2²⁰⁰⁰ + 1. Each large prime in all three fixtures has the form K · 2ᵉ + 1 for an explicitly recorded odd K < 2ᵉ. The certificates verify a^((q−1)/2) = −1 modulo the proposed prime q. For any prime divisor $\ell$ of q, this forces 2ᵉ to divide $\ell$−1. Such a divisor exceeds √q, proving primality. For the unbalanced fixture, a = 5. Independent balanced 2,048-bit random inputs were outside the experiment.

## The deterministic algorithm

For each m = 1, 2, 4, …, run up to 64m square tests for each of six multipliers, give a fixed-seed Brent search at most A m steps, then advance the block search. The default A is 1,024. Every candidate split is checked with integer arithmetic. Over the stages through m the total collision budget is A(2m−1). The block search alone guarantees termination for composites, including when every collision seed fails. The implementation uses batched gcds, one- or two-limb Montgomery products for odd moduli of at most 127 bits and GMP above that. The budget controls a genuine tradeoff. On the separate 80-bit budget-comparison inputs, the median internal times were 1245.0, 120.3 and 62.5 ms at A = 64, 1,024 and 4,096. On the 40-bit prime controls the corresponding values were 27.4, 62.2 and 130.3 ms. [Brent, BIT, 1980](https://maths-people.anu.edu.au/brent/pub/pub051.html)

Write P_m(u) as the product of the m consecutive odd candidates 2(u+j)+1 for 0 ≤ j < m. With Q_m(i) = P_m(mi), the first m samples cover every positive odd candidate below 2m², and

$$Q_{2m}(i)=Q_m(2i)Q_m(2i+1).$$

Q_m is a degree-m polynomial in i modulo N. Interpolate its samples at 0 through m to the missing indices through 4m+1, or truncate as soon as the required blocks cover √N. The interpolation implementation stores factorial residues at fixed byte width and retains only the needed coefficients of each packed product. Each gcd of a block product with N can reveal a proper factor. If the gcd equals N, inspecting the blocks and then the candidates in a block separates the factors. The first such block containing a prime divisor yields a proper gcd while its candidates are smaller than N. All blocks prior to the final one lie below √N, and the final rounding adds fewer than 2m candidate units. The finitely many smallest inputs are also covered directly. [Bostan, Gaudry and Schost, SIAM Journal on Computing, 2007](https://specfun.inria.fr/bostan/publications/BoGaSc07.pdf)

The shift uses Lagrange interpolation. For x > m the value is

$$Q_m(x)=\frac{x!}{(x-m-1)!}\sum_{j=0}^{m}\frac{(-1)^{m-j}Q_m(j)}{j!(m-j)!(x-j)} \pmod N.$$

The inner sums are coefficients of one convolution. Each unreduced coefficient is at most (m+1)(N−1)², so byte-aligned integer packing with radix greater than that bound has no carries between coefficients. One GMP multiplication performs the convolution. Every denominator is checked for invertibility collectively via a gcd before use. An obstructing nonunit itself yields a split.

For the least prime divisor p, some stage with m = O(√p) covers p. At each stage there are O(m) modular operations and one integer convolution with O(m(log N + log m)) packed bits. With fast multiplication this is $\widetilde O(\sqrt p\,\log N)$ bit work and softly linear storage in the same quantity. The notation suppresses polylogarithmic factors in the bit work bound. For balanced semiprimes this yields the usual fourth-root upper bound up to logarithmic factors. If p ≤ N^(1/3) the same executable has a sixth-root bound up to logarithmic factors. More generally p ≤ N^(2/k) gives the kth-root bound. The fixed collision schedule preserves these guarantees.

## The sixth root from the gap between two multiples

The executable scans k = 1 through 6 on every odd non-square semiprime that survives the small-prime check. For each k it starts at the least integer X ≥ 2√(kN) of the appropriate parity. One stream per k covers every coprime allocation k = uv. Each stream tests 64m consecutive parity-compatible values per stage, advancing X by 2. The difference X²−4kN is updated by adding 4X+4. A square gives a split by taking the gcd of (X−√(X²−4kN))/2 with N. For an odd k, X is even. For an even k with coprime u,v, X is odd. [Lehman, 1974, as analyzed by Harvey](https://arxiv.org/abs/2010.05450)

At X = up+vq, the difference is (up−vq)². If k is coprime to N, that representation yields a proper factor. The number of checks in the relevant stream is bounded by

$$1+\frac{(up-vq)^2}{8\sqrt{uvN}}.$$

Indeed the displacement up+vq−2√(uvN) is (up−vq)²/(up+vq+2√(uvN)). Its denominator is at least 4√(uvN), and successive candidates differ by two. The integer theorem in Lean handles the initial ceiling. With a fixed list of six multipliers the extra work at each stage is O(m) tests on O(log N)-bit integers. If a stream needs J tests, the successful stage has m = O(J), hence all work through that stage is softly linear in J times the bit length. Combined with the small-factor method this gives

$$\widetilde O\!\left((\ln N)\min\left\{\sqrt p,\;1+\min_{u,v}\frac{(up-vq)^2}{\sqrt{uvN}}\right\}\right),$$

where p is the smaller prime and the inner minimum ranges over coprime positive u,v with uv ≤ 6 and coprime to N. The small-prime check handles the excluded divisibility cases. The statement includes the cost of the other streams, block shifts and bounded collision work.

| Time up to logarithmic factors | Sufficient scaled gap for a fixed u,v |
|---|---|
| $N^{1/2}$ | $O(N^{1/2})$ |
| $N^{1/3}$ | $O(N^{5/12})$ |
| $N^{1/4}$ | $O(N^{3/8})$ |
| $N^{1/5}$ | $O(N^{7/20})$ |
| $N^{1/6}$ | $O(N^{1/3})$ |
| $N^{1/h}$ | $O(N^{1/4+1/(2h)})$ |
| Polynomial in the bit length | $O(N^{1/4}(\ln N)^d)$ for fixed d |

The first two rows describe the gap search in isolation. The block fallback already has a fourth-root worst-case bound up to logarithmic factors. Neither a fixed small gap nor a small scaled gap is guaranteed for all balanced prime pairs.

There is an exact geometric explanation. Set x = √(q/p) and s = √(u/v). Then

$$up+vq-2\sqrt{uvN}=\frac{v\sqrt N}{x}(x-s)^2.$$

For x in [1,√2], J early probes at one multiplier cover only a neighborhood of radius O(√J N^(−1/4)/√v) around each represented s. This also quantifies the limitation of adding more slopes. Suppose one tests the first J positions at every k ≤ H and wants these neighborhoods to cover the entire continuous interval. For J small enough compared to √N the radii are less than 1/4, so every contributing u is comparable to v, v = O(√H), and only O(v) numerators contribute for a given v. Summing the lengths gives O(√J N^(−1/4) H^(3/4)). Since H ≤ HJ, covering an interval of fixed positive length requires HJ = Ω(N^(1/3)). Larger J already costs at least this much. This is a geometric coverage bound for that uniform scanning strategy. Prime-product inputs are discrete, and faster algorithms can batch arithmetic across probes.

## A bound for sweeping all small multipliers

The continuous covering obstruction has a short direct proof. Let $H=t^2$ be the largest multiplier, with $t\ge1$. Take the normalized square-root ratio $x=1+1/(8t)$, which has $1\le x^2\le2$. Every tested direction $a=\sqrt{u/v}$ has $uv\le H$. If $u\le v$, then $a\le1$. If $u>v$, then $v\le t$ and $a^2\ge1+1/t$. This gives $a\ge1+1/(4t)$, since the square of the latter lower bound is at most $1+1/t$. In both cases $|x-a|\ge1/(8t)$.

The displacement at that ratio is $v\sqrt N(x-a)^2/x$. Reaching the target in $J$ step-two probes requires this displacement to be at most $2J$. Using $v\ge1$ and $x\le2$ gives $\sqrt N\le256HJ$. This replaces the earlier cube-root lower bound for this particular uniform scan of a continuous interval. Realizable prime ratios are discrete, and different allocations of probes can change the budget.

## One evaluation on a multiplication network

Let b be the bit length of N, w = ⌈b/2⌉ and B = 2ʷ. For N = pq with p ≤ q the eligible first factors are the proper divisors d < B. At least p qualifies because p² ≤ N < B². There are either one or two eligible divisors. A prime square contributes its root once. A multiplication network with widths w and b−1 excludes the trivial pairs by construction. The existing Rudich–Rousseau network instead fixes the high bits of its first operand to zero. It then includes 1, whose known contribution is subtracted. [Rudich and Rousseau, 2026](https://hexagonmath.org/2610.00600v1)

Choose M ≥ 2B. A local digit or group of digits contributing a to d receives weight 1 + Ma modulo M². Multiplication adds the digit contributions because the cross term is divisible by M². Summing over valid settings consequently gives a public residue Z = c + MS, where c counts the eligible first factors and S sums them. Both lie below M. Recover c and S by division with remainder. If c = 1, S is the smaller factor. If c = 2, the two factors are (S ± √(S²−4N))/2. The public power-of-two choice M = 2B uses at most b+3 bits per residue. The odd choice M = 2B+1 uses at most b+4 and permits division by powers of two in signed contraction identities. Ranks calculated specifically in characteristic three require a separate cost analysis over the enlarged ring. This is a packed form of the first-moment computation used in expectation semirings. [Li and Eisner, 2009](https://aclanthology.org/D09-1005/)

For N = 899 the factors are 29 and 31. With B = 32 and M = 64, the tensor network returns 3,842. Division by 64 gives S = 60 and c = 2. The discriminant is 4. On the identical schoolbook multiplication graph, the clamped prefix method used four forward evaluations and 1,032,472 scalar ring operations. The packed method used one evaluation and 942,553 such operations. These counts omit indexing, reductions, allocation and final integer decoding. The shape of each baseline table is reduced when a prefix bit becomes fixed.

Two other exact implementations are included. Over the field of three elements, mark the first-factor bits by indeterminates and differentiate the resulting formal sum of products at all ones. Each bit marginal is the exact number, between 0 and 2, of eligible factors having a one at that position. Their binary weighted sum is S. A reverse pass needs O(C) field operations for a given marked arithmetic circuit of C binary gates and stores intermediate values. In the Boolean network, retaining one feasible eliminated bit per table entry and following those choices backwards also gives a split. Multiplicative inputs were never pruned using their unknown factors. On 899 the Boolean method was the fastest of the four network methods. [Darwiche, A Differential Approach to Inference](https://arxiv.org/abs/1301.3847) · [Baur–Strassen theorem for arithmetic circuits](https://cse.buffalo.edu/faculty/atri/courses/matrix/matrix-vect-notes.pdf) · [Dechter, 1999](https://ics.uci.edu/~dechter/publications/r76A.pdf)

For the dense schoolbook representation, the first- and second-operand bits induce a complete bipartite subgraph through the AND constraints. At the first elimination of an operand bit all opposite operand bits are still adjacent. For odd N this forces a dense bucket of at least w bits in any such order before clamping. The one-pass extraction removes repeated evaluations while leaving this exponential tensor cost. The formal proof on the signed network establishes the value of its marked valid settings. The package contains no runtime certificate for executing its modified recursive contraction.

## How much faster can the root exponent converge?

A November 2026 preprint reports a zero-error randomized classical algorithm with worst-case expected bit time $L_N[1/3,105]$. Its guarantee is distinct from the deterministic guarantee of the executable above. A separate preprint reports expected $L_N[1/3,2.97]$ under Dirichlet GRH. These are preprint results. The Google authors describe a companion Lean formalization for subsequent release. [Cogentic, Theorem 1](https://github.com/google-research/google-research/tree/master/cogentic_research_papers/integer_factorization) · [Multilevel descent, Theorem 1.2](https://crypto.sjtu.edu.cn/factoring.pdf)

For any positive c in a bound of this form, write x = ln N and f(x) = c x^(1/3) (ln x)^(2/3). The effective exponent on N is c(ln x/x)^(2/3). The main term crosses N^(1/k) when x/ln x = (ck)^(3/2), so sufficient logarithmic input size grows on the order of k^(3/2) ln k. Optimizing f(x)−x/k bounds the root prefactors of the same expected-time algorithm.

At the large maximizer, f′(x) = 1/k gives x = (ck/3)^(3/2) ln x (1+2/ln x)^(3/2). Consequently ln x ∼ (3/2)ln k, x ∼ c^(3/2) k^(3/2)ln k/(2√3), and f(x)−x/k ∼ 2x/k. The derivative is eventually strictly decreasing. Bounded x contributes O(1). For a limsup time guarantee use c+ε and then let ε decrease to zero. Thus one can choose root prefactors satisfying

$$\mathbb E[T(N)]\le C_k N^{1/k},\qquad
\limsup_{k\to\infty}\frac{\ln C_k}{\sqrt{k}\ln k}\le\frac{c^{3/2}}{\sqrt3}.$$

Equivalently this yields $C_k=k^{O(\sqrt{k})}$ in expected time. The earlier deterministic envelope $\exp(3(\log N)^{3/4})$ yields $C_k=\exp(O(k^3))$ by direct optimization. A polynomial in k for one algorithm would give polynomial bit time by taking k = ⌈ln N⌉. The reported results leave that gap open. [Deterministic bound, Theorem 1.1](https://github.com/google-research/google-research/tree/master/cogentic_research_papers/deterministic_factoring_l34)


## A proof of the sharp prefactor using upper and lower bounds

The supremum in the expected-time comparison can be controlled without assuming a particular maximizer. Put $c=3d^2$, $s=\sqrt k$, $L=\log k$ and $g=\sqrt{1+1/L}$. For $x\ge1$, set $z=x^{1/3}$ and $w=(\log x)^{1/3}$. The inequality $3a^2z-z^3\le2a^3$ follows from $(z-a)^2(z+2a)\ge0$. Substituting $a=dsgw$ bounds $f(x)$ by $x/(sg)^2+2d^3sg\log x$. Apply $\log x\le\log X+x/X$ at $X=8d^3s^3L$. For $L\ge1$, the sum of the two resulting coefficients of $x$ is at most $1/k$. Hence

$$\frac{\sup_{x\ge1}(f(x)-x/k)}{sL}\le
 2d^3 g\left(\frac32+\frac{\log L+\log(8d^3)}{L}\right).$$

For large $k$, take $x=d^3s^3(3L/2)$. Then $\log x\ge3L/2$. At this point the normalized difference is at least $3d^3$. The upper bound tends to the same value $3d^3=c^{3/2}/\sqrt3$. Lean checks both inequalities and the limit. The result concerns conversion of the stated envelope into root bounds. An algorithm whose time falls below that envelope may admit smaller prefactors.

# Public exponent ranks

**28 November 2026.** On a triangle of Lehman coefficient pairs guaranteed to contain an approximation for every balanced semiprime, the public exponent used by Harvey has an exact rank function. One integer square root evaluates its prefix count. This gives access by rank to a candidate set of order $N^{1/3}$ using time polynomial in the bit length of $N$. The factor-dependent collision inside that set remains unresolved. The experiments below measure two rules for choosing a direction and a separate bound limits one way to batch the coefficients.

## A triangle that covers every balanced input

Write $N=pq$, with odd primes $q<p\le 2q$. For $4\le R\le N/4$ put $Q=\lfloor \sqrt R/2\rfloor$. Use the whole triangle

$$\mathcal T_Q=\{(a,b):1\le b\le Q,\ b\le a\le2b\}.$$

It contains $Q(Q+3)/2$ pairs. The Dirichlet approximation theorem gives $1\le b\le Q$ and an integer $a$ with $|a-bp/q|\le1/(Q+1)$. As $b\le bp/q\le2b$ and the error is below one, this $a$ lies between $b$ and $2b$. For this pair, $ab\le2Q^2\le R$ and

$$0\le aq+bp-2\sqrt{Nab}
=\frac{(aq-bp)^2}{aq+bp+2\sqrt{Nab}}
\le\frac{\sqrt N}{4(Q+1)^2\sqrt{ab}}.$$

Thus restricting the search to this triangle preserves the order of the usual Lehman window for balanced inputs. The candidate-count theorem below also holds for any integer $N\ge8Q^2$, whether prime or composite. [Harvey, Lemma 3.3 and Algorithm 4.2](https://arxiv.org/pdf/2010.05450)

## An exact public prefix in one square root

Let $F(a,b)=\lceil2\sqrt{Nab}\rceil$ and let $E(a,b)=aN+b-F(a,b)$. Harvey uses $\alpha^{E(a,b)}\bmod N$ as an initial value for each pair. Two identities give the order of the unexponentiated integers.

1. $E(a,b)=\lfloor(\sqrt{aN}-\sqrt b)^2\rfloor$.
2. $(a-1)N<E(a,b)<aN$. Indeed $ab\le2Q^2$ gives $F\le N$, and $2\sqrt{Nab}>b$. Within row $a$, $E$ decreases strictly as $b$ increases. The derivative of the unrounded expression in $b$ is $1-\sqrt{aN/b}<-1$ on $b\le a$ for $N\ge8$.

Consequently the order of the coefficient pairs is identical for every admissible $N$ at fixed $Q$. Each row is read in increasing $a$, and its entries in decreasing $b$. The absolute positions of the exponents on the number line still depend on $N$. Each completed row $a$ contributes $\min(a,Q)-\lceil a/2\rceil+1$ pairs. To count the rows through an integer $u$, set $t=\min(2Q,\max(0,u))$, $s=\min(t,Q)$ and use

$$C_Q(u)=s(s+1)/2+(t-s)Q-\lfloor(t+1)^2/4\rfloor+t.$$

For a public integer threshold $h\ge0$, take $k=\lfloor h/N\rfloor$. Rows $1$ through $k$ count in full. When $k<2Q$, the only partial row is $a=k+1$. There $aN\ge h+1$, so the strict comparison at the boundary gives the following equivalences.

$$E(a,b)\le h
\iff (\sqrt{aN}-\sqrt b)^2<h+1
\iff b>(\sqrt{aN}-\sqrt{h+1})^2.$$

The first allowable integer is therefore

$$b_0=aN+h+2-\lceil2\sqrt{aN(h+1)}\rceil.$$

Add $\max(0,\min(a,Q)-\max(\lceil a/2\rceil,b_0)+1)$ to $C_Q(k)$. Negative thresholds give zero and $k\ge2Q$ gives the full triangle. The formula handles perfect squares and ties using integer arithmetic. Given a one-based rank, binary-search $C_Q(a)$ to select its row and then count $b$ down from $\min(a,Q)$. Both queries take polynomial bit time in the inputs. For the thresholds of interest the integers have $O(\log N)$ bits.

**Example.** Take $N=667=29\cdot23$ and $Q=6$. There are 27 pairs. Exactly one pair satisfies the Dirichlet bound $|23a-29b|\le23/7$, namely $(5,4)$. Here $4Nab=53\,360=231^2-1$, $E=3108$, and the prefix counts at 3107 and 3108 are 9 and 10. With the successful rank supplied for comparison, bisection probes ranks $14,7,10$. Finding this target in the example used the supplied factors. The count and the inverse rank use only $N,Q$ and their public query.

**Two products differing in one bit take opposite first branches.** Using the public choice $R=\lfloor N^{1/3}\rfloor$, both products below give $Q=6$ and the same ordered list of 27 coefficient pairs. Their bitwise XOR is exactly $65\,536=2^{16}$. Exhaustive checking gives exactly one pair satisfying $|aq-bp|\le q/7$ for each product.

| $N$ | $p$, $q$ | Unique pair $(a,b)$ | Rank | Probes with a correct comparison |
|---:|---|---|---:|---|
| 5,151,631 | 2,539 and 2,029 | (5,4) | 10 | 14, 7, 10 |
| 5,217,167 | 2,699 and 1,933 | (7,5) | 17 | 14, 21, 17 |

Thus the order of the list, the low 16 product bits and every bit above the one flipped are identical. A method that uses the flipped bit or its interactions with other bits still has both full inputs available. This finite example specifically rules out predicting the first branch from the shared data alone.

**2,048-bit tests.** For each supplied example set $R=\lfloor N^{1/3}\rfloor$. The number of pairs has 680 bits in every case. I checked 261 public ranks per example, including the two ends and random interior positions. Both $\#\{E\le h-1\}=k-1$ and $\#\{E\le h\}=k$ held at the exponent selected by rank $k$. Separately, I used the supplied factors to locate the last continued-fraction convergent of $p/q$ whose denominator is at most $Q$. These three guaranteed directions were at 6.772916%, 0.766165%, and 45.380088% of the ordered lists for examples 13, 14, and 15, respectively. Further directions can satisfy the Lehman window. The three percentages concern this choice of convergent.

**What the missing comparison would compute.** At the correct linear form $u=aq+bp$, one has $u^2-4Nab=(aq-bp)^2$ and $E-(u-F)=(p-1)(aq-b)$. The latter identity gives the collision of powers modulo $p$. An ordinary prefix includes every coefficient pair meeting its threshold. To use bisection to find a factor, a comparison must detect whether any pair in the prefix has a successful offset $u-F$ in its Lehman window. One factor-free specification checks for a square discriminant and a resulting nontrivial gcd with $N$. The prefix formula above never evaluates that condition. [Harvey, Algorithms 4.1 and 4.2](https://arxiv.org/pdf/2010.05450)

## What really varies in $N^{x}$

| Deterministic bound, up to subpower factors | Source of the saving |
|---|---|
| $N^{1/2}$ | Trial division tests potential factors up to the square root. |
| $N^{1/3}$ | Lehman balances the number of multiplier groups against the lengths of their search windows. |
| $N^{1/4}$ | Pollard–Strassen batches potential divisors with polynomial product and evaluation methods. |
| $N^{2/9}$ | Hittmeir organizes Lehman candidates into groups for a baby-step/giant-step search. |
| $N^{1/5}$ | Harvey shares one baby-step list across the groups. |

The nonreciprocal intermediate exponent $2/9$ is part of the historical sequence. Each saving changes the work performed per group, how many groups are covered, or how much precomputation they share. [Lehman](https://doi.org/10.1090/S0025-5718-1974-0340163-2) · [Harvey's historical and technical account](https://web.maths.unsw.edu.au/~davidharvey/talks/rtca2023.pdf)

There is also an infinite family with an explicit denominator. Hales and Hiary solve the $r$-power divisor problem for $r>1$ with leading term $M^{1/(2r+3)}$. Its exponents are $1/7,1/9,1/11,\ldots$. The method exploits the multiplicity of a hidden factor, through the small error between $aq+rbp$ and $(r+1)(ab^rM)^{1/(r+1)}$ when $M=p^rq$. Harvey and Hittmeir list all positive $d$ with $d^r\mid M$ with leading term $M^{1/(4r)}$. [Hales and Hiary, Theorems 1.1–1.2](https://doi.org/10.1007/s11139-024-00959-7) · [Harvey and Hittmeir, Theorem 1.1](https://doi.org/10.1007/s40993-022-00387-w)

On $M=N^r$ these two leading terms become $N^{r/(2r+3)}$ and exactly $N^{1/4}$. The second equality holds for every $r$. Even the refined local estimate $M^{\theta(1-\theta)/r}$, with $\theta=\log_M(p^r)$, becomes $N^{\theta(1-\theta)}$ with $\theta=\log_N p$, independent of $r$. For balanced $p,q$ this has exponent close to $1/4$. The estimates apply to the size of the actual input to each algorithm. A returned nontrivial divisor of $N^r$ can itself be a known power of $N$. [Harvey and Hittmeir, §4](https://doi.org/10.1007/s40993-022-00387-w)

There is an elementary obstruction to raising just one hidden prime to a higher multiplicity. If $v_p(M)\ne v_q(M)$ for a publicly constructed positive integer $M$, let $t$ be the largest integer with $N^t\mid M$. Then $\gcd(N,M/N^t)$ gives the prime of larger multiplicity. Dividing out whole copies of $N$ and taking this gcd already costs polynomial time for a polynomial-bit $M$. If both multiplicities are at least $r$, then $M\ge N^r$. These identities cover the direct powering idea.

For a running-time bound $N^{x(N)}$ and $n=\lceil\log_2 N\rceil$, the scale for polynomial bit time is $x(N)=O(\log n/n)$. A rate such as $1/\sqrt n$ goes to zero and gives $2^{\Theta(\sqrt n)}$. Lenstra and Pomerance already proved a general **expected-time** bound with $x(N)\to0$ in 1992. Rudich and Rousseau's October 2026 preprint reports a deterministic $N^{o(1)}$ bound. Shunia's November preprint describes a deterministic exact divisor-prefix calculation with bound $2^{O(n/\sqrt{\log n})}$. These last two are preprint claims, and their full proof developments were not independently rebuilt here. [Lenstra and Pomerance](https://math.dartmouth.edu/~carlp/PDF/paper85.pdf) · [Rudich and Rousseau](https://hexagonmath.org/2610.00600v1) · [Shunia](https://hexagonmath.org/2610.00711v1)

## Testing the direction chosen by the full public product

For the mixed recovery criterion define $K=\lceil\operatorname{bitlength}(N)/4\rceil$. For an odd-over-odd candidate $\lambda=a/b\in[1,2]$, the real agreement is $t=\lfloor-\log_2|a/b-p/q|\rfloor$. The modular agreement is $s=\max(v_2(aq-bp),v_2(ap-bq))$, with $v_2(0)=+\infty$. Record $\min(K,s+t)$, taking the exact ratio to score $K$. A high score represents the existence of a mixed guess at that quality. It is computed after candidate generation using the labels. For $s+t\ge K$ the residue-root list and the short ratio interval give the mixed recovery guarantee. The spatial width in the scaled divisor variable is $O(\sqrt N/2^{s+t})$, at most $O(N^{1/4})$ at threshold, to which the short-interval theorem of Lenstra applies with a constant number of pieces. [Lenstra, *Lattices*, §15](https://pub.math.leidenuniv.nl/~stevenhagenp/ANTproc/06hwl.pdf)

I chose the 413 reduced odd-over-odd seed ratios $a/b\in[1,2]$ with odd denominator at most 64. Set $x$ to the nearest odd integer to $\sqrt{Nb/a}$. For each $1\le j\le K$, take the integer $y$ nearest $N/x$ satisfying $xy\equiv N\pmod{2^j}$. The new direction is the larger of $x,y$ divided by the smaller. Discard ratios outside $[1,2]$. The controls replace the right-hand side of the congruence with $N+2$ or $N+8$, retaining the same real target, seeds and search budget. The latter control preserves the first three product bits.

| Supplied product | Fixed seeds | Lift with $N$ | Lift with $N+8$ | Deepest true prefix, moving both coordinates and ranking by product error |
|---|---:|---:|---:|---:|
| 13 | 15 | 21 | 22 | 7 |
| 14 | 12 | 20 | 24 | 8 |
| 15 | 13 | 19 | 20 | 8 |

Each entry in the three score columns gives the best mixed score reached, with recovery threshold 512. The last column counts genuine consecutive residue bits retained by a different search. All three true products and their supplied factor pairs were checked by exact multiplication.

There is a reason a fixed $x$ runs out of modular information. On a valid product lift, multiplication by the odd unit $x$ gives

$$x(yq-xp)\equiv p(q^2-x^2),\qquad x(yp-xq)\equiv q(p^2-x^2)\pmod{2^j}.$$

While $y$ can keep moving, the two valuations, each truncated at $j$, agree exactly with those of $q^2-x^2$ and $p^2-x^2$. Once $j$ exceeds both finite valuations, all later lifts have the same true modular agreement. The maximum of this saturation level across all seeds was 13, 14 and 14 bits on the three inputs. Earlier levels can coincidentally match more bits than the level enforces.

For the moving search I used 17 evenly spaced seed ratios from 1 through 2 and retained four states per seed at each depth. Each odd solution $(r,t)\bmod 2^j$ of $rt\equiv N$ has exactly two valid children. Choose the child bits $u,v$ subject to $u+v\equiv(N-rt)/2^j\bmod2$. Represent each child by integers $X,Y$ nearest the seed's real coordinates in their residue classes. Rank by $|XY-N|$, with total coordinate displacement as a tie-breaker. A comparison that ranked the same tree by displacement alone retained a true branch for 12, 6 and 10 bits. In both runs the supplied labels were used only to check survival and measure the resulting candidates.

In each of eight fresh, reproducibly seeded bands I sampled 64 distinct balanced prime pairs from the top quarter of the indicated factor size. Each product thus has exactly the stated bit length and each ratio lies below $4/3$. The full-size supplied examples are separate from these samples. The entries below count scores attaining $K$ among the 64 products in each row.

| Product bits | $K$ | Fixed seeds | Lift with $N$ | Lift with $N+8$ |
|---:|---:|---:|---:|---:|
| 24 | 6 | 64 | 64 | 64 |
| 32 | 8 | 64 | 64 | 64 |
| 48 | 12 | 59 | 64 | 64 |
| 64 | 16 | 18 | 62 | 63 |
| 80 | 20 | 2 | 21 | 24 |
| 96 | 24 | 0 | 4 | 2 |
| 112 | 28 | 0 | 0 | 0 |
| 128 | 32 | 0 | 0 | 0 |

## How much a straight batch can cover

Harvey's search budgets, ignoring logarithmic factors, are $R$ for the coefficients, $m$ for shared baby steps and $G=\sqrt N/(\sqrt R\,m)$ for longer intervals. The proposed $N^{1/6}$ balance would use $R=N^{1/3}$ and $m=N^{1/6}$. Suppose a batch lies along an integer line and uses one affine prediction for $F(a,b)$ with uniform error at most $cm$, for a fixed $c$. Allow the lines and their predictions to depend on the full $N$. [Harvey, §3 and Proposition 4.2](https://arxiv.org/pdf/2010.05450)

Along $(a+tu,b+tv)$ let $f(t)=2\sqrt{N(a+tu)(b+tv)}$. Where the coordinates are positive,

$$f''(t)=-\frac{\sqrt N\,(av-bu)^2}{2[(a+tu)(b+tv)]^{3/2}}.$$

Take a balanced convex subregion inside the coefficient triangle with both coordinates comparable to $\sqrt R$. For example take $B=\lfloor Q/2\rfloor$ and $B\le b\le a\le2B$. Inside it $ab\le R$ also between any two of its points. Off an origin line, integer $av-bu$ is nonzero, so $-f''\ge\kappa=\sqrt N/(2R^{3/2})$. At three ordered integer parameters $t_1,t_2,t_3$, the excess of $f(t_2)$ above the endpoint chord is at least $\kappa(t_2-t_1)(t_3-t_2)/2$. Subtract a quadratic with constant second derivative to get this inequality directly from concavity.

Five collinear integer points have gaps of at least two on each side of the median, using a primitive integer step on the line. When $R^3\le N$, the excess is at least one. Exact affine ceilings on those five points would give excess strictly below one because each ceiling changes the underlying value by less than one. Thus five points cannot share an exact affine ceiling. With error $cm$, the allowable excess is at most $2(cm+1)$. A median-point argument then bounds the number in a single batch by

$$O(1+\sqrt m\,R^{3/4}/N^{1/4})=O(1+\sqrt{R/G}).$$

Lines through the origin contain at most one positive primitive coefficient pair. The triangle above contains $\Theta(R)$ primitive pairs. One elementary proof counts the whole square before taking its symmetric half. The number of noncoprime pairs is at most $B^2\sum_{d\ge2}d^{-2}+O(B\log B)$, and $\sum_{d\ge2}d^{-2}=\pi^2/6-1<1$. Thus the number of individually processed affine batches must satisfy

$$L=\Omega(R/(1+\sqrt{R/G}))=\Omega(\min(R,\sqrt{RG})).$$

At $R=N^{1/3}$ and $m=N^{1/6}$ this gives $L=\Omega(N^{1/4})$. More generally, if $R\le G$ the budgets $(L,m,G)$ dominate $(R,m,G)$ up to constants. Their maximum is at least of order $N^{1/5}$ since $RG^2m^2=N$. If $R\ge G$, use $L\gtrsim\sqrt{RG}$ and $(\sqrt{RG})^2Gm^2=N$ for the same result. This proof applies to algorithms that pay per explicit affine batch and retain the $m,G$ budgets. Nonlinear aggregation and shared evaluation across many batches lie outside its hypotheses. The exact prefix count sidesteps this cost by visiting only the partially counted row.

On five finite grids, 210,724 nonradial equally spaced triples were exhaustively checked. Fifty had exactly affine ceilings. The longest observed runs were $3,3,4,4,3$ as the grid sizes increased, so four can actually occur. Stănică's November 4 preprint gives an independent example of nonlinear aggregation through missing residue classes of a quadratic image. Its bound retains leading exponent $1/5$. [Stănică, §3](https://arxiv.org/html/2611.06580v1)


# Factoring with ratio information

**28 November 2026** · Classical bit complexity

Let $N=pq$ for distinct odd primes $q<p<2q$. Set $b=\log_2 N$, up to rounding when counting input bits. A supplied interval of width $2^{-h}$ containing $p/q$ gives a deterministic sixth-root factoring bound when $h\ge b/18$. For a 2,048-bit product, 114 bits suffice. The threshold can also be split between a ratio interval and low residue bits at the sixth-root operating point.

The proof restricts Harvey and Hittmeir’s search to the supplied interval and counts both the lattice and multiplicative-order setup. Combining the result with Coppersmith’s short-interval theorem gives a continuum of bounds down to polynomial time with sufficient input information. An endpoint test below obtains certified information from the product itself on part of the equal-prime-bit-length input family. Arbitrary inputs still need a way to generate the interval or a short guaranteed list. All explicit experimental cells use Python’s standard library.

## Localizing the search

Suppose $\rho=p/q$ is known to lie in $[u,v]\subseteq[1,2]$ of width at most $2^{-h}$, with endpoints represented in polynomially many input bits. The smaller factor lies in $[\sqrt{N/v},\sqrt{N/u}]$. The logarithmic width of this interval is $\tfrac12\log(v/u)\le 2^{-h}/2$. Its first and last candidate integers can be computed exactly with integer arithmetic.

Set $m=1$ in Harvey and Hittmeir’s Algorithm 4.3. Write $H$ for their $m_0$. Start the geometric cells at the first candidate and stop at the last one. Each next integer start is $\lceil(1+1/H)L\rceil$. Consequently there are $O(1+H2^{-h})$ cells. Their Proposition 3.3 constructs integer coefficients for each cell in polynomial time in $b$. There is one giant step per cell. The same table of $O(1+\sqrt N/H^{3/2})$ baby steps serves all cells. The proof of their Proposition 4.4 only needs the true factor to belong to a visited cell. With an incomplete candidate list, an unsuccessful search reports that no factor was recovered. A failed search cannot certify primality.

For a baby table of length $K$, build an element of order exceeding $K$, or obtain a factor, using the large-order theorem with $D=K+1$. Its cost is $\widetilde O(\sqrt K)$, within the search budget. All soft-O expressions in this notebook suppress factors polynomial in $b$. Finite small values of $N$ may be handled directly.

[Harvey and Hittmeir, Propositions 3.3, 4.2 and 4.4, and Algorithm 4.3](https://arxiv.org/pdf/2105.11105) · [Harvey and Hittmeir, Theorem 1.1 on orders](https://arxiv.org/html/2601.11131v2)

The charged running time for one interval is
$$
   \widetilde O\!\left(1+H2^{-h}+\frac{\sqrt N}{H^{3/2}}\right).
$$
Take $H$ of order $N^{1/5}2^{2h/5}$. The two variable terms both become $N^{1/5}2^{-3h/5}$. At $h=b/18$, $H$ is of order $N^{2/9}$. There are $O(1+N^{1/6})$ cells and the baby table also has $O(1+N^{1/6})$ entries. Integers rounded up or a constant number of adjacent intervals affect only constant factors. This tradeoff is a corollary of the published algorithms with a restricted search range.

## From a fifth root to polynomial time with ratio information

Put $\eta=h/b$. For the larger factor $p=\sqrt{N\rho}$, the ratio interval induces an ordinary interval of width at most $\sqrt N\,2^{-h}/2$ by the mean value theorem. Divide it into $O(1+N^{1/4}2^{-h})$ windows of width at most a fixed constant times $N^{1/4}$. In each one, Coppersmith’s theorem for an approximation to the larger prime finds it in polynomial time if it is present. Verify candidate factors by division.

Taking the better of the two proved costs yields the exponent below for **supplied ordinary ratio information**. This is an upper bound for these methods.
$$
  x(\eta)=
  \begin{cases}
   (1-3\eta)/5, &0\le\eta\le 1/8,\\
   1/4-\eta, &1/8\le\eta\le 1/4,\\
   0, &\eta\ge 1/4.
  \end{cases}
$$
More precisely the cost is $N^{x(\eta)}\operatorname{poly}(b)$. The two bounds cross at $\eta=1/8$. At the zero endpoint polynomial factors remain. On the first branch a hint fraction $(k-5)/(3k)$ suffices for a $k$th root when $5\le k\le8$. For $k\ge8$, $1/4-1/k$ is sufficient by the second branch. Other methods can have different information requirements.

[Coppersmith, high bits known, EUROCRYPT 1996](https://doi.org/10.1007/3-540-68339-9_16) · [Galbraith, Mathematics of Public Key Cryptography, chapter 19](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch19.pdf)

## Trading ratio bits for low bits at the sixth root

Let $s$ bits specify $p\bmod M$, where $M=2^s$, and let $t$ bits specify a ratio interval of width $2^{-t}$. Recover the smaller prime’s residue by $q\equiv Np^{-1}\pmod M$. All prime factors are odd. For $s=0$ use the single class modulo one. Only this residue and the supplied interval need to be visited in Algorithm 4.3.

With $U=MH$, the cell count is $O(1+H2^{-t})=O(1+U2^{-(s+t)})$. The baby table has length $K=O(1+\sqrt N/U^{3/2})$. The algorithm requires an element $\beta$ for which $\beta^{M^2}$ has order exceeding the table length. An order of $\beta$ greater than $M^2(K+1)$ suffices because $\operatorname{ord}(\beta^{M^2})=\operatorname{ord}(\beta)/\gcd(\operatorname{ord}(\beta),M^2)$. The large-order theorem costs $\widetilde O(M\sqrt{K+1})$ or factors $N$ directly. Residue classes are supplied directly, so there is no loop over $1,\dots,M$.

Use $h=s+t=\lceil b/18\rceil$, discarding excess bits or enlarging the interval by a constant factor if helpful. Choose $U$ of order $N^{2/9}$, with $H=\lceil U/M\rceil$. The cells and baby steps both cost $\widetilde O(N^{1/6})$. Even if all $h$ bits are residue bits, order generation costs at most $\widetilde O(N^{1/18+1/12})=\widetilde O(N^{5/36})$. Its target is smaller than $N-1$ for sufficiently large $N$. Thus **any split of the sixth-root budget** works. The general table in the preceding section assumes ratio information only.

A polynomial-size list of possible mixed hints preserves the bound if one entry is correct and the cost of producing the list fits the budget. A large list must be charged. For $J$ guesses with the same $s,t$ sharing one table, at most $O(J+JU2^{-s-t})$ cells are visited. The effective localization in the second term is $s+t-\log_2 J$, and the first term pays for all $J$ guesses. Human-supplied or label-derived hints establish a promise case.

[Harvey and Hittmeir, Algorithm 4.3 and Proposition 4.4](https://arxiv.org/pdf/2105.11105) · [Order setup, Theorem 1.1](https://arxiv.org/html/2601.11131v2)

## A public source of correct ratio bits

Suppose the two primes have the same bit length $d$. The product determines $d=\lceil\operatorname{bitlength}(N)/2\rceil$. Put $B=2^{d-1}$. Then $B\le q<p<2B$, giving
$$
   1\le\rho\le V(N)=\min\!\left(\frac{N}{B^2},\frac{4B^2}{N}\right).
$$
The first upper bound follows from $q\ge B$, and the second from $p<2B$. Whenever $V(N)-1\le2^{-h}$, the product itself supplies a certified interval of the required width. The census includes every distinct unordered pair of primes with the indicated bit length. It counts eligible products exactly by binary search on a sorted prime list. For up to 12-bit primes it independently verifies the count by checking each product.

The predicate can be false in the middle of the product range. For either successful endpoint, both primes lie in a common edge interval of length $O(B2^{-h})$. The number of qualifying pairs is at most $O((1+B2^{-h})^2)$ by counting even the nonprime integers there. The prime number theorem gives $\Theta((B/\log B)^2)$ pairs overall. Consequently the certified fraction is $O((B^{-1}+2^{-h})^2\log^2 B)$, which goes to zero at the sixth-root threshold as the input grows.

## An integer obstruction to a two-list multiplier search

Harvey poses a square-root search across the $R\asymp N^{1/3}$ Lehman multipliers. A tempting implementation gives each coefficient $a$ and $b'$ its own exponent table, then tries to approximate the centre $F(a,b')=\lfloor2\sqrt{Nab'}\rfloor$ by $A(a)+B(b')$. An additive table has zero alternating sum on every four-corner rectangle. Here the alternating sum is
$$
   2\sqrt N(\sqrt{a_1}-\sqrt{a_0})(\sqrt{b'_1}-\sqrt{b'_0})+\epsilon,
   \qquad |\epsilon|<2.
$$
This follows by factoring the unrounded expression. Each of the two positive and two negative floor errors is bounded in magnitude by one. When both coefficients are of order $N^{1/6}$, changing each by a fixed positive increment gives a mixed difference of order $N^{1/3}$. Any additive approximation therefore has maximum error at least one quarter the absolute mixed difference. The same argument applies to $aN+b'-F(a,b')$ because the extra terms are additive.

The finite construction below uses four odd reduced fractions with products of coefficients at most $N^{1/3}$. The obstruction rules out a uniform additive approximation in the integers at the sixth-root error scale on these rectangles. Sparse witness subsets, nonadditive representations and congruences modulo an order are outside its scope. Harvey’s full arithmetic sixth-root search over unrestricted multipliers remains a separate question.

[Harvey, Remark 3.4 and discussion after it](https://arxiv.org/pdf/2010.05450)

## A sixth-root construction proposed for unrestricted inputs

Umans and Wang’s Theorem 5.5 relates a strong prefactored divisor-cover conjecture to a deterministic factoring exponent $\max(\alpha,\beta)/2$. At $\alpha=\beta=1/3$ this gives $1/6$. In this approach two sets have at most $X^\beta$ entries each and the logarithm of each entry is at most $X^\alpha$. Every positive integer through $X$ must divide a nonzero difference from the sets. The conjecture also asks for structure and prefactorizations. A uniform factoring application must obtain and process the appropriate description at the input scale.

The product of at most $X^{2\beta}$ difference magnitudes must be divisible by $\operatorname{lcm}(1,\ldots,X)$. Its logarithm is therefore at least $(1+o(1))X$ by the prime number theorem and at most $O(X^{\alpha+2\beta})$. This forces $\alpha+2\beta\ge1$, hence $\max(\alpha,\beta)/2\ge1/6$. The sixth root is the best exponent available from this particular bound. A 2026 preprint rules out a single arithmetic progression at $(1/3,1/3)$. Higher-rank difference sets are a distinct question.

[Umans and Wang, Sections 3 and 5](https://users.cms.caltech.edu/~umans/papers/UW2025.pdf) · [Arithmetic-progression lower bound](https://arxiv.org/abs/2608.06681)

## How zero should be interpreted

On general inputs, Lenstra and Pomerance proved $L_N[1/2,1+o(1)]$ expected time for a randomized algorithm in 1992. This already beats $N^{1/k}$ for any fixed $k$ as $N\to\infty$. For deterministic factoring, Rudich and Rousseau’s 2026 preprint reports one machine within $C_k 2^{b/k}$ for each fixed $k$, with uncomputed constants. A separate November 25 Cogentic preprint claims a deterministic bound $O(\exp(3(\ln N)^{3/4}))$ for finding a nontrivial divisor. Its displayed leading term is $N^{3/(\ln N)^{1/4}}$. This notebook uses the authors’ reported statements for comparison.

For a bound $N^{a(b)}\operatorname{poly}(b)$, polynomial time in the input bits requires $a(b)=O(\log b/b)$. The reported subexponential bounds do not establish that rate. The table gives a different zero endpoint when certified information about the factor ratio is supplied.

[Lenstra and Pomerance, Journal of the AMS](https://math.dartmouth.edu/~carlp/PDF/paper85.pdf) · [Rudich and Rousseau](https://hexagonmath.org/2610.00600v1) · [Cogentic, deterministic factoring statement](https://github.com/google-research/google-research/tree/master/cogentic_research_papers/deterministic_factoring_l34)


# Classical root bounds and finite searches

**28 November 2026** · Classical deterministic factoring · Exact verification and arithmetic experiments

Write $N=pq$, and let $b$ be the number of bits of $N$. Rudich and Rousseau give one finite-alphabet deterministic Turing machine that outputs the smallest prime factor using at most $C_k 2^{\lfloor b/k\rfloor}$ steps for every fixed positive integer $k$. A division of $N$ by that factor yields the second prime. This covers arbitrary semiprimes using only $N$. The notebook records a local rebuild of their published proof, an explicit corollary in $N$, a calculation from the proof's recurrence, and separate experiments on elementary searches. [Paper](https://hexagonmath.org/2610.00600v1) · [Source at the revision rebuilt here](https://github.com/IsaacRudich/SubexponentialDeterministicFactoring/tree/c91cc3f4947caca8977e81a5d14244f73b5ae2b1)

## A sixth root and every smaller fixed root

Set $k=6$ to obtain $O(N^{1/6})$. For an arbitrary fixed $k$, apply the theorem with $2k$. For $N$ of $b$ bits, $2^{b-1}\le N<2^b$. Thus
$$
  \frac{T(N)}{N^{1/k}}\le C_{2k}\,2^{1/(2k)} N^{-1/(2k)}\longrightarrow 0.
$$
The constants may grow with $k$. The algorithm and its input stay the same. Our accompanying Lean corollary verifies the integer formulation $\forall k\ge1,\ \forall A\in\mathbb N,\ \exists N_0,\ \forall N\ge N_0,\ A\,T(N)^k\le N$. Here $T(N)$ is the certified step bound for the machine at the binary length of $N$. The artifact below includes the exact source.

The classical bit-complexity consequence is $2^{o(b)}$. Polynomial time would require $b^{O(1)}$, equivalently $\log T=O(\log b)$. The function $2^{\sqrt b}$ illustrates the difference. Lenstra and Pomerance's peer-reviewed 1992 result also beats every fixed root on every input in **expected** time using randomness. [Lenstra and Pomerance, Theorem 10.5](https://math.dartmouth.edu/~carlp/PDF/paper85.pdf)

## A recurrence that actually occurs in the proof

The algorithm recovers the bits of a divisor. It asks whether there is a divisor greater than $1$ with each candidate binary prefix, representing multiplication $de=N$ as a network of Boolean constraints. The counting computation recursively rewrites groups of those constraints. The Lean lemma **N_step** gives the following one-level inequality for $K\ge48$ and $G\ge K$. Here $G$ is the grouping parameter and $W_i$ is the shared-bit width of the level.
$$
  24W_{i+1}\le23W_i+48G_i^4.
$$
If $D$ bounds every $G_i^4$ in $r$ rounds, put $\rho=23/24$. Summing the geometric series gives
$$
  W_r\le \rho^r W_0 + 48D(1-\rho^r).
$$
Therefore $r_k=\lceil \log k/\log(24/23)\rceil$ rounds reduce the coefficient of $W_0$ to at most $1/k$. The local factor $23/24$, the additive term, and costs of the surrounding counting algorithm all enter the proof. The local coefficient alone gives no time estimate for a finite input. The complete theorem accounts for the other costs and chooses the recursion depth from the input length. [One-level result, lines 206–218](https://github.com/IsaacRudich/SubexponentialDeterministicFactoring/blob/c91cc3f4947caca8977e81a5d14244f73b5ae2b1/FactoringAux/EngineCostRate.lean#L206-L218) · [Full algorithm and proof outline](https://hexagonmath.org/pdf/2610.00600v1)

## An explicit rate from a separate preprint

A 25 November 2026 Cogentic preprint states worst-case deterministic bit complexity $O(F(N))$ for returning a proper divisor of every composite integer $N$, with $F(N)=\exp(3(\ln N)^{3/4})$. Its proof has a different arithmetic construction. The local Lean rebuild reported here checks the Rudich–Rousseau result. The calculation in this section takes Cogentic's stated theorem as its premise. [Theorem 1.1 and status of its companion formalization](https://github.com/google-research/google-research/tree/master/cogentic_research_papers/deterministic_factoring_l34)

With $s=\ln N$, $F(N)=N^{3/s^{1/4}}$. For each $k$, $F(N)\le N^{1/k}$ precisely when $s\ge(3k)^4$. Multiplying $s$ by 16 doubles the available root index. This comparison is for the displayed functions. The multiplicative constant and the starting threshold in the big-O bound are separate. The final column below rounds $\log_2 N$ **up** at equality. An entire $b$-bit range meets the comparison when its lower endpoint satisfies $(b-1)\ln2\ge(3k)^4$.

## What an elementary factor search can certify

For odd primes $p<q$, Fermat searches $a=\lceil\sqrt N\rceil,\lceil\sqrt N\rceil+1,\ldots$ until $a^2-N$ is a square. Its successful candidate is $a=(p+q)/2$. If $\Delta=q-p$, the number of candidates through success is exactly $1+(p+q)/2-\lceil\sqrt N\rceil$, and
$$
  \frac{p+q}{2}-\sqrt N
  =\frac{\Delta^2}{2(p+q+2\sqrt N)}
  \le\frac{\Delta^2}{8\sqrt N}.
$$
Hence $\Delta\le N^{1/4+1/(2k)}$ gives $O(1+N^{1/k})$ square tests. For $k=6$, the sufficient gap is $\Delta\le N^{1/3}$. For $\Delta\le N^{1/4}(\log N)^c$, the number of tests is $O(1+(\log N)^{2c})$, and each costs polynomial time in $b$. The algorithm begins at $\lceil\sqrt N\rceil$, using no factor-gap input. Coverage depends on the factors. [Evan Dummit, Number Theory, Fermat factorization](https://dummit.cos.northeastern.edu/teaching_sp24_3527/numthy_3_cryptography_v4.00.pdf)

A second check uses Pollard's $p-1$ method with the fixed base 2. Put $E_B=\operatorname{lcm}(1,\ldots,B)$. For an odd prime $r$, let $H(r)$ be the largest maximal prime power in $\operatorname{ord}_r(2)$, with $H=1$ for order 1. Then $r\mid2^{E_B}-1$ exactly when $H(r)\le B$. Check a gcd after every increase of $E_B$. When $H(p)\ne H(q)$, the first proper factor appears at $B_*=\min(H(p),H(q))$. When the thresholds agree, both factors enter together. Sieve the prime powers through $B$ and use modular powers at each event. This costs $B\,\mathrm{poly}(b)$ bit operations for $B\le N$ and applies wherever $B_*^k\le N$ with distinct thresholds. The check uses $N$ alone. Prime orders are computed separately only for verifying our experimental results. [Lenstra, §2, Pollard's method](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1986d/art.pdf)

Each search has cap $\lfloor N^{1/k}\rfloor$. This is a candidate count for Fermat and a smoothness bound for the order test. These units have different bit costs. The census sweeps each search through the largest requested cap and checks the exact first success against each smaller cap. Each recovered factor is independently verified. The two searches receive the product and their search budget. All pairs of distinct 12-bit primes are included once. The finite decaying percentages do not imply an asymptotic success rate.

The earlier endpoint test assumes both primes have the same bit length. With $L=2^{\lceil b/2\rceil-1}$, the product gives the ratio bound $q/p\le \min(N/L^2,4L^2/N)$. Its sufficient sixth-root criterion requires this upper bound to be at most $1+2^{-\lceil b/18\rceil}$. On this census, 3,745 products meet it. Adding the two capped searches covers 13,524 further products. Example tuples list $(N,p,q,\lfloor N^{1/6}\rfloor,\text{Fermat candidates},H(p),H(q))$.

# Width and depth of the deterministic machine

## Main bound

For an input of $b$ binary digits, one finite-alphabet deterministic machine computes the least prime factor within

$$
2^{O(b/(\ln b)^\gamma)},\qquad \gamma=\frac{\ln(12/11)}{\ln 16}=0.03138272052\ldots
$$

For the original grid, the directly machine-checked statement uses the actual discrete round count $r(b)$. It bounds the base-two integer logarithm of the factoring machine's time by $C(1+(11/12)^{r(b)}b)$ beyond the first positive-round threshold. Its $C$ is independent of the input. The exact identities for the schedule give $r(b)=\ln\ln b/\ln16+O(1)$ by taking ordinary logarithms. The finite number of smaller bit lengths can be absorbed into an asymptotic upper bound.

The two-sided width estimate for the original program is $\Theta(b/(\ln b)^\gamma)$. Its literal terminal sum enumerates two raised to this quantity in a single evaluation. Getting polynomially many terms would require width $O(\ln b)$. With a runtime written as $N^{e(N)}$, polynomial time in the input length means $e(N)=O(\ln\ln N/\ln N)$.


For a bit length b and γ = ln(12/11) / ln 12, the theorem **allLengths** gives one finite-alphabet deterministic factoring machine and one positive constant C with

$$T(b)\le 2^{C(1+b)/(1+\ln(1+b))^\gamma}\qquad(b\ge0).$$

The input and output use the upstream binary encodings. The function computed is Nat.minFac. For a product of two primes, dividing by the returned divisor gives the other factor. Constants in the time bound are existential. At 2,048 bits the literal terminal sum still has 2^90,192,961,866,240 indices.


# Contraction over the field of three elements

## Prefix counts from a single field

Let $N=pq$, with $p,q$ prime and possibly equal. For a prefix interval $J$ let $A$ be the number of positive divisors of $N$ in $J$. The representative in $\{0,1,2\}$ of

$$A-[1\in J]-[N\in J]\pmod 3$$

equals the ordinary count of proper divisors in $J$. Indeed every proper divisor is $p$ or $q$. Starting with the whole bit range, retain its lower half exactly when that half contains a proper divisor. After $b$ binary decisions the surviving integer is $\min(p,q)$. The upstream function searches among all divisors at least two. Adding the known indicator of $N$ to the recovered proper count gives exactly its input convention. Its multiplication network returns the count including both endpoints.

The normalization used in a contraction matters. For $m=t\,\#\mathrm{rectangles}$ the upstream identity on the set of *actual rectangles* multiplies the grid value by $2^m$. Modulo three the inverse is $2^m$. Enumerating additional indices at nonrectangles instead repeats every true term $(t+1)^{\#\mathrm{nonrectangles}}$ times. That multiplier can vanish modulo three. Use the true rectangle sum.

## The exact coefficient matrices

Let $x,y,u,v$ be three-bit blocks. Use $a=(x,y)$ and $b=(v,u)$ and let $k(a)=x\mathbin{\oplus} y$. Write $s_a\in\{-1,1\}$ for the pinned signed octonion entry. Over $\mathbb F_3$ take the square matrix of characters

$$V_{a,(k,h)}=[k(a)=k]\,s_a\,(-1)^{\langle y,h\rangle},\qquad k,h\in\{0,1\}^3.$$

At one fixed key, summing the character product over $h$ gives zero unless the two $y$ values coincide. Equal key and $y$ determine $a$. The diagonal sum is eight, hence $VV^\top=2I$ over $\mathbb F_3$ and $V$ is invertible. Summing the mode products with $h=0$ gives $R$. Summing over $h\ne0$ gives $C$ since $R+C=2I$. In both cases this is an explicit factorization by field-valued functions of the two sides of a cut.

For $t$ full blocks, expand $A_i=[z^i]\bigotimes_s(R_s+zC_s)$. The result is $V^{\otimes t}D_i(V^{\otimes t})^\top$, where $D_i$ is the diagonal indicator of words with precisely $i$ nonzero frequencies. Its rank is exactly

$$r_i=\binom{t}{i}8^t7^i.$$

The other cut exchanges $R$ and $C$ and has rank $r_{t-i}$. For a partial final block, fixing its unused coordinates to zero restricts rows and columns and preserves the upper bound. A cut can also index its literal row in $2\lambda$ bits. This gives widths at most $\min(2\lambda,\lceil\log_2 r_i\rceil)$ and $\min(2\lambda,\lceil\log_2 r_{t-i}\rceil)$. A rank label can encode the XOR keys, the chosen $i$-subset, and its $i$ nonzero frequencies in mixed radix. Subset ranking or unranking uses binomial coefficients. Unused binary labels carry weight zero.

Majdoddin gives the rank-8 projector, its rank-56 complement and the characteristic-zero eigenvalues in Section 2.3. For frequency support of size $j\le i$ the eigenvalue there is

$$2^j\binom{t-j}{i-j}8^{t-i}(-6)^{i-j}.$$

The eigenvalue vanishes for $j>i$. The Walsh basis is invertible modulo every odd modulus because its square Gram scalar is a power of eight. Modulo $3^a$ a layer with $j\le i$ survives exactly when $i-j+v_3\binom{t-j}{i-j}<a$. In characteristic three this gives precisely $j=i$. The $j=i$ layer survives in every odd prime characteristic, showing optimality of characteristic three for the ordinary rank of these fixed pieces. The description over prime powers concerns diagonal support, where the notion of rank over a ring requires care. [Majdoddin, 2026, Section 2.3](https://arxiv.org/html/2610.41622v1)

This also gives a bounded-factor extension. If $N$ has at most $s$ prime factors counted with multiplicity, it has at most $2^s-2$ distinct proper divisors. The same prefix argument works with any $3^a>2^s-2$. For three prime factors, modulus nine suffices. Only frequency weights $i$ and $i-1$ can survive at degree $i$, and the latter survives exactly when $i\ge1$ and $3$ does not divide $t-i+1$. This gives a two-layer version of the single-layer semiprime identity.

## From one piece to the grid width

The product of the exact row and column ranks satisfies

$$r_ir_{t-i}=448^t\binom{t}{i}^2\le1792^t.$$

**Attribution of the improvement.** Majdoddin’s rational rank formula gives the same upper bound $1792^t$. Indeed the rational rank product is a sum of terms $64^t\binom tj\binom t\ell7^{j+\ell}$ with $j\le i$ and $\ell\le t-i$. Bound $7^{j+\ell}\le7^t$ and sum each binomial over all indices to obtain $64^t7^t4^t$. Counting algebraic ranks instead of the original bit encoding accounts for the improved leading coefficient. Modulo three also minimizes the ranks at each degree among odd characteristics and suffices for exact semiprime branch counts. In the middle layer $i=\lfloor t/2\rfloor$, the ratio of the rational rank to the ternary rank tends to $7/6$. To see this, the contribution from layer $i-s$, relative to layer $i$, is $7^{-s}\binom{t}{i-s}/\binom{t}{i}$. For fixed $s$ the binomial ratio tends to one and it never exceeds one. Summing the geometric majorant gives the limit.

With $t=\lceil\lambda/3\rceil$, the sum of the two bit widths is at most $\lambda\log_2(1792)/3+O(1)$. In either orientation the total shared width is twice the number of straight unoriented wires, plus twice the sum of that orientation’s rectangle widths. The smaller total is at most the mean of the two totals. There are $\binom G2^2\le G^4/4$ rectangles and at most $G^3\lambda$ straight shared bits, giving

$$U\le \rho G^4\lambda+G^3\lambda+O(G^4),\qquad
\rho=\frac{\log_2(1792)}{12}.$$

The literal-row cap preserves the upstream per-vertex bound $P=G^3\lambda$. Regrouping into $K$ groups uses a padded outgoing width bounded by $U+GP/K$. Relative to $W=G^4\lambda$, its linear coefficient is at most $\rho+1/G+1/K$. For $K_0=48$, $G_j=3K_j^8$ and $K_{j+1}=G_j^2$, define the explicit *upper-bound coefficient*

$$H_r=\prod_{0\le j<r}(\rho+1/K_j+1/G_j).$$

It decreases to zero geometrically. In fact $H_r/\rho^r$ has a finite positive limit since $\sum 1/K_j$ converges. Write $s=2/(\rho(K_1-1))$. For $j\ge1$, $K_j\ge K_1^j$, so the product of the relative corrections for all $j\ge1$ lies between 1 and $1/(1-s)$. Integer power comparisons justify $0.90061<\rho<0.90062$. These give rational enclosures for each adjacent threshold in the table. Here $r$ counts contraction levels, not bit-prefix queries.

| Target | Original $11/12$ coefficient | Ternary coefficient |
| --- | ---: | ---: |
| $1/2$ | 9 | 7 |
| $1/3$ | 13 | 11 |
| $1/4$ | 17 | 14 |
| $1/5$ | 19 | 16 |
| $1/6$ | 21 | 18 |
| $1/100$ | 54 | 45 |
| $1/1{,}000{,}000$ | 160 | 133 |

Thus the threshold for $1/k$ is $\ln(k)/\ln(1/\rho)+O(1)$ rounds. The upstream grouping schedule has $r=\ln\ln b/\ln16+O(1)$ for $b$ input bits. The leading fraction has order $(\ln b)^{-\gamma}$, where $\gamma=\ln(1/\rho)/\ln16=0.03775523405\ldots$. To bring the expression $bH_r$ down to $O(\ln b)$ through this geometric factor alone would take $(\ln b-\ln\ln b)/\ln(1/\rho)+O(1)$ rounds. This comparison counts the coefficient of the leading width. It omits additive padding, evaluations of local weights, the group search and compiler costs. An end-to-end time bound at this improved rate for the modified code would require pricing those costs.

## A finite tradeoff for every decomposition in the crossing span

Let $E_Q$ use $C$ exactly on the positions in $Q$ and $R$ elsewhere. Write the crossing as a sum of $m$ pieces $B_\ell=\sum_Q a_{\ell Q}E_Q$ with arbitrary scalar coefficients in $\mathbb F_3$. The supports may overlap. In each flattening, distinct $Q$ occupy disjoint diagonal Walsh supports. If $S$ is the set of nonzero coefficients of one piece, its two ranks are $8^t\sum_{Q\in S}7^{|Q|}$ and $8^t\sum_{Q\in S}7^{t-|Q|}$. The product of the two contributions from any individual $Q$ is $448^t$. By Cauchy–Schwarz the product of the two ranks is therefore at least $448^t|S|^2$, with equality for a nonempty piece precisely when all its subsets have the same weight.

Every one of the $2^t$ subsets must appear in some piece, since the target tensor has a nonzero coefficient on each $E_Q$. At least one piece has $|S|\ge\lceil 2^t/m\rceil$. This proves

$$\max_\ell\ \mathrm{rank}_{\mathrm{row}}(B_\ell)\,\mathrm{rank}_{\mathrm{col}}(B_\ell)
\ \ge\ 448^t\left\lceil\frac{2^t}{m}\right\rceil^2\ \ge\ \frac{1792^t}{m^2}.$$

**Construction.** Set $s=\lceil2^t/m\rceil$ and split each weight layer into consecutive batches of at most $s$ subsets. The number of batches is at most $m+t$ because $\sum_i\lceil\binom ti/s\rceil < 2^t/s+t+1\le m+t+1$. Within every batch the rank product is exactly $448^t$ times the square of its size. Thus with at most $m+t$ pieces we attain the lower bound for a budget of $m$ as an upper bound. The lexicographic rank of each $i$-subset determines its batch by integer division, so the decomposition is explicit.

For $t=20$ and $m=t+1$, the old 21 pieces have largest layer $\binom{20}{10}=184,756$. Batches of size $\lceil2^{20}/21\rceil=49,933$ give 36 pieces. The largest rank product shrinks by $(184,756/49,933)^2=13.69057798\ldots$. This ratio describes one crossing, and the new grid has additional piece choices to evaluate. In general this construction saves a factor of order $t$ in the worst rank product relative to grouping by weight, using at most $2t+1$ pieces. Both keep the same leading exponential coefficient. Indeed for $m=2^{o(t)}$ the lower bound is $2^{t\log_2(1792)-o(t)}$. Restricting the same covering argument to the central weight layer also puts an exponential lower bound on both orientations of one piece. This result leaves decompositions using other tensors, correlated global choices and multiplication-specific identities open.

**The full exponential tradeoff.** For a budget $m_t=\lceil 2^{\beta t}\rceil$, $0<\beta\le1$, let $P_t$ be the smallest possible worst rank product in this span. Then

$$\lim_{t\to\infty}\frac{\log_2P_t}{t}=\log_2(1792)-2\beta.$$

The lower bound follows above. For the upper bound, apply the batch construction with requested budget $m_t-t$ for all sufficiently large $t$. It fits within $m_t$, and its batch size has logarithm $(1-\beta)t+O(1)$. At the subexponential endpoint, the $t+1$ original weight layers attain the $\beta=0$ rate. A budget of exactly one piece need not attain this endpoint.

On a large grid this gives a leading width coefficient $\rho-\beta/6$ and charges $\beta/12$ per incoming width bit for enumerating all independent rectangle choices. In a cost model in which a child costs $2^{cW'}$ and $G,K,\lambda$ tend to infinity, the combined leading exponent in units of incoming width is $\beta/12+c(\rho-\beta/6)$. Its slope in $\beta$ is $(1-2c)/12$. Thus this model favors more pieces for $c>1/2$ and fewer for $c<1/2$. It describes one level and omits finite padding, table generation and cross-branch sharing. None of the factoring running-time statements rely on this model.

## The original 2,048-bit wire graph

The original machine uses zero recursive rounds at this length and a final grouping into 48 colors. Its padded label has 90,192,960,553,530 bits. The graph carries just $5\cdot16^2-1=1,279$ wires of 513 bits in total. The pair-width condition is therefore automatic. The remaining capacity constraint allows $g/24$ clusters of each color for $g=3\cdot48^8$. The numerically first valid base-48 code fills its most significant digits with color zero up to capacity, then uses color one, and continues. Thus cluster $a$ has color $\lfloor(g-1-a)/(g/24)\rfloor$. Multiplication gates in each of the four length-16 families have cluster $\lfloor ag/16\rfloor$ for position $a$. Carry gates use $\lfloor ag/256\rfloor$. These rules reproduce the literal first grouping without enumerating radix-48 codes.

There are 24 populated groups. Their internal wires number 292 and their crossing wires 987. Using only independent crossing labels reduces the outer width to 506,331 bits. For a prefix $S$ of an elimination order, let $c(S)$ count crossing wires. When appending vertex $v$ with degree $d(v)$, the update involves $u=(c(S)+c(S\cup\{v\})+d(v))/2$ wires. Keeping, for each nonempty set $D$, the minimum of $\max(\mathrm{work}(D\setminus\{v\}),u)$ over $v\in D$ gives the exact best peak. Replacing $u$ by $c(D)$ gives the best peak storage width independently. The optima are 549 and 493 wires respectively, or 281,637 and 252,909 bits. Every graph edge label can still have further algebraic restrictions. These widths bound dense outer-table operations under local-weight access.

## Factoring complexity in input bits

One fixed deterministic factoring machine meets $O(N^{1/k})$ for every fixed $k\ge1$. A separate preprint gives $O(\exp(3(\ln N)^{3/4}))$ worst-case bit operations. Its main term is $N^{3/(\ln N)^{1/4}}$. For that term, $\ln N\ge(3k)^4$ suffices for a $k$th root. In terms of a binary input length $b$, the resulting upper bound is $\exp(O(b^{3/4}))$. Polynomial time in $b$ would require $\ln T=O(\ln b)$. The optimal deterministic classical complexity of general semiprime factoring remains open. [Rudich–Rousseau](https://hexagonmath.org/2610.00600v1) · [Cogentic, Theorem 1.1](https://github.com/google-research/google-research/tree/master/cogentic_research_papers/deterministic_factoring_l34)

**One constant for the entire root family.** Let $A=2187/256$. The stated Cogentic bound implies, with one fixed $C$ independent of $k$ and $N$,

$$T(N)\le C\,e^{A k^3}N^{1/k}\qquad(k>0).$$

Take $x=\ln N$, $y=x^{1/4}$ and $a=9k/4$. The elementary polynomial identity

$$3y^4-4ay^3+a^4=(y-a)^2(3y^2+2ay+a^2)\ge0$$

gives $3x^{3/4}-x/k\le A k^3$. Equality in this continuous bound occurs at $x=(9k/4)^4$, so $A$ is sharp when converting the displayed exponential envelope. The asymptotic constant in the source can absorb its finite initial range. This gives an explicit rule across all reciprocal exponents. The root prefactor from $k$ to $k+1$ grows by $e^{A(3k^2+3k+1)}$. Minimizing $A k^3+x/k$ over positive real $k$ recovers the original envelope at $k_*=(4/9)x^{1/4}$. This is a bound on the same algorithm at every $k$. Sharpness here concerns the envelope, not an optimality claim for factoring.

**Exactly when the root family yields polynomial bit time.** For one fixed algorithm with running time $T(N)$, the following are equivalent for $d>0$ after adjusting a constant to cover small inputs:

1. $T(N)=O((\ln N)^d)$.
2. One constant $B$ works for all integers $k\ge1$ and inputs $N\ge2$ in $T(N)\le Bk^d N^{1/k}$.

For (2) to (1) take $k=\lceil\ln N\rceil$, giving $N^{1/k}\le e$. For (1) to (2), write $x=\ln N$ and maximize $x^de^{-x/k}$ at $x=dk$. Its maximum is $(dk/e)^d$. Thus the question of upgrading the same algorithm to polynomial time is exactly whether its root prefactors can be bounded polynomially in $k$. The certified $e^{Ak^3}$ is an upper bound on those prefactors and does not rule out a much smaller one for the actual algorithm.

The elementary Lean theorem in BitRoots.lean uses the binary form with $2^{\lfloor b/k\rfloor}$ and a positive integral degree $d$. It proves both directions with the floors included. For all positive integers $k,d$, its explicit inequality is $b^d\le(kd)^d2^{\lfloor b/k\rfloor}$. A number of bit length $b$ satisfies $2^{b-1}\le N<2^b$, so the two root conventions agree up to a factor of two independent of $k$.

# Sources and formal records



- Isaac Rudich and Louis-Martin Rousseau, *Deterministic Factoring in Time $N^{o(1)}$*. [Preprint](https://hexagonmath.org/2610.00600v1)
- Joseph Shunia, *An Improved Subexponential Bound for Deterministic Integer Factorization*. [Preprint](https://hexagonmath.org/2610.00711v1)
- Cogentic, *Unconditional Deterministic Subexponential Integer Factoring and Quadratic Nonresidue Construction*. [Preprint and statement of Theorem 1.1](https://github.com/google-research/google-research/tree/master/cogentic_research_papers/deterministic_factoring_l34)

The machine and its compiler are the work of Rudich and Rousseau's project. Parts of the Lean machine instantiation and symmetric-array reasoning adapt their public proofs. The upstream Apache 2.0 license is included as `LICENSE-upstream.txt`.



The upstream factoring program, proofs, and compiler are by Isaac Rudich and Louis-Martin Rousseau. Their original statement is a deterministic term of order N raised to o(1). The earlier quantitative analysis used a grid of size 3K⁸ and the denominator ln 16 in γ. The extension files here adapt that earlier analysis to the revised program. The included Apache 2.0 license is from the pinned upstream repository.

- [Rudich and Rousseau, pinned formalization](https://github.com/IsaacRudich/SubexponentialDeterministicFactoring/tree/c91cc3f4947caca8977e81a5d14244f73b5ae2b1)
- [Gavinsky, Lovett, Saks and Srinivasan, A Tail Bound for Read-k Families of Functions](https://arxiv.org/abs/1205.1478)
- [Shunia, An Improved Subexponential Bound for Deterministic Integer Factorization](https://hexagonmath.org/2610.00711v1)
- [Shunia, Deterministic integer factorization from abundance decisions](https://arxiv.org/abs/2611.34242)

The public repository includes the exact data, build instructions and claim-by-claim Lean index. [Formal index](../../lean/projects/factoring-exponents/README.md) · [Witness and source register](../../artifacts/factoring-exponents/README.md) · [Executable studies](../../code/factoring-exponents/README.md).

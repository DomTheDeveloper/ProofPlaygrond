# Semiprime contraction modulo three

Research note and reproducibility files, November 28, 2026.

For a product of two primes, counting divisors modulo three determines every prefix decision in the search for the smaller prime. The same arithmetic makes the coefficient matrices in the Rudich–Rousseau contraction smaller. The sharp local leading coefficient for grouping by weight is $\log_2(1792)/12=0.9006129101\ldots$. With the original grouping sizes the leading width crosses a sixth of the incoming width at 18 rounds. The previously analyzed integer encoding reached that threshold at 21 rounds.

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

## Reproduce the checks

With Python 3.10 or newer and a C++20 compiler, use the following commands in this directory.

~~~sh
python3 ternary_spectrum.py
c++ -O3 -std=c++20 optimal_order.cpp -o optimal_order
python3 check_widths.py ./optimal_order
python3 wire_profile.py
~~~

The spectral test checks 4,096 block entries, 150 multiblock examples over four moduli, independent elimination on all 64 fibers of a $4,096\times4,096$ matrix, dimension identities through 50 blocks and all 22 semiprimes below 64. A separate check tests both cuts of all 81 scalar-linear combinations in the two-block span on one XOR fiber. The six-bit end-to-end test explicitly enumerates a toy multiplication table. It demonstrates the oracle reduction. The order test compares the C++ dynamic program with exhaustive permutation search on 21 weighted graphs before solving the 24-group instance.

The new Lean modules import the upstream project at commit c91cc3f4947caca8977e81a5d14244f73b5ae2b1 with Lean 4.35.0 and its pinned Mathlib. After building that project, run the bundled verify.sh with the repository path. The companion PDF summarizes the local rank and width calculation. [Pinned upstream repository](https://github.com/IsaacRudich/SubexponentialDeterministicFactoring/tree/c91cc3f4947caca8977e81a5d14244f73b5ae2b1)

| Lean module | Statement checked |
| --- | --- |
| BitRoots | Equivalence between polynomial bit time and polynomially bounded root prefactors, including the dyadic floor. |
| SixthThreshold | Exact integer inequalities placing the sixth threshold at 18 rounds, plus the batch example at 20 blocks. |
| TernaryBlock | The one-block signed Walsh Gram matrix and both decompositions of the actual upstream crossing. |
| TernaryTensor | The generating identity over every commutative ring receiving a homomorphism from the field of three elements, for arbitrary block count, and the full tensor Gram identity. Specializing the identity to a polynomial indeterminate gives the coefficient calculation in this note. |
| TernaryTradeoff | The support-size rank-product inequality for the stated dimension formulas, and the quartic polynomial identity used in the root-prefactor conversion. |
| TernaryPrefix | Recovery of exact proper counts and correctness of the upstream binary search for every semiprime, including prime squares. |
| TernaryMachineInput | Instantiation of that search with the upstream multiplication network and inversion of the actual-rectangle multiplier modulo three. |

The dimension count, cover argument, exact tradeoff curve and passage to real logarithms are ordinary proofs above. The formal files and finite experiments have different scopes. The archive contains the Lean output and exact numerical test logs. The modified evaluator has no compiled end-to-end runtime certificate.

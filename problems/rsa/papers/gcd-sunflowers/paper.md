# Equal Pairwise GCDs and LCMs in Families of Almost Primes

Dom the Developer · November 2026

**Abstract.** Prime-factor multiplicities turn greatest common divisors into intersections of finite sets. This correspondence transfers sharp sunflower thresholds to integers, including integers divisible by prime squares. We give the semiprime thresholds for every tuple size, explicit obstructions for small ranks, and a block construction with exponential growth. A dual argument classifies all maximum-size families of bounded-rank integers with a common pairwise least common multiple. For the interval version of Erdős problem 535, we identify the normalized growth rate with a supremum over finite sunflower-free families. The formal proof catalogue records the hypotheses behind each conclusion.

## Prime layers and finite thresholds

Throughout, families contain distinct positive integers. Write $\Omega(n)=\sum_p v_p(n)$ and $\Omega(1)=0$. An $r$-sunflower consists of $r$ distinct sets whose pairwise intersections coincide. The common intersection may be empty. On the arithmetic side, the condition is that all pairwise GCDs coincide, including the possibility that they all equal one. We use natural logarithms.

Represent an integer by its layers
$$L(n)=\{(p,j):p\text{ prime},\ 1\le j\le v_p(n)\}.$$
Counting layers gives $|L(n)|=\Omega(n)$. Unique factorization makes this encoding injective, and taking minima of exponents gives
$$L(a)\cap L(b)=L(\gcd(a,b)).$$
Conversely, label the vertices of any finite set family by distinct primes and take the product of the labels in each set. These products are squarefree and send intersections to GCDs. Consequently the attainable sizes of $r$-tuple-free families at exact rank $k$ are exactly the attainable sizes of $r$-sunflower-free uniform families of $k$-sets. This holds for $r\ge2$ with no upper bound on the integers. Allowing $\Omega(n)\le k$ gives the same attainable sizes: pad each row with private new labels until its size is $k$. Two different rows share none of the padding. Counting only *different* prime divisors would give no finite triple threshold. In a strict divisibility chain the GCD of two members is the smaller member, so the powers of two give arbitrarily large counterexamples.

## Semiprimes and products of three primes

At rank two a sunflower with $r\ge3$ petals is a star of $r$ edges or a matching of $r$ edges in a simple graph. The empty core gives a matching; a singleton core gives a star. Prime squares already have two distinct layers. Let $g(r)$ be the largest size that avoids both configurations. The classical result of Abbott, Hanson and Sauer [1] gives
$$g(r)=\begin{cases}r(r-1)&r\text{ odd},\\r(2r-3)/2&r\text{ even}.\end{cases}$$
The arithmetic forcing size is $g(r)+1$. For $r=3,4,5,6,7,8$ the sizes are respectively $7,11,21,28,43,53$.

For the upper bound put $d=r-1$. Both the maximum degree and matching number $\nu$ are at most $d$. Tutte–Berge gives a set of $z$ vertices whose removal leaves components of orders $t_i$ with $\nu=z+\sum_i\lfloor t_i/2\rfloor$. The removed vertices account for at most $dz$ edges. In a component with $t$ vertices and $e$ edges one has $2e\le dt$ and $2e\le t(t-1)$. Comparing these estimates gives $e\le d\lfloor t/2\rfloor$ except for odd components with $\lfloor t/2\rfloor\ge\lceil d/2\rceil$, each of which can contribute an additional $\lfloor d/2\rfloor$. At most $\lfloor\nu/\lceil d/2\rceil\rfloor$ components qualify. Thus [2]
$$|E|\le d\nu+\lfloor d/2\rfloor\lfloor\nu/\lceil d/2\rceil\rfloor.$$
For even $d$, take two disjoint cliques on $d+1$ vertices. For odd $d\ge3$, start with a clique on $d+2$ vertices. Delete a path of two edges and a perfect matching on the remaining $d-1$ vertices. Add $(d-1)/2$ disjoint stars of $d$ edges each. The large component contributes at most $(d+1)/2$ matching edges; each star contributes one. Counting the edges attains the upper bound in each parity.

For three petals, $15,21,35$ and $143,187,221$ realize two disjoint triangles. A triple inside one triangle has three different GCDs. Any triple meeting both has a coprime pair and a pair sharing a prime. The independent seven-semiprime formalization also classifies all six-member obstructions. At four petals a ten-member witness is $14,22,26,35,51,55,57,65,69,77$.

At rank three, the classical extremal number for three petals is twenty [1]. Thus twenty-one positive integers with $\Omega(n)=3$ force three equal pairwise GCDs, also when some members are cubes or contain prime squares. The witness has rows
$$\begin{gathered}
30,174,310,555,1001,1309,1729,\\
2146,2294,2697,2737,3059,3289,3441,\\
3553,4199,4495,4807,5083,5365.
\end{gathered}$$
All are squarefree. The accompanying verifier checks the prime factorizations and tests all $\binom{20}{3}=1140$ triples. For the semiprime witnesses it tests all $\binom63=20$ triples and all $\binom{10}4=210$ quadruples. These exhaustions certify the lower examples. The general rank-three upper bound uses the published twenty-set theorem.

## Block products and Erdős problem 535

Let $f_r(N)$ be the maximum size of a subset of $\{1,\dots,N\}$ avoiding $r$ distinct members with a common pairwise GCD. Let $f_r^{\mathrm{sf}}(N)$ impose squarefreeness as well. If a sunflower-free template consists of $q$ sets of size $k$ on $v$ vertices, take $m$ disjoint copies and select one row per copy. The $q^m$ unions have size $km$. If two proposed petals coincide in one block, their intersection there is the entire projected row. All projected petals contain this row, so uniform size makes them identical there. Otherwise all projections are distinct there and would be a forbidden sunflower. Repeating this argument in every block rules out a sunflower of distinct global rows. Labeling vertices by the first $vm$ primes gives, with $p_j$ the $j$th prime,
$$ f_r^{\mathrm{sf}}(p_{vm}^{km})\ge q^m.$$

For the classical three-petal recursive construction, substitute three independent rows below each choice of one of the ten rank-three base rows on six vertices. Projection onto the occupied top blocks preserves the sunflower obstruction, and uniformity handles collisions below those blocks. With $q_0=1$, the recurrence $q_{t+1}=10q_t^3$ yields
$$k_t=3^t,\quad v_t=6^t,\quad q_t=10^{(3^t-1)/2}.$$
Depth two gives $10{,}000$ squarefree products of nine primes with no equal-GCD triple, and depth three gives $10^{13}$ products of twenty-seven primes. The twenty-row certificate above is a separate, stronger rank-three example.

For $r\ge3$, put $H_r(k)$ equal to the maximum size of a sunflower-free family of $k$-sets, and put $\sigma_r=\sup_{k\ge1}\log H_r(k)/k$. The fixed-petal exponential sunflower theorem [3] bounds this supremum. Singletons give $H_r(1)=r-1$. We explain why both interval extrema have the same rate,
$$\begin{gathered}\lim_{N\to\infty}\frac{\log f_r(N)\,\log\log N}{\log N}
\\=\lim_{N\to\infty}\frac{\log f_r^{\mathrm{sf}}(N)\,\log\log N}{\log N}
=\sigma_r.\end{gathered}$$

For the lower bound write $L=\log N$, $\ell=\log L$, and take $m=\lfloor (1-\epsilon)L/(k\ell)\rfloor$ with fixed $0<\epsilon<1$. A prime-counting estimate $p_j=O(j\log j)$ gives $km\log p_{vm}\le(1-\epsilon+o(1))L$. Our products fit in $[1,N]$, and the normalized logarithm of their count tends to $(1-\epsilon)\log q/k$. Take the supremum over templates and let $\epsilon$ tend to zero. In particular the recursive template proves, for each fixed $0<c<\log(10)/2$ and all sufficiently large $N$,
$$ f_3(N)\ge N^{c/\log\log N}.$$
For each $r\ge3$ the checked unconditional lower coefficient is $\max\{\log(10)/2,\log(r-1)\}$ with strict inequality for $c$. Using a rank-two extremizer also gives $c<\log(g(r))/2$. The six-semiprime construction alone gives $c<\log(6)/2$.

For the matching upper bound set $y=L/\ell^3$, $T=\lfloor y\rfloor$, $E=\lfloor L/\log 2\rfloor$, $K=\lfloor L/\log y\rfloor$, for sufficiently large $N$. Group by the exponents of primes at most $T$. There are at most $(E+1)^{T+1}$ groups. Within each group the remaining prime layers determine the integer and have size at most $K$: each contributes at least $\log y$ to $\log n$. At each positive rank $j$ a group contains at most $H_r(j)\le e^{\sigma_r j}$ elements. At rank zero it has at most one. Taking logarithms gives
$$\log f_r(N)\le (T+1)\log(E+1)+\log(K+1)+\sigma_r K.$$
The first term is $O(L/\ell^2)$ and the second is $O(\ell)$. Since $\log y=\ell-3\log\ell$, the last term divided by $L/\ell$ tends to $\sigma_r$. This matches the squarefree lower bound. The characterization leaves the numerical value of $\sigma_r$ undetermined.

## Equal pairwise LCMs

For divisors of a positive integer $M$, the involution $a\mapsto M/a$ exchanges equal-pairwise-GCD and equal-pairwise-LCM families at every tuple size. In particular $\gcd(M/a,M/b)=M/\operatorname{lcm}(a,b)$ for $a,b\mid M$.

Suppose a family of distinct positive integers of rank at most $k$ has a common pairwise LCM. Its size is at most $k+1$. To see this, choose a largest layer set $B$. Each other set misses some element of $B$. Two other sets cannot miss the same element: their union omits it while the union of either with $B$ contains it. Missing elements thus give distinct representatives in $B$. For sharpness choose $k+1$ distinct primes with product $M$ and take all quotients $M/p$. For $k=0$ use the singleton $\{1\}$.

For equality at $k\ge1$, let $D$ consist of the complements of the $k+1$ layer sets in $L(M)$, and put $s=\Omega(M)$. These complements are pairwise disjoint, with at most one empty, so $s\ge k$. If $s>k$ then $(k+1)(s-k)\le s$, forcing $s=k+1$. Every complement must then be a singleton. If $s=k$, exactly one complement is empty and the others are singletons. Each layer occurs as a singleton deletion. A non-top layer of a repeated prime cannot be deleted alone; hence $M$ is squarefree. There are precisely two possibilities. For $s=k+1$, take $M/p$ for every $p\mid M$. For $s=k$, take $M$ together with $M/p$ for every $p\mid M$. The second possibility has mixed ranks. In particular every extremal exact-rank-two triple has the form $pq,pr,qr$ for three distinct primes.

There is a related reciprocal-sum construction for Erdős problem 856 [5]. Given pairwise disjoint nonempty finite prime pools $P_i$, form all products $A=\{\prod_i p_i:p_i\in P_i\}$. Three distinct products with equal pairwise LCMs are impossible: in each coordinate three prime choices must all coincide for their pairwise unions to agree. Distinct prime labels separate coordinates. Multiplicativity gives
$$\sum_{a\in A}\frac1a=\prod_i\left(\sum_{p\in P_i}\frac1p\right).$$
When all products fit below $N$, the right side is a lower bound for the triple-avoiding reciprocal-sum extremum. For example, the pools $\{2,3\}$ and $\{5,7\}$ give the values $10,14,15,21$ and sum $2/7$.

## Sources and verification

[1] A. V. Kostochka, “Extremal problems on $\Delta$-systems,” survey, section 2. Historical uniform extremal values and references to Abbott–Hanson–Sauer and Abbott–Gardner. [Survey](https://kostochk.web.illinois.edu/docs/2000/survey3.pdf).

[2] V. Chvátal and D. Hanson, “Degrees and matchings,” Journal of Combinatorial Theory, Series B, 1976. [DOI](https://doi.org/10.1016/0095-8956(76)90004-6).

[3] OpenAI, “An exponential bound for sunflowers,” November 2026. Fixed-petal theorem and formalization. [Project](https://github.com/openai/math/tree/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026).

[4] K. Kitamura, “Equal pairwise GCDs,” Lean development for Erdős problem 535. [Source at a fixed revision](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/tree/962e156cca56704950f55323579858a332c142f2).

[5] Formal Conjectures, Erdős problems 535 and 856. [535](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/535.lean) and [856](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/856.lean).

Lean checks the capacity identity from the statement of the published fixed-petal theorem, including the prime cutoff, asymptotic estimates, and the squarefree lower bound. The external theorem and the adapter have separate toolchain pins. The equality classification and the seven-semiprime result have direct proofs. The general rank-two and rank-three thresholds use the cited classical extrema. These results concern families of integers. They give neither a factoring algorithm for a single RSA modulus nor a resolution of P versus NP.

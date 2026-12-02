# Algebraic Sequences for Prime Products

## Exact Compression and the Cost of Construction

By **Dom the Developer** · December 2, 2026

# Domain and claims

The requested output is $(p,q)$ from $N=pq$, where $p>q$ are distinct positive primes. The literal equation $f(N)=pq$ alone is the identity $f(N)=N$. Set $B=\operatorname{bitlength}(N)$ and $M=\lfloor\sqrt N\rfloor$.

Existence, representation size, and construction cost are different questions. The first two receive constructive answers here; no improved general factoring bound is established for the third. Lagrange interpolation is classical , as is divisibility scanning . No novelty claim is made for these tools.

# An exact coefficient sequence

For $d\ge2$, let $$R_{N,d}(X)=X^N\bmod(X^d-1)\in\mathbb{Z}[X],
\qquad c_d(N)=[X^0]R_{N,d}(X).$$ The polynomial remainder has degree below $d$. Define $$\label{eq:prefix}
A_1(N)=1,\qquad A_k(N)=\prod_{d=2}^{k}(1-c_d(N))\quad(k\ge2).$$ The empty product convention covers $k=1$.

<div id="lem:indicator" class="lemma">

**Lemma 1**. *$R_{N,d}(X)=X^{N\bmod d}$, and $c_d(N)=1$ exactly when $d$ divides $N$; otherwise $c_d(N)=0$.*

</div>

<div class="proof">

*Proof.* Write $N=td+r$ with $0\le r<d$. Then $$X^N-X^r=(X^d-1)X^r\sum_{j=0}^{t-1}X^{jd}.$$ The sum is empty if $t=0$. Thus $X^r$ is a remainder of degree below $d$. It is unique because every nonzero multiple of the monic polynomial $X^d-1$ has degree at least $d$. Its constant coefficient is one precisely when $r=0$. ◻

</div>

An equivalent integer identity is $$c_d(N)=\left\lfloor N/d\right\rfloor-\left\lfloor(N-1)/d\right\rfloor.$$ For $r=0$, the two quotients are $t$ and $t-1$; otherwise both are $t$. This expresses ordinary divisibility in a second notation.

<div id="thm:run" class="theorem">

**Theorem 2** (Exact run pattern). *For the stated semiprime domain, $$A_k(N)=\begin{cases}1&1\le k<q,\\0&k\ge q.\end{cases}$$ Consequently, $$\label{eq:selector}
q=1+\sum_{k=1}^{M}A_k(N),\qquad p=N/q.$$*

</div>

<div class="proof">

*Proof.* The least divisor of $N$ greater than one is $q$: a prime divisor of any divisor $d>1$ of $pq$ equals $p$ or $q$ by Euclid’s lemma, so $d\ge q$, and $q$ itself divides $N$. For $k<q$, every factor in <a href="#eq:prefix" data-reference-type="eqref" data-reference="eq:prefix">[eq:prefix]</a> is one. For $k\ge q$, the product includes $1-c_q=0$. Since $p>q$, we have $N>q^2$ and $M\ge q$. The sum therefore contains exactly $q-1$ ones. ◻

</div>

The recurrence $A_k=A_{k-1}(1-c_k)$ describes the persistent zero tail. The defining quantities are specified from $N$; the varying number of terms is not assumed inexpensive.

# Generating polynomial and compression

The formal series $G_N(z)=\sum_{k\ge1}A_k(N)z^{k-1}$ is a polynomial: $$\label{eq:gen}
G_N(z)=\sum_{j=0}^{q-2}z^j,\qquad
(1-z)G_N(z)=1-z^{q-1}.$$ The second identity follows by cancellation of adjacent terms. Thus $$\label{eq:compressed}
G_N(z)=\frac{1-z^{q-1}}{1-z}$$ denotes an exact polynomial quotient. It also holds as a formal-power-series identity because $1-z$ is invertible there. Evaluating the polynomial at one gives $G_N(1)=q-1$; direct substitution into the uncancelled quotient would give an invalid $0/0$ expression.

At $q=2$, $A_1=1$ and all later terms vanish, so $G_N=1$. Specifically, $N=6$ gives $M=2$ and $(A_1,A_2)=(1,0)$, verifying the endpoint convention.

<div class="proposition">

**Proposition 3** (Representation size). *The infinite sequence has an exact $O(\log q)$-bit encoding in the agreed format *$r$ ones, then zeros forever*, with $r=q-1$. Formula <a href="#eq:compressed" data-reference-type="eqref" data-reference="eq:compressed">[eq:compressed]</a> has the same asymptotic symbolic size when its exponent is written in binary.*

</div>

<div class="proof">

*Proof.* The integer $q-1\ge1$ uses $\lfloor\log_2(q-1)\rfloor+1$ ordinary binary bits; add the fixed format template. A self-delimiting integer format still costs $O(\log q)$ bits, though its extra overhead need not be constant. The same exponent and a fixed numerator/denominator template describe <a href="#eq:compressed" data-reference-type="eqref" data-reference="eq:compressed">[eq:compressed]</a>. ◻

</div>

The finite prefix through $M$ has run lengths $q-1$ and $M-q+1$. If $N$ is known, the latter is determined; otherwise storing $M$ as well costs $O(B)$ bits. These are upper bounds for specified encodings, not universal optimal-compression theorems.

<div id="thm:equiv" class="theorem">

**Theorem 4** (Compression–factorization equivalence). *Computing the explicit run length $r=q-1$ from $N$ and computing the ordered factors $(p,q)$ from $N$ reduce to one another with polynomial overhead in $B$.*

</div>

<div class="proof">

*Proof.* Given $r$, form $q=r+1$ and $p=N/q$. Elementary addition and exact division cost at most $O(B^2)$ bit operations and $O(B)$ additional workspace. Conversely, the factors give $r=q-1$ by subtraction, preceded by a comparison if their order is unspecified. ◻

</div>

The same conclusion holds for the prescribed encoding $(1-z^r)/(1-z)$ with explicit exponent. Exact equality with $G_N$ implies $z^r=z^{q-1}$, hence $r=q-1$. Equality at a few numerical evaluation points is not that hypothesis. Arbitrary succinct programs with expensive decoding are outside this encoding theorem. Indeed, $N$ plus the defining program already describes the sequence compactly; executing the program may be expensive.

# Literal evaluation cost

Evaluating all $A_1,\ldots,A_M$ by the recurrence and Lemma <a href="#lem:indicator" data-reference-type="ref" data-reference="lem:indicator">1</a> makes exactly $M-1$ remainder tests. Elementary binary long division costs $O(B^2)$ per test. Index updates and the running sum fit inside that bound. A conservative exact-square-root setup uses $O(B)$ schoolbook square comparisons, costing $O(B^3)$. Final division costs $O(B^2)$. Hence this specified procedure has $$T=O(B^3+MB^2),\qquad S=O(B)\text{ streaming bits}.$$ Storing all terms adds $M$ bits. The calculation uses the monomial normal form, not a dense expansion of $X^N$.

Since $2^{B-1}\le N<2^B$, $M=\Theta(2^{B/2})$. The all-$M$ loop has exponentially many iterations. Stopping at the first zero reduces the tests to $q-1$; for equal-width factors that remains of order $\sqrt N$. These are costs of these evaluations, not lower bounds on all equivalent computations.

An exact value oracle for $A_k$ would locate the transition between $A_1=1$ and $A_M=0$ using at most $\lceil\log_2(M-1)\rceil$ binary-search queries. Each query reduces the unresolved interval to at most half its length, rounded upward. The bound includes zero queries for $M=2$. A uniform polynomial-cost evaluator would therefore give a polynomial-cost factor selector. Definition <a href="#eq:prefix" data-reference-type="eqref" data-reference="eq:prefix">[eq:prefix]</a> does not supply such an evaluator: it uses $k-1$ literal divisibility tests. Work inside queries and input-dependent setup must be counted.

# A sequence of rational polynomials

Let $S=\{r_1<\cdots<r_h\}$ be a finite prime catalogue, $h\ge2$, with nodes $n_{ij}=r_ir_j$ for $i<j$. Unique factorization makes the $H=\binom h2$ nodes distinct. Define $$L_{ij}(X)=\prod_{\substack{a<b\\(a,b)\ne(i,j)}}
\frac{X-n_{ab}}{n_{ij}-n_{ab}},
\qquad Q_S(X)=\sum_{i<j}r_iL_{ij}(X).$$

<div class="theorem">

**Theorem 5**. *$Q_S\in\mathbb{Q}[X]$, $\deg Q_S\le H-1$, and $Q_S(r_ir_j)=r_i$ for every $i<j$. It is the unique polynomial of degree at most $H-1$ with those values.*

</div>

<div class="proof">

*Proof.* All denominators are nonzero integers. At $n_{uv}$ the basis polynomial $L_{uv}$ equals one, and every other basis polynomial contains a zero factor. This proves the values and rationality; the products give the degree bound. The difference of two candidate interpolants would have $H$ distinct roots and degree at most $H-1$, so it vanishes. ◻

</div>

<div class="theorem">

**Theorem 6** (Eventually correct polynomial sequence). *There is an explicitly computable sequence $P_t\in\mathbb{Q}[X]$ such that $P_t(pq)=q$ for every $t\ge p$ and every distinct-prime pair $p>q$.*

</div>

<div class="proof">

*Proof.* For integer $t\ge3$, take $S_t$ to be all primes at most $t$ and set $P_t=Q_{S_t}$. Define $P_1=P_2=0$. Finite prime enumeration and exact rational arithmetic compute each polynomial. Once $t\ge p$, both factors are in the catalogue, so interpolation returns $q$. ◻

</div>

In particular, $(N/P_N(N),P_N(N))=(p,q)$. The index $N$ is the numerical input value, not its bit length. Forward generation of prime-product labels is legitimate and needs no external factor oracle. Its enumeration, coefficient construction, storage, and evaluation remain part of the cost. Pointwise eventual correctness is not a uniform efficient evaluation bound.

## Nested recurrence

Let $Q_h$ use the first $h$ primes and define $$V_h(X)=\prod_{1\le i<j\le h}(X-r_ir_j).$$ The new nodes on adjoining $r_{h+1}$ are $y_i=r_ir_{h+1}$, $1\le i\le h$. They differ from every old node, so $V_h(y_i)\ne0$. Let $H_h$ be the degree-at-most-$h-1$ interpolant of $$H_h(y_i)=\frac{r_i-Q_h(y_i)}{V_h(y_i)}.$$ Then $$\label{eq:recurrence}
Q_{h+1}=Q_h+V_hH_h.$$ At old nodes the correction vanishes; at new nodes it supplies the required residual. Its degree is at most $h(h+1)/2-1$, one less than the new total number of nodes. Uniqueness proves the identity. This preserves old answers without asserting a bounded-size update.

## Degree bound and example

<div class="proposition">

**Proposition 7**. *For $h\ge3$, any ordinary polynomial $Q$ returning the smaller prime on every pair-product from $S$ satisfies $\deg Q\ge h-1$.*

</div>

<div class="proof">

*Proof.* $Q-r_1$ has the $h-1$ distinct roots $r_1r_j$, $j=2,\ldots,h$. It is nonzero because $Q(r_2r_3)=r_2\ne r_1$. Apply the root bound. ◻

</div>

For $h=2$ a constant works. Degree is not circuit size: repeated squaring can describe high degree compactly. No general construction-time lower bound follows.

For three primes $a<b<c$ the degree-two interpolant is $$Q(X)=a+\frac{(X-ab)(X-ac)}{bc(c-a)}.$$ At $ab$ and $ac$ its correction vanishes; at $bc$ the correction is $b-a$. For $(a,b,c)=(23,29,31)$ it becomes $$Q(X)=23+\frac{(X-667)(X-713)}{7192}.$$ It returns $23,23,29$ at $667,713,899$, but returns $794/31\ne19$ at the outside-catalogue input $551=19\cdot29$. All four products have ten bits. Catalogue validity does not establish same-width universal validity.

# Fixed algebraic relations

<div id="thm:fixed" class="theorem">

**Theorem 8**. *If $F(X,Y)\in\mathbb R[X,Y]$ or $\mathbb C[X,Y]$ satisfies $F(pq,q)=0$ for every distinct-prime pair $p>q$, then $F=0$.*

</div>

<div class="proof">

*Proof.* Write $F(X,Y)=\sum_i a_i(Y)X^i$. Fix a prime $q$. Infinitely many primes $p>q$ give infinitely many roots $X=pq$ of $F(X,q)$, so this univariate polynomial is identically zero. Hence $a_i(q)=0$ for every $i$. Infinitely many prime choices of $q$ force each coefficient polynomial to vanish identically. ◻

</div>

A finite fixed family of algebraic branches cannot cover all smaller-factor answers: multiplying their defining nonzero polynomials contradicts Theorem <a href="#thm:fixed" data-reference-type="ref" data-reference="thm:fixed">8</a>. This remains true if a branch may return either factor. Let $F$ be the product, $D=\deg_Y F$, and $$K(X,Y)=F(X,Y)Y^DF(X,X/Y).$$ This is a nonzero polynomial: the transformation sends a monomial $X^iY^j$ to $X^{i+j}Y^{D-j}$, with distinct exponent pairs remaining distinct. Coverage of either factor gives $K(pq,q)=0$ everywhere, a contradiction.

## Equal operand widths

The same result holds when both operands must have equal bit length, across all bit lengths. First, dyadic prime counts are unbounded. Otherwise a common bound $C$ on the number of primes in $[2^{b-1},2^b)$ would imply convergence of $\sum_{\ell\text{ prime}}1/\ell$ by comparison with $\sum_b C2^{-(b-1)}$. That reciprocal-prime sum diverges: if it converged, the finite Euler products $$E(x)=\prod_{\ell\le x,\ \ell\text{ prime}}(1-1/\ell)^{-1}$$ would be bounded, since $-\log(1-1/\ell)\le2/\ell$. Expanding the positive geometric series shows $E(x)\ge\sum_{n\le x}1/n$, a contradiction.

If a nonzero $F$ has total degree $d$, choose one dyadic interval containing at least $2(d+1)$ primes. Choose $d+1$ lower primes $q_i$ and $d+1$ higher primes $p_j$. For each $q_i$, the degree-at-most-$d$ polynomial $T\mapsto F(q_iT,q_i)$ has $d+1$ roots $p_j$, so it vanishes identically. Every coefficient polynomial then has $d+1$ roots $q_i$ and degree at most $d$, forcing $F=0$.

The condition concerns equal operand widths; products may have $2b-1$ or $2b$ bits. These theorems exclude only fixed algebraic relations and finite fixed unions. They do not exclude floors, remainders, iteration, branching, growing polynomial families, or fast algorithms. A single fixed-width domain is finite and admits interpolation. No general factoring lower bound follows.

# Fixed exact validation

The sequence fixture uses only $N\in\{35,143,551,2867,899\}$, with operands at most six bits and no arbitrary-target interface. All 116 coefficient remainder checks agree with 232 separately evaluated floor quotients. The complete 121 sequence terms are retained in the records.

|  $N$ | $M$ | $q$ | $p$ | Ones | Zeros |
|-----:|----:|----:|----:|-----:|------:|
|   35 |   5 |   5 |   7 |    4 |     1 |
|  143 |  11 |  11 |  13 |   10 |     1 |
|  551 |  23 |  19 |  29 |   18 |     5 |
| 2867 |  53 |  47 |  61 |   46 |     7 |
|  899 |  29 |  29 |  31 |   28 |     1 |

Exact sequence results.

Exact rational interpolation on prefixes of $(2,3,5,7,11,13)$ passed all 35 node evaluations, covering 15 distinct nodes, and all four coefficient-level recurrence identities. The following bit lengths refer to reduced coefficients, excluding signs and object overhead. They are finite observations rather than universal complexity bounds. The labels were supplied by known forward-generated catalogues; these are interpolation checks, not blind factor recovery.

| Primes | Nodes | Degree | Max. num. bits | Max. den. bits |
|-------:|------:|-------:|---------------:|---------------:|
|      2 |     1 |      0 |              2 |              1 |
|      3 |     3 |      2 |              5 |              6 |
|      4 |     6 |      5 |             24 |             25 |
|      5 |    10 |      9 |             79 |             82 |
|      6 |    15 |     14 |            139 |            138 |

Fixed rational-polynomial measurements.

## Removing one enumeration dimension

There are $t=2^{b-2}$ odd exact-$b$-bit integers for $b\ge2$. The preceding builder considered $2^{2b}$ raw binary words and $t(t-1)$ eligible ordered distinct pairs. Fixing $u$ in $uv=N$ determines at most one integer $v$. A row census makes $t$ divisibility tests and computes the quotient in each divisible row. Under the distinct-prime equal-width promise only $u=p$ and $u=q$ succeed.

Across the five fixtures, the counts are 6464 raw words, 366 eligible old product checks, 38 row remainder tests, and 10 quotient divisions. This removes a redundant enumeration dimension using classical trial division. Its elementary row cost is $O(2^b b^2)$ plus separately chosen certification. The old graph construction and the census have different additional workloads; ratios of these counts are not runtime speedup factors.

# Formal scope and reproduction

The companion Lean development is scoped to the declarations listed in its README and compiler receipt. The polynomial interpolation construction, fixed-relation obstruction, and bit-complexity accounting are written proofs unless separately listed as kernel checked. Checking a smaller formal core does not formalize the full paper.

The programs use Python’s standard library and exact integers or reduced rational arithmetic. Sources, raw results, hashes, reproduction instructions, and the preceding tiny baseline are included. Diagnostic times vary on rerun; the original isolated reproduction matched every non-timing result field. No RSA-sized factor-recovery experiment or access to the earlier 1024-bit product dataset is part of this validation.

# Paths forward

The remaining objective is a uniformly constructible representation with a proved small total bit cost. Coefficient generation, input-dependent setup, intermediate integer sizes, storage, evaluation and decoding must all be counted. A short expression with an unknown exponent does not establish that bound.

For the explicit run-length format, Theorem <a href="#thm:equiv" data-reference-type="ref" data-reference="thm:equiv">4</a> identifies the missing computation precisely. For graphs, the corresponding question concerns obtaining arithmetic edge labels and route decisions from $N$. A proposed recurrence must be correct outside its fitted catalogue and include all its inputs in the cost. The existence and compression theorems are complete; a fast general constructor remains unproved.

<div class="thebibliography">

9 NIST, *Digital Library of Mathematical Functions*, Sec. 3.3(i), Lagrange interpolation. <https://dlmf.nist.gov/3.3>. A. J. Menezes, P. C. van Oorschot and S. A. Vanstone, *Handbook of Applied Cryptography*, CRC Press, 1996, Sec. 3.2.1. <https://cacr.uwaterloo.ca/hac/about/chap3.pdf>.

</div>

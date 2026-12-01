# The N-dimensional sawtooth box: two dimensions is the optimum

**Dom the Developer**
Research conducted December 2026

**Abstract.** Sawtooth binary search locates the larger prime factor of a
semiprime $N=pq$ in $O(\log N)$ certified turns, so the complexity is set entirely
by the cost of one turn — the comparator "is $p>R$?", equivalently "does $N$ have a
factor $\le \lfloor (N-1)/R\rfloor$?". We study the family of comparators obtained
by tiling the one-dimensional factor interval $[1,T]$, $T=\lfloor\sqrt N\rfloor$,
into a $d$-dimensional box of side $s=N^{1/(2d)}$ (so $s^d=T$) and evaluating one
block polynomial at the giant-step grid by product/remainder-tree multipoint
evaluation. We prove the per-search cost is
$\widetilde O\!\left(s+T/s\right)=\widetilde O\!\left(N^{e(d)}\right)$ with
$e(1)=\tfrac12$ and $e(d)=\tfrac12-\tfrac1{2d}$ for $d\ge2$, show $e$ is strictly
increasing for $d\ge2$, and conclude that **$d=2$ is the unique optimum**
($e(2)=\tfrac14$), with every higher dimension strictly worse and tending back to
$\tfrac12$ as $d\to\infty$. The $d=2$ box is exactly Pollard–Strassen's
$\widetilde O(N^{1/4})$, which we realize in the repository's sawtooth comparator
(a quadratic improvement over its prior scalar $\widetilde O(\sqrt N)$ path) and
confirm by measured exponents. The result is bounded honestly: $N^{1/4}$ is
classical and exponential ($2^{232}$ at $928$ bits), worse than GNFS's
$L_N[1/3]\approx 2^{83}$; descending below $\tfrac14$ requires a global
order-finding sweep (Harvey's $N^{1/5}$), not a higher-dimensional box.

## 1. The comparator is the whole cost

For distinct odd primes $q<p$ with $N=pq$, bisection over the row of the larger
prime needs at most $1+\lceil\log_2 D\rceil$ comparator calls on $D$ candidate rows.
Thus the number of turns never establishes a fast algorithm; the decisive quantity
is the cost of a single `hilo` evaluation. The exact comparator reduces to a factor
test: $p>R \iff q\le \lfloor(N-1)/R\rfloor \iff \gcd\!\big(N,\prod_{2\le d\le C}d\big)>1$
with $C=\lfloor(N-1)/R\rfloor$. Any exact `hilo` costing $\mathcal C$ yields
deterministic factoring in $\widetilde O(\mathcal C)$ by running the $O(\log N)$-turn
search, so the comparator is pinned to the deterministic factoring record from both
sides.

## 2. The $d$-dimensional box

The underlying search is one-dimensional: the least prime factor lies in $[1,T]$,
$T=\lfloor\sqrt N\rfloor$. Fix $d\ge1$ and set $s=\lceil T^{1/d}\rceil=N^{1/(2d)}$.
Index a candidate by its base-$s$ digits $k=i_1 s^{d-1}+\dots+i_d$: a side-$s$ grid
with $s^d=T$ cells. Writing the block-$m$ product
$\{ms+1,\dots,ms+s\}=g(ms)$ for the monic
$$
g(x)=\prod_{j=1}^{s}(x+j)\pmod N ,
$$
one builds $g$ once (degree $s$) and evaluates it at the $T/s=s^{\,d-1}$ giant-step
points $x=0,s,2s,\dots$ by a product/remainder tree. A nontrivial
$\gcd(g(ms),N)$ localizes a factor to block $m$, refined by $s$ scalar gcds. The
"spiral" is only the order the giant steps are visited (a two-ended, centre-out
traversal recovers the identical factor); traversal order changes nothing but the
order.

## 3. The cost, and the $d=2$ optimum

Multipoint evaluation of a degree-$s$ polynomial at $P$ points costs
$\widetilde O(s+P)$ ring multiplications. Here $P=T/s$, so one search costs
$$
\mathrm{work}(d)=\widetilde O\!\left(s+\tfrac{T}{s}\right)
=\widetilde O\!\left(N^{1/(2d)}+N^{(d-1)/(2d)}\right).
$$
The dominant exponent is $e(1)=\tfrac12$ (a single block: a degree-$T$ product,
$\sqrt N$ work) and, for $d\ge2$,
$$
\boxed{\,e(d)=\frac{d-1}{2d}=\frac12-\frac1{2d}\,}.
$$

**Theorem.** Over $d\in\{1,2,3,\dots\}$, $\mathrm{work}(d)$ has its minimal exponent
at $d=2$, where $e(2)=\tfrac14$.

*Proof.* For $d\ge2$, $e(d)=\tfrac12-\tfrac1{2d}$ is strictly increasing in $d$
(derivative $\tfrac1{2d^2}>0$), so on $d\ge2$ it is minimized at $d=2$ with value
$\tfrac14$. The remaining case $d=1$ has $e(1)=\tfrac12>\tfrac14$. Equivalently, the
two terms $s$ and $T/s$ balance exactly at $s=\sqrt T=N^{1/4}$, i.e. $d=2$, the
arithmetic–geometric minimum of $s+T/s$. $\square$

Thus more dimensions can only hurt: raising $d$ shrinks the block polynomial but
multiplies the giant steps faster, and $e(d)\to\tfrac12$ as $d\to\infty$ — the box
crawls back to the scalar $\sqrt N$.

| $d$ | $1$ | $\mathbf 2$ | $3$ | $4$ | $5$ | $\to\infty$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $e(d)$ | $1/2$ | $\mathbf{1/4}$ | $1/3$ | $3/8$ | $2/5$ | $\to 1/2$ |
| bits at $928$ | $464$ | $\mathbf{232}$ | $309$ | $348$ | $371$ | $\to 464$ |

## 4. Realization and measurement

The repository's prior sawtooth comparator used a segmented-sieve gcd and its
block-product demo multiplied $L=N^{1/4}$ blocks of $L$ terms — $L^2=\sqrt N$
multiplications (measured $\log_2$-slope $0.482$). We realize the $d=2$ fast
comparator in `fast_comparator.py` (block polynomial + multipoint evaluation), a
genuine quadratic drop $\widetilde O(\sqrt N)\to\widetilde O(N^{1/4})$, verified to
return the correct factor and exact `hilo` on $40/40$ semiprimes to $56$ bits. The
general-$d$ box is `nd_sawtooth_box.py`; its structural cost $s+T/s$ measured across
$256$–$1024$-bit inputs reproduces the predicted slopes exactly:

| $d$ | $1$ | $2$ | $3$ | $4$ | $5$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| measured slope | $0.500$ | $0.250$ | $0.333$ | $0.375$ | $0.400$ |
| predicted $e(d)$ | $0.500$ | $0.250$ | $0.333$ | $0.375$ | $0.400$ |

## 5. Honest scope

The $d=2$ exponent $\widetilde O(N^{1/4})$ is classical — Pollard (1974) and
Strassen (1976), with the modern bound $O(M_{\mathrm{int}}(N^{1/4}\log N))$ of
Bostan–Gaudry–Schost (2007) and the $\sqrt{\log\log N}$ refinement of Costa–Harvey
(2014). What is new here is the unified $d$-dimensional analysis with the sharp
optimality theorem and its measured confirmation, and the realization of the fast
comparator inside the sawtooth framework (a quadratic speedup over the repository's
prior code). None of this is a new exponent for factoring: $N^{1/4}=2^{232}$ at
$928$ bits is exponential and far above GNFS's $L_N[1/3,(64/9)^{1/3}]\approx2^{83}$,
so for a balanced modulus such as RSA-280 GNFS remains the only feasible route. A
spiral, a rotation, or a higher-dimensional box cannot beat $\tfrac14$; the sole
structure known to go below it is a *global* Lehman + order-finding sweep (Hittmeir
$N^{2/9}$; Harvey $N^{1/5}$), which is not a localizable per-turn comparator and is
still $2^{186}\gg2^{83}$.

## Reproducibility

- Fast $d=2$ comparator: [`code/atlas-maps/fast_comparator.py`](../../code/atlas-maps/fast_comparator.py) (verified $40/40$).
- General-$d$ box and spiral, exponent table and measured slopes:
  [`code/atlas-maps/nd_sawtooth_box.py`](../../code/atlas-maps/nd_sawtooth_box.py).
- Multipoint-evaluation primitives: [`code/atlas-maps/hh_collision.py`](../../code/atlas-maps/hh_collision.py).
- Comparator catalogue and the one-turn wall: [`sawtooth-search/FORMULAS.md`](../../sawtooth-search/FORMULAS.md) §22, [`code/atlas-maps/HILO-ADVANCE.md`](../../code/atlas-maps/HILO-ADVANCE.md).

# One skeleton, two laws: a classification of factoring searches

**Dom the Developer**
Research conducted December 2026

**Abstract.** We give a single formal skeleton that specializes to every
factoring search in this repository — Fermat/sawtooth, the $N^{1/4}$ box,
Pollard $\rho$ and $p-1$, Williams $p+1$, SQUFOF, order-finding (Harvey
$N^{1/5}$), Schnorr–Lenstra in the imaginary class group, and QS/GNFS. Each is a
tuple $(\mathcal S,\varphi,G,K,\mathrm{ext})$: search an index set $\mathcal S$,
map it by $\varphi$ into a finite abelian structure $G$, hit a *collision target*
$K\subseteq G$, and extract a factor by one gcd. There are exactly three targets,
and we show all three are, at bottom, **a nontrivial square root of unity modulo
$N$** (or a direct divisor), located in whichever $G$ is cheapest to search. The
running time obeys one of two laws, each a $\mathrm{collect}+\mathrm{combine}$
minimization: a **geometric** law giving deterministic exponent $e=\sigma/2$ for a
search space of size $N^\sigma$ (box $1/4$, SQUFOF $1/4$, $\rho$ $1/4$, Harvey
$1/5$), and a **smoothness** law giving $L_N[1/2,1]$ (QS, Schnorr–Lenstra),
lowered to $L_N[1/3]$ (GNFS) by shrinking the integers tested for smoothness. We
derive both laws, confirm the geometric exponents by measurement ($0.250,0.272,
0.241$) and the smoothness law by the Dickman density and the invariance of the
$L[1/2]$ form, organize the methods into three equivalence classes, and locate
precisely the three levers that would beat the current records — each either a
known wall or a sharp, still-open conjecture that our own program has already
tested and found null.

## 1. The skeleton

Let $N=pq$ with odd primes $p>q$ and $T=\lfloor\sqrt N\rfloor$. A **factoring
search** is a tuple $\mathfrak M=(\mathcal S,\varphi,G,K,\mathrm{ext})$:

- $\mathcal S$ a finite index set (the candidates);
- $G$ a finite abelian group or monoid attached to $N$;
- $\varphi:\mathcal S\to G$ a map computable in $\mathrm{poly}(\log N)$ per point;
- $K\subseteq G$ a **collision target**: a torsion/kernel/coset subset whose
  nontrivial membership exposes a factor;
- $\mathrm{ext}$ a $\mathrm{poly}(\log N)$ map from a *witness* (an $x$, or pair,
  with $\varphi(x)\in K$ nontrivially) to a divisor $1<d<N$.

Running the search means probing $\varphi$ on $\mathcal S$ until a witness
appears. Everything that differs between methods is (i) which target $K$, and
(ii) how the cost of finding a witness scales. The extractor is always one gcd.

## 2. Three targets — all the same square root of unity

**(T1) Square root of unity, directly.** $G=(\mathbb Z/N\mathbb Z)^\times$,
$K=\{z:z^2=1\}\setminus\{\pm1\}$. A witness is $z\not\equiv\pm1$ with
$z^2\equiv1$; then $\gcd(z-1,N)$ splits $N$. Realized as a **congruence of
squares** $x^2\equiv y^2\pmod N$, $x\not\equiv\pm y$ (take $z=xy^{-1}$):
$$
\boxed{\,x^2\equiv y^2\!\!\pmod N,\ x\not\equiv\pm y\ \Longrightarrow\ \gcd(x-y,N)\in\{p,q\}\,}
$$
This is Fermat, sawtooth, CFRAC, QS and GNFS. Fermat/sawtooth produce it from the
half-sum: with $a=\tfrac{p+q}2,\ b=\tfrac{p-q}2$,
$$
N=a^2-b^2,\qquad a^2-N=b^2,\qquad a^2\equiv b^2\pmod N .
$$

**(T2) Two-torsion of the class group.** $G=\mathrm{Cl}(D)$, the group of
primitive reduced binary quadratic forms of discriminant $D$; $K=G[2]$, the
**ambiguous forms** (those equal to their own inverse). For $D=-4N$ (imaginary)
genus theory makes $G[2]$ correspond exactly to the factorizations of $N$ into two
coprime parts, and a reduced ambiguous form $(a,0,c)/(a,a,c)/(a,b,a)$ reads one
off. This is SQUFOF (the real-quadratic form cycle, $D=N$ or $4N$) and
Schnorr–Lenstra (imaginary, $D=-4N$). Under the CRT isomorphism
$(\mathbb Z/N\mathbb Z)^\times\cong(\mathbb Z/p)^\times\times(\mathbb Z/q)^\times$
a nonprincipal $2$-torsion class maps to a nontrivial square root of unity — the
same object as T1, found in a different group.

**(T3) Kernel of reduction.** $G=(\mathbb Z/N\mathbb Z)^\times$ again, but the
witness is an element collapsing modulo one prime only:
$$
\alpha^{k}\equiv\alpha^{j}\!\!\pmod p\quad\text{but not}\pmod N
\ \Longrightarrow\ \gcd(\alpha^{k-j}-1,\,N)=p .
$$
This is $\rho$ (birthday collision), Pollard $p-1$ and Williams $p+1$ (choose the
exponent so $\mathrm{ord}_p(\alpha)\mid$ it), and order-finding. When the order
$t=\mathrm{ord}_p(\alpha)$ is even, $\alpha^{t/2}$ is again a nontrivial square
root of unity mod $p$ (so T3 $\Rightarrow$ T1 whenever $\alpha^{t/2}\not\equiv\pm1$).

**So the universal core is a nontrivial square root of $1\bmod N$** (or a direct
divisor). The art is only *where* to look for it: the unit group ($\rho$, $p\pm1$,
order-finding), the class group (SQUFOF, Schnorr–Lenstra), or the lattice of
smooth relations (QS, GNFS). This is verified for all three targets in
`unified_search.py` (each extractor returns a true factor).

## 3. Two cost laws, each a collect+combine minimum

Write the running time of a method as $T(\theta)=A(\theta)+B(\theta)$ minimized
over a parameter $\theta$: $A$ generates candidates, $B$ combines them into a
witness. Two regimes.

### 3.1 The geometric law (group $\Rightarrow$ collision by BSGS / product tree)

Let the effective search space have size $M=|\mathcal S_{\mathrm{eff}}|=N^{\sigma}$.
A group structure permits baby-step/giant-step: build a degree-$s$ block
polynomial ($A(s)=s$) and multipoint-evaluate it at $M/s$ giant steps
($B(s)=M/s$) by a product/remainder tree. Then
$$
T(s)=\widetilde O\!\left(s+\tfrac Ms\right)\ \xrightarrow{\ s=\sqrt M\ }\ \widetilde O(\sqrt M),
\qquad\boxed{\,e=\tfrac\sigma2\,}.
$$
The deterministic exponent is **exactly half the space exponent**. Hence:

| method | space $\sigma$ | $e=\sigma/2$ | measured |
| --- | ---: | ---: | ---: |
| box (Pollard–Strassen, 2-D sawtooth) | $1/2$ (interval $[1,T]$) | $1/4$ | $0.250$ |
| SQUFOF | $1/2$ | $1/4$ | $0.241$ |
| Pollard $\rho$ | $1/2$ (birthday on $[1,T]$) | $1/4$ | — |
| Harvey order-finding | $2/5$ (Lehman-reduced) | $1/5$ | $0.272$ |

The $2$-D box is the $\min_s(s+M/s)$ optimum of the sawtooth family (companion
paper); no spiral or dimension beats it. The only way below $1/4$ is to shrink
$\sigma$: Lehman’s balance $p\approx q$ cuts $\sigma$ from $1/2$ to $2/5$, but only
over a *global* sweep (§5).

### 3.2 The smoothness law (no usable group $\Rightarrow$ relations + linear algebra)

Collect integers that are $B$-smooth over a factor base of $\approx B$ primes,
then combine by linear algebra over $\mathbb F_2$ into a congruence of squares.
With the Dickman density $\rho(u)$, $u=\ln X/\ln B$ ($X$ the size of the integers
tested),
$$
T(B)=\underbrace{B/\rho(u)}_{\text{collect}}+\underbrace{B^{2}}_{\text{combine}} .
$$
Minimizing with $X\approx\sqrt N$ gives $B^\*=L_N[\tfrac12,\tfrac1{\sqrt2}]$ and
$$
\boxed{\,T^\*=L_N[\tfrac12,\,1]\,},\qquad L_N[a,c]=\exp\!\big(c\,(\ln N)^{a}(\ln\ln N)^{1-a}\big).
$$
This is QS and — with $G=\mathrm{Cl}(-4N)$ and smoothness of the group order —
Schnorr–Lenstra. GNFS keeps the identical optimization but replaces $X$: number-field
**norms** of size $\exp\!\big(O((\ln N)^{2/3}(\ln\ln N)^{1/3})\big)$, optimized also
over the polynomial degree $d\sim(\ln N/\ln\ln N)^{1/3}$, giving
$$
T^\*=L_N[\tfrac13,\,(64/9)^{1/3}].
$$
Two confirmations (`unified_search.py`): $\rho(u)$ matches measured smooth-density
and converges to it from above as $X\to\infty$ (the finite-size overshoot, ratio
$1.21\to1.14$ at $u=2$); and the minimized $\log T^\*$ keeps a **constant ratio**
$0.886$ (coefficient of variation $0.002$) to $\log L_N[\tfrac12,1]$ across
$128$–$384$ bits — i.e. it has the $L[1/2]$ functional form.

## 4. Three equivalence classes

Call two subroutines **factoring-equivalent** if each yields the other in
randomized polynomial time.

- **[ORACLE]** — *computing it is factoring.* The exact hilo comparator
  $\chi_R(N)=[\,p>R\,]$, $\sigma(N)$, $\varphi(N)$, $p+q$, the class number
  $h(-4N)$, the order of a random unit, a single abundance bit, $\sqrt{-1}\bmod
  N$, and the Dedekind-sum combination $s(p,q)+s(q,p)$ all lie here
  (Bach–Miller–Shallit 1986 ff.; Cornacchia for $\sqrt{-1}$). The last is an
  **exact sawtooth cancellation**: Dedekind reciprocity gives
  $s^2=12N\,(s(p,q)+s(q,p))+5N-1$, pinning $s=p+q$ exactly — but the Dedekind sum
  $s(a,N)$ with *known* $a$ is in $P$ (Euclid recursion), so the oracle lives on
  the secret pair, not a free computation ([`EXACT-CANCELLATION.md`](../../code/atlas-maps/EXACT-CANCELLATION.md)).
- **[GEOMETRIC]** — localizable $\sqrt{\cdot}$ search, $\widetilde O(N^{\sigma/2})$:
  box, SQUFOF, $\rho$ at $\sigma=\tfrac12$ ($N^{1/4}$). Harvey’s $N^{1/5}$ belongs
  to the geometric law but is a **global** sweep, not a per-cut comparator.
- **[SUBEXP]** — smoothness search: QS and Schnorr–Lenstra at $L[1/2]$, GNFS at
  $L[1/3]$.

**Proposition (comparator $\equiv$ factoring).** If an exact
$\chi_R(N)=[\,p>R\,]$ costs $C(N)$, then $N$ factors in $O(C(N)\log N)$: binary
search on $R$ over the row of $p$ converges in $\lceil\log_2 T\rceil$ calls, and
each call is one comparator. Conversely factoring gives $\chi$ in $O(1)$. $\square$

This pins the **[GEOMETRIC]** class to the deterministic factoring record from
both sides: a *localizable* exponent below $1/4$ and “a faster exact hilo’’ are
literally the same object, and either is a breakthrough.

## 5. Can we beat $L[1/2]$ and $L[1/3]$? Exactly three levers.

The classification says the exponent is set by $(\sigma,\text{structure},X)$.
There are three — and only three — ways to move it, so we state each sharply.

1. **Lower $\sigma$ *localizably* (beat $N^{1/4}$ per turn).** By §3.1 one needs a
   search space smaller than $N^{1/2}$ that is still cut by a single comparator
   query. Lehman achieves $\sigma=2/5$ but only globally (hence Harvey’s
   $N^{1/5}$ is a sweep, not a hilo). A localizable version would be an $N$-only
   filter $\psi_N$ on the half-sum $a$ with $\psi_N(a^\*)=1$ at the true
   $a^\*=\tfrac{p+q}2$ and **vanishing density** $\delta_N\to0$. By §4 such a
   $\psi_N$ is factoring-complete. *Status:* our `window_rank_experiment` measured
   $\delta_N$ for the natural candidates and found it **does not vanish** (a
   constant tied to the $9/8$ window) — a quantified null. Open in general.

2. **Shrink $X$ from $\sqrt N$ to norms (beat $L[1/2]\to L[1/3]$).** Already done:
   this *is* the step from QS to GNFS. The lever is the size of the integers whose
   smoothness you need, and the number field is the device that shrinks it.

3. **Shrink $X$ below the GNFS optimum (beat $L[1/3]$).** One would need a
   structure producing smooth-testable quantities smaller than GNFS’s
   degree-optimized norms with the same coverage. The $\mathrm{collect+combine}$
   Lagrange optimum already balances norm size against degree; tower and multiple
   NFS improve only the **constant** $(64/9)^{1/3}$, not the exponent $1/3$, which
   is the conjectured wall for sieve methods. We verify this floor explicitly in
   [`BEAT-L13.md`](../../code/atlas-maps/BEAT-L13.md) / `l13_barrier.py`: the
   two-sided-smoothness optimum is a *unique* degree-minimum landing on the known
   $(64/9)^{1/3},\,3^{1/3},\,(8/9)^{1/3}$, so no $(d,E,B)$ beats $1/3$; the only
   escape is a Frobenius-like low-size relation generator (which collapsed
   small-characteristic DLP to quasi-polynomial) with no analogue for $N=pq$. No
   classical structure is known to break it (Shor’s polynomial-time algorithm is
   quantum and orthogonal).

So for a single balanced modulus the honest frontier is unchanged: GNFS
$L[1/3]\approx2^{83}$ at $928$ bits is the only feasible route; the geometric
class tops out at the $N^{1/4}$ box ($2^{232}$); Harvey’s $N^{1/5}$ ($2^{186}$)
and Schnorr–Lenstra $L[1/2]$ ($2^{93}$) sit strictly between and crack nothing at
RSA-280 scale. The one genuinely open, theorem-shaped lever is lever 1 — a
vanishing-density localizable filter — which our own program named and measured.

## 6. Honest scope

This paper classifies and unifies; it does not improve any exponent. Every
instantiation, equivalence, and the extraction for all three targets is
standard; the contribution is the single skeleton
$(\mathcal S,\varphi,G,K,\mathrm{ext})$, the identification of all three targets
as one square root of unity, the clean statement that the geometric exponent is
$\sigma/2$ and the smoothness exponent is set by $X$, and the measured
confirmations. Nothing here factors a balanced RSA modulus, and the records
$L[1/3]$ (sub-exponential) and $N^{1/4}$ (deterministic, localizable) stand.

## Reproducibility

- Framework, three extractors, and both cost laws (measured): [`code/atlas-maps/unified_search.py`](../../code/atlas-maps/unified_search.py) (self-test `all_ok`).
- The two rungs below the box: [`code/atlas-maps/imaginary_class_group.py`](../../code/atlas-maps/imaginary_class_group.py) (Schnorr–Lenstra, $L[1/2]$, verified), [`code/atlas-maps/order_finding_factor.py`](../../code/atlas-maps/order_finding_factor.py) (Harvey $N^{1/5}$, verified); synthesis in [`code/atlas-maps/BELOW-THE-BOX.md`](../../code/atlas-maps/BELOW-THE-BOX.md).
- The geometric optimum and the box: [`papers/sawtooth-spiral/paper.md`](../sawtooth-spiral/paper.md), [`code/atlas-maps/fast_comparator.py`](../../code/atlas-maps/fast_comparator.py), [`code/atlas-maps/nd_sawtooth_box.py`](../../code/atlas-maps/nd_sawtooth_box.py).
- The comparator↔factoring pinning and the null density result: [`code/atlas-maps/HILO-ADVANCE.md`](../../code/atlas-maps/HILO-ADVANCE.md), `window_rank_experiment`, [`sawtooth-search/FORMULAS.md`](../../sawtooth-search/FORMULAS.md).

### Sources
Pollard–Strassen; Bostan–Gaudry–Schost, *SIAM J. Comput.* 2007; Shanks (SQUFOF),
Gower–Wagstaff *Math. Comp.* 77 (2008); Hittmeir arXiv:1608.08766, arXiv:2006.16729;
Harvey arXiv:2010.05450 (*Math. Comp.* 90, 2021); Schnorr–Lenstra *Math. Comp.* 43
(1984); Lenstra–Pomerance *J. Amer. Math. Soc.* 5 (1992); Canfield–Erdős–Pomerance
(Dickman $\rho$); Buhler–Lenstra–Pomerance (GNFS); Bach–Miller–Shallit *SIAM J.
Comput.* 1986; H. Cohen, *A Course in Computational Algebraic Number Theory* (GTM 138).

# Attacking L[1/3]: the GNFS wall, the exact crack, and why we did not break it

Goal: beat GNFS's $L_N[1/3,(64/9)^{1/3}]$ for a single balanced modulus,
classically. This is the biggest open target in the field since GNFS (1993). We
went at it as hard as it deserves. We did **not** break it — and here is the
precise anatomy of why, with running code (`l13_barrier.py`), plus the one crack
worth aiming at and an honest test of whether any of our own tools can reach it.

## 1. Where the 1/3 comes from (and why it is a floor *within the framework*)

Every general-purpose method extracts a congruence of squares from **smooth
relations**. The entire cost is set by the size $X$ of the numbers that must be
$B$-smooth, because the smoothness probability is $\rho(u)$, $u=\ln X/\ln B$.

- **QS**: tests one value $Q(x)=(x+\lceil\sqrt N\rceil)^2-N$ of size $\sim N^{1/2}E$.
  Exponent $1/2$.
- **GNFS**: a degree-$d$ polynomial makes the relevant object the **product of two
  norms**, $X\sim E^{\,d+1}N^{2/d}$. Optimizing over the degree is the whole game.

In the $L[1/3]$ regime set $U=(\ln N)^{1/3}(\ln\ln N)^{2/3}$ and write
$\ln B=\beta U$, $\ln E=\eta U$, $d=\delta\,(\ln N/\ln\ln N)^{1/3}$. Then
$\ln X/U=\delta\eta+2/\delta$, the smoothness-constraint "enough relations"
($2\ln E+\ln\rho(u)=\ln B$) becomes $2\eta-\tfrac13\frac{\delta\eta+2/\delta}{\beta}=\beta$,
and balancing sieve against linear algebra ($\eta=\beta$) gives
$$
3\beta^2=\delta\beta+\frac2\delta,\qquad
\beta(\delta)=\frac{\delta+\sqrt{\delta^2+24/\delta}}6,\qquad
\text{cost}=2\beta\cdot U .
$$
`part1_framework_optimum` minimizes $2\beta(\delta)$ over $\delta$ and recovers the
textbook optimum to four digits:

| quantity | computed | known |
| --- | ---: | ---: |
| cost constant | $1.9230$ | $(64/9)^{1/3}=1.9229$ |
| degree constant $\delta$ | $1.4423$ | $3^{1/3}=1.4422$ |
| smoothness constant $\beta$ | $0.9615$ | $(8/9)^{1/3}=0.9615$ |

and the cost **as a function of degree is a unique interior minimum**:

| $\delta$ | $0.70$ | $1.00$ | $\mathbf{1.44}$ | $2.00$ | $2.80$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| cost $/U$ | $2.199$ | $2.000$ | $\mathbf{1.923}$ | $2.000$ | $2.284$ |

So **no choice of $(d,E,B)$ beats $1/3$** — it is a Lagrange floor of the
two-sided-smoothness framework, not a tuning we have failed to find.

## 2. The lever, measured at real size: norm shrinkage (`part2`)

Norm sizes are pure arithmetic, so we measure them at $2048$–$6144$ bits (no
factoring). Median bits of the number(s) that must be smooth:

| $N$ bits | QS (one norm) | NFS product norm, $d=5$ | $d=8$ | $d=11$ |
| ---: | ---: | ---: | ---: | ---: |
| $2048$ | $1048$ | $958$ | $720$ | $652$ |
| $4096$ | $2072$ | $1778$ | $1233$ | $1023$ |
| $6144$ | $3096$ | $2596$ | $1744$ | $1397$ |

The NFS product-norm is far below QS and keeps shrinking with degree (at fixed
sieve width). **The only lever on the exponent is the size of the smooth-tested
number.** QS $\to$ GNFS *is* that lever (one $N^{1/2}$ number $\to$ a product of
norms with $N$-exponent $2/d$). To beat $1/3$ you must shrink it further for the
same coverage — and §1 says the degree alone cannot.

## 3. What would actually break it — and why nobody has

Everything known either stays in the framework (floor $1/3$) or moves only the
constant:

- **Multiple / Tower NFS** (Coppersmith; Barbulescu–Pierrot; Kim–Barbulescu):
  several number fields, a relation smooth on *one* algebraic side — raises the
  yield, lowers the constant below $(64/9)^{1/3}$, exponent still $1/3$.
- **Galois / automorphism descent**: a factor $|{\rm Aut}|$ speedup — constant only.
- **Coppersmith's factorization factory / batch NFS** (Bernstein–Lange): amortizes
  precomputation across *many* $N$ to $L[1/3,(32/9)^{1/3}]$ per modulus — better
  constant, needs a population, useless for one RSA-280.
- **Lattice / Coppersmith root-finding**: factors $N$ given $\sim$half the bits of
  $p$; with no hint it is $\gtrsim N^{1/4}$ (exponential), not sub-$L[1/3]$. The
  2025–26 rank-3-lattice work (Gao–Feng–Hu–Pan) stays at the deterministic
  $N^{1/5}$. **Cautionary record:** Schnorr's 2021 "Fast Factoring by SVP"
  (eprint 2021/232) *claimed* to destroy RSA; the relation yield did not hold up
  under scrutiny and the claim was withdrawn in substance. The frontier is
  littered with such near-misses — a reason for discipline, not despair.

**The one structural escape.** Small-characteristic finite-field DLP — the same
$L[1/3]$ sieve world — was collapsed to **quasi-polynomial** (Barbulescu–Gaudry–
Joux–Thomé 2014; Granville–… ) because the **Frobenius** $x\mapsto x^{p}$ is a
cheap map producing a dense supply of *constant-degree* (hence tiny-norm)
multiplicative relations, enabling a recursive descent. The exponent fell not by
better sieving but by **extra structure outside the framework**. Integer $N=pq$
has no Frobenius: no cheap endomorphism generating low-size relations. **That
absence is the wall.** The sharp open question is therefore:

> **Conjecture / target (a "factoring Frobenius").** Does there exist a
> $\mathrm{poly}(\log N)$-time map $\Phi$ on residues/ideals/forms attached to $N$
> that produces $\Omega(\text{poly})$ multiplicative relations among elements of
> size $\exp\!\big(o((\ln N)^{2/3}(\ln\ln N)^{1/3})\big)$ — i.e. smaller than the
> GNFS product norm? Such a $\Phi$ would give sub-$L[1/3]$ factoring. None is known.

This is the same theme as the geometric lever (a vanishing-density $N$-only filter
on the half-sum): both are requests for **extra multiplicative structure in $N$
that is not there for free.**

## 4. Can any of OUR tools supply it? Honest no.

We tested the repository's arsenal against the requirement "produce sub-GNFS-norm
relations," and none qualifies — they are not even in the smoothness framework
where $L[1/3]$ lives:

- **Sawtooth / box / fast comparator / N-D box**: the geometric (collision) class,
  $\widetilde O(N^{1/4})$ — *exponential*. The weighted coordinate
  $F_{a,b}(x)=aN/x+bx$ and the frontier recurrence $x_-x_+=aN/b$ live on the
  factor interval, scale $\sim N^{1/2}$ (QS-class size, *above* the GNFS norm), and
  are comparators, not relation generators. They do not touch $L[1/3]$; for large
  $N$ they are far slower than GNFS.
- **Imaginary class group (Schnorr–Lenstra)**: genuinely sub-exponential, but
  $L[1/2]$ — already **beaten** by GNFS via smaller norms. No known class-group
  construction reaches $L[1/3]$ (that would itself be major).
- **Order-finding (Harvey $N^{1/5}$)**: deterministic, exponential, a global sweep —
  below the box, far above GNFS.

So our methods sit in the exponential ($N^{1/4}$, $N^{1/5}$) and $L[1/2]$ classes;
**none produces the sub-$L[1/3]$ norms the crack requires.**

## 5. Verdict (honest)

- The $1/3$ exponent is a **proven floor of the sieve framework** (§1, verified to
  the known constants with a unique degree-minimum). We re-derived it, we did not
  evade it.
- The exponent-lever is **norm size** alone (§2, measured). Degree optimization
  bottoms out at $1/3$; MNFS/Tower/Galois/batch move only the constant.
- Beating $1/3$ requires **structure outside the framework** — a factoring
  Frobenius / low-size relation generator (§3) — which is unknown for $\mathbb Z$
  and which **none of our tools provides** (§4).
- We did **not** beat GNFS. At $928$ bits it remains $\approx2^{83}$, the only
  feasible route; RSA-280 stands. The genuinely open, worth-chasing object is the
  §3 conjecture — the same "extra multiplicative structure" our own program keeps
  pointing at, still not found. That is the honest frontier, not a result.

### Sources
Buhler–Lenstra–Pomerance (GNFS, 1993); Coppersmith (factorization factory /
multiple NFS, 1993); Bernstein–Lange (batch NFS, eprint 2014/921);
Barbulescu–Pierrot (multiple NFS); Kim–Barbulescu (tower NFS, CRYPTO 2016);
Barbulescu–Gaudry–Joux–Thomé (quasi-poly small-char DLP, EUROCRYPT 2014);
Gao–Feng–Hu–Pan (rank-3 lattices, arXiv:2512.19076); Schnorr (eprint 2021/232,
claim not substantiated); Canfield–Erdős–Pomerance (Dickman $\rho$). Framework
optimum and norm measurements: `l13_barrier.py` (self-test `all_ok`).

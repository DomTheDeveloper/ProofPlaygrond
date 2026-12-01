# Below the N^{1/4} box: imaginary numbers, order finding, and the hilo wall

The sawtooth paper (`papers/sawtooth-spiral/`) proved the N-dimensional box tops
out at the **2-D optimum N^{1/4}** (Pollard-Strassen, realized in
`fast_comparator.py`): no spiral, rotation, or higher dimension beats it. The
user's next levers were **imaginary numbers**, **order finding**, and **better
hilo methods**. Here is what each buys, measured, with honest placement.

## The full exponent ladder (928-bit / RSA-280 scale, ln N ~ 643)

| method | cost | ~ops at 928 bit | kind | in repo |
| --- | --- | ---: | --- | --- |
| scalar sawtooth | N^{1/2} = L[1,1/2] | 2^464 | det., per-turn | `sawtooth_search.py` |
| **2-D box** (Pollard-Strassen) | **N^{1/4} = L[1,1/4]** | **2^232** | **det., a real hilo** | `fast_comparator.py` |
| Harvey order-finding | N^{1/5} = L[1,1/5] | 2^186 | det., **global sweep** | `order_finding_factor.py` |
| Schnorr-Lenstra (imag. class group) | L[1/2, 1] | 2^93 | randomized, **full factorizer** | `imaginary_class_group.py` |
| **GNFS** | **L[1/3, 1.923]** | **2^83** | the only feasible route | (CADO-NFS plan) |

L[a,c] = exp((c+o(1))(ln N)^a (ln ln N)^{1-a}); a bigger first exponent is
asymptotically slower. Two new rungs are now built and verified; both sit below
the box, and **neither is a faster hilo comparator, and neither cracks RSA-280.**

## 1. Imaginary numbers -> the class group -> L[1/2] (`imaginary_class_group.py`)

Work in the class group of positive-definite binary quadratic forms of **negative**
discriminant D = -4N -- the imaginary quadratic field Q(sqrt(-N)). That group is
finite of order h(D); by Gauss genus theory its **2-torsion is exactly the
ambiguous forms** (a,0,c)/(a,a,c)/(a,b,a), and a reduced ambiguous form of
discriminant -4N reads off a splitting of N. Schnorr-Lenstra (Math. Comp. 43,
1984) finds one: raise a random form to a smooth exponent to land in the 2-Sylow,
then square down to an order-2 element. Heuristic time **L_N[1/2, 1]** --
sub-exponential, **below** the box, **above** GNFS.

Built here with exact integer form arithmetic (composition via the ideal norm
form; reduction per Cohen 5.4.2). **Verified**: 3000 reduction checks; class
numbers h(D) match for 11 discriminants incl. the non-cyclic h(-479)=25; the
group axioms (identity, inverse, closure, associativity) hold on groups to h=10;
and Schnorr-Lenstra factored **20/20** semiprimes to ~40 bits (with B-escalation
when h(-4N) is not yet smooth).

- The real-quadratic (positive-discriminant) analogue, SQUFOF, was already in the
  repo (`squfof.py`): same ambiguous/square-form idea, but **O(N^{1/4})** -- it
  only *ties* the box. The *imaginary* side is the one that beats it.
- **Gaussian/Eisenstein integers buy nothing** for a general N: writing N=a^2+b^2
  (Z[i]) or a^2+ab+b^2 (Z[omega]) needs a square root of -1 (resp. -3) mod N
  (Cornacchia), which itself requires the factorization. Factoring-hard.

## 2. Order finding -> Harvey's N^{1/5} (`order_finding_factor.py`)

The deterministic record. Hittmeir's lemma: given N and D, return an element of
multiplicative order > D, or a factor, in O(sqrt D) via the **gcd(alpha^k -
alpha^j, N) collision** (a match holding only mod p gives gcd = p). Harvey's
assembly couples it to Lehman via the identity
`alpha^{aq+bp} == alpha^{aN+b} (mod p)` (because p-1 | aN+b-(aq+bp)), whose right
side is computable from N alone. A baby/giant split of Lehman's interval -- in the
exponent -- becomes **one** product tree f(x)=prod(x-v_h) evaluated at the m
points alpha^i, with gcd(f(alpha^i), N) = p at the genuine collision.

**Verified**: 40/40 balanced semiprimes factored. The candidate work s+m (the
quantity a fast product tree turns into time) measured **exponent 0.255** over
2^16..2^40 -- approaching the theoretical 0.2 and far below the brute-Lehman
**0.4** candidate count. The toy uses naive O(n^2) poly multiply and O(nm) Horner
evaluation, so its *wall-clock* is ~N^{2/5}, **not** N^{1/5}; realizing N^{1/5}
time needs an **FFT product tree + Bluestein multipoint evaluation over Z/NZ** --
the one genuinely hard piece. The number theory, Lehman enumeration, and
order-finder are all easy and all correct here.

## 3. "Better hilo methods"? Not below N^{1/4}.

The decisive point for the sawtooth program: **neither sub-box method is a
localizable hilo comparator.** An exact "is p > R?" turn costing C yields
deterministic factoring in Õ(C) (run the O(log N) search), so any per-turn
comparator is pinned to the deterministic record from both sides -- and below
N^{1/4} per turn would itself be a world-record breakthrough.

- Harvey's N^{1/5} is **one global sweep** over the entire N^{2/5} candidate set
  (a square-root speedup across the whole space at once); it is not a width-`w`
  interval query, which stays Õ(sqrt w). It gives no faster single turn.
- Schnorr-Lenstra and the class-group methods are **one-shot full factorizers** --
  run once, out pops a factor via an ambiguous form. None answers a one-bit
  threshold query for less than a full run.

So the best **exact hilo** remains the N^{1/4} box we already built
(`fast_comparator.py`). The genuinely open, theorem-shaped lever is still the one
our own program named (`CANDIDATE-LOCATION.md` Section 4): a cheap N-only
estimator of the gap |p-q| / sum s whose filter density *vanishes* with N. None is
known; one would be the breakthrough.

## Bottom line

Two real rungs below the box are now in the repo and verified -- the imaginary
class group (L[1/2]) and order-finding (N^{1/5}). Both are asymptotically faster
than the N^{1/4} sawtooth box; **both are still exponential** (2^93 and 2^186 at
928 bits), both lose to GNFS (2^83), **neither is a faster hilo comparator**, and
**none factors RSA-280.** The honest ranking is unchanged: GNFS remains the only
feasible route to p.

### Sources
Schnorr-Lenstra, *Math. Comp.* 43 (1984) 289-311; Lenstra-Pomerance, *J. Amer.
Math. Soc.* 5 (1992) 483-516; Gower-Wagstaff, *Math. Comp.* 77 (2008) 551-588
(SQUFOF); Hittmeir arXiv:1608.08766, arXiv:2006.16729; Harvey arXiv:2010.05450
(*Math. Comp.* 90, 2021); Gao-Feng-Hu-Pan arXiv:2512.19076; Oznovich-Volk
arXiv:2506.07668; Harvey-Hittmeir arXiv:2601.11131; H. Cohen, *A Course in
Computational Algebraic Number Theory* (GTM 138), Sections 5.4, 8.6-8.7. Form
composition cross-checked against the Apache-2.0 `getamis/alice` NUCOMP
implementation. (2025-2026 preprints are recent and not independently verified
here; the core results are standard.)

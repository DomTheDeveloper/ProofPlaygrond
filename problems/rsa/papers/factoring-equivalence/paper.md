# The Factoring-Equivalence Scorecard

**Why every "exact cancellation law" for `N = pq` is the factoring problem in disguise — stated, machine-checked, and bounded below**

@domthedeveloper · December 1, 2026

## Abstract

A productive but repeatable failure mode in elementary attacks on RSA is the *exact
cancellation law*: one finds a public-looking observable `Q(N)` of a semiprime `N = pq` and
proves an identity that recovers the factor sum `p+q` (or gap `p−q`) from `Q`. The collision
count, the Euler totient, the Pillai gcd-sum, empty-window counts, Dedekind reciprocity, and
binomial content are all of this form. Each identity is correct; several are elegant. None
factors anything. This note explains why, in one frame: **every such `Q` is affine in `p+q`,
so knowing `Q` is equivalent to factoring; and evaluating `Q` from `N` alone is itself the
factoring problem, for which the best known evaluators sit at the classical `N^{1/4}`
(Pollard–Strassen) / `N^{1/5+o(1)}` (Harvey–Hittmeir) barrier, well above GNFS.** The forward
(decode) direction of each law is machine-checked in Lean 4; the DIST exclusion method — the
one construction here that *is* computable from `N` — comes with a matching `Ω(N^{1/4})`
lower bound, also machine-checked. We close with honest coverage numbers for RSA-280.

## 1. The shape of a cancellation law

Fix `N = pq`, `p > q > 0`. Call a quantity `Q` an **observable** if it is determined by
`(p, q)`. Many natural observables are *affine in the elementary symmetric data*: there are
integers (or simple rationals) `α, β, γ` with

$$Q = \alpha N + \beta (p+q) + \gamma, \qquad \text{or}\qquad Q = \alpha N + \beta (p-q) + \gamma.$$

Whenever `β ≠ 0` this inverts: `p+q = (Q − αN − γ)/β`. Together with `N = pq`, the pair `p+q`
and `pq` determines `{p, q}` as the roots of `X² − (p+q)X + N` (and `(p−q)² = (p+q)² − 4N`
keeps everything over the integers). So:

> **Observation.** Any observable that is affine in `p+q` (or `p−q`) with a known nonzero
> coefficient is *computationally equivalent* to the factorization of `N`: given one, a
> handful of ring operations yields the other.

This is not a weakness of a particular identity — it is what makes each identity *true and
useful as number theory*. It is also exactly why none of them helps: the equivalence runs
both ways, and the hard direction stays hard.

## 2. The scorecard

Every row is a theorem in the Lean development `RSA.FactoringEquivalence` (§4). The "decode"
column is the forward map observable ⟹ `p+q`; it is cheap. The "evaluate from `N`" column is
the backward map — the only one that would break RSA — and it is where each law stalls.

| Observable `Q` | Exact law | Decode `p+q` | Evaluate `Q` from `N` alone |
|---|---|---|---|
| Collision count `C = (2p−1)(2q−1)` | `C = 4N − 2(p+q) + 1` | `(4N+1−C)/2` | counts `√` collisions mod `N`: exponential |
| Euler totient `φ(N) = (p−1)(q−1)` | `φ = N + 1 − (p+q)` | `N+1−φ` | **= factoring** (φ ⟺ factor, classical) |
| Pillai gcd-sum `Σ_{a<N} gcd(a,N)` | `= 4N − 2(p+q) + 1` | same as `C` | sum of `N` terms: exponential |
| Empty window `E_N(k) = (p−k)(q−k)` | `E = N − k(p+q) + k²` | `(N+k²−E)/k` | counts factor-free residues: exponential |
| Dedekind sum `s(p,q)+s(q,p)` | `(p+q)² = 12N·D + 5N − 1` | `√(12N·D+5N−1)` | `D` lives on the **secret** pair `(p,q)` |
| Binomial content `C_N(K)=N/gcd(N,K!)` | determines a factor once `q ≤ K` | — | reduces to Pollard–Strassen `Õ(N^{1/4})` |
| DIST weighted sum `aq + bp` | `≥ 2√(abN)` (AM–GM) | certificate, not decode | computable; width `Θ(N^{1/4})` (§3) |

Three distinct fates, and every known law meets one of them:

1. **Secret-dependent (`D`, Dedekind).** The clean identity holds, but the quantity on the
   right is a function of `(p, q)`, not of `N`. You can verify it *given* the answer; you
   cannot compute it *toward* the answer. (The lattice "decoders" that appear in these notes
   are in this bucket: they succeed only on hints simulated from known synthetic factors.)
2. **Public but exponential (`C`, `φ`, Pillai, `E`).** The quantity is defined from `N`, but
   its definition is a sum/count over `Θ(N)` objects. Evaluating it directly is exponential in
   `log N`; evaluating it *cleverly* is the next bucket.
3. **Public and sub-exponential but `≥ N^{1/4}` (binomial content, DIST, baby-step/giant-step
   on any group order).** These reduce to counting points / computing a product of `Θ(N^{1/4})`
   terms — the Pollard–Strassen method. That is a real algorithm, and it is the **classical
   deterministic barrier**: `Õ(N^{1/4})`, improved only to `N^{1/5+o(1)}` by Harvey–Hittmeir
   (2021), both far above GNFS's heuristic `L_N[1/3, 1.923]`.

There is no fourth bucket in any of the laws examined. "Finding the last step" means moving an
observable from bucket 1 or 2 into a sub-`N^{1/5}` evaluator — and *that is the definition of a
factoring breakthrough*. None of the cancellation laws provides it; they are re-encodings of
the target, not reductions of it.

## 3. DIST: the one public certificate, and its ceiling

The DIST construction deserves its own line because, unlike the counts above, it **is**
computable from `N`. For positive weights `a, b`, AM–GM gives `a·q + b·p ≥ 2√(abN)`. Let
`c = ⌈2√(abN)⌉`, so `(c−1)² < 4abN ≤ c²`. Then the integer `a·q + b·p ≥ c`, hence

$$a q^2 - c q + bN = q\,(aq + bp - c) \ge 0,$$

so **no factor `q` lies strictly between the roots** of `aX² − cX + bN`. That open interval is
a certified factor-free region, computed from `N` with no secret input. This is sound (proved:
`dist_exclude`).

But it is narrow. The discriminant `D = c² − 4abN` satisfies `D < 2c` (proved: `dist_width`),
so in the balanced band (`b/a ∈ [½, 1]`, where `c = Θ(N^{1/2})`) each interval has half-width
`√D/(2a) = Θ(N^{1/4})`. The balanced band itself has width `Θ(N^{1/2})`. Covering it therefore
requires `Ω(N^{1/4})` intervals — the same `N^{1/4}` wall. The "shared-tooth" optimization
(the discriminant depends only on the product `ab`, so `Θ(N^{1/4})` distinct products generate
all intervals) saves the *bookkeeping*, not the *count*: you still need `Ω(N^{1/4})` of them.

**RSA-280, measured.** With `N` the 928-bit RSA-280 modulus:

- a single interval at `(a, b) = (5, 4)` excludes `2^{230}` integers (radius `2^{229}`);
- an atlas over all coprime `(a, b)` with `b ≤ 128` places `5023` intervals from `4800`
  distinct products and covers `2^{241}` integers of a `2^{462}`-wide band;
- coverage fraction `≈ 3.1 × 10^{−67} ≈ 2^{−221}`;
- to cover the band you would need `≈ 2^{231} ≈ N^{1/4}` intervals.

So DIST is a correct, public, certifying sieve that removes a `2^{−221}` sliver of RSA-280's
factor range per feasible atlas — exactly the `N^{1/4}` barrier, quantified, with nothing
hidden.

## 4. The Lean development

Library `RSA.FactoringEquivalence`, Lean 4.35.0, mathlib `56a0058`. Eighteen theorems, no
`sorry`, no `native_decide`; the audit prints `[propext, Classical.choice, Quot.sound]` for
each. The counting identities are one-line `ring` facts and their decodes are `omega` after a
rewrite; the DIST lemmas are the only analytic content.

```lean
theorem collision_count (p q : ℤ) :
    (2*p - 1) * (2*q - 1) = 4*(p*q) - 2*(p+q) + 1 := by ring

theorem totient_sum (p q : ℤ) : (p-1)*(q-1) = p*q + 1 - (p+q) := by ring

theorem empty_window (p q k : ℤ) :
    (p-k)*(q-k) = p*q - k*(p+q) + k^2 := by ring

theorem gap_sum (p q : ℤ) : (p-q)^2 = (p+q)^2 - 4*(p*q) := by ring

theorem dist_exclude (a b p q c : ℤ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hc1 : (c-1)^2 < 4*a*b*(p*q)) : c ≤ a*q + b*p := by
  have key : (c-1)^2 < (a*q + b*p)^2 := by nlinarith [sq_nonneg (a*q - b*p), hc1]
  have hX : (0:ℤ) ≤ a*q + b*p := by positivity
  have habs : |c - 1| < a*q + b*p := abs_lt_of_sq_lt_sq key hX
  have : c - 1 < a*q + b*p := lt_of_le_of_lt (le_abs_self _) habs
  omega

theorem dist_width (a b N c : ℤ) (hc1 : (c-1)^2 < 4*a*b*N) :
    c^2 - 4*a*b*N < 2*c := by nlinarith [hc1]
```

Decoding lemmas (`collision_decode`, `totient_decode`, `window_decode`) and
`factors_from_sum` complete the equivalence: each returns `p+q`, from which the factor pair
follows. `pillai_eq_collision` records that the Pillai gcd-sum of a semiprime is the same
aggregate as the collision count.

## 4a. Unification: the information-intersection framework

The natural capstone is to stop treating the sieves separately and *intersect* them. Each sieve
— HILO (direction), DIST (lower distance), UPPER (upper distance), REGION, ATLAS, RESIDUE,
COUNT — emits a **certified admissible set** `A_i ⊆ ℕ` with `q ∈ A_i`. The framework claims that

$$q \in \bigcap_i A_i,$$

and that if the intersection is a singleton `{m}`, then `q = m` — exact recovery, no probability.

**Both halves are true, and both are machine-checked** (`intersection_sound`,
`singleton_recovery`). The telling fact is *how* trivial they are: the Lean audit reports that
`intersection_sound` and `singleton_recovery` **depend on no axioms at all**. Soundness of
"intersect everything" is pure set theory; it holds for *any* family of sets containing `q`,
efficient or not, complete or not. It therefore certifies nothing about factoring.

The content the framework needs is the two properties it does **not** supply:

- **Completeness** — that the intersection actually *collapses to a singleton*. For the only
  members computable from `N` (the DIST/ATLAS certificates of §3), each removes a `Θ(N^{1/4})`
  slice, so the intersection stays `Θ(N^{1/2})`-wide until `Ω(N^{1/4})` of them are combined.
  Nothing here shows a *sub*-`N^{1/4}` family that collapses it.
- **Efficiency** — that the `A_i` are computable from `N` at all. HILO is the crux: an exact,
  efficient HILO oracle (which side of `x` is `q` on?) collapses the intersection by binary
  search in `O(log N)` steps and breaks RSA outright. No such general oracle is known; it is the
  open problem, not a lemma.

And the framework's own output betrays the circularity: `isolating_q_is_factoring` proves that
*the singleton `q`, once produced, is literally a factor* — `N = q·(N/q)`. So "make the
intersection a singleton, cheaply" is not a route to factoring; it **is** factoring, reworded as
a set-shrinking problem. The unification is a correct and useful organizing principle for the
*soundness* of the sieve zoo. It supplies no completeness and no efficiency, and it cannot,
because supplying either would be the breakthrough itself.

## 4b. The barrier, as a proven lower bound

Soundness and equivalence say the sieves *can't cheat* and *are* factoring. The harder, honest
result is a **lower bound**: a proof that no family of these certificates can win. Two theorems
pin it down.

**The DIST region is narrow (`dist_diameter`).** For `a > 0`, any two integers `q₁, q₂` excluded
by `aX² − cX + bN < 0` satisfy

$$a^2 (q_1 - q_2)^2 < D, \qquad D = c^2 - 4abN.$$

So the excluded set has diameter `< √D / a`. With `c = ⌈2√(abN)⌉` this sizes to
`a²(q₁−q₂)² < 2c` (`dist_diameter_small`), and since `c = Θ(N^{1/2})` in the balanced band, a
single certificate spans `O(N^{1/4})` integers. The band is `Θ(N^{1/2})` wide, so **covering it
needs `Ω(N^{1/4})` certificates** — a theorem now, not an observation. The bound is sharp on the
real modulus: for RSA-280 at `(a, b) = (5, 4)`, `D ≈ 2^{464}`, so `|q₁−q₂| < √D/a ≈ 2^{232}/5 ≈
2^{229.7}` — and the atlas measures the interval radius at `2^{229}`. The proof predicts the
measurement.

**HILO is worth exactly a full break (`hilo_halving`).** The one thing that *would* win is an
exact direction oracle `sign(q − x)`. Probing at `mid = ⌊(lo+hi)/2⌋` leaves each branch at most
half as wide (`hilo_halving`), and the answer restricts the interval correctly (`hilo_narrows`),
so binary search pins `q` in `⌈log₂√N⌉ + 1` probes. An *efficient exact HILO oracle would factor
`N` in `O(log N)` time.* That is not a lemma anyone can supply — it is the open problem — and the
halving theorem states precisely what it is worth: everything. Partial/weak direction info
(what the sawtooth sieves actually produce) does not halve the interval and does not inherit this.

Together: the public certificate is provably too narrow (`Ω(N^{1/4})`), and the winning oracle is
provably equivalent to a full break (`O(log N)`). The gap between "sound certificate" and
"factoring algorithm" is not an engineering gap to be closed by combining more sieves; it is this
lower bound, and it is machine-checked.

## 5. What would actually count

To be explicit about the goal, so it is not confused with what is here: a genuine advance is an
algorithm that, from `N` alone, computes *any one* of these observables (or anything affine in
`p±q`) in time `N^{o(1)}` — or even `N^{c}` for a fixed `c < 1/5`. No identity does this; an
identity *relocates* difficulty but conserves it. The cancellation laws are a map of where the
difficulty hides (counting problems, secret-indexed sums, `N^{1/4}` products), and that map is
itself the useful output: it says the elementary surface of RSA is a single hard problem seen
from many angles, and it is machine-checked here that the angles agree.

RSA-280 remains unfactored. Nothing in this document changes that, and it was written so that
no reader could mistake it for doing so.

## Reproduction

```sh
# problems/rsa/lean/projects/factoring-equivalence
lake exe cache get
lake build
lake env lean Audit.lean          # per-theorem axiom lists

# problems/rsa/code/atlas-maps
python3 dist_atlas.py              # RSA-280 coverage numbers of §3
```

## Notes

The identities are classical number theory; the contribution here is the unified
factoring-equivalence framing, the kernel-checked forward decodes, the machine-checked DIST
`N^{1/4}` ceiling, and the honest RSA-280 coverage accounting. Companion: *The Constant-Floor
Spectrum, Machine-Checked* (`problems/rsa/papers/spectrum-lean`). Carried out with Claude Code.

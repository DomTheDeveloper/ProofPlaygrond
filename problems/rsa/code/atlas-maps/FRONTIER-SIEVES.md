# Frontier sieves: the budget-window recurrence and three decisive-cut primitives

A working analysis, in the spirit of
[`ROUTE-PAST-ONE-FIFTH.md`](../../papers/sieve-barriers/ROUTE-PAST-ONE-FIFTH.md):
commentary and new primitives built on existing theorems, **not** a new factoring
exponent. Everything here is exact and verified (`check_frontier_sieve.py`), and
everything here is still exponential in `log N` for a balanced modulus — the proven
`N^{1/5}` actual-row barrier and the candidate-location "wall" both stand. The
contribution is sharper *planning*: knowing the exact cost of settling one sawtooth
cut, and spending it only where a cut is cheap.

Grounded in [`candidate-location/paper.tex`](../../papers/candidate-location/paper.tex)
(the weighted coordinate `F_{a,b}(x)=aN/x+bx`, the lift `D=m·gcd(br²−aN,m)`, the
inverse-budget window) and [`sawtooth-search/FORMULAS.md`](../../sawtooth-search/FORMULAS.md)
§7 (`R·S−(R²+N)=(p−R)(R−q)`). Code: [`frontier_sieve.py`](frontier_sieve.py) on top
of [`sawtooth_locator.py`](sawtooth_locator.py).

---

## 0. The recurrence (this is the new structural fact)

The candidate-location paper gives, for a public row `(a,b,m,r)` and budget `K`, a
certified window: the strict integer interval where `b x² − T_K x + aN < 0`, with
`T_K = u₀ + K·D`. It treats each `K` **statically**. The missing observation is how
the window **moves** with `K`. Its two real endpoints are the roots of
`b x² − T_K x + aN`, so by Vieta:

> **Invariant.** `x₋(K) · x₊(K) = aN/b`, the same for every `K`.
> **Step.** `x₋(K) + x₊(K) = T_K/b`, increasing by exactly `D/b` per budget unit.

So every budget window of a row is a chord of the **one fixed hyperbola**
`x₋·x₊ = aN/b`; raising the budget slides both endpoints along it, `x₊` outward and
`x₋ = aN/(b·x₊)` inward. Differentiating gives the **frontier-advance law**

```
    d x₊ / dK = (D/b) · x₊ / (x₊ − x₋),
```

large near balance (`x₊≈x₋`, the window opens fast) and falling to `D/b` once
unbalanced. Pushing the outer frontier from balance `√(aN/b)` out to an endpoint `f`
costs, in closed form,

```
    K(f) = ( b·f + aN/f − u₀ ) / D        targets on this branch.
```

All four statements are checked exactly against the paper's own `N=77` and `N=143`
windows, the invariant over random rows, and the advance law against a second-order
central difference (`check_frontier_sieve.py::check_recurrence`).

**Why it matters and its honest limit.** `K(f)` is the *exact* price of a cut. For a
thin cut just past `√N` it is ~0 (the `K=0` window already reaches it — measured
`thin=0` targets). For a full side `f=N/3` it is `Θ((N/3)/D)` per branch, and with
`D ≤ m²` and `≈φ(m)` unit branches the side costs `Θ(N/g)` — **exponential**
(measured `≈7.8·10¹¹` targets at a 44-bit `N`). Maximising `D` (full stationarity,
`g=m`, `D=m²`) is the *only* lever and only moves the constant/exponent. This is the
same floor the barrier paper proves from the representation side; the recurrence
re-derives it from the budget side and makes it a usable cost model.

---

## A. Choose windows by how far they advance a decisive exclusion

**Primitive:** `cover_cost(N,a,b,m,r,frontier)` and `side_cover_cost(N,lo,hi,m)`.

The recurrence turns "pick a good window" into an interval-covering problem with an
exact price per piece. A window is *useful for a cut* only insofar as its outer
endpoint advances the exclusion frontier of the side that decides the cut; a wide
empty cell floating mid-side buys nothing until the frontier reaches it. The
decisive quantity is therefore **advance per unit (setup+decode) cost**, which the
frontier-advance law supplies in closed form.

*Mathematical target, met:* a bound on the work to settle a cut `R` whose decisive
side is `[lo,hi]` is `side_cover_cost = Σ_{unit r mod m} K(hi)`, exact and returned by
the primitive. *Consequence:* schedule the **cheapest decisive cut first** — a cut
whose settling side is a thin band near `√N` is nearly free, so the sawtooth search
should prefer cuts that need only a short frontier advance, not the geometric
midpoint. *Honest limit:* settling a cut whose decisive side is a constant fraction
of `[√N, N/3]` is exponential; no schedule removes that. A `K=0` window is still a
genuine zero-decode exclusion certificate, and `gcd(N,m)>1` is surfaced as a direct
factor.

---

## B. Use geometric weight selection to reduce planning itself

**Primitive:** `stationarity_slope(N,a,m,r,A,Z)`.

The planner's setup cost is `O((V+H)·A(B))` with `H ≤ φ(m)·W²` weight pairs tried
per branch. The endpoint-balanced-weight theorem says the geometric width `ρ(b)` on a
source progression `[A,Z]` is **unimodal** with minimum at `b* = aN/(AZ)`
(`sawtooth_locator.minimax_weight`). So the width-minimiser over *any* admissible
slope set is one of the two members bracketing `b*` — no `W²` scan.

The selection rule with a guarantee the user asked for: restrict to the
**full-stationarity class** `b ≡ aN·r⁻² (mod m)` (which forces `g=m`, `D=m²`, the
best frontier advance) and take the member nearest `b*`. By unimodality this is the
width-minimiser *within that class*, found in `O(1)` candidates per `(a,m,r)` instead
of `φ(m)·W²`. Verified: the chosen slope is fully stationary (`g=m, D=m²`) and
minimises width within its class (`check_frontier_sieve.py::check_selection`).

*Honest gap (stated, not hidden):* width-minimisation (`b*`) and target-count
minimisation (`K`, paper §8) are **different** objectives, because `b` also moves the
alignment `τ` and step `D`. The rule gives a provably width-optimal, maximally-
stationary slope at `O(1)` planning cost; it does **not** prove that slope minimises
`K` over the whole box. It competes with the full family at far lower setup cost (the
first clause of the user's requirement), and the residual question — a restricted
family with a *provably sufficient cover* — remains the open §8/§9 obligation.

---

## C. Aim measurements at a decisive interval question

**Primitive:** `hilo_from_sum_bracket(N,R,s_lo,s_hi)` and the resolution law.

FORMULAS §7 gives the exact bridge `R·S − (R²+N) = (p−R)(R−q)` with `S=p+q`; for
`R>√N` the factor `R−q>0`, so **`sign(R·S−R²−N) = sign(p−R)`**. Hence a *bracket*
`S∈[s_lo,s_hi]` decides the cut as long as it does not straddle the pivot
`S₀ = R + N/R`. This is the precise sense in which a measurement is decisive: it must
answer "which side of `S₀` is `S`," not merely shrink the density of survivors.

*Cost + precision + consequence (the required accounting):*
- **Consequence of output.** A symmetric measurement of `S` to half-width `ε` resolves
  cut `R` **iff** `|R·S − R²−N| > R·ε`, i.e. `|(p−R)(R−q)| > R·ε` — verified exactly
  over 6000 cuts (`check_sum_bracket`). A straddling bracket returns `UNKNOWN`
  honestly; a deciding bracket is always correct.
- **Precision needed, by depth.** Early (coarse) sawtooth cuts are far from `p`, so
  the margin `|(p−R)(R−q)|` is large and a *loose* `S`-bracket resolves them for free;
  the margin shrinks toward the final cuts, where `|p−R|→1` forces `ε = O((R−q)/R)`,
  i.e. `S` essentially exactly — as hard as factoring. So a cheap `S`-bracket is a
  **coarse-cut accelerator**: it prunes the top of the binary search and reduces the
  number of expensive comparator calls, never their per-call cost.
- **Cost from `N`.** This is the unbuilt half, honestly: the only exact `S` readings
  (`σ(N)`, `φ`, `J₂`; FORMULAS §16, `exact_sum.py`) cost `O(√N)`, and no cheap tight
  bracket on `S` is known. The primitive consumes whatever bracket a measurement
  supplies and states exactly which cuts that precision buys.

---

## Two new combination sieves (design; same honest ceiling)

These compose the atlas objects above with other exact machinery in the tree. Both
are exact-certificate sieves; neither escapes the exponential wall, and each is worth
building only as a **structured-key catcher**.

1. **2-adic × hyperbolic-band sieve.** Intersect a budget window (a balance band,
   `x₋x₊=aN/b`) with the 2-adic square-root-midpoint classes of
   [`dyadic_midpoint.py`](dyadic_midpoint.py) (`a≡√N mod 2^{2t}`; Lean
   `factor-midpoint-search`, theorem `factorForExponent_succeeds`). A band of width
   `w` crossed with a class of modulus `2^{2t} ≳ w` leaves collinear candidates →
   one quadratic (the "thin rectangle" of FORMULAS §14). Catches keys that are *both*
   near-balanced *and* have a small odd part in `p±q`. Cost honest: needs
   `2t ≳ ½log₂ w`, still exponential for a generic gap.

2. **Partial-lift CRT value sieve.** Sieve the **scalar** `u=F(x)` (not the source
   `x`) by its forced residues `u≡τ_i (mod D_i)` across a CRT family of small moduli
   `m_i`, using *intermediate* lifts (`1<g_i<m_i`) to trade modulus size against
   coefficient size per the paper's §3 interpolation. Choosing `(a,b,g_i)` to maximise
   `∏D_i` against the value range drives the target count `K→0` with smaller
   coefficients than full stationarity on a single modulus. This is the multi-modulus
   generalisation of the single-row budget window; its coverage obligation across a
   global cover is exactly the open candidate-location problem.

---

## Status

Exact local certificates and an exact cost model for one sawtooth cut; a verified
`O(1)`-per-row weight selector; a verified sum-bracket comparator with its precision
law. Prototype [`frontier_sieve.py`](frontier_sieve.py), checks
[`check_frontier_sieve.py`](check_frontier_sieve.py) (16 exact assertions, all pass).
This work also corrected an off-by-one in `sawtooth_locator.budget_window`'s strict
upper endpoint (now the paper's proven `(10.1)` form; brute-force matched on 11,538
cases). No new global factoring exponent, and no balanced-RSA factorization, is
claimed or implied.

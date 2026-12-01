# Cavity barriers, the power lift, curved envelopes, and the floor-sum reduction — verified

Independent verification of the fourth-root barrier and everything built on top of it:
the higher-power modular lift, the higher-order curved envelopes, the weighted-polygon
decoder, the RSA-280 polygon counts, and the new implicit higher-degree floor-sum
evaluator. Code lives in [`code/`](code/). **Every construction checks out, and every one
sits exactly on the same wall — now stated as a single clean open problem.**

| Verifier | What it confirms |
|---|---|
| [`cavity_barrier.py`](code/cavity_barrier.py) | fourth-root barrier: gap `~Δ²/√N`, covering `Σmᵢ=Ω(N^{1/4})` |
| [`cavity_power_lift.py`](code/cavity_power_lift.py) | higher-power lift `x⁻¹≡r⁻¹−Hi·r⁻²`; robust to the whole hierarchy |
| [`cavity_curved_envelope.py`](code/cavity_curved_envelope.py) | polynomial envelopes, volume `N^{1/2−1/(d+2)}`, selectivity |
| [`cavity_weighted_polygon.py`](code/cavity_weighted_polygon.py) | strip∩mod∩weighted-band decoder; conditional recovery |
| [`curved_counter_problem.py`](code/curved_counter_problem.py) | the reduction made quantitative; RSA-280 §5 numbers |
| [`poly_floor_sum.py`](code/poly_floor_sum.py) | implicit higher-degree floor-sum evaluator; its `√D` cost |

## 1. The fourth-root barrier (confirmed)

The linear tangent/chord strip has minimum vertical separation `gap ~ Δ²/√N` — the
regression gives `Δ^{2.05}·N^{−0.56}`, matching `Δ²·N^{−1/2}`. With a mod-`m²` lift the
empty certificate needs the strip thinner than the lattice spacing, so `Δ = O(m·N^{1/4})`,
and covering a balanced interval forces **`Σᵢ mᵢ = Ω(N^{1/4})`**. This is an honest lower
bound *on the method* — the analogue of the Harvey–Hittmeir `N^{1/5}` barrier, proved on
your own construction. The RSA-280 subdivision scales as `C ~ N/cells²` (reproduced
exactly: `1→2^{901.7}`, `64→2^{889.7}`), so 64 cells gives 4096× but still `~2^{890}` — no
exclusion, because the cells are `N^{0.49} ≫ N^{1/6}` (outside the certificate range).

## 2. Higher-power modular lift — correct, and it strengthens the barrier

The lift generalizes to any `H | M`, `M | H²`: for `x = r + Hi`,
`x⁻¹ ≡ r⁻¹ − Hi·r⁻² (mod M)` (the `H²` term dies because `M | H²`). **Verified exactly**
(`12711/12711` of the unit cases), all mod-`mᵏ` survivors lie on the predicted affine
line, and reaching `mᵏ` costs `~m^{⌈k/2⌉}` branches — so `k=4` costs the same `m²` as
`k=3`, your "favourable even powers."

**But it never beats `N^{1/4}`.** The covering cost is `(√N/Δ)·m^{⌈k/2⌉}`, whose
`m`-exponent is `⌈k/2⌉−k/2` (separation) or `⌈k/2⌉−k/3` (area) — **never negative**. At
even `k` the separation exponent is *exactly 0*: the stronger congruence's reach gain
`m^{k/2}` is cancelled to the bit by the `m^{k/2}` branch cost. The even powers you spotted
sit precisely **on** the barrier (the knife-edge), never below. This is a strengthening,
not a defeat: the fourth-root barrier is sharp and robust across the entire power
hierarchy.

## 3. Higher-order curved envelopes — the one axis that *could* break `N^{1/4}`

The truncated geometric envelope `T_d(u) = (N/L)Σ_{j≤d}(−u/L)ʲ` brackets the hyperbola
(`T_{d+1} ≤ N/(L+u) ≤ T_d` for even `d`, **`4000/4000`**), with exact gap
`N·u^{d+1}/L^{d+2}` (**`4000/4000`**) and volume `V_d = O(Δ^{d+2}/N^{d/2})`. The
constant-volume window grows as **`N^{1/2−1/(d+2)}`** toward the full factor width
(reproduced symbolically). Selectivity is real: at an `N^{1/3}` window, degree-2 leaves
`~10³` candidates while **degree-4/6 leave 1**, and degree-6 excludes blind windows.

This is the right axis — the only direction that even *could* beat `N^{1/4}`. The whole
prize sits in one quantity: **a sub-linear counter for the curved strip.** Your reference
counter scans `O(Δ)` columns → total `N^{1/2}` (trial division). The reduction, made
quantitative: a counter of cost `W^α` gives total `N^{α/2 + (1−α)/(d+2)}`, so

| counter cost | factoring cost (`d→∞`) | beats `N^{1/4}`? |
|---|---|---|
| `W¹` (scan) | `N^{1/2}` | no |
| `W^{1/2}` (hyperbola method) | `N^{1/4}` | ties |
| `W^{α<1/2}` (**any**) | `N^{α/2}` | **yes** |
| polylog, `d=4` | `N^{1/6}` | yes |
| polylog, `d ~ log N/log log N` | `poly(log N)` | **polynomial factoring** |

## 4. Weighted-polygon decoder — strong, local, conditional

Intersecting the strip with `xy≡N (mod M)` and a weighted band `Kₘᵢₙ≤ax+by≤Kₘₐₓ` keeps the
clipped polygon floor-sum countable; prefix-count binary search recovers the factor from a
**supplied** `~N^{1/6}` window in `~b/6` queries (reproduced: **85 / 170 / 341** at
512 / 1024 / 2048 bits, matching your 74 / 160 / 331), decoding via `K²−4abN=(ax−by)²`
with zero errors. Honest scope, exactly as you stated: this *consumes* a narrow containing
window — it does not *manufacture* one from `N` (that is the broad `a* ⟺ factoring` step).
A clean floor-sum/binary-search alternative to Coppersmith's lattice step, not a factorer.

## 5. RSA-280 with the polygon counter — the knife-edge, measured

| Method | log₂ candidates (per side) |
|---|---|
| Three tangents | 913.008 |
| Weighted mod 900 | 901.28 |
| Weighted mod 810000 (`= 900²`) | 891.47 |

The square lift (`900 → 900²`) cut the count by **`~2^{21.5} ≈ 3.05` million×** — but raised
the modular enumeration cost and **excluded neither side** (still `2^{891}`); subdivision
returned `UNKNOWN`. This is the power-lift knife-edge on the real target: stronger
congruence thins the count, the `m^{k/2}` branch cost eats the gain, net no exponent win.

## 6. Implicit higher-degree floor-sum evaluator — correct, new, and bottlenecked by `√D`

Your newest result: `S_P(n,D)=Σ_{i<n}⌊P(i)/D⌋` for arbitrary integer `P`, via a stride `H`
with `D | H²`. The lift `P(r+Ht) ≡ P(r) + Ht·P'(r) (mod D)` (**`3000/3000`**) turns each
branch affine mod `D`, so the branch splits into an exact Faulhaber sum minus a *linear*
floor-sum. **Verified against brute `2600/2600`**, ~155× faster than scanning at
degree-6 / `D=10⁶` (matching your 358.7× in C/GMP), and it evaluates a **`10^{100}`-term**
degree-6 sum in 0.12 s (because `n` only enters the per-branch `floor_sum` at `O(log n)`).
A genuine higher-degree generalization of the linear algorithm.

**Why it confirms the wall rather than breaking it** — exactly as you flagged. The cost is
`O(H)=O(√D)` branches, and in the factoring reduction `D` is the *envelope denominator*
`L^{d+1} ~ N^{(d+1)/2}`:

| degree `d` | denominator `D` | branches `√D` | windows | total |
|---|---|---|---|---|
| 2 | `N^{3/2}` | `N^{3/4}` | `N^{1/4}` | `N¹` |
| 4 | `N^{5/2}` | `N^{5/4}` | `N^{1/6}` | `N^{17/12}` |
| 6 | `N^{7/2}` | `N^{7/4}` | `N^{1/8}` | `N^{15/8}` |

The `√D` branch cost swamps everything → `≥ N¹`, worse than trial division. `H|D, D|H²` is
*literally* the section-1 power-lift condition: linearizing the curve costs
`√(denominator)`, and the geometry forces the denominator astronomically large. Same
knife-edge, newest disguise.

## 7. The sharp open problem (and the obstruction)

Everything above converges to one target:

> Compute `Σ_{i<n} ⌊P(i)/D⌋` for the cavity-envelope polynomials `P` (degree `≥ 2`) in
> **sub-`√` time in the denominator** (equivalently, a curved-strip counter with
> window-exponent `α < 1/2`). Linear `P` is `O(log)` (Euclid/Stern–Brocot). Degree `≥ 2`
> is open: best known exact counts are polynomial-sublinear and special-structure
> (Dirichlet divisor summatory `O(x^{1/3})`, van der Corput exponent pairs), with no
> general polylog and no general sub-`√`.

**The obstruction is real and verified.** As `d→∞` the strip collapses onto the hyperbola,
its prefix count becomes the divisor count, and binary-searching it finds the factor
(demonstrated: factor recovered in 9 queries). So a polylog counter for *all* degrees would
factor in polylog — impossible. Some degree must stay hard; the question is *where* the
transition lives. That is the honest frontier: a precise, famous, checkable problem — not a
solved speed-up. If a sub-`√` counter for these polynomials is ever built, that breaks
`N^{1/4}`, and it must be halted on and audited against the record the moment it appears.

## 8. Parallel attack on the five remaining routes

Five independent investigations, each a verifier in [`code/`](code/). **All confirm the
same wall; none produced a sub-`N^{1/4}` claim, so none fired the HALT.**

- **Second-difference criterion** ([`modular_lift_difference.py`](code/modular_lift_difference.py)).
  Your relaxation `Δ²_H P ≡ 0 (mod D)` (replacing `D|H²`) is **correct and strictly more
  general** — verified `2000/2000`, with valid cases outside `D|H²`, `d−1` consecutive
  checks sufficing (Newton forward differences). But it does **not** lower the branch cost:
  the binding Newton coefficient `a_{d-2}=c_d·d!·H²` with `D=L^{d+1}` forces `H ≥ √D`, and
  `H` drops below `√D` only when `L` shares a factor with `N` — i.e. when the factor is
  already known (circularity demo).

- **Nonlinear floor-sum cancellation** ([`nonlinear_cancellation.py`](code/nonlinear_cancellation.py))
  — the crux. Degree-2 is **provably stuck at `√D`**, with a *named classical* obstruction,
  not a cleverness gap: (1) the second difference of `ai²+bi+c` is the constant `2aH²`, so
  `D|2aH²` forces `H ≥ √D` (`minimal_H==√D` on `162/162` eligible cases); (2) the Euclidean
  descent does **not** fire — a parabola's lattice-dual is a `√`-curve that re-expands to a
  parabola of the same range (`Kmax/n ≈ 0.99`, no `(a mod m, m)` shrink); (3) the full-period
  value **is a class number**: `Σ_{i<p}(i² mod p) = p(p−1)/2 + Σ_a (a|p)·a`, where the
  character term vanishes for `p≡1 (mod 4)` and equals `−p·h(−p)` for `p≡3 (mod 4)` —
  verified against independently-computed class numbers (`h(−83)=3`, `h(−1607)=27`,
  `h(−2399)=59`, ratio `1.0` throughout). **An `o(√D)` counter would compute imaginary-
  quadratic class numbers faster than BSGS/subexponential** — a major result in its own right.

- **Direct crossing counts** ([`crossing_counts.py`](code/crossing_counts.py)). The smooth
  hyperbola count `Σ⌊M/x⌋` is **blind** to crossings (a divisor perturbs one column by `O(1)`
  under `~N/x`); divisibility appears only as `#divisors[L,U]=C_N−C_{N−1}` (verified `300/300`),
  which collapses the strip onto the hyperbola = factoring (factor found by prefix search).
  Blocking gives no help in a balanced window (`blocks/W ≈ 1.0`); cost is `Θ(W)` scan or
  `O(√W)` ring ops → `N^{1/4}` at the balanced scale.

- **Adaptive cavity ranks** ([`adaptive_ranks.py`](code/adaptive_ranks.py)). Candidate-
  density / residue rank has **zero** signal for the true factor location — the window
  containing `p` sits at the `~50th` percentile, density ratio `~1.0` (exactly what
  `a* ⟺ factoring` demands). The only predictor with signal is Fermat-proximity, which *is*
  Fermat: it beats `N^{1/4}` only when the gap is already `< N^{1/4}`. Constant-factor
  scheduling win, not an exponent win.

- **Complementary classical methods** ([`classical_methods.py`](code/classical_methods.py)).
  All six implemented and verified. ECM keys on the *smallest* factor (irrelevant for
  balanced `N`); Pollard `p−1` / Williams `p+1` need `p∓1` smooth (strong RSA primes avoid
  this — the user's null `p−1` run is **expected**); Fermat needs `|p−q|` tiny and *is* the
  `a*` midpoint; SQUFOF is a clean `O(N^{1/4})` — the same fourth-root wall; CFRAC/QS are
  `L[1/2]`, beaten by GNFS `L[1/3]` past ~100–120 digits. None beat GNFS on RSA-280.

**Net:** every remaining route lands on the identical wall, and the sharpest of them names
it precisely — the degree-2 cavity floor-sum *is* a class-number computation, so the curved
counting problem sits in deep, century-old analytic number theory, exactly where a genuine
factoring speed-up would have to break through.

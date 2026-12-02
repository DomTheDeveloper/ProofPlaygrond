# The curved floor-sum reduction for integer factorization, and its class-number barrier

**Correction (December 1, 2026):** Read the [mathematical erratum](erratum.md) before interpreting the reduction or class-number claims. It proves an elementary complete-period symmetry and documents endpoint, denominator and complexity qualifications; those corrections take precedence over the original statements below.

**An honest open-problem note.** This write-up states, as precisely as we can, a reduction
that the sawtooth/cavity program keeps rediscovering from different directions — *factoring
reduces to fast exact counting of lattice points in a thin strip under a polynomial
approximation of the hyperbola `y = N/x`* — and then explains, with proofs and citations,
why every realization we have tried hits the **same** wall. The wall has a name:
**computing the relevant counts is as hard as computing imaginary-quadratic class numbers**,
which is believed strictly harder than factoring itself.

**Nothing here factors RSA-280 or beats any factoring record.** Every "public" quantity we
reach is *factoring-equivalent*: you can only evaluate it quickly if you can already factor.
The value of the note is a clean, verified map of why that is, and a sharply posed open
problem at the end.

All claims below are checked by code in [`../../graph/code/`](../../graph/code/)
(`cavity_curved_envelope.py`, `poly_floor_sum.py`, `nonlinear_cancellation.py`,
`cavity_cancellation.py`, `dedekind_fourier_oracles.py`, `curved_counter_problem.py`).

---

## 1. The reduction

Fix `N = pq` balanced (`p, q ≈ √N`). On a window `[L, L+Δ]` the hyperbola branch `y = N/x`
is convex, and its truncated Taylor/geometric series gives integer-polynomial envelopes
that **bracket** it: for `x = L+u`,

```
T_{d+1}(u) ≤ N/(L+u) ≤ T_d(u),   T_d(u) = (N/L) Σ_{j=0}^d (−u/L)^j,
gap = T_d − T_{d+1} = N u^{d+1} / L^{d+2}.
```

(The same geometry — line, parabola, higher Taylor polynomials around `√N` — was published
by *A Geometric Approach to Integer Factorization*, arXiv:1802.03658; that work **detects**
an integer point by a perfect-square test and claims no sub-`√N` bound. Our reformulation is
to **count** lattice points in the strip, which is the part that connects to floor-sums and
to class numbers.)

Writing `T_d = P_d(u)/D` with `D = L^{d+1}`, the number of candidate factor pairs in the
cavity over the window is the **floor-sum difference**

```
C_d(window) = Σ_u ( ⌊P_d(u)/D⌋ − ⌊P_{d+1}(u)/D⌋ ).
```

A factor `p ∈ [L,L+Δ]` forces a lattice point in the strip, so `C_d = 0` is an exact
*empty-window certificate*, and a prefix-count binary search over the window **recovers the
factor** once a counter exists. Hence:

> **Reduction.** An exact counter for `C_d` running in time `T(Δ)` yields deterministic
> factoring in time `(#windows) · T(Δ)`. With the constant-volume window
> `Δ = N^{1/2 − 1/(d+2)}` (where the strip holds `O(1)` points), `#windows = N^{1/(d+2)}`,
> so a counter of cost `Δ^α` gives total `N^{α/2 + (1−α)/(d+2)} → N^{α/2}` as `d → ∞`.

The payoff ledger (verified symbolically in `curved_counter_problem.py`):

| counter cost `Δ^α` | factoring cost (`d→∞`) | vs. the walls |
|---|---|---|
| `α = 1` (scan) | `N^{1/2}` | trial division |
| `α = 1/2` (hyperbola method) | `N^{1/4}` | ties the *classical* Pollard–Strassen threshold |
| `α < 1/2` (**any**) | `N^{α/2} < N^{1/4}` | would beat it |
| polylog, `d ≥ 4` | `N^{1/6}` | below `N^{1/4}` |
| polylog, `d ∼ log N/log log N` | `poly(log N)` | polynomial factoring |

So **the entire prize is the exponent `α` of an exact counter** for the degree-`d` polynomial
floor-sum. The divisor-summatory tradition already supplies the folklore endpoints: the
difference `D(N) − D(N−1) = d(N)` detects divisors (Dirichlet's hyperbola method sums `d(n)`
*without* factoring each `n`), and the best known *single-value* `D(N)` is `O(N^{1/3})`
(Sladkey, arXiv:1206.3369; `N^{1/3+o(1)}` Polymath). We found **no** prior source framing
"difference the divisor sum / count a thin hyperbolic strip" as a *factoring primitive* — it
is true by definition but, as far as the literature search went, unwritten as a reduction.

---

## 2. What is actually known about the counter (the complexity ledger)

- **Linear floor-sum `Σ ⌊(ai+b)/m⌋` is genuinely polylog** — `O(log m)` by the
  Euclidean/Stern–Brocot recursion (AtCoder Library `floor_sum`), which *is* a Dedekind-sum
  computation via Rademacher reciprocity. Even `Σ i·⌊·⌋` and `Σ⌊·⌋²` stay polylog (Binner,
  arXiv:2107.08308) — because the floor **argument** is still linear. This is `d = 0`.
- **Degree `≥ 2` (parabola and up): no polylog algorithm is known.** Counting lattice points
  under a parabola is in the divisor/Gauss-circle tier; the best known *exact* methods are
  polynomial-sublinear (`n^{1/3}`–`n^{2/3}`, convex-hull + Stern–Brocot hull walk). The
  structural reason: the partial sawtooth sum of a quadratic is an **incomplete quadratic
  Gauss/Weyl sum with no finite reciprocity**. (The *complete*/full-period sum is polylog via
  Gauss reciprocity — see §3, which is exactly where the hardness surfaces.) There is no
  proven lower bound ruling out a future polylog algorithm — the honest status is "none
  known," not "impossible."
- **The factoring walls, stated precisely.** `N^{1/4}` (Pollard 1974 / Strassen 1977;
  Bostan–Gaudry–Schost 2007; Costa–Harvey 2014) is the **classical, structural** wall — it is
  simultaneously Pollard–Strassen's FFT sweep length and Coppersmith's largest LLL-resolvable
  window (meet-in-the-middle of "search the interval" vs. "shrink the interval"). But it is
  **no longer the record**: Hittmeir 2020 (`N^{2/9}`) and **Harvey 2021 (`N^{1/5}`,
  Math. Comp. 90, arXiv:2010.05450)** broke it; `N^{1/5}` is the current unconditional
  deterministic frontier for general `N` (still so in 2025–26). GNFS is heuristic `L[1/3]`.
  So a counter with `α < 2/5` would be needed even to touch the *record*, and `α` polylog at
  growing `d` to threaten GNFS.

---

## 3. The barrier: the degree-2 count is a class number

This is the decisive, verified finding (`nonlinear_cancellation.py`,
`dedekind_fourier_oracles.py`). For the branch/lift evaluator, computing the quadratic
floor-sum reduces to the full-period value `Σ_{i<p}(i² mod p)`, and

```
Σ_{i=0}^{p-1} (i² mod p) = p(p−1)/2 + Σ_{a=1}^{p-1} (a/p)·a,
```

where the character term is **Dirichlet's class number** (Dirichlet 1839): for prime
`p ≡ 3 (mod 4)`, `p > 3`,

```
Σ_{a=1}^{p-1} (a/p)·a = − p · h(−p).
```

We verified this against independently computed class numbers — `h(−83)=3`, `h(−283)=3`,
`h(−1607)=27`, `h(−2399)=59` — exactly. And:

- **`h(−D)` has no known classical polylog algorithm.** Best unconditional is Shanks
  baby-step/giant-step `O(D^{1/4})`; best asymptotic is subexponential `L[1/2]`
  (Hafner–McCurley 1989, GRH). The only polynomial algorithm is quantum (Hallgren 2002).
- **Class groups are believed *strictly harder* than factoring** — `L[1/2]` vs. GNFS
  `L[1/3]` — which is precisely why imaginary-quadratic class groups are used as
  hidden-order groups in time-lock crypto / VDFs. Conversely, factoring `≤` class-group
  computation is classical (genus theory / ambiguous forms: Šimerka; Schoof 1982;
  Schnorr–Lenstra 1984; Mosunov arXiv:1502.07953). No reduction the other way is known.

So the quadratic counter is not merely "hard": a sub-`√` version would compute class numbers
faster than any known method. The analytic coincidence "lattice points under a parabola ↔
class numbers of imaginary quadratic fields" is itself known (Córdoba; Chamizo–Pastor
arXiv:1611.04498; Chamizo–Iwaniec) — but only as an **error-term / mean-value** identity.
**Fusing it into a statement about the *computational* cost of the exact count appears to be
new**, and it is the honest crux of this program.

Independently, a limiting argument closes the door on *all* degrees at once: as `d → ∞` the
envelopes converge to the hyperbola, the strip collapses onto the divisors, and the prefix
count becomes the divisor count — so a counter that stayed polylog for every `d` would factor
in polylog. Some degree must be hard; §3 says the hardness is already class-number-grade at
`d = 2`.

---

## 4. Why every "public" shortcut is a restatement, not a reduction

The program has produced several beautiful identities that *look* like they move the hidden
factor sum `s = p+q` into public view. Each is **correct** and each is **factoring-equivalent**
(verified in `dedekind_fourier_oracles.py`, `cavity_cancellation.py`):

- **Dedekind reciprocity oracle.** `s² = 12N(s(p,q)+s(q,p)) + 5N − 1` is exact (Rademacher
  reciprocity). But `D = s(p,q)+s(q,p)` lives on the **secret** pair; `s(a,N)` for *known* `a`
  is `O(log)` (depth ≈ 11, in P) and leaks nothing. An exact oracle, not a route from `N`.
- **Collision count = Pillai's gcd-sum.** `C(N) = #{(x,y) mod N : x² ≡ y²} = (2p−1)(2q−1) =
  4N − 2s + 1` has a *public* definition, but via the quadratic Gauss sum `|G_N(a)|² = N·gcd(a,N)`
  it equals `Σ_{a<N} gcd(a,N)` = **Pillai's function** `= ∏_i (2p_i − 1)` — a function of the
  **factorization**. Evaluating it *is* factoring; direct evaluation is `Θ(N)`.
- **"Sparse anomaly" = a factor.** The Fourier energies are `gcd(a,N)`: flat `1` except at
  multiples of `p` or `q`. "Find the first frequency with energy `> 1`" is finding a
  factor — the anomalies have density `∼ 2/√N`, so locating one costs `∼ √N` (measured: the
  first anomaly sits at `a = min(p,q)`). You can *query* any single energy in polylog; you
  cannot *locate* the rare anomaly without a factor. The Fourier route is a perfect circle.
- **Exact sieve density.** `R_ℓ(N) = (ℓ + (N|ℓ))/2` residues of `s` survive mod `ℓ`
  (verified) — a clean ≈1-bit-per-prime theorem replacing the earlier empirical one. It
  **narrows** the candidate set but never isolates `s`: reaching `O(1)` needs `∼ bits(N)/2`
  primes and an exponential interval scan.

Two more instances from the "spectral/gap" wave, both verified and both anchored the same way:
the **binomial content** `C_N(K) = gcd(N, C(N,1), …, C(N,K)) = N/gcd(N,K!)` (a three-state
`N`/`p`/`1` comparator whose first transition sits at `q`) — which **is Pollard–Strassen**,
since `gcd(N, K!)` at `K = ⌊√N⌋` is exactly its factorial gcd, `O(N^{1/4})`; and the Fourier
autocorrelation `R_N(1) = φ(N)`, with `p+q = N+1−φ(N)`. The latter is the sharpest statement
of the whole wave: **an efficient evaluator of `R_N(1) = φ(N)` from `N` alone *is* a
polynomial-time factoring algorithm** (the textbook `φ ⟺ factoring` equivalence; given `φ(N)`
we recover `(p,q)` in `O(1)`, verified 200/200). So "find a new reciprocity for `R_N(1)`" is
not a step toward factoring — it is a restatement of it. Every public-only aggregate this
program has produced collapses to one of exactly **two anchors**: `φ(N)` / `p±q` (each `⟺`
factoring), or the factorial-gcd / first-binomial-coefficient route (`=` Pollard–Strassen
`N^{1/4}`). (`code/final_barrier_identities.py`.)

And the two **cancellation** methods (counting a floor-sum difference without either sum):
Claim 1 (`C = Σ_j #{x : P(x) ≡ −j, E(x) ≥ j}`) is an exact reindexing, cost `O(E_max)`;
Claim 2 (for `D = ℓ^k`, `ℓ ≡ 3 mod 4`, under `2(b²−4ac) ≡ 4a(E+1)`) uses the symmetry
`δ_{E+1−j} ≡ −δ_j` and the `−1`-QNR pairing to count a **constant-offset symmetric band** in
`O(k)` — a genuine new tool (verified 288/288). **But neither reaches the cavity:** the cavity
offset `E(u) = N u^{d+1}/L` is **variable and curved**, with `E_max ∼ D^{5/6}…D ≫ √D`
(verified). So Claim 1 on the cavity costs more than the `√D` affine method, and Claim 2's
constant-offset regime is not the cavity at all — and, tellingly, Claim 2 is fast *precisely
because* the quadratic-residue / class-number content **cancels** under the `−1` pairing. The
cavity count is the quantity that *carries* that content; it cannot shed it.

---

## 4′. An *executable* realization at the wall: the signed-gap crossing

Unlike the oracles above (exact but uncomputable from `N`), one construction is a genuine,
runnable factorer — it just lands exactly on the classical wall. Pick public `d` with
`Jacobi(d,N) = −1`; in the norm-one torus of `R_d = (Z/N)[t]/(t²−d)` the order is
`|T_d| = N−1 ± (p−q)`, so for `g ∈ T_d`,

```
g^{N-1} = g^{±(p−q)}  (mod N)      [computable publicly by ring exponentiation].
```

A bounded discrete log recovers `δ = p−q`, then `p,q = (√(δ²+4N) ± δ)/2`. **Verified: it
factors (8/8 at each size up to 48-bit).** Its cost is baby-step/giant-step over the gap
width `W`: `O(√W)` ring ops. For balanced `N`, `W ≈ √N`, so this is `O(N^{1/4})` — measured
BSGS steps track `N^{1/4}` (≈91/367/1650/5972 vs `N^{1/4}`=64/256/1024/4096). It is a lovely
realization — a sibling of SQUFOF and Pollard–Strassen — **of** the wall, not through it; for
RSA-280 it is `≈ 2^{232.5}` ops, slower than Harvey–Hittmeir `N^{1/5}` and far slower than
GNFS. (`code/signed_gap_crossing.py`.)

Two follow-ups confirm the wall holds. **(A)** The algebraic constraint `δ²+4N = S²` (Fermat's
condition, `S=p+q`) verifies a matched `δ` in `O(1)` but does not prune the meet-in-the-middle
below `√W`: the multiplicative DLP structure and the additive square constraint do not combine
to sub-`N^{1/4}` here. Whether they ever can is an instance of the open problem. **(B)** A
`DIST`/`HILO`/`REGION` trio can be *defined* — e.g. the weighted-sum squared-distance identity
`F_{a,b}(q) − 2√(abN) = a(q−x*)²/q` (Lawrence–Lehman, `x* = √(bN/a)`) is exact — but every one
of them is **secret-gated**: evaluating `F` at the secret `q`, or the crossing value `g^{±δ}`,
is what costs. A `DIST` computable from `N` alone with sub-`√N` resolution would localize the
factor, which is the `a* ⟺ factoring` wall; `adaptive_ranks.py` measured *zero* `N`-only
location signal. The weighted compression helps only **after** a narrow region is supplied.

**(C) A genuinely public, efficient `DIST` — capped at `N^{1/4}`.** There is one `DIST` that
*is* public and `O(log)`: the convex tangent/secant lattice-strip count
`J_N(L,U,x) = Σ_t (⌊B(t)⌋ − ⌈T(t)⌉ + 1)` (`T` = tangent at `x`, `B` = secant through `L,U`;
both linear, so Euclidean floor-sums). `J = 0` certifies **no factor within the window** —
from `N` alone, verified sound (`divisor present ⟹ J ≥ 1`, 400/400). Its reach is real and
better than one might expect: at favorable **rational** positions `x = (4/5)√N` the empty
radius reaches `≈ N^{1/4}` (verified at 160- and 320-bit scale; the published RSA-280 radius
`≈ 2^{228} ≈ N^{0.245}` sits right there), versus `≈ N^{1/6}` at a generic position. **But the
radius is hard-capped at `Θ(N^{1/4})`**: the strip's center height is `≈ r²/√N`, so for
`r > N^{1/4}` it exceeds 1 and the strip *must* contain a lattice point (`J > 0`) — no larger
region is certifiable. This cap is exactly the Coppersmith threshold. Hence each certificate
excludes `< 2N^{1/4}` integers; covering the width-`N^{1/2}` factor range needs `Ω(N^{1/4})`
certificates; and `DIST`-scan (localize to one `N^{1/4}` window) + lattice finish is
`Θ(N^{1/4})` — the classical wall once more, above Harvey–Hittmeir `N^{1/5}`. An exclusion
atlas, however cleverly its tangents overlap, excludes only a vanishing fraction of the range
below `Ω(N^{1/4})` work. (`code/dist_certificate.py`.)

## 5. The open problem

> **Problem.** Give an exact algorithm for `Σ_{i<n} ⌊P(i)/D⌋`, for the cavity-envelope
> polynomials `P` of degree `d ≥ 2` and `D = L^{d+1}`, running in time `Δ^α` with `α < 1/2`
> in the window width (ideally `polylog`).

By §1 this is equivalent to deterministic factoring below the classical `N^{1/4}` threshold
(and, at growing `d`, below the `N^{1/5}` record and toward polynomial time). By §3 it is at
least as hard as computing imaginary-quadratic class numbers, for which the best known
classical bound is subexponential `L[1/2]` — so a positive answer would be a major result in
computational number theory in its own right, not merely a factoring record. By the limiting
argument it cannot hold for all `d` simultaneously. **Where, as a function of `d`, the counter
transitions from the polylog linear base case to class-number hardness is the real question,
and it is open.**

If such a counter is ever constructed and checked against brute force, it must be treated as a
**halt-and-verify** event: emit the exact cost-claim line `(method, input bit-length, measured
exponent)` and audit it against the `N^{1/5}` record before any public claim.

**Why the obvious candidate does not already settle it.** The literature's exact `O(n^{1/3})`
lattice counter (Sladkey's divisor summatory; the convex-hull hull-walk) is tantalizing — a
`W^{1/3}` *strip* counter would give factoring `→ N^{1/6}`, below `N^{1/5}`. But that algorithm
computes the **smooth area count** `D(n) = Σ⌊n/i⌋` (all lattice points under the hyperbola),
which is **blind to divisors**: `D_N − D_{N-1} = d(N)` (verified 200/200), and at a divisor the
column value `⌊N/x⌋ ≈ N/x` carries only a single `O(1)` divisibility step. So the fast counter
is an *area* counter, not a *crossing/strip* counter. The factoring-relevant object is the thin
strip (the crossings), and that is the class-number-hard quantity of §3. The open problem is
therefore sharper than "a sub-`√` curved counter": it is **a sub-`√` counter for the thin
crossing strip specifically** — one that would have to beat the `h(−D)` barrier. That is why the
`n^{1/3}` area result does not transfer, and why §5 remains genuinely open rather than already
closed by known technology. (`code/curved_counter_frontier.py`.)

**The `h(−D)` obstruction is not special to degree 2 — it recurs at every degree.** The
degree-`d` crossing strip's complete value over a prime period `ℓ` is
`S_d(ℓ) = Σ_{i<ℓ}(i^d mod ℓ) = gcd(d, ℓ−1) · (sum of the index-gcd(d,ℓ−1) multiplicative subgroup
of F_ℓ^*)` — verified 400/400. So the obstruction at *every* degree is "sum a nontrivial
multiplicative subgroup of `F_ℓ^*`": at `gcd = 2` that subgroup sum is Dirichlet's class number
(`S_2(ℓ) = ℓ(ℓ−1)/2 − ℓ·h(−ℓ)` for `ℓ ≡ 3 (mod 4)`, matched exactly, e.g. `h(−2399) = 59`); at
`gcd = 3, 4, …` it is a cubic/quartic power-residue sum — a Jacobi-sum / higher-`L`-value
invariant with no known classical polylog evaluation. Raising `d` does not escape to an easier
invariant; it **relocates** the hardness to a different subgroup sum of the same character. With
no descending reciprocity for `d ≥ 2`, and the exact-limit identity (the strip count becomes the
divisor count), the evidence that **no finite-degree representation evades the barrier is strong
and uniform** — though still not a proof, since a proof would settle the deterministic hardness
of factoring. (`code/crossing_strip_barrier.py`.)

---

## 6. Novelty and credit

- The **reduction** (fast curved-strip counting ⟹ factoring) belongs to the
  divisor-summatory / Dirichlet-hyperbola tradition; it is folklore-by-definition and should
  not be claimed as wholly new. The polynomial-envelope-of-`N/x` *geometry* is published
  (arXiv:1802.03658, as detection not counting).
- The **class-number ingredients** are all prior art and must be cited: the first-moment
  identity (Dirichlet 1839); `h(−D)` complexity (Shanks; Hafner–McCurley 1989); factoring ≤
  class-group (Schoof 1982; Schnorr–Lenstra 1984; Mosunov); the analytic parabola ↔
  class-number link (Córdoba; Chamizo–Pastor; Chamizo–Iwaniec).
- The piece that appears **unpublished** is the fusion: stating the *computational* hardness
  of exactly counting lattice points under the factoring cavity's parabola as a class-number
  barrier, and using it to explain why this whole family of sawtooth/cavity methods sits on
  the `N^{1/4}` structural wall. That is the contribution this note records — a barrier, not a
  break.

## 7. On "unification" and the GNFS comparison

Two claims deserve to be settled on the record, because they are the ones most likely to be
over-read. **(a) The information-intersection theorem** — each sieve certifies a set `A_i ∋ q`,
so `q ∈ ⋂_i A_i`, and a singleton intersection is `q` — is a **tautology**. It is correctness,
and says nothing about *efficiency* or *completeness*. Reaching a singleton means excluding
`~√N` candidates; the only public, efficient excluder is the DIST certificate, capped at radius
`N^{1/4}`, so `Ω(N^{1/4})` certificates are required, and every other sieve here is either
factoring-equivalent to evaluate (`φ(N)`, `p±q`, the gap parity, the collision count) or gains
`~1 bit/prime` (needing `bits(N)/2` primes and an exponential scan). Efficient *collective
completeness* therefore **is** the `N^{1/4}` wall; no tautology about intersections supplies it.
**(b) "Improved on GNFS"** is not established. The one concrete datum — a quadratic sieve at
`66.5 s` versus NFS at `601.4 s` — is on a **280-bit** input, i.e. `≈ 84` decimal digits, which
is *below* the classical QS/NFS crossover (`~100–120` digits); QS winning there is expected, not
a breakthrough. It is **not** the RSA-280 challenge, which is `280` decimal **digits** (`≈ 930`
bits) — roughly an `11×` larger exponent regime, squarely GNFS territory. The remaining measured
speed-ups are against non-GNFS baselines (contiguous scanning, a Fermat sweep) and cannot be
multiplied, and the 2048-bit successes are smooth-order special families (Williams `p+1` /
Pollard `p−1`), not general RSA. The combined framework is a correct, well-engineered multi-sieve
toolkit with real special-family advantages; it is not a general improvement over GNFS, and no
factor of RSA-280 has been produced. (`code/unified_intersection.py`.)

## 8. Complexity ledger, and the one lever

**What the methods here actually cost.** The reduction of §1 says factoring via crossing-strip
counting costs `(#windows) × (per-window strip-count cost)`. With constant-volume windows of
width `W = N^{1/2 − 1/(d+2)}` there are `N^{1/(d+2)}` of them, so for a strip counter of cost
`T(W) = W^α` the total is `N^{α/2 + (1−α)/(d+2)}`.

| method | time | status |
|---|---|---|
| trial division / contiguous scan | `N^{1/2}` | baseline |
| DIST-scan (linear tangent/secant certificate, capped at radius `N^{1/4}`) | `Õ(N^{1/4})` | **ours** |
| signed-gap crossing (quadratic-ring BSGS over the gap `√N`) | `Õ(N^{1/4})` | **ours** |
| weighted-cavity compression, shared-tooth sieving | `Õ(N^{1/4})` broad decision | **ours** (special-family / scheduling wins on top) |
| Pollard–Strassen / Coppersmith structural threshold | `N^{1/4}` | classical; the wall our methods realize |
| Harvey–Hittmeir (deterministic record) | `N^{1/5+o(1)}` | not ours |
| GNFS (heuristic, practical record) | `L_N[1/3, 1.923]` | not ours |

So **our complexity is `Õ(N^{1/4})`** — every executable method in this program realizes the
classical `N^{1/4}` structural wall, matching Pollard–Strassen and Coppersmith. It is **above**
the deterministic record (`N^{1/5}`) and far above GNFS. The linear/area counters we can run are
either polylog-per-window but capped at the `N^{1/4}`-radius certificate, or the `n^{1/3}` area
count that is blind to crossings (§5) — both land at `N^{1/4}`.

**The one lever.** Improvement requires a *thin-strip* counter with window-exponent `α`:

- `α < 1/2` ⟹ beats `N^{1/4}`;
- `α < 2/5` ⟹ beats the `N^{1/5}` deterministic record;
- `α = polylog` ⟹ sub-`N^{1/5}`, and `→ poly(log N)` as `d → log N / log log N` (polynomial factoring).

And by §3/§5 that thin-strip count **is** an incomplete (windowed) multiplicative-subgroup sum,
which at every degree `d` is class-number / `L`-value-grade — the complete versions cost
`O(D^{1/4})` (Shanks) or subexponential (Hafner–McCurley), with no classical polylog known. So
the single, well-posed way to "get better" is: **evaluate incomplete power-residue / character
sums over a window faster than the complete-sum bounds** (equivalently, find a degree-`d ≥ 2`
analogue of the Euclidean/Dedekind floor-sum reciprocity that actually descends). That is an open
analytic-number-theory problem whose solution would be significant independently of factoring —
and the honest terminus of this program.

## Appendix A. The subgroup-sum structure theorem (proof)

This is the one genuinely new, fully elementary theorem under §5 — and the only part of the
barrier that is an actual theorem (the hardness/impossibility is *not*; see the caveat below).

**Theorem.** Let `ℓ` be a prime, `d ≥ 1` an integer, and `g = gcd(d, ℓ−1)`. Then
`S_d(ℓ) := Σ_{i=0}^{ℓ−1} (i^d mod ℓ) = g · Σ_{h ∈ H} h`, where `H = { x^d : x ∈ F_ℓ^* }` is the
unique subgroup of `F_ℓ^*` of order `(ℓ−1)/g` (equivalently index `g`).

**Proof.** The `i=0` term is `0`. On the cyclic group `F_ℓ^*` of order `ℓ−1`, the power map
`φ : x ↦ x^d` is a homomorphism; its image is the subgroup of order `(ℓ−1)/gcd(d,ℓ−1) = (ℓ−1)/g`,
which is exactly `H` (and equals `{x^g}`, the two having the same order in a cyclic group). Its
kernel is the set of `x` with `x^d = 1`, of size `gcd(d, ℓ−1) = g`, so `φ` is `g`-to-`1` onto `H`.
Grouping the `ℓ−1` nonzero summands by their image value, each `h ∈ H` is hit exactly `g` times,
giving `Σ_{i=1}^{ℓ−1}(i^d mod ℓ) = g · Σ_{h∈H} h`. ∎

**Corollary (degree 2 = class number).** For `ℓ ≡ 3 (mod 4)`, `g = 2` and `H` is the quadratic
residues, so `S_2(ℓ) = 2·Σ_{QR} r`. Combining with Dirichlet's class-number formula
`Σ_{a=1}^{ℓ−1} (a/ℓ)·a = −ℓ·h(−ℓ)` gives `S_2(ℓ) = ℓ(ℓ−1)/2 − ℓ·h(−ℓ)` — e.g. `h(−83)=3`,
`h(−1607)=27`, `h(−2399)=59` (verified). For `g = 3, 4, …` the inner sum is a cubic/quartic
power-residue (Jacobi-sum / higher-`L`-value) sum, with no known classical polylog evaluation.

**What this does and does not establish.** The theorem pins the *arithmetic identity* of the
crossing-strip count's period value, uniformly in `d`. It does **not** prove the count is hard to
evaluate — that is an inference from the best known complexity of the subgroup sums (`O(ℓ^{1/4})`
Shanks / subexponential), and a proof of hardness would settle the deterministic complexity of
factoring, which is open. The Lean formalization (`problems/rsa/lean/RSA/SubgroupSumBarrier.lean`)
therefore machine-checks the *identity* on finite instances and states the general identity; it
does **not**, and cannot, certify the barrier.

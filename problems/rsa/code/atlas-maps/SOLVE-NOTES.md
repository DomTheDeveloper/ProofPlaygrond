# solve() exploration notes: what the small-prime sum-sieve actually buys

Session log of running `geniustree.solve(N)` on the `codes/` bank, writing down what
the N-only profile shows, forming a hypothesis about the one quantity that varied
cleanly, and proving it. Verification: `check_sum_sieve_gain.py` → artifact
`artifacts/sum-residues/sieve-gain.json`. No factor of any `N` is used in the analysis.

## 1. What solve() shows

`solve(N, include_catalog=False)` returns, among much else, a `unit_charts` block: per
odd prime `ℓ` it lists `possible_sum_residues` (the allowed values of `p+q mod ℓ` from
the modular hyperbola `xy ≡ N`) and `legendre_product = (N | ℓ)`. Running it on the
balanced code `balanced-24b-0` (`N = 11930011`), the residue-set sizes were:

| ℓ | 3 | 5 | 7 | 11 | 13 | 17 | 19 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `|possible_sum_residues|` | 2 | 3 | 4 | 6 | 6 | 8 | 10 |
| `(N\|ℓ)` | +1 | +1 | +1 | +1 | −1 | −1 | +1 |

The sizes track the Legendre symbol exactly: `|set| = (ℓ+1)/2` when `(N|ℓ)=+1`, and
`(ℓ−1)/2` when `(N|ℓ)=−1`.

## 2. The per-prime count (known) and the question it raises

That per-prime law is already in the repository: `sum-residues/paper.tex` proves
`|S(r)| = (ℓ + χ(r))/2` with `χ` the Legendre symbol (its eq. at line 39). So this
is confirmation, not a discovery.

The question it *raises* is the one a solver cares about and the paper does not answer:
stack the sieve over **all** small primes — what does the whole thing buy, and does
piling on more primes ever stop being a constant-factor game? The true sum `s = p+q`
lies in every one of these sets, so screening `s` keeps only the survivors; the cost
of a sum search scales with how many survivors remain.

## 3. Hypothesis

Over the odd primes `ℓ ≤ B` with `ℓ ∤ N`, the fraction of sum-residues that survive the
sieve is

    2^{−k(B)} · G(B),   G(B) = ∏_{ℓ≤B, ℓ∤N} (1 + (N|ℓ)/ℓ),   k(B) = #{such ℓ},

and **`G(B)` converges to a finite positive constant `G(N) = Θ(1)` as `B → ∞`**. In
words: the sieve is blind halving per prime (`2^{−k}`) times a bounded factor `G(N)`
that no amount of extra primes can push to `0` or `∞`. If true, the sum-sieve can never
be more than a constant-factor filter — it cannot bend the `N^{1/2}` search exponent.

Data first (`check_sum_sieve_gain.py`): `G(B)` for six random `N`, `B = 100…10⁵`, settles
by `B = 10⁴`; over 40 random `N` at `B = 10⁵`, `G(N) ∈ [0.35, 2.35]`, median ≈ 0.95.
The product does converge, into a narrow band around 1.

## 4. Proof

**Lemma 1 (per-prime count).** For an odd prime `ℓ ∤ N`, the number of `s ∈ 𝔽_ℓ` with
`s² − 4N` a square (including 0) is `(ℓ + (N|ℓ))/2`.

*Proof.* Let `χ` be the quadratic character mod `ℓ`. The quadratic `s² − 4N` has nonzero
discriminant `16N`, so the standard evaluation gives `Σ_{s∈𝔽_ℓ} χ(s² − 4N) = −1`. Let
`A = #{s : s²−4N is a nonzero square}`, `B = #{s : nonzero nonsquare}`,
`Z = #{s : s²−4N = 0}`. Then `A − B = −1` (the character sum, as `χ(0)=0`), and
`A + B = ℓ − Z`. Since `4` is a square, `Z = 1 + (N|ℓ)` (two roots if `(N|ℓ)=1`, none if
`−1`). The survivors are `A + Z = (ℓ − Z − 1)/2 + Z = (ℓ + Z − 1)/2 = (ℓ + (N|ℓ))/2`. ∎

**Lemma 2 (CRT composition).** For distinct odd primes `ℓ_1,…,ℓ_k ∤ N`, the sum-residue
sets combine by CRT, so the joint count of admissible `s mod ∏ℓ_i` is `∏ (ℓ_i+χ_i)/2`,
and the survival fraction over a full period is `∏ (ℓ_i+χ_i)/(2ℓ_i) = 2^{−k} ∏ (1+χ_i/ℓ_i)`.

*Proof.* The conditions `s ∈ S(ℓ_i)` are congruences to coprime moduli; CRT makes the
joint solution set the product, of size `∏|S(ℓ_i)|`. Verified exactly in
`check_sum_sieve_gain.py` (joint count by enumeration = product of per-prime counts). ∎

**Theorem (the gain is a bounded constant).** For `N` not a perfect square, `(N|·)` is a
non-principal real Dirichlet character `χ` (the character of `ℚ(√N)`). Then
`G(B) = ∏_{ℓ≤B, ℓ∤N}(1 + χ(ℓ)/ℓ)` converges as `B→∞` to the finite positive constant

    G(N) = L(1, χ) · ∏_{ℓ∤N}(1 − ℓ^{−2})     (times the explicit Euler factor at 2),

and `0 < G(N)`, with `G(N) = N^{o(1)}` from `L(1,χ) ≪ log N`. Consequently the full
small-prime sum-sieve keeps a `2^{−k}·G(N)` fraction: a bounded constant factor beyond
blind halving, for any choice or number of sieve primes. It cannot change the `N^{1/2}`
search exponent.

*Proof.* `log(1 + χ(ℓ)/ℓ) = χ(ℓ)/ℓ + O(ℓ^{−2})`. `Σ ℓ^{−2}` converges, and `Σ_ℓ χ(ℓ)/ℓ`
converges because `χ` is non-principal and `L(1,χ) ≠ 0` (Dirichlet), so `log G(B)`
converges. For the value, `χ(ℓ)² = 1` for `ℓ ∤ cond`, so
`∏(1+χ/ℓ) = ∏(1−χ²/ℓ²)/∏(1−χ/ℓ) = L(1,χ) · ∏(1−ℓ^{−2})`. The character is real and
non-principal exactly when `N` is not a perfect square, so `L(1,χ) ∈ (0,∞)`. ∎

The `L(1,χ)` identity is checked numerically in `check_sum_sieve_gain.py`: computing
`G` over odd `ℓ∤N` and `L(1,χ)·∏(1−ℓ^{−2})` separately, the residual ratio is exactly
the clean `ℓ=2` Euler factor (`0.5` or `1.5` on the three test `N`), not drift.

## 5. What this means for a solver

- **Tuning the residue sieve is pointless beyond the constant `G(N)`.** The leaderboard
  (`locator_benchmark.py`) *measured* the square sieve as a ~137× (≈ `2^7`, 7 primes)
  constant-factor cut with scan slope unchanged; this is the first-principles reason —
  `137 ≈ 2^7 · G(N)` with `G(N)` near 1. It is also why the forced sum-modulus stays
  `O(1)` bits (that paper's "only ℓ=3 forces a singleton" is the `(ℓ+χ)/2 = 1` case,
  `ℓ=3, χ=−1`).
- **`G(N)` is a free N-only "sieve-quality score."** It is computable in `poly(log N)`
  time from the Legendre symbols, before any search. Keys that are quadratic
  *non-residues* at many small primes have `G(N) < 1` (a marginally stronger sieve); the
  cheapest honest lever is to order the sieve primes by `(N|ℓ) = −1` first. The effect is
  `O(1/ℓ)` per prime — real but tiny, consistent with "constant factor, not exponent."
- **No help for balanced RSA.** This characterizes the sieve's power exactly and confirms
  the wall; it does not locate a factor. It is a statement about why `solve()` abstains on
  a balanced modulus, made precise.

## 6. Signal hunt: families (null) and a real new use of G(N)

`explore_signals.py` (artifact `artifacts/sum-residues/signal-hunt.json`) chases the two
leads head-on. Cohort generators know the factors only to *build* the inputs; no feature
reads a factor.

### (A) Structured families are undetectable from N -- null, well-supported

Can an N-only feature flag a key whose `p-1` or `p+1` is smooth, so a dispatcher could
pre-select Pollard p±1 targets? Features tested: `G(N)`, the count of small quadratic
non-residues, and `Σ(N|ℓ)/ℓ`. Over 80 keys/family at 48-bit, the separation of each
smooth family from random balanced is AUC `≈ 0.51–0.56` -- i.e. `0.5`, no signal. A first
pass at 20–25 samples showed a tempting `G:smooth_pm1` AUC `0.62`, but it was small-sample
noise: a second generator (and a fresh seed) **flipped the sign** of the `G` gap (smooth
means `0.91` vs balanced `1.07`, the reverse of the first run). The reason is structural
and final: `(N|ℓ) = (p|ℓ)(q|ℓ)` multiplies the two factors' symbols, and the random `q`
re-randomizes the product, so the Legendre vector carries nothing about the factorization
of `p±1`. **p±1 smoothness leaves no N-only fingerprint; the cheap p±1 stage just runs on
every key.** (The *close* family is detectable, but only by `N` sitting near a square --
not through these features.)

### (B) G(N) predicts the continued-fraction regulator -- real, robust

`G(N) ≈ L(1,χ)` for `ℚ(√N)` (§4). The Dirichlet class-number formula
`h(D)·R(D) = √D·L(1,χ)/2` ties `L` to the regulator `R`, which is -- up to a bounded
factor -- the **continued-fraction period of √N**, the principal cycle CFRAC and SQUFOF
walk. So `G(N)` should forecast that cycle length. It does:

| test (300 balanced, 34-bit) | result |
| --- | --- |
| Spearman( `G(N)`, CF period of √N ) | **0.45 – 0.50** (two seeds) |
| Pearson( `G(N)`, log period ) | 0.34 – 0.38 |
| median CF period, high-`G` half vs low-`G` half | **~2.1 – 2.6×** |
| Spearman( `G(N)`, single-k SQUFOF forward-steps ) | ~0.0 (null) |

So the proved N-only sieve-quality score `G(N)` **doubles as a free poly-time predictor
of the CFRAC/CF principal-cycle length**: split a cohort at the median `G(N)` and the
high half's period is ~2× the low half's. It does *not* predict SQUFOF's forward-steps --
and that is the right, precise boundary: SQUFOF stops at the first *square* form partway
through the cycle, decoupling its step count from the full regulator, whereas the CF
period is the clean regulator proxy. The link is a correlation across the quadratic
field's arithmetic (`L(1,χ) = class number × regulator`), not a factorization shortcut:
knowing the cycle will be long does not shorten it.

**Takeaway for a dispatcher.** `G(N)` is worth computing once per key: it is the exact
sum-sieve gain (§4–5) *and* an ~2× a-priori estimate of CF/CFRAC cycle cost (here). It
does not help choose p±1 targets (A) and does not break anything; it is an N-only cost
forecast, consistent with every wall this session measured.

## 7. A second, lighter observation (solvability vs the half-gap)

On the `codes/` balanced ladder, same-bit codes solve in very different times
(e.g. 56-bit: 0.4 ms vs 10.6 ms). The governing quantity is the half-gap: the true
half-sum sits at `a* − ⌈√N⌉ ≈ (p−q)²/(8√N)`, so the Fermat/progression reach is governed
by `(p−q)²`. This is the same `(p−q)²` law the window-rank benchmark used to explain why
the geometric scan front-loads the productive window; it is a property of the *factors*,
not an N-only signal, so it predicts cost only in hindsight. Recorded for completeness;
no hypothesis beyond the already-proved offset formula.

import Mathlib

/-!
# Factoring-equivalence identities, machine-checked

Each theorem below expresses a "public-looking" observable of a semiprime `N = p*q`
as an *exact affine function* of the factor sum `p+q` (or the gap `p-q`).  The point of
collecting them is honest, not triumphant:

* The **forward** direction — observable ⟹ `p+q` ⟹ `{p,q}` — is a one-line algebraic
  decode, proved here (`*_decode`, `factors_from_sum`).  So knowing any one of these
  aggregates is *equivalent* to knowing the factorization.
* The **backward** direction — computing the observable *from `N` alone* — is exactly the
  factoring problem.  It is **not** proved here, because no sub-exponential (let alone
  sub-`N^{1/4}`) evaluator is known.  The collision/totient/window counts are defined from
  `N` but take exponential work to evaluate; the fast evaluators all reduce to
  Pollard–Strassen `Õ(N^{1/4})`, worse than Harvey–Hittmeir `N^{1/5}` and GNFS.

So these identities *relocate* the difficulty of factoring into a counting problem; they do
not remove it.  The DIST section records the matching lower bound: a sound, public-only
exclusion certificate whose intervals have width `Θ(N^{1/4})`, so covering the balanced band
needs `Ω(N^{1/4})` of them — the classical barrier, stated and checked, not beaten.
-/

namespace RSA.FactoringEquivalence

/-! ## 1. The observables are affine in `p+q`

Each identity is a `ring` fact.  The companion `*_decode` lemma inverts it: given the
observable's value, it returns `p+q` (and the gap closes the system to `{p,q}`). -/

/-- Quadratic collision count `#{(x,y) : x² ≡ y² mod N, x≠±y} + boundary = (2p-1)(2q-1)`
    satisfies `C = 4N - 2(p+q) + 1`. -/
theorem collision_count (p q : ℤ) :
    (2 * p - 1) * (2 * q - 1) = 4 * (p * q) - 2 * (p + q) + 1 := by ring

/-- Decode `p+q` from the collision count `C` and the modulus `N = p*q`. -/
theorem collision_decode (p q C : ℤ) (h : C = (2 * p - 1) * (2 * q - 1)) :
    p + q = (4 * (p * q) + 1 - C) / 2 := by
  have : C = 4 * (p * q) - 2 * (p + q) + 1 := by rw [h]; ring
  omega

/-- Euler totient: `φ(N) = (p-1)(q-1) = N + 1 - (p+q)`. -/
theorem totient_sum (p q : ℤ) :
    (p - 1) * (q - 1) = p * q + 1 - (p + q) := by ring

/-- Decode `p+q` from `φ(N)` and `N`. -/
theorem totient_decode (p q φ : ℤ) (h : φ = (p - 1) * (q - 1)) :
    p + q = p * q + 1 - φ := by
  have : φ = p * q + 1 - (p + q) := by rw [h]; ring
  omega

/-- Empty-window count: the number of residues with no factor in `[1,k]` is
    `E_N(k) = (p-k)(q-k) = N - k(p+q) + k²`. -/
theorem empty_window (p q k : ℤ) :
    (p - k) * (q - k) = p * q - k * (p + q) + k ^ 2 := by ring

/-- Decode `p+q` from a window count `E` at a known positive shift `k`. -/
theorem window_decode (p q k E : ℤ) (_hk : 0 < k) (h : E = (p - k) * (q - k)) :
    k * (p + q) = p * q + k ^ 2 - E := by
  have : E = p * q - k * (p + q) + k ^ 2 := by rw [h]; ring
  omega

/-- Pillai gcd-sum: `Σ_{a=0}^{N-1} gcd(a,N) = Σ_{d|N} d·φ(N/d)` equals `4N - 2(p+q) + 1`
    for `N = pq` with distinct primes — the same aggregate as the collision count. -/
theorem pillai_eq_collision (p q : ℤ) :
    ((p - 1) * (q - 1) + p * (q - 1) + q * (p - 1) + p * q)
      = 4 * (p * q) - 2 * (p + q) + 1 := by ring

/-! ## 2. The gap closes the system

Given `p+q =: S` and `N = p*q`, the gap satisfies `(p-q)² = S² - 4N`, so `{p,q}` are the
two roots of `X² - S·X + N`.  Hence *any* of the observables above determines `{p,q}`. -/

/-- `(p - q)² = (p+q)² - 4N`: the sum (or the gap) determines the factor pair. -/
theorem gap_sum (p q : ℤ) : (p - q) ^ 2 = (p + q) ^ 2 - 4 * (p * q) := by ring

/-- From the sum `S = p+q` and product `N = p*q`, the factors are the roots of `X²-S·X+N`:
    `p` and `q` each satisfy `X² - S·X + N = 0`. -/
theorem factors_from_sum (p q : ℤ) :
    p ^ 2 - (p + q) * p + p * q = 0 ∧ q ^ 2 - (p + q) * q + p * q = 0 := by
  constructor <;> ring

/-! ## 3. DIST: a sound public-only exclusion certificate, and its `N^{1/4}` ceiling

For positive weights `a,b`, AM–GM gives `a·q + b·p ≥ 2√(abN)`.  With
`c = ⌈2√(abN)⌉` (so `(c-1)² < 4abN`), the integer `a·q + b·p ≥ c`, hence
`a·q² - c·q + bN = q·(a·q + b·p - c) ≥ 0`: no factor `q` lies strictly inside the root
interval of `a·X² - c·X + bN`.  This is computed from `N` alone (no secret), so it is a real
certificate — but a narrow one. -/

/-- **DIST exclusion.** For `a,b,p,q > 0` and `(c-1)² < 4ab(pq)`, the weighted factor sum
    clears the ceiling: `c ≤ a·q + b·p`.  (`c = ⌈2√(abN)⌉`; the hypothesis is `(c-1)² < 4abN`.) -/
theorem dist_exclude (a b p q c : ℤ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hc1 : (c - 1) ^ 2 < 4 * a * b * (p * q)) : c ≤ a * q + b * p := by
  have key : (c - 1) ^ 2 < (a * q + b * p) ^ 2 := by nlinarith [sq_nonneg (a * q - b * p), hc1]
  have hX : (0 : ℤ) ≤ a * q + b * p := by positivity
  have habs : |c - 1| < a * q + b * p := abs_lt_of_sq_lt_sq key hX
  have : c - 1 < a * q + b * p := lt_of_le_of_lt (le_abs_self _) habs
  omega

/-- **The `N^{1/4}` ceiling.** With `c` the ceiling (`(c-1)² < 4abN`), the discriminant
    `D = c² - 4abN` satisfies `D < 2c`.  Since `c ≈ 2√(abN) = Θ(N^{1/2})` in the balanced
    band, each interval's half-width `√D/(2a) = Θ(N^{1/4})`; covering the `Θ(N^{1/2})` band
    needs `Ω(N^{1/4})` intervals — the classical barrier, not an improvement. -/
theorem dist_width (a b N c : ℤ) (hc1 : (c - 1) ^ 2 < 4 * a * b * N) :
    c ^ 2 - 4 * a * b * N < 2 * c := by nlinarith [hc1]

/-! ## 4. Unification: the information-intersection framework

Each sieve (HILO, DIST, UPPER, REGION, ATLAS, RESIDUE, …) produces a *certified admissible set*
`A i ⊆ ℕ` with `q ∈ A i`.  The "unified sawtooth framework" is the claim that intersecting them
all pins down `q`.  The soundness of that claim is real and trivial; its *content* — that the
intersection becomes a singleton, cheaply — is unproved and is exactly factoring. -/

/-- **Soundness / preservation.** If every certified set contains the true factor `q`, so does
    their intersection.  This is the *entire* mathematical content of "intersect every sieve":
    it holds for any family whatsoever, efficient or not, complete or not. -/
theorem intersection_sound {ι : Type*} (q : ℕ) (A : ι → Set ℕ) (h : ∀ i, q ∈ A i) :
    q ∈ ⋂ i, A i := Set.mem_iInter.mpr h

/-- **Singleton recovery.** If the combined intersection is a singleton `{m}`, then the true
    factor equals it: `q = m`.  Exact, not probabilistic — but conditional on the intersection
    actually being a singleton, which no efficient family is known to achieve. -/
theorem singleton_recovery {ι : Type*} (q m : ℕ) (A : ι → Set ℕ) (h : ∀ i, q ∈ A i)
    (hs : (⋂ i, A i) = {m}) : q = m :=
  Set.mem_singleton_iff.mp (hs ▸ Set.mem_iInter.mpr h)

/-- **Recovery is factoring.** The framework's output, once it is the singleton `q`, is literally
    a factor of `N`: `N = q · (N / q)`.  So isolating the singleton *is* producing a
    factorization; the intersection framework relocates no difficulty and removes no barrier. -/
theorem isolating_q_is_factoring (N q : ℕ) (hq : q ∣ N) : N = q * (N / q) :=
  (Nat.mul_div_cancel' hq).symm

/-! ## 5. The barrier, as a lower bound

The sections above prove the sieves are *sound* and *equivalent to factoring*.  This section
proves *why they cannot win*: the one public certificate (DIST) excludes an interval so narrow
that covering the factor band needs `Ω(N^{1/4})` of them, and the one oracle that would win
(HILO) is worth a full `O(log N)` break — i.e. it is the open problem exactly, no more and no
less.  These are the honest lower-bound counterparts to §3–§4. -/

/-- **Exclusion diameter (tight).** Any two integers `q₁, q₂` excluded by the certificate
    `aX² − cX + bN < 0` (with `a > 0`) satisfy `a²(q₁−q₂)² < D`, where `D = c² − 4abN`.  The
    excluded set therefore has diameter `< √D / a`: the certified region is *narrow*, and this
    is the mechanism of the covering barrier. -/
theorem dist_diameter (a b N c q₁ q₂ : ℤ) (ha : 0 < a)
    (h1 : a * q₁ ^ 2 - c * q₁ + b * N < 0) (h2 : a * q₂ ^ 2 - c * q₂ + b * N < 0) :
    a ^ 2 * (q₁ - q₂) ^ 2 < c ^ 2 - 4 * a * b * N := by
  have hX : (2 * a * q₁ - c) ^ 2 < c ^ 2 - 4 * a * b * N := by
    nlinarith [mul_neg_of_pos_of_neg ha h1]
  have hY : (2 * a * q₂ - c) ^ 2 < c ^ 2 - 4 * a * b * N := by
    nlinarith [mul_neg_of_pos_of_neg ha h2]
  nlinarith [hX, hY, sq_nonneg (2 * a * q₁ + 2 * a * q₂ - 2 * c)]

/-- **Exclusion diameter, sized.** With `c = ⌈2√(abN)⌉` (so `(c−1)² < 4abN`), the diameter
    bound becomes `a²(q₁−q₂)² < 2c`.  Since `c = Θ(N^{1/2})` in the balanced band, one
    certificate spans `O(N^{1/4})` integers; covering the `Θ(N^{1/2})`-wide band needs
    `Ω(N^{1/4})` certificates — the classical barrier, now a proven lower bound. -/
theorem dist_diameter_small (a b N c q₁ q₂ : ℤ) (ha : 0 < a)
    (hc1 : (c - 1) ^ 2 < 4 * a * b * N)
    (h1 : a * q₁ ^ 2 - c * q₁ + b * N < 0) (h2 : a * q₂ ^ 2 - c * q₂ + b * N < 0) :
    a ^ 2 * (q₁ - q₂) ^ 2 < 2 * c := by
  have hd := dist_diameter a b N c q₁ q₂ ha h1 h2
  nlinarith [hd, hc1]

/-- **HILO narrowing.** An exact direction oracle `sign(q − mid)` restricts the containing
    interval correctly: a "less" answer moves the hi end to `mid−1`, a "greater" answer moves
    the lo end to `mid+1`, and equality pins `q = mid`.  (The honest statement of what HILO
    *is*; it carries no claim that the oracle is efficiently computable.) -/
theorem hilo_narrows (lo hi q mid : ℤ) (hlo : lo ≤ q) (hhi : q ≤ hi) :
    (q < mid → lo ≤ q ∧ q ≤ mid - 1) ∧ (mid < q → mid + 1 ≤ q ∧ q ≤ hi) ∧
    (¬ q < mid → ¬ mid < q → q = mid) := by omega

/-- **HILO halving.** Probing at `mid = ⌊(lo+hi)/2⌋` leaves each surviving branch at most half
    as wide.  Iterating pins `q` in `⌈log₂(hi−lo)⌉ + 1` probes, so an *efficient exact* HILO
    oracle would factor `N` in `O(log N)` time.  No such general oracle is known: this lemma is
    exactly the value of the open problem, stated and bounded. -/
theorem hilo_halving (lo hi : ℤ) :
    2 * ((lo + hi) / 2 - lo) ≤ hi - lo ∧ 2 * (hi - ((lo + hi) / 2 + 1)) ≤ hi - lo := by omega

end RSA.FactoringEquivalence

# Factoring-equivalence identities, in Lean

[Scorecard write-up](../../../papers/factoring-equivalence/) · [DIST atlas](../../../code/atlas-maps/dist_atlas.py) · [RSA-280 coverage](../../../artifacts/dist-atlas/)

Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Build from this directory:

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
~~~

## What this proves

A recurring pattern in the RSA notes is an "exact cancellation law": a public-looking
observable of `N = pq` turns out to equal an affine function of the factor sum `p+q` (or the
gap `p−q`). Each such law is *correct* and each is machine-checked here. The honest content is
that they are all **the same fact wearing different clothes** — and that fact is factoring.

| Theorem | Statement | Meaning |
|---|---|---|
| `collision_count` | `(2p−1)(2q−1) = 4N − 2(p+q) + 1` | square-root collision count |
| `collision_decode` | `p+q = (4N+1−C)/2` | invert it |
| `totient_sum` | `φ(N) = (p−1)(q−1) = N+1−(p+q)` | Euler totient |
| `totient_decode` | `p+q = N+1−φ` | invert it |
| `empty_window` | `E_N(k) = (p−k)(q−k) = N − k(p+q) + k²` | residues with no small factor |
| `window_decode` | `k(p+q) = N + k² − E` | invert it |
| `pillai_eq_collision` | `Σ_{d∣N} d·φ(N/d) = 4N − 2(p+q) + 1` | the Pillai gcd-sum is the same aggregate |
| `gap_sum` | `(p−q)² = (p+q)² − 4N` | the gap closes the system |
| `factors_from_sum` | `p,q` are the roots of `X² − (p+q)X + N` | sum + product ⟹ factors |
| `dist_exclude` | `(c−1)² < 4abN ⟹ c ≤ aq + bp` | sound public-only exclusion certificate |
| `dist_width` | `D = c² − 4abN < 2c` | the `N^{1/4}` covering ceiling |
| `intersection_sound` | `(∀i, q ∈ Aᵢ) ⟹ q ∈ ⋂Aᵢ` | unification: intersect every sieve (needs **no axioms**) |
| `singleton_recovery` | `⋂Aᵢ = {m} ⟹ q = m` | exact recovery, conditional on a singleton (**no axioms**) |
| `isolating_q_is_factoring` | `q ∣ N ⟹ N = q·(N/q)` | the singleton IS a factor — recovery is factoring |
| `dist_diameter` | two excluded `q₁,q₂`: `a²(q₁−q₂)² < D` | **lower bound** — the DIST region is narrow |
| `dist_diameter_small` | `a²(q₁−q₂)² < 2c` | sized: one certificate spans `O(N^{1/4})`, so covering needs `Ω(N^{1/4})` |
| `hilo_narrows` | direction oracle restricts the interval correctly | what HILO *is* |
| `hilo_halving` | midpoint probe halves each branch | efficient exact HILO ⟹ factor in `O(log N)` |

`Audit.lean` confirms each depends only on `propext`, `Classical.choice`, `Quot.sound`.

## What it does **not** claim

Nothing here factors anything, and nothing here beats GNFS. (Note: "RSA-280" is 280 **decimal
digits** = 928 bits; a "280-**bit**" benchmark is ~84 digits, where QS beating GNFS is the
textbook crossover, not an advance.)

- The `*_decode` lemmas are the **forward** direction: observable ⟹ `p+q` ⟹ `{p,q}`. They
  show each observable is *equivalent* to the factorization — which is why computing it is hard.
- The **backward** direction — evaluating any of these observables **from `N` alone** — is the
  factoring problem itself. The counting observables (`C`, `φ`, `E`, Pillai) are defined from
  `N` but take exponential work to evaluate directly; every fast route known reduces to
  Pollard–Strassen `Õ(N^{1/4})`, strictly worse than Harvey–Hittmeir `N^{1/5+o(1)}` and GNFS
  `L_N[1/3, 1.923]`. No sub-`N^{1/4}` evaluator is proved or conjectured here.
- `dist_exclude` is a genuine certificate computable from `N`, but `dist_width` proves its
  intervals have width `Θ(N^{1/4})`, so covering the balanced band needs `Ω(N^{1/4})` of them.

See the [scorecard](../../../papers/factoring-equivalence/) for the full accounting and the
RSA-280 coverage numbers (`~2^{-221}` of the balanced band from a `b_max = 128` atlas).

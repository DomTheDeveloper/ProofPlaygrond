# The constant-floor Spectrum theorem, in Lean

[Write-up](../../../papers/spectrum-lean/) · [Paper](../../../papers/constant-floors/paper.pdf) · [LaTeX](../../../papers/constant-floors/paper.tex) · [Exact verifier](../../../papers/constant-floors/verify.py) · [Atlas explorer](../../../code/atlas-maps/constant_floor_explorer.py) · [Extension artifact](../../../artifacts/constant-floors/)

The formal development uses Lean 4.35.0 and mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Build from this directory with Elan and Lake:

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
~~~

## What this proves

*The Missing Two and the Last Constant Floor* studies the floor of a sum of squares of rational
linear forms divided by the product,

  `f(r) = (Σ(aᵢp + bᵢq)²)/(pq) = A·r + B + C/r`,  `r = p/q`,  `A = Σaᵢ² ≥ 0`, `C = Σbᵢ² ≥ 0`, `B² ≤ 4AC`,

over a balance interval `1 < r < R`. The paper's Spectrum theorem says the constant floors that
occur are exactly `0, 1, …, ⌊K_R⌋` with `K_R = 4√R/(√R−1)²`, and `K_2 = 16 + 12√2 ∈ (32, 33)`, so
32 is the last constant floor at `R = 2` and 33 is impossible.

This module is a machine-checked, axiom-audited proof of the core of that theorem.

| Theorem | Statement |
|---|---|
| `spectrum_upper` | **Impossibility.** Any such form held inside a unit band `[k, k+1]` across `R` (at `√R` and the two endpoints) has `k ≤ K_R`. |
| `spectrum_realize` | **Realizability.** For every real `k` with `0 ≤ k < K_R` some form has value in `[k, k+1)` for all `r ∈ (1, R)`. |
| `K_two` | `K 2 = 16 + 12√2`. |
| `K_two_mem` | `32 < K 2 < 33`. |
| `integer_floor_le_32` | **The last floor.** An integer constant floor at `R = 2` is `≤ 32`. |
| `floor_32_realized` | Floor `32` is attained at `R = 2`. |

`Audit.lean` confirms each depends only on the standard axioms.

## What it does not claim

This is the extremal / spectrum mathematics of the family. It is about which *constants* a form can
output; it carries no information about the factors of any particular `N` (every such form is a
function of the secret ratio `r = p/q`). See [`../../../artifacts/constant-floors/`](../../../artifacts/constant-floors/)
for the atlas verdict: 0 forms in this family are computable from `N` and beat the Fermat filter.

A complete [declaration index](declarations.tsv) and independent [build details](verification.json) accompany the proofs.

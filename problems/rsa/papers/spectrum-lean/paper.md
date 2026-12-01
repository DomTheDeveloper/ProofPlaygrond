# The Constant-Floor Spectrum, Machine-Checked

**A kernel-checked proof of the last constant floor, in Lean 4**

@domthedeveloper · December 1, 2026

## Abstract

The companion paper *The Missing Two and the Last Constant Floor* classifies, for a semiprime `N = pq` with factor ratio `r = p/q` restricted to a balance interval `1 < r < R`, the integer constants attainable as `⌊F⌋` where `F = (Σᵢ(aᵢp + bᵢq)²)/(pq)`. The attainable floors are exactly `0, 1, …, ⌊K_R⌋` with `K_R = 4√R/(√R − 1)²`; at `R = 2`, `K_2 = 16 + 12√2 ∈ (32, 33)`, so 32 is the last constant floor and 33 is impossible. This note records a complete **machine-checked** proof of that spectrum in Lean 4 with mathlib. We prove the impossibility half (a unit band forces `k ≤ K_R`) from a single endpoint identity and one application of AM–GM, and the realizability half by an explicit one-parameter family of single squares. The development compiles against Lean 4.35.0 and mathlib `56a0058`; an axiom audit confirms every theorem depends only on `propext`, `Classical.choice`, `Quot.sound`. Scope is explicit: the result is about which *constants* the family outputs and gives **no** information about the factors of any particular `N`, because every form is a function of the secret ratio `r = p/q`.

## 1. The family and the theorem

For rational pairs `(aᵢ, bᵢ)`, with `r = p/q`,

$$F(p,q)=\frac{\sum_i(a_ip+b_iq)^2}{pq}=f(r),\qquad f(r)=Ar+B+\frac{C}{r},$$

where `A = Σaᵢ² ≥ 0`, `B = 2Σaᵢbᵢ`, `C = Σbᵢ² ≥ 0`, and `B² ≤ 4AC` (Cauchy–Schwarz). `f` is **scale-free**: it depends only on `r`. It has *constant floor* `k` on the balance interval if `k ≤ f(r) < k+1` for all `r ∈ (1, R)`.

> **Theorem (Spectrum).** For real `R > 1` with `K_R = 4√R/(√R − 1)²`, the constant floors attained on `1 < r < R` are precisely `0, 1, …, ⌊K_R⌋`. In particular `K_2 = 16 + 12√2 ∈ (32, 33)`, so the floors at `R = 2` are exactly `0` through `32`.

## 2. Impossibility: a unit band forces `k ≤ K_R`

Let `t = √R` (so `t > 1`, `t² = R`) and `V = At + C/t ≥ 0`.

**Endpoint identity.** `f(1) + f(R) − 2f(t) = (t−1)²·V/t`. *(Substitute `R = t²`: the `A`-coefficient is `1+t²−2t = (t−1)²`, the `C`-coefficient is `1 + t⁻² − 2t⁻¹ = (t−1)²/t²`; the `B` terms cancel; the sum is `(t−1)²(A + C/t²) = (t−1)²V/t`.)*

**AM–GM.** `B ≤ V`, since `(At + C/t)² ≥ 4AC ≥ B²` and `At + C/t ≥ 0`; hence `f(t) = V + B ≤ 2V`.

**Proof.** With constant floor `k`: `t = √R ∈ (1,R)` gives `f(t) ≥ k`, and `f(1), f(R) ≤ k+1`. So

$$\frac{(t-1)^2}{t}V = f(1)+f(R)-2f(t) \le 2(k+1)-2k = 2,$$

giving `V ≤ 2t/(t−1)²`, and then `k ≤ f(t) ≤ 2V ≤ 4t/(t−1)² = K_R`. ∎

At `R = 2`: `K_2 = 4√2/(3−2√2) = 4√2(3+2√2) = 16 + 12√2`, and `4/3 < √2 < 17/12` (as `16/9 < 2 < 289/144`) gives `32 < K_2 < 33`. So an integer constant floor at `R = 2` has `k ≤ 32`.

## 3. Realizability: every floor below `K_R` is attained

Fix `0 ≤ k < K_R`. The interval `(k/(4t), (k+1)/(1+t)²)` is nonempty — clearing denominators, `k/(4t) < (k+1)/(1+t)²` is equivalent to `k(t−1)² < 4t`, i.e. `k < K_R`. Pick `c` inside it (`c > 0`) and take the single square `A = c, B = 2tc, C = t²c` (so `B² = 4AC`), giving `f(r) = cr + 2tc + t²c/r`.

- **Lower:** `f(r) − 4tc = c(r−t)²/r ≥ 0`, so `f(r) ≥ 4tc > k`.
- **Upper:** for `1 < r < R = t²`, `f(r) − (1+t)²c = c(r−1)(r−t²)/r < 0`, so `f(r) < (1+t)²c < k+1`.

Hence the form has constant floor `k`. For `R = 2, k = 32` the explicit integer form `(157p+222q)²/(66²pq)` realizes 32 directly.

## 4. The Lean development

Formalized in Lean 4 (`v4.35.0`) against mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, in the library `RSA.Spectrum`. Two definitions:

```lean
noncomputable def f (A B C r : ℝ) : ℝ := A * r + B + C / r
noncomputable def K (R : ℝ) : ℝ := 4 * Real.sqrt R / (Real.sqrt R - 1) ^ 2
```

The six public theorems:

```lean
theorem spectrum_upper (A B C R k : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hB : B ^ 2 ≤ 4 * A * C) (hR : 1 < R) (hlow : k ≤ f A B C (Real.sqrt R))
    (he1 : f A B C 1 ≤ k + 1) (heR : f A B C R ≤ k + 1) : k ≤ K R

theorem spectrum_realize (R k : ℝ) (hR : 1 < R) (hk : 0 ≤ k) (hkK : k < K R) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ B ^ 2 ≤ 4 * A * C ∧
      ∀ r : ℝ, 1 < r → r < R → k ≤ f A B C r ∧ f A B C r < k + 1

theorem K_two : K 2 = 16 + 12 * Real.sqrt 2
theorem K_two_mem : (32 : ℝ) < K 2 ∧ K 2 < 33

theorem integer_floor_le_32 (A B C : ℝ) (k : ℤ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hB : B ^ 2 ≤ 4 * A * C) (hlow : (k : ℝ) ≤ f A B C (Real.sqrt 2))
    (he1 : f A B C 1 ≤ (k : ℝ) + 1) (heR : f A B C 2 ≤ (k : ℝ) + 1) : k ≤ 32

theorem floor_32_realized :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ B ^ 2 ≤ 4 * A * C ∧
      ∀ r : ℝ, 1 < r → r < 2 → (32 : ℝ) ≤ f A B C r ∧ f A B C r < 33
```

`spectrum_upper` is §2: set `t = √R`; prove the endpoint identity by `field_simp; ring` after substituting `R = t²`; route AM–GM through `B² ≤ V²` via `sq_nonneg (A*t - C/t)` (avoiding a degenerate `A = 0` split); close with `nlinarith`. `spectrum_realize` is §3: pick `c` with `exists_between`; both band inequalities reduce to the two displayed factorizations (`field_simp; ring`) plus sign analysis. The corollaries combine these with `K_two_mem`.

The three independent lemmas were proved by parallel agents against a shared, pre-typechecked interface, then assembled with the corollaries. The library builds with `lake build`, and `Audit.lean` prints for each theorem `depends on axioms: [propext, Classical.choice, Quot.sound]` — no `sorry`, no `native_decide`.

## 5. What the theorem does and does not give

It is an extremal statement about scale-free invariants: the exact set of integer constants the family emits on a balance interval, governed by `K_R`. It is **not** about factoring. Every `f` is a function of `r = p/q` — the factoring secret. A constant-floor form returns the same value on both sides of the midpoint (no locating information); a non-constant form can't be evaluated from `N` without `r`. The only part of the family computable from `N` is `N mod 576`, which reproduces the ordinary Fermat mod-144 midpoint filter. The atlas records this: the forms are gated quantities and the leakage/crossing audits are unchanged.

## Reproduction

```sh
# problems/rsa/lean/projects/constant-floor-spectrum
lake exe cache get
lake build
lake env lean Audit.lean    # prints the per-theorem axiom lists
```

## Notes

The mathematics is from *The Missing Two and the Last Constant Floor* (`problems/rsa/papers/constant-floors`); the contribution here is the complete kernel-checked Lean proof and this account of it. The Lean development and this write-up were carried out with Claude Code.

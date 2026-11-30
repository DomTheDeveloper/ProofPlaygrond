module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.Linarith

/-! Squared energies over the rationals cover integral Gram matrices and
rational orthogonal projections. The finite set consists of occupied blocks. -/
@[expose] public section

namespace LatticeSupport

theorem support_bound {ι : Type*} (S : Finset ι) (energy : ι → ℚ)
    {U C Q : ℚ} (block : ∀ j ∈ S, U ≤ energy j)
    (domination : ∑ j ∈ S, energy j ≤ C * Q) :
    (S.card : ℚ) * U ≤ C * Q := by
  calc
    (S.card : ℚ) * U = ∑ _j ∈ S, U := by simp
    _ ≤ ∑ j ∈ S, energy j := Finset.sum_le_sum block
    _ ≤ _ := domination

/-- Exactness for a vector-valued search domain. The candidate comparison
is required only on supports that were actually searched. -/
theorem exact_by_support {ι X : Type*} (S : X → Finset ι)
    (energy : X → ι → ℚ) (Q : X → ℚ) (valid : X → Prop)
    {h : ℕ} {C U V : ℚ} (hC : 0 < C) (hU : 0 ≤ U)
    (block : ∀ x, valid x → ∀ j ∈ S x, U ≤ energy x j)
    (domination : ∀ x, valid x → ∑ j ∈ S x, energy x j ≤ C * Q x)
    (searched : ∀ x, valid x → (S x).card ≤ h → V ≤ Q x)
    (threshold : C * V ≤ ((h : ℚ) + 1) * U) :
    ∀ x, valid x → V ≤ Q x := by
  intro x hx
  by_cases hs : (S x).card ≤ h
  · exact searched x hx hs
  · have hc : h + 1 ≤ (S x).card := by omega
    have hr : (h : ℚ) + 1 ≤ ((S x).card : ℚ) := by exact_mod_cast hc
    exact (mul_le_mul_iff_right₀ hC).mp
      (threshold.trans ((mul_le_mul_of_nonneg_right hr hU).trans
        (support_bound _ _ (block x hx) (domination x hx))))

theorem strict_competitor {ι : Type*} (S : Finset ι) (energy : ι → ℚ)
    {U Q : ℚ} {H : ℕ} (hU : 0 < U) (block : ∀ j ∈ S, U ≤ energy j)
    (total : ∑ j ∈ S, energy j ≤ Q) (beats : Q < (H : ℚ)^2 * U) :
    S.card < H^2 := by
  have h := support_bound S energy (C := 1) block (by simpa using total)
  have hs : (S.card : ℚ) < (H : ℚ)^2 :=
    (mul_lt_mul_iff_left₀ hU).mp (lt_of_le_of_lt (by simpa using h) beats)
  exact_mod_cast hs

end LatticeSupport

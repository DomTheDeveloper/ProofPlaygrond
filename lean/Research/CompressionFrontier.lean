import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact exponent frontier for the conditional collision-family budget

Author: Dom the Developer

For r = N^a and B = N^b, the displayed four-term budget in
`problems/rsa/papers/batched-evaluation/frontier_proposition.tex` has
exponents (1-a)/4, theta*a, b, and 1/2-b-a/2.

This file proves the exact minimax exponent theta/(4*theta+1), including
the small-factor term. It also proves the sharp compression threshold for
a requested exponent. These are algebraic theorems about the specified
cost model. They neither construct the assumed compressed procedure nor
give a lower bound for arbitrary factoring algorithms. Setup, order
construction, and every other omitted cost must still be charged.
-/

noncomputable section

namespace Research.CompressionFrontier

/-- The optimum exponent in the stated model. -/
def optimum (theta : ℝ) : ℝ := theta / (4 * theta + 1)

/-- The dominant exponent of all four displayed input-dependent terms. -/
def budgetExponent (theta a b : ℝ) : ℝ :=
  max ((1 - a) / 4) (max (theta * a) (max b ((1 : ℝ) / 2 - b - a / 2)))

/-- The trial stage and the compressed-family stage already enforce the frontier. -/
theorem lower_bound_from_trial {theta a c : ℝ} (htheta : 0 < theta)
    (htrial : (1 - a) / 4 ≤ c) (hcompressed : theta * a ≤ c) :
    optimum theta ≤ c := by
  have hden : 0 < 4 * theta + 1 := by linarith
  unfold optimum
  apply (div_le_iff₀ hden).mpr
  have hscaled := mul_le_mul_of_nonneg_left
    (show 1 - a ≤ 4 * c by linarith) htheta.le
  nlinarith

/-- The other three terms enforce the same frontier independently of the trial term. -/
theorem lower_bound_from_collision {theta a b c : ℝ} (htheta : 0 < theta)
    (hcompressed : theta * a ≤ c) (hbaby : b ≤ c)
    (hcollision : (1 : ℝ) / 2 - b - a / 2 ≤ c) :
    optimum theta ≤ c := by
  have hden : 0 < 4 * theta + 1 := by linarith
  unfold optimum
  apply (div_le_iff₀ hden).mpr
  have hscaled := mul_le_mul_of_nonneg_left
    (show 1 ≤ 4 * c + a by linarith) htheta.le
  nlinarith

/-- No parameter choice lowers this particular exponent budget below the frontier. -/
theorem optimum_le_budget {theta : ℝ} (htheta : 0 < theta) (a b : ℝ) :
    optimum theta ≤ budgetExponent theta a b := by
  apply lower_bound_from_trial htheta
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)

/-- The proposed balanced pair makes the small-factor exponent equal to the frontier. -/
theorem balanced_trial {theta : ℝ} (htheta : 0 < theta) :
    (1 - 1 / (4 * theta + 1)) / 4 = optimum theta := by
  have hden : 4 * theta + 1 ≠ 0 := ne_of_gt (by linarith)
  unfold optimum
  field_simp
  ring

/-- At the same pair, the compressed-family exponent is the frontier. -/
theorem balanced_compressed (theta : ℝ) :
    theta * (1 / (4 * theta + 1)) = optimum theta := by
  simp [optimum, div_eq_mul_inv]

/-- At the same pair, the collision exponent is the frontier. -/
theorem balanced_collision {theta : ℝ} (htheta : 0 < theta) :
    (1 : ℝ) / 2 - optimum theta - (1 / (4 * theta + 1)) / 2 =
      optimum theta := by
  have hden : 4 * theta + 1 ≠ 0 := ne_of_gt (by linarith)
  unfold optimum
  field_simp
  ring

/-- Exact attainment, with all four terms included. -/
theorem balanced_budget {theta : ℝ} (htheta : 0 < theta) :
    budgetExponent theta (1 / (4 * theta + 1)) (optimum theta) =
      optimum theta := by
  unfold budgetExponent
  rw [balanced_trial htheta, balanced_compressed, balanced_collision htheta]
  simp

/-- The algebraic minimax problem has this attained value. -/
theorem exact_minimax {theta : ℝ} (htheta : 0 < theta) :
    (∀ a b, optimum theta ≤ budgetExponent theta a b) ∧
      ∃ a b, budgetExponent theta a b = optimum theta := by
  exact ⟨optimum_le_budget htheta,
    ⟨1 / (4 * theta + 1), optimum theta, balanced_budget htheta⟩⟩

/-- For a target below one quarter, this is the exact required compression exponent. -/
theorem target_threshold {theta c : ℝ} (htheta : 0 < theta) (hc : c < 1 / 4) :
    optimum theta ≤ c ↔ theta ≤ c / (1 - 4 * c) := by
  have hden : 0 < 4 * theta + 1 := by linarith
  have htarget : 0 < 1 - 4 * c := by linarith
  rw [optimum, div_le_iff₀ hden, le_div_iff₀ htarget]
  constructor <;> intro h <;> nlinarith

/-- A smaller positive compression exponent strictly improves the model's optimum. -/
theorem optimum_strictMono {theta eta : ℝ} (htheta : 0 < theta) (heta : theta < eta) :
    optimum theta < optimum eta := by
  have hdtheta : 0 < 4 * theta + 1 := by linarith
  have hdeta : 0 < 4 * eta + 1 := by linarith
  rw [optimum, optimum, div_lt_div_iff₀ hdtheta hdeta]
  nlinarith

theorem uncompressed_frontier : optimum 1 = 1 / 5 := by norm_num [optimum]
theorem square_root_frontier : optimum (1 / 2) = 1 / 6 := by norm_num [optimum]
theorem quarter_power_frontier : optimum (1 / 4) = 1 / 8 := by norm_num [optimum]
theorem eighth_power_frontier : optimum (1 / 8) = 1 / 12 := by norm_num [optimum]

/-- In particular, a sixth-root model target is exactly the square-root compression target. -/
theorem sixth_root_iff {theta : ℝ} (htheta : 0 < theta) :
    optimum theta ≤ 1 / 6 ↔ theta ≤ 1 / 2 := by
  have h := target_threshold htheta (by norm_num : (1 / 6 : ℝ) < 1 / 4)
  norm_num at h
  exact h

end Research.CompressionFrontier

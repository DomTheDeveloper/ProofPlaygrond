import Research.CompressionFrontier

/-!
# Stability and setup costs at the compression frontier

Author: Dom the Developer

These results concern the four-term exponent budget, not lower bounds on
factoring itself. They identify the unique optimal parameter schedule, quantify
how close a nearly optimal schedule must be, and retain a separate setup charge.
An efficient complete compressed-family procedure remains an open obligation.
-/

noncomputable section
namespace Research.CompressionFrontier

theorem budget_le_iff (theta a b c : ℝ) :
    budgetExponent theta a b ≤ c ↔
      (1 - a) / 4 ≤ c ∧ theta * a ≤ c ∧ b ≤ c ∧
        (1 : ℝ) / 2 - b - a / 2 ≤ c := by
  simp [budgetExponent]

/-- Near-optimal schedules must keep the family exponent in this interval. -/
theorem near_optimal_family {theta a b delta : ℝ} (htheta : 0 < theta)
    (hbudget : budgetExponent theta a b ≤ optimum theta + delta) :
    1 / (4 * theta + 1) - 4 * delta ≤ a ∧
      a ≤ 1 / (4 * theta + 1) + delta / theta := by
  obtain ⟨htrial, hcompressed, _, _⟩ := (budget_le_iff _ _ _ _).mp hbudget
  have trial := balanced_trial htheta
  have compressed := balanced_compressed theta
  have cancel : theta * (delta / theta) = delta := by
    field_simp [ne_of_gt htheta]
  constructor
  · linarith
  · by_contra h
    have scaled := mul_lt_mul_of_pos_left (lt_of_not_ge h) htheta
    nlinarith

/-- The baby exponent must also stay near its balanced value. -/
theorem near_optimal_baby {theta a b delta : ℝ} (htheta : 0 < theta)
    (hbudget : budgetExponent theta a b ≤ optimum theta + delta) :
    optimum theta - delta - (delta / theta) / 2 ≤ b ∧
      b ≤ optimum theta + delta := by
  obtain ⟨_, _, hbaby, hcollision⟩ := (budget_le_iff _ _ _ _).mp hbudget
  have family := (near_optimal_family htheta hbudget).2
  have balanced := balanced_collision htheta
  constructor
  · linarith
  · exact hbaby

/-- The real exponent model has exactly one optimal pair. -/
theorem unique_optimizer {theta a b : ℝ} (htheta : 0 < theta)
    (hbudget : budgetExponent theta a b = optimum theta) :
    a = 1 / (4 * theta + 1) ∧ b = optimum theta := by
  have hle : budgetExponent theta a b ≤ optimum theta + 0 := by
    simp [hbudget]
  have family := near_optimal_family htheta hle
  have baby := near_optimal_baby htheta hle
  simp only [mul_zero, sub_zero, zero_div, add_zero] at family baby
  exact ⟨le_antisymm family.2 family.1, le_antisymm baby.2 baby.1⟩

/-- The separately justified setup/order exponent is retained. -/
def totalExponent (setup theta a b : ℝ) : ℝ :=
  max setup (budgetExponent theta a b)

theorem setup_lower_bound {theta : ℝ} (htheta : 0 < theta)
    (setup a b : ℝ) :
    max setup (optimum theta) ≤ totalExponent setup theta a b := by
  exact max_le_max_left setup (optimum_le_budget htheta a b)

theorem balanced_total {theta : ℝ} (htheta : 0 < theta) (setup : ℝ) :
    totalExponent setup theta (1 / (4 * theta + 1)) (optimum theta) =
      max setup (optimum theta) := by
  unfold totalExponent
  rw [balanced_budget htheta]

/-- Feasibility accounts for setup as well as the collision model. -/
theorem total_target_iff {theta setup c : ℝ} (htheta : 0 < theta) :
    (∃ a b, totalExponent setup theta a b ≤ c) ↔
      setup ≤ c ∧ optimum theta ≤ c := by
  constructor
  · rintro ⟨a, b, h⟩
    exact max_le_iff.mp ((setup_lower_bound htheta setup a b).trans h)
  · intro h
    refine ⟨1 / (4 * theta + 1), optimum theta, ?_⟩
    rw [balanced_total htheta]
    exact max_le_iff.mpr h

theorem total_compression_threshold {theta setup c : ℝ} (htheta : 0 < theta)
    (hc : c < 1 / 4) :
    (∃ a b, totalExponent setup theta a b ≤ c) ↔
      setup ≤ c ∧ theta ≤ c / (1 - 4 * c) := by
  rw [total_target_iff htheta, target_threshold htheta hc]

/-- A finite requirement for size-dependent small target exponents.
Uniform algorithms and hidden constants require separate proofs. -/
theorem small_target_requires_small_compression {theta c : ℝ}
    (htheta : 0 < theta) (hc : c ≤ 1 / 8)
    (htarget : optimum theta ≤ c) : theta ≤ 2 * c := by
  have hden : 0 < 4 * theta + 1 := by linarith
  have h := (div_le_iff₀ hden).mp htarget
  have hscaled := mul_le_mul_of_nonneg_right hc htheta.le
  nlinarith

/-- The requested hundredth-root target needs a 1/96 family exponent in this
model. This is an exact algebraic threshold, not an achieved algorithm. -/
theorem hundredth_root_iff {theta : ℝ} (htheta : 0 < theta) :
    optimum theta ≤ 1 / 100 ↔ theta ≤ 1 / 96 := by
  have h := target_threshold htheta (by norm_num : (1 / 100 : ℝ) < 1 / 4)
  norm_num at h
  exact h

end Research.CompressionFrontier

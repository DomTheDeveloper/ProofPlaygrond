import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real-variable comparison of a discrete twelve-fold schedule with its exact logarithmic rate. -/
namespace Factoring.Convergence

noncomputable def gamma : ℝ := Real.log (12 / 11 : ℝ) / Real.log 12

theorem gamma_pos : 0 < gamma :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem twelve_rpow_gamma : (12 : ℝ) ^ gamma = 12 / 11 := by
  rw [Real.rpow_def_of_pos (by norm_num), gamma]
  have h : Real.log 12 ≠ 0 := (Real.log_pos (by norm_num : 1 < (12:ℝ))).ne'
  rw [show Real.log 12 * (Real.log (12 / 11 : ℝ) / Real.log 12) =
    Real.log (12 / 11 : ℝ) by field_simp, Real.exp_log (by norm_num)]

private theorem power_cancels (r : ℕ) :
    (11 / 12 : ℝ) ^ r * ((12 : ℝ)^r) ^ gamma = 1 := by
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (r : ℝ),
      Real.rpow_mul_natCast (by norm_num), twelve_rpow_gamma, ← mul_pow]
  norm_num

/-- A rounding interval of one level loses at most one inverse contraction factor. -/
theorem scheduleSandwich (r : ℕ) {u : ℝ} (lo : (12 : ℝ)^r ≤ u)
    (hi : u < (12 : ℝ)^(r+1)) :
    1 ≤ (11 / 12 : ℝ)^r * u^gamma ∧ (11 / 12 : ℝ)^r * u^gamma < 12 / 11 := by
  constructor
  · rw [← power_cancels r]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) lo gamma_pos.le) (by positivity)
  · have hun : 0 ≤ u := (show 0 ≤ (12:ℝ)^r by positivity).trans lo
    have ht := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hun hi gamma_pos) (show 0 < (11/12:ℝ)^r by positivity)
    calc _ < _ := ht
         _ = 12 / 11 := by
            rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num), ← mul_assoc,
                power_cancels, one_mul, twelve_rpow_gamma]

theorem normalizeLog (r : ℕ) {x A : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A)
    (h : x ≤ A * (12 : ℝ)^r) :
    (11 / 12 : ℝ)^r * x^gamma ≤ A^gamma := by
  have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h gamma_pos.le)
    (show 0 ≤ (11 / 12 : ℝ)^r by positivity)
  calc _ ≤ _ := h1
       _ = A^gamma := by
         rw [Real.mul_rpow hA (by positivity), mul_left_comm, power_cancels, mul_one]

end Factoring.Convergence

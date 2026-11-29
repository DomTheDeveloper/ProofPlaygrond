import SharpLog
import Mathlib.Data.Nat.Log

/-! A restriction applying to every grid schedule that at least squares its group count. -/

namespace Factoring.Convergence

noncomputable def ceilingGamma : ℝ := Real.log (12/11:ℝ) / Real.log 2

theorem squaringLower (K : ℕ → ℕ) (start : 2 ≤ K 0)
    (step : ∀ j, K j ^ 2 ≤ K (j+1)) (r : ℕ) : (2:ℕ)^(2^r) ≤ K r := by
  induction r with
  | zero => simpa using start
  | succ j ih =>
    rw [pow_succ 2 j, pow_mul]
    exact (Nat.pow_le_pow_left ih 2).trans (step j)

/-- Any explicit terminal width with at least the per-level retained fraction 11/12
    satisfies this lower bound, even with ideal coloring and only K_r ≤ b required. -/
theorem gridBarrier (K : ℕ → ℕ) (start : 2 ≤ K 0) (step : ∀ j, K j ^ 2 ≤ K (j+1))
    (r b : ℕ) (budget : K r ≤ b) {w c : ℝ} (hc : 0 ≤ c)
    (width : c * b * (11/12:ℝ)^r ≤ w) :
    2^r ≤ Nat.log 2 b ∧ c*b ≤ w*(Nat.log 2 b : ℝ)^ceilingGamma := by
  have depth := Nat.le_log_of_pow_le (by decide : 1 < 2) ((squaringLower K start step r).trans budget)
  refine ⟨depth,?_⟩
  have hbase : (2:ℝ)^r ≤ (Nat.log 2 b : ℝ) := by exact_mod_cast depth
  have hp : 0 < ceilingGamma := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have eid : (2:ℝ)^ceilingGamma = 12/11 := by
    rw [Real.rpow_def_of_pos (by norm_num), ceilingGamma]
    have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : 1 < (2:ℝ))).ne'
    rw [show Real.log 2 * (Real.log (12 / 11 : ℝ) / Real.log 2) =
        Real.log (12 / 11 : ℝ) by field_simp, Real.exp_log (by norm_num)]
  have cancel : (11/12:ℝ)^r * ((2:ℝ)^r)^ceilingGamma = 1 := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (r:ℝ), Real.rpow_mul_natCast (by norm_num),
        eid, ← mul_pow]
    norm_num
  have hpower := Real.rpow_le_rpow (by positivity) hbase hp.le
  have h := mul_le_mul_of_nonneg_left hpower (show 0 ≤ (11/12:ℝ)^r by positivity)
  rw [cancel] at h
  have cb : 0 ≤ c*(b:ℝ) := mul_nonneg hc (by positivity)
  have u : 0 ≤ (Nat.log 2 b : ℝ)^ceilingGamma := Real.rpow_nonneg (by positivity) _
  have hscaled := mul_le_mul_of_nonneg_left h cb
  have hwidth := mul_le_mul_of_nonneg_right width u
  nlinarith only [hscaled,hwidth]

#print axioms Factoring.Convergence.gridBarrier
end Factoring.Convergence

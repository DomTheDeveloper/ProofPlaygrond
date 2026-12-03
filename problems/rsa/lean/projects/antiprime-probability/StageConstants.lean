import Mathlib.Tactic.NormNum

/-! Rational inequalities used to make the fixed-width analytic exponent explicit. -/
namespace Antiprime.StageConstants

theorem fixed_width_parameters :
    let c : ℚ := 7/5
    let ε : ℚ := 1/250
    let u := 1 - 2*ε
    let δ : ℚ := 1/65536
    1 < c ∧ c^2 < 2 ∧ 8/9 ≤ u ∧ u < 1 ∧ 0 < δ ∧ δ < 1/4 ∧
    8*c/(c-1)*(1/u-1) = 7/31 ∧ 7/31 < (1/4 : ℚ) ∧
    ε/(4*(1-ε)) = 1/996 ∧
    4*c/((c-1)*(1/2-δ))*(2*δ) = 56/65534 ∧
    56/65534 < (1/996 : ℚ) ∧ δ/2 = 1/131072 := by
  norm_num

end Antiprime.StageConstants

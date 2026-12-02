import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Derivative-free version of the curvature argument for integer lines. -/
namespace SemiprimeBatches

theorem lineDeterminant (a b u v i j : ℝ) :
    (a+i*u)*(b+j*v)-(a+j*u)*(b+i*v)=(j-i)*(a*v-b*u) := by ring

/-- A and B are the two cross-corner square roots. M and C are the
interior geometric mean and the interpolated endpoint geometric mean.
The identity follows by expanding the corresponding square roots. -/
theorem chordIdentity (u v w z l : ℝ) :
    (l*u^2+(1-l)*w^2)*(l*v^2+(1-l)*z^2)-
       (l*u*v+(1-l)*w*z)^2=l*(1-l)*(u*z-w*v)^2 := by ring

/-- U bounds every square root of a corner product of the bounding box. -/
theorem chordLower {M C A B U l D : ℝ} (hc : 0≤M-C)
    (hmc : M+C≤2*U) (hab : 0≤A+B) (hcross : A+B≤2*U)
    (hl : 0≤l) (hu : l≤1) (id : M^2-C^2=l*(1-l)*(A-B)^2)
    (det : D=A^2-B^2) : l*(1-l)*D^2 ≤ 8*U^3*(M-C) := by
  have eq : D^2=(A+B)^2*(A-B)^2 := by rw [det]; ring
  have cap := pow_le_pow_left₀ hab hcross 2
  have lhs := mul_le_mul_of_nonneg_right cap (mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hu)) (sq_nonneg (A-B)))
  have rhs := mul_le_mul_of_nonneg_right hmc (mul_nonneg hc (sq_nonneg (2*U)))
  rw [eq]
  nlinarith only [lhs,rhs,show (M+C)*(M-C)*(2*U)^2=l*(1-l)*(A-B)^2*(2*U)^2 by
    rw [← id]; ring]

/-- Eliminating the affine interpolation weight gives the product of the two
integer spacings. The nonzero line determinant occurs squared. -/
theorem chordSpacings {i m j D : ℝ} (h : i<j) :
    ((j-m)/(j-i))*(1-(j-m)/(j-i))*((j-i)*D)^2=(j-m)*(m-i)*D^2 := by
  field_simp [ne_of_gt (sub_pos.mpr h)]; ring

/-- An integer-valued affine ceiling has strictly less than one unit of chord
excess, even at unequal spacings. -/
theorem ceilingChord {l e₀ e₁ e₂ : ℝ} (hl : 0≤l) (hu : l≤1)
    (h₀ : e₀<1) (h₁ : e₁<1) (h₂ : 0≤e₂) :
    l*e₀+(1-l)*e₁-e₂<1 := by
  have h := max_lt h₀ h₁
  have t := mul_le_mul_of_nonneg_left (le_max_left e₀ e₁) hl
  have s := mul_le_mul_of_nonneg_left (le_max_right e₀ e₁) (sub_nonneg.mpr hu)
  linarith

end SemiprimeBatches

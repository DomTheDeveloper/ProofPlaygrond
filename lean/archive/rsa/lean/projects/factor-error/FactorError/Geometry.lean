import FactorError.Curve
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Arcosh

noncomputable section
namespace FactorError
open Real Set

theorem weighted_defect {a b N G x : ℝ} (hx : x ≠ 0) (hG : a*G^2=b*N) :
    a*x+b*N/x-2*a*G = a*(x-G)^2/x := by
  field_simp; nlinarith

theorem weighted_minimum {a b N : ℝ} (ha : 0<a) (hb : 0<b) (hn : 0<N) :
    a*sqrt (b*N/a) = sqrt (a*b*N) := by
  have e := sq_sqrt (show 0 ≤ b*N/a by positivity)
  have e' := (eq_div_iff ha.ne').mp e
  have s := sq_sqrt (show 0 ≤ a*b*N by positivity)
  have a₂ : (a*sqrt (b*N/a))^2 = (sqrt (a*b*N))^2 := by
    rw [mul_pow,s]; linear_combination a*e'
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp a₂

theorem weighted_discriminant (a b p q : ℤ) :
    (a*p+b*q)^2-4*a*b*(p*q) = (a*p-b*q)^2 := by ring

theorem certificate_interior {a b N s x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (2*a*x-s)^2 < s^2-4*a*b*N ↔ a*x+b*N/x < s := by
  have scale : 0 < 4*a := by linarith
  have eqn : (2*a*x-s)^2-(s^2-4*a*b*N) = (4*a)*(a*x^2+b*N-s*x) := by ring
  have sign : 4*a*(a*x^2+b*N-s*x)<0 ↔ a*x^2+b*N-s*x<0 := by
    simpa only [mul_zero] using (show 4*a*(a*x^2+b*N-s*x) < 4*a*0 ↔ a*x^2+b*N-s*x < 0 from mul_lt_mul_iff_right₀ scale)
  rw [←sub_neg,eqn,sign,←lt_sub_iff_add_lt',div_lt_iff₀ hx]
  constructor <;> intro h <;> nlinarith

theorem midpoint_direction {p G N B : ℝ} (hp : 0 < p) (hg : 0 < G)
    (hb : 0 < B) (mid : G^4*B^2=N^3) :
    G < p ↔ N^3 < p^4*B^2 := by
  rw [←mid,mul_lt_mul_iff_left₀ (sq_pos_of_pos hb)]
  exact (pow_lt_pow_iff_left₀ hg.le hp.le (by norm_num : (4:ℕ) ≠ 0)).symm

theorem halfsum_square (p q : ℝ) : ((p+q)/2)^2-p*q = ((q-p)/2)^2 := by ring

theorem halfsum_inverse {p q : ℝ} (h : p ≤ q) :
    (p+q)/2-sqrt (((p+q)/2)^2-p*q)=p := by
  rw [halfsum_square,Real.sqrt_sq (by linarith)]; ring

theorem halfsum_cosh {r p q : ℝ} (hr : 0<r) (hp : 0<p) (sq : r^2=p*q) :
    (p+q)/2 = r*cosh (log (r/p)) := by
  rw [cosh_eq,exp_neg,exp_log (div_pos hr hp)]
  field_simp; nlinarith

theorem offset_arcosh {r p q : ℝ} (hr : 0<r) (hp : 0<p) (hq : 0<q)
    (hpr : p ≤ r) (sq : r^2=p*q) : log (q/p)=2*arcosh (((p+q)/2)/r) := by
  rw [halfsum_cosh hr hp sq,mul_div_cancel_left₀ _ hr.ne',
    arcosh_cosh (log_nonneg ((one_le_div hp).mpr hpr))]
  have h := congrArg log sq
  rw [log_pow,log_mul hp.ne' hq.ne'] at h
  rw [log_div hq.ne' hp.ne',log_div hr.ne' hp.ne']; push_cast at h; linarith

def fraction (D s : ℝ) := (cosh (s*D)-1)/(cosh D-1)

theorem cosh_height (x : ℝ) : cosh x-1=2*sinh (x/2)^2 := by
  conv_lhs => rw [show x=2*(x/2) by ring,cosh_two_mul]
  nlinarith [cosh_sq_sub_sinh_sq (x/2)]

theorem fraction_formula (D s : ℝ) : fraction D s = (sinh (s*(D/2))/sinh (D/2))^2 := by
  rw [fraction,cosh_height,cosh_height, div_pow,show s*D/2=s*(D/2) by ring]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]

theorem midpoint_fraction {D : ℝ} (hD : 0<D) :
    fraction D (1/2) = 1/(4*cosh (D/4)^2) := by
  rw [fraction_formula,show 1/2*(D/2)=D/4 by ring]
  conv_lhs => arg 1; arg 2; rw [show D/2=2*(D/4) by ring,sinh_two_mul]
  have n := (sinh_pos_iff.mpr (by linarith : 0<D/4)).ne'
  have c := (cosh_pos (D/4)).ne'
  field_simp <;> norm_num

theorem midpoint_quarter {D : ℝ} (hD : 0<D) : fraction D (1/2) ≤ 1/4 := by
  rw [midpoint_fraction hD]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [one_le_cosh (D/4),sq_nonneg (cosh (D/4)-1)]

private theorem convex_sinh : ConvexOn ℝ (Ici 0) sinh := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici _) continuous_sinh.continuousOn
    differentiable_sinh.differentiableOn
  rw [Real.deriv_sinh]
  exact cosh_strictMonoOn.monotoneOn.mono interior_subset

theorem parabolic_bounds {D s : ℝ} (hD : 0<D) (hs : 0≤s) (hs₁ : s≤1) :
    ((D/2)/sinh (D/2))^2*s^2 ≤ fraction D s ∧ fraction D s ≤ s^2 := by
  rw [fraction_formula]
  let a := D/2
  have ha : 0<a := by dsimp [a]; linarith
  have hsa : 0 ≤ s*a := mul_nonneg hs ha.le
  have hsinh := sinh_pos_iff.mpr ha
  have upper := convex_sinh.2 (show (0:ℝ)∈Ici 0 by exact le_refl (0:ℝ)) (show a∈Ici 0 from ha.le)
    (sub_nonneg.mpr hs₁) hs (show 1-s+s=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,sinh_zero] at upper
  have lower := (self_le_sinh_iff).2 hsa
  have hL : s*a/sinh a ≤ sinh (s*a)/sinh a := div_le_div_of_nonneg_right lower hsinh.le
  have hU : sinh (s*a)/sinh a ≤ s := (div_le_iff₀ hsinh).mpr upper
  have low := pow_le_pow_left₀ (div_nonneg hsa hsinh.le) hL 2
  have z := pow_le_pow_left₀ ((div_nonneg hsa hsinh.le).trans hL) hU 2
  exact ⟨by convert low using 1 <;> dsimp [a] <;> ring,z⟩

theorem halfsum_width_full (B y : ℝ) : (B*y^2+B)/2-B*y = B*(1-y)^2/2 := by ring
theorem halfsum_width_short (B y : ℝ) : (B/2+2*B*y^2)/2-B*y = B*(y-1/2)^2 := by ring

end FactorError

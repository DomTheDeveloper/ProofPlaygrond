import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace SignedMidpoints
open Real
def halfSumCurve (N x : ℝ) := (x+N/x)/2
def coeff (x y : ℝ) := 2*log x*log y
def cutCoeff (N t : ℝ) := coeff t (N/t)

theorem halfSum_at (p q : ℝ) (hp : p≠0) : halfSumCurve (p*q) p=(p+q)/2 := by
  unfold halfSumCurve; field_simp
theorem diagonal_distance (r x : ℝ) (hx : x≠0) :
    halfSumCurve (r^2) x-r=(x-r)^2/(2*x) := by unfold halfSumCurve; field_simp; ring
theorem coefficient_at_product (p q : ℝ) (hp : p≠0) (hq : q≠0) :
    (log (p*q))^2-2*coeff p q=(log (p/q))^2 := by
  rw [log_mul hp hq, log_div hp hq]; unfold coeff; ring
theorem coefficient_cut_gap (p q t : ℝ) (hp : p≠0) (hq : q≠0) (ht : t≠0) :
    cutCoeff (p*q) t - coeff p q = 2*log (t/q)*log (p/t) := by
  unfold cutCoeff coeff
  rw [log_div (mul_ne_zero hp hq) ht, log_mul hp hq, log_div ht hq, log_div hp ht]; ring
theorem coefficient_right (p q t : ℝ) (hq : 0<q) (hp : 0<p) (ht : q<t) :
    coeff p q < cutCoeff (p*q) t ↔ t<p := by
  have ht0 := lt_trans hq ht
  rw [← sub_pos, coefficient_cut_gap p q t hp.ne' hq.ne' ht0.ne',
    mul_pos_iff_of_pos_left (mul_pos (by norm_num) (log_pos ((one_lt_div hq).2 ht)))]
  rw [log_pos_iff (div_nonneg hp.le ht0.le), one_lt_div ht0]
theorem enclosure (S z Z : ℝ) (h : 0≤z) (bound : z≤Z) :
    (S^2-Z^2)/2≤(S^2-z^2)/2 ∧ (S^2-z^2)/2≤S^2/2 := by
  constructor <;> nlinarith [sq_nonneg z,mul_nonneg (sub_nonneg.mpr bound) (show 0≤Z+z by linarith)]
theorem log_pair_selector (r u t : ℝ) (ht : 0<t) (hr : 0<r) :
    r*u/t<r ∧ r<t ↔ u<t ∧ r<t := by
  rw [div_lt_iff₀ ht,mul_lt_mul_iff_right₀ hr]

theorem second_difference (a b s : ℝ) :
    (s+a+b)^2-(s+a)^2-(s+b)^2+s^2=2*a*b := by ring
theorem third_difference (a b c s : ℝ) :
    ((s+c+a+b)^2-(s+c+a)^2-(s+c+b)^2+(s+c)^2)-
    ((s+a+b)^2-(s+a)^2-(s+b)^2+s^2)=0 := by ring
theorem prime_power_coefficient (a L : ℝ) :
    (a*L)^2-((a-1)*L)^2=(2*a-1)*L^2 := by ring

theorem imprimitive_euler {M N : ℕ} [NeZero M] [NeZero N] (div : M ∣ N)
    (χ : DirichletCharacter ℂ M) {s : ℂ} (ok : χ≠1 ∨ s≠1) :
    (χ.changeLevel div).LFunction s = χ.LFunction s *
      ∏ p ∈ N.primeFactors, (1-χ p*(p:ℂ)^(-s)) :=
  DirichletCharacter.LFunction_changeLevel div χ ok

/-- Differentiate the omitted Euler factors after writing their exponents as logarithms. -/
theorem tagged_derivative (F : ℝ → ℝ) (f a b : ℝ) (hf : HasDerivAt F f 0) :
    HasDerivAt (fun s => F s*(1-exp (-a*s))*(1+exp (-b*s))) (2*F 0*a) 0 := by
  have ha := ((hasDerivAt_id (0:ℝ)).const_mul (-a)).exp
  have hb := ((hasDerivAt_id (0:ℝ)).const_mul (-b)).exp
  convert (hf.mul ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub ha)).mul
    ((hasDerivAt_const (0:ℝ) (1:ℝ)).add hb) using 1
  · rfl
  · simp; ring

theorem signed_center (B ep eq x y : ℝ) :
    B*(1+ep*eq*x*y)-B*(1-ep*x)*(1-eq*y)=B*(ep*x+eq*y) := by ring
theorem gain_error (v trueValue G e : ℝ) (hg : 0<G)
    (read : |v-G*trueValue|≤e) : |v/G-trueValue|≤e/G := by
  have eq : v/G-trueValue=(v-G*trueValue)/G := by field_simp
  rw [eq,abs_div,abs_of_pos hg]; exact div_le_div_of_nonneg_right read hg.le

def doublePair (v : ℝ × ℝ) := (v.1^2-2*v.2,v.2^2)
theorem power_sum (j : ℕ) (a b : ℝ) :
    doublePair^[j] (a+b,a*b)=(a^(2^j)+b^(2^j),a^(2^j)*b^(2^j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ, pow_mul, pow_mul]
    unfold doublePair; dsimp; congr 1 <;> ring

theorem harmonic_double (x : ℝ) :
    4*sin (2*x)^2=4*(4*sin x^2)-(4*sin x^2)^2 := by
  rw [sin_two_mul]; nlinarith [sin_sq_add_cos_sq x,congrArg (fun y : ℝ => y*sin x^2) (sin_sq_add_cos_sq x)]
theorem harmonic_range (x : ℝ) : 0≤4*sin x^2 ∧ 4*sin x^2≤4 := by
  constructor <;> nlinarith [sq_nonneg (sin x), sq_nonneg (cos x), sin_sq_add_cos_sq x]

/-- Differentiate the coefficient and the half-sum in x at fixed N=x*y. -/
theorem coefficient_parametric_slope (x y : ℝ) (hx : 0<x) (hy : 0<y) (ne : x≠y) :
    (2*(log y-log x)/x)/((1-y/x)/2)= -4*log (x/y)/(x-y) := by
  rw [log_div hx.ne' hy.ne']; field_simp [hx.ne',sub_ne_zero.mpr ne]; ring
theorem halfSum_deriv (N x : ℝ) (hx : x≠0) :
    HasDerivAt (halfSumCurve N) ((1-N/x^2)/2) x := by
  have h := ((hasDerivAt_id x).add ((hasDerivAt_const x N).div (hasDerivAt_id x) hx)).div_const 2
  convert h using 1
  · rfl
  · simp; ring
theorem coeff_deriv (N x : ℝ) (hn : N≠0) (hx : x≠0) :
    HasDerivAt (fun t => 2*log t*(log N-log t)) (2*(log (N/x)-log x)/x) x := by
  have h := ((hasDerivAt_log hx).const_mul 2).mul ((hasDerivAt_const x (log N)).sub (hasDerivAt_log hx))
  convert h using 1 <;> simp [log_div hn hx] <;> ring
end SignedMidpoints

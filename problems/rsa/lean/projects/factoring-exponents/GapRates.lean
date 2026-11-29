import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Algebraic cost certificates. A candidate count and the cost of implementing
one candidate are different quantities. Variables for real roots are explicit. -/
namespace SemiprimeRates

/-- s is the geometric mean of the scaled factors. x is the first compatible
candidate, j the number of increments of two to the target. -/
theorem increments {P Q s x j : ℝ} (hs : 0 < s) (hprod : s^2=P*Q)
    (hstart : 2*s ≤ x) (hhit : x+2*j=P+Q) :
    j ≤ (P-Q)^2/(8*s) := by
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [sq_nonneg (P+Q-2*s), mul_nonneg hs.le (sub_nonneg.mpr hstart)]

/-- N=t^(4h), so sqrt(N)=t^(2h) and its h-th root is t^4. -/
theorem rootBudget {t D : ℝ} (h : ℕ) (ht : 0 ≤ t) (hD : 0 ≤ D)
    (hgap : D ≤ t^(h+2)) : D^2 ≤ (t^h)^2*t^4 := by
  calc D^2 ≤ (t^(h+2))^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hgap) (add_nonneg hD (pow_nonneg ht (h+2)))]
       _ = _ := by rw [pow_add]; ring

/-- z=N^(1/4) and L can be any nonnegative polynomial in bit length. -/
theorem polyBudget {z D L : ℝ} (hz : 0 < z) (hd : 0 ≤ D) (hg : D ≤ z*L) :
    D^2/z^2 ≤ L^2 := by
  apply (div_le_iff₀ (sq_pos_of_pos hz)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ z*L+D by linarith)]

theorem smallFactorSixth {m p N : ℕ} (hm : m^2 ≤ p) (hp : p^3 ≤ N) :
    m^6 ≤ N := by
  calc m^6 = (m^2)^3 := by ring
       _ ≤ p^3 := Nat.pow_le_pow_left hm 3
       _ ≤ N := hp

noncomputable def gapExponent (h : ℝ) := 1/4+1/(2*h)

theorem reciprocalLaw (h : ℝ) (hh : h ≠ 0) :
    2*gapExponent h-1/2 = 1/h := by unfold gapExponent; field_simp; ring

theorem gapTable :
    gapExponent 2=1/2 ∧ gapExponent 3=5/12 ∧ gapExponent 4=3/8 ∧
    gapExponent 5=7/20 ∧ gapExponent 6=1/3 := by norm_num [gapExponent]

theorem slopeDisplacement (v q x s : ℝ) :
    v*q*s^2 + v*q*x^2 - 2*v*q*x*s = v*q*(x-s)^2 := by ring

/-- Sharp price for converting the deterministic quartic envelope to roots. -/
theorem quarticEnvelope (y k : ℝ) (hk : 0 < k) :
    3*y^3 - y^4/k ≤ (2187/256:ℝ)*k^3 := by
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply (le_div_iff₀ hk).2
  nlinarith [mul_nonneg (sq_nonneg (y-9*k/4))
    (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg y)) (sq_nonneg (y+9*k/4)))]

theorem envelopeEquality (k : ℝ) (hk : k ≠ 0) :
    3*(9*k/4)^3-(9*k/4)^4/k=(2187/256:ℝ)*k^3 := by field_simp; ring

/-- Exact criterion on a positive logarithmic input scale x = ln N. -/
theorem polynomialCriterion {x a d : ℝ} (hx : 0 < x) :
    Real.exp (x*a) ≤ Real.exp (d*Real.log x) ↔ a ≤ d*Real.log x/x := by
  rw [Real.exp_le_exp, le_div_iff₀ hx, mul_comm x a]

/-- The two published continuous envelopes, parameterized by log N. -/
noncomputable def expectedLogEnvelope (c x : ℝ) := c*x^(1/3:ℝ)*(Real.log x)^(2/3:ℝ)
noncomputable def rootLogPrefactor (c k x : ℝ) := expectedLogEnvelope c x-x/k
noncomputable def limitingCoefficient (c : ℝ) := c^(3/2:ℝ)/Real.sqrt 3

/-- Asymptotic optimization in the analytic note, stated independently of any
factoring preprint. The proof is sharpExpectedEnvelope in ExpectedEnvelope.lean. -/
def expectedEnvelopeLimit : Prop := ∀ c : ℝ, 0 < c →
  Filter.Tendsto (fun k : ℕ => (sSup {r : ℝ | ∃ x : ℝ, 1 ≤ x ∧
    r = rootLogPrefactor c k x})/(Real.sqrt k * Real.log k))
    Filter.atTop (nhds (limitingCoefficient c))

end SemiprimeRates

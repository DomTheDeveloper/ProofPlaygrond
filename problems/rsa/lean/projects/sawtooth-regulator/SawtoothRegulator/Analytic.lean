module

public import SawtoothRegulator.Regulator
public import SawtoothRegulator.Moments
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open MeasureTheory Set
namespace SawtoothRegulator.Analytic
noncomputable section

def z (D x : ℝ) := Real.pi*x^2/D
def erfc (x : ℝ) : ℝ := 2 / Real.sqrt Real.pi * ∫ t in Ioi x, Real.exp (-t^2)
def eOne (x : ℝ) : ℝ := ∫ t in Ioi x, Real.exp (-t)/t
def weight (D x : ℝ) : ℝ := (Real.sqrt D/x*erfc (Real.sqrt (z D x))+eOne (z D x))/2
def integralWeight (D x : ℝ) : ℝ := ∫ v in Ioi 1, (1+1/v)*Real.exp (-z D x*v^2)
def tailBound (D M : ℝ) := Real.sqrt D*Real.exp (-z D M) /
    (2*Real.sqrt Real.pi*(z D M)*Real.sqrt (z D M))
def interpolationError (D a H : ℝ) (k : ℕ) := (2*Real.sqrt D/a)*(4*H/a)^k

def thetaSum (N : ℕ) : ℝ := ∑' k : ℕ, (chi N (k+1):ℝ)*weight (4*(N:ℝ)) (k+1)
def dirichletOne (N : ℕ) : ℝ := ∑' k : ℕ, (chi N (k+1):ℝ)/(k+1)

/-- The theta transformation and the integral identities used by the original evaluator.
This is an explicit analytic specification; the finite error lemmas below do not presume it. -/
def ThetaIdentity (N : ℕ) : Prop :=
    thetaSum N = Real.sqrt N * dirichletOne N ∧
    ∀ x : ℝ, 0<x → weight (4*N) x=integralWeight (4*N) x

def GaussianTail (N M : ℕ) : Prop :=
    |∑' k : ℕ, (chi N (M+k+1):ℝ)*weight (4*N) (M+k+1)| ≤ tailBound (4*N) M

def CauchyMajorant (D x derivative : ℝ) (j : ℕ) : Prop :=
    |derivative|/j.factorial ≤ 2*Real.sqrt D/x*(4/x)^j

def secondDerivative (D x : ℝ) : ℝ :=
    Real.sqrt D*erfc (Real.sqrt (z D x))/x^3+(3+4*z D x)*Real.exp (-z D x)/x^2

theorem gaussian_exponent (M j : ℝ) : M^2+2*M*j≤(M+j)^2 := by nlinarith [sq_nonneg j]

theorem gaussian_decay {a M j : ℝ} (ha : 0≤a) :
    Real.exp (-a*(M+j)^2) ≤ Real.exp (-a*M^2)*Real.exp (-2*a*M*j) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left (gaussian_exponent M j) ha]

theorem finite_error (s : Finset ℕ) (χ w P e : ℕ → ℝ)
    (hχ : ∀ n∈s, |χ n| ≤ 1) (hw : ∀ n∈s, |w n-P n| ≤ e n) :
    |(∑ n∈s, χ n*w n)-(∑ n∈s, χ n*P n)| ≤ ∑ n∈s, e n := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  rw [← mul_sub,abs_mul]
  have bound := mul_le_mul_of_nonneg_right (hχ n hn) (abs_nonneg (w n-P n))
  simpa using bound.trans (by simpa using hw n hn)

theorem kernel_error {truth segment approximate tail interp rounding output : ℝ}
    (ht : |truth-segment| ≤ tail) (hi : |segment-approximate| ≤ interp)
    (hr : |approximate-output| ≤ rounding) : |truth-output| ≤ tail+interp+rounding := by
  have eq : truth-output=((truth-segment)+(segment-approximate))+(approximate-output) := by ring
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht hi)) hr)

theorem signed_endpoints {v l u x : ℝ} (lo : l≤x) (hi : x≤u) :
    min (v*l) (v*u)≤v*x ∧ v*x≤max (v*l) (v*u) := by
  rcases le_total 0 v with pos|neg
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left lo pos),
      (mul_le_mul_of_nonneg_left hi pos).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hi neg),
      (mul_le_mul_of_nonpos_left lo neg).trans (le_max_left _ _)⟩

/-- A scale-one interval in hR fixes a scale for the allowed L-value width. -/
theorem scaled_width (n : ℝ) (h : 0<n) (l u : ℝ) :
    Real.sqrt n*u-Real.sqrt n*l<1 ↔ u-l<1/Real.sqrt n := precision_scale h

def primePowerWeight (X p : ℝ) (a : ℕ) : ℝ :=
  let r := p^a
  if 9*r ≤ X then 1/(a*r)
  else 3*(Real.log X-Real.sqrt (r/X)*Real.log r)/(2*a*r*Real.log (3*X))

def primePowerError (D X : ℝ) : ℝ :=
  2.324*Real.log D/(Real.sqrt X*Real.log (3*X)) *
  ((1+3.88/Real.log (X/9))*(1+2/Real.sqrt (Real.log D))^2 + 4.26/(Real.sqrt X*Real.log D))

theorem log_enclosure {L f E : ℝ} (hL : 0<L) (h : |Real.log L-f| ≤ E) :
    Real.exp (f-E)≤L ∧ L≤Real.exp (f+E) := by
  rw [abs_le] at h
  rw [← Real.exp_log hL]
  exact ⟨Real.exp_le_exp.mpr (by linarith),Real.exp_le_exp.mpr (by linarith)⟩

def smoothSum (N X : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 X,
    (chi N n:ℝ)/n*(1-(n:ℝ)/X)^2

def smoothedTail (D X : ℝ) := Real.sqrt D/(2*X)
def triangularSum (N m : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 m, (chi N n:ℝ)*(1-(n:ℝ)/m)
def residualWeight (X n : ℝ) : ℝ := if n≤X then 2/X-n/X^2 else 1/n
def gridError (r X : ℝ) := Real.log r/2+(2+2*Real.log r+2*Real.log X)/X
def recurrenceError (K t A F : ℝ) := (K*(K+1)/2+t*A)/F
def smoothError (M K t A F : ℝ) := M^2*recurrenceError K t A F+(3*A+1)/F
def roughMassError (i : ℕ) : ℝ := 9/(8*(i:ℝ)^2)
def logUpper (i : ℝ) := 1/i-1/(2*i^2)+1/(3*i^3)

theorem residual_identity {X n : ℝ} (hX : X≠0) (hn : n≠0) (cap : n≤X) :
    1/n-(1-n/X)^2/n=residualWeight X n := by
  simp only [residualWeight,if_pos cap]; field_simp; ring

theorem one_large_prime {B p q n : ℕ} (cap : n≤B^2) (hp : B<p) (hq : B<q)
    (prod : p*q∣n) (pos : 0<n) : False := by
  have le := Nat.le_of_dvd pos prod
  have h := Nat.mul_lt_mul_of_lt_of_lt hp hq
  nlinarith

end
end SawtoothRegulator.Analytic

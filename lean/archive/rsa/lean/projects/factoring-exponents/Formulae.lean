import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SemiprimeFormulae
open Finset

/-- Integer-scaled interpolation coefficients before reducing modulo N.
The first factor x!/(x-m-1)! is common to the convolution entries. -/
noncomputable def shiftedSample (s : ℕ → ℚ) (x m : ℕ) : ℚ :=
  (x.factorial:ℚ)/(x-m-1).factorial * ∑ j ∈ range (m+1),
    (-1:ℚ)^(m-j)*s j/((j.factorial:ℚ)*(m-j).factorial*((x:ℚ)-j))

/-- Rationalization at the Lehman center. P=aq, Q=bp, s=√(PQ). -/
theorem linearFormExcess {P Q s : ℝ} (h : s^2=P*Q) (pos : 0<P+Q+2*s) :
    P+Q-2*s=(P-Q)^2/(P+Q+2*s) := by
  apply (eq_div_iff (ne_of_gt pos)).2
  nlinarith only [h]

theorem linearFormWindow {P Q s E : ℝ} (hs : 0<s) (h : s^2=P*Q)
    (amgm : 2*s≤P+Q) (err : (P-Q)^2≤E) :
    0≤P+Q-2*s ∧ P+Q-2*s≤E/(4*s) := by
  constructor
  · linarith
  · apply (le_div_iff₀ (by positivity)).2
    nlinarith only [sq_nonneg (P+Q-2*s),h,err]

/-- Equality in any commutative ring, so it descends to residues modulo 2^j. -/
theorem directionCongruences {R : Type*} [CommRing R] (x y p q : R)
    (h : x*y=p*q) :
    x*(y*q-x*p)=p*(q^2-x^2) ∧ x*(y*p-x*q)=q*(p^2-x^2) := by
  constructor
  · calc x*(y*q-x*p)=(x*y)*q-p*x^2 := by ring
         _ = _ := by rw [h]; ring
  · calc x*(y*p-x*q)=(x*y)*p-q*x^2 := by ring
         _ = _ := by rw [h]; ring

noncomputable def lineCurvature (N a b u v t : ℝ) :=
  -(Real.sqrt N*(a*v-b*u)^2)/(2*((a+t*u)*(b+t*v))^(3/2:ℝ))
noncomputable def affineCapacity (R G : ℝ) := 1+Real.sqrt (R/G)
noncomputable def affineGroups (R G : ℝ) := R/affineCapacity R G
noncomputable def hintBudget (N H : ℝ) (h : ℕ) :=
  1+H/(2:ℝ)^h+Real.sqrt N/H^(3/2:ℝ)

theorem floorError {u v w z : ℝ} (a : 0≤u ∧ u<1) (b : 0≤v ∧ v<1)
    (c : 0≤w ∧ w<1) (d : 0≤z ∧ z<1) : |u+v-w-z|<2 := by
  rw [abs_lt]
  constructor <;> linarith

noncomputable def widthCoefficient (rho : ℝ) (K G : ℕ → ℝ) (r : ℕ) :=
  ∏ j ∈ range r, (rho+1/K j+1/G j)
noncomputable def gridCharge (rho G label : ℝ) := rho*G^4*label+G^3*label
noncomputable def layerBudget (beta : ℝ) (t : ℕ) : ℕ := ⌈(2:ℝ)^(beta*t)⌉₊
noncomputable def layerRate (beta : ℝ) := Real.log 1792/Real.log 2-2*beta

/-- Two finite endpoint bounds used to pass to the exponential layer rate.
The logarithmic estimate assumes the relevant integer budgets, which are
eventually larger than t for every fixed 0 < beta. -/
def layerSandwich (t m P : ℕ) : Prop :=
  1792^t ≤ P*m^2 ∧ P ≤ 448^t*((2^t+(m-t)-1)/(m-t))^2

end SemiprimeFormulae

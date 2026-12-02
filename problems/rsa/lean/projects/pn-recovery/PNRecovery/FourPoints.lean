module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
@[expose] public section

/-!
# Four hyperbola points obstruct a proper affine line

These field identities prove the local obstruction in characteristics different
from two and three. They do not assert a prime-power lifting or CRT theorem.

Author: Dom the Developer
-/
namespace PNRecovery.FourPoints
variable {K : Type*} [Field K]

def firstPoint (N : K) : K × K := ((N-1)/2,(N+1)/2)
def secondPoint (N : K) : K × K := ((N-4)/4,(N+4)/4)
def onHyperbola (N : K) (P : K × K) : Prop := P.2^2-P.1^2=N
def determinant (P Q : K × K) : K := P.1*Q.2-P.2*Q.1

private theorem four_ne_zero (h2 : (2 : K)≠0) : (4 : K)≠0 := by
  have he : (4 : K)=2*2 := by ring
  rw [he]
  exact mul_ne_zero h2 h2

theorem firstPoint_on_hyperbola (N : K) (h2 : (2 : K)≠0) :
    onHyperbola N (firstPoint N) := by
  unfold onHyperbola firstPoint
  dsimp
  field_simp
  ring

theorem secondPoint_on_hyperbola (N : K) (h2 : (2 : K)≠0) :
    onHyperbola N (secondPoint N) := by
  have h4 := four_ne_zero h2
  unfold onHyperbola secondPoint
  dsimp
  field_simp
  ring

theorem neg_on_hyperbola {N : K} {P : K × K} (hP : onHyperbola N P) :
    onHyperbola N (-P) := by
  simpa [onHyperbola] using hP

theorem four_points_on_hyperbola (N : K) (h2 : (2 : K)≠0) :
    onHyperbola N (firstPoint N) ∧ onHyperbola N (-firstPoint N) ∧
    onHyperbola N (secondPoint N) ∧ onHyperbola N (-secondPoint N) := by
  exact ⟨firstPoint_on_hyperbola N h2,neg_on_hyperbola (firstPoint_on_hyperbola N h2),
    secondPoint_on_hyperbola N h2,neg_on_hyperbola (secondPoint_on_hyperbola N h2)⟩

theorem determinant_eq (N : K) (h2 : (2 : K)≠0) :
    determinant (firstPoint N) (secondPoint N)=3*N/4 := by
  have h4 := four_ne_zero h2
  unfold determinant firstPoint secondPoint
  dsimp
  field_simp
  ring

theorem determinant_ne_zero {N : K} (hN : N≠0)
    (h2 : (2 : K)≠0) (h3 : (3 : K)≠0) :
    determinant (firstPoint N) (secondPoint N)≠0 := by
  rw [determinant_eq N h2]
  exact div_ne_zero (mul_ne_zero h3 hN) (four_ne_zero h2)

/-- Two independent vectors and the negative of the first already exclude any
proper affine line in characteristic different from two. -/
theorem affine_coefficients_zero {P Q : K × K} {a b c : K}
    (h2 : (2 : K)≠0) (hdet : determinant P Q≠0)
    (hP : a*P.1+b*P.2+c=0)
    (hnP : a*(-P).1+b*(-P).2+c=0)
    (hQ : a*Q.1+b*Q.2+c=0) : a=0 ∧ b=0 ∧ c=0 := by
  change a*(-P.1)+b*(-P.2)+c=0 at hnP
  have h2c : (2 : K)*c=0 := by linear_combination hP+hnP
  have hc : c=0 := (mul_eq_zero.mp h2c).resolve_left h2
  subst c
  have ha : a*determinant P Q=0 := by
    unfold determinant
    linear_combination Q.2*hP-P.2*hQ
  have hb : b*determinant P Q=0 := by
    unfold determinant
    linear_combination -Q.1*hP+P.1*hQ
  exact ⟨(mul_eq_zero.mp ha).resolve_right hdet,
    (mul_eq_zero.mp hb).resolve_right hdet,rfl⟩

/-- No nontrivial affine linear equation contains the four explicit points. -/
theorem four_points_not_on_proper_affine_line {N a b c : K}
    (hN : N≠0) (h2 : (2 : K)≠0) (h3 : (3 : K)≠0)
    (h : ∀ P ∈ [firstPoint N,-firstPoint N,secondPoint N,-secondPoint N],
      a*P.1+b*P.2+c=0) : a=0 ∧ b=0 ∧ c=0 := by
  apply affine_coefficients_zero h2 (determinant_ne_zero hN h2 h3)
  · exact h _ (by simp)
  · exact h _ (by simp)
  · exact h _ (by simp)

end PNRecovery.FourPoints

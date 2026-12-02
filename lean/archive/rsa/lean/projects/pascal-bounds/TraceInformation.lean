module
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public section
namespace PascalInformation

/-- Clearing unit denominators separates a displacement from its odd coefficient. -/
theorem traceDifference (a N x y : ℤ) :
    (x^2+a*N)*y - (y^2+a*N)*x = (x-y)*(x*y-a*N) := by ring

theorem localUnit {x y a N : ℤ} (hx : Odd x) (hy : Odd y) (ha : Even a) :
    IsCoprime (2:ℤ) (x*y-a*N) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨z,hz⟩ := ha
  exact ⟨-(2*u*v+u+v-z*N),1,by rw [hu,hv,hz]; ring⟩

theorem traceIsometry {x y a N : ℤ} (hx : Odd x) (hy : Odd y) (ha : Even a) (k : ℕ) :
    (2:ℤ)^k ∣ (x^2+a*N)*y-(y^2+a*N)*x ↔ (2:ℤ)^k ∣ x-y := by
  rw [traceDifference]
  exact ⟨(localUnit (N:=N) hx hy ha).pow_left.dvd_of_dvd_mul_right,
    fun h => dvd_mul_of_dvd_left h _⟩

/-- The local binary weighted trace distinguishes the two lifts of each lower prefix. -/
theorem distinctLift (j : ℕ) : ¬ (2:ℤ)^(j+1) ∣ (2:ℤ)^j := by
  rintro ⟨z,h⟩
  rw [pow_succ, mul_assoc] at h
  have pos : (2:ℤ)^j ≠ 0 := by positivity
  have eq : 1=2*z := mul_left_cancel₀ pos ((mul_one ((2:ℤ)^j)).trans h)
  omega

#print axioms PascalInformation.traceDifference
#print axioms PascalInformation.traceIsometry
#print axioms PascalInformation.distinctLift
end PascalInformation

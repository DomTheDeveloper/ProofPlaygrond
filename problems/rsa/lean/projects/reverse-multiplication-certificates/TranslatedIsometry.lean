import Mathlib.Tactic.Ring
import Mathlib.Algebra.Divisibility.Units

/-!
# Congruence preservation by the translated partner

Public byline: Dom the Developer.

This file proves exact preservation of every principal-ideal congruence by
x ↦ 2 + N/x on unit inputs in a commutative ring. Specializing the divisor to
powers of two gives preservation of all dyadic difference levels. It does not
assert the separate orbit-index/state-index correspondence.
-/

namespace KnownNReversibility

variable {R : Type*} [CommRing R]

/-- The translated partner evaluated on an explicitly invertible operand. -/
def translatedUnitPartner (N x : Rˣ) : R := 2 + (N : R) * (↑(x⁻¹) : R)

/-- Exact cleared-denominator difference identity. -/
theorem translatedUnitPartner_difference (N x y : Rˣ) :
    (translatedUnitPartner N x - translatedUnitPartner N y) * (x : R) * (y : R) =
      -(N : R) * ((x : R) - (y : R)) := by
  unfold translatedUnitPartner
  calc
    ((2 + (N : R) * (↑(x⁻¹) : R)) - (2 + (N : R) * (↑(y⁻¹) : R))) *
        (x : R) * (y : R) =
        (N : R) * ((↑(x⁻¹) : R) * (x : R)) * (y : R) -
        (N : R) * ((↑(y⁻¹) : R) * (y : R)) * (x : R) := by ring
    _ = -(N : R) * ((x : R) - (y : R)) := by simp only [Units.inv_mul, mul_one]; ring

/-- Every principal-ideal congruence is preserved in both directions. -/
theorem translatedUnitPartner_dvd_difference_iff (N x y : Rˣ) (d : R) :
    d ∣ translatedUnitPartner N x - translatedUnitPartner N y ↔
      d ∣ (x : R) - (y : R) := by
  calc
    (d ∣ translatedUnitPartner N x - translatedUnitPartner N y) ↔
        d ∣ (translatedUnitPartner N x - translatedUnitPartner N y) * (x : R) * (y : R) :=
      (y.isUnit.dvd_mul_right.trans x.isUnit.dvd_mul_right).symm
    _ ↔ d ∣ -(N : R) * ((x : R) - (y : R)) := by rw [translatedUnitPartner_difference]
    _ ↔ d ∣ (x : R) - (y : R) := N.isUnit.neg.dvd_mul_left

/-- The translated map loses no distinction between unit inputs. -/
theorem translatedUnitPartner_injective (N : Rˣ) :
    Function.Injective (translatedUnitPartner N) := by
  intro x y hxy
  have hzero : (0 : R) ∣ translatedUnitPartner N x - translatedUnitPartner N y := by
    simp [hxy]
  have h := (translatedUnitPartner_dvd_difference_iff N x y 0).mp hzero
  simp only [zero_dvd_iff, sub_eq_zero] at h
  exact Units.ext h

/-- Specialization to every dyadic difference level; there is no width cap. -/
theorem translatedUnitPartner_dyadic_iff (N x y : Rˣ) (j : ℕ) :
    (2 : R) ^ j ∣ translatedUnitPartner N x - translatedUnitPartner N y ↔
      (2 : R) ^ j ∣ (x : R) - (y : R) :=
  translatedUnitPartner_dvd_difference_iff N x y ((2 : R) ^ j)

/-- Exact finite dyadic valuation strata, including their nondivisibility
boundary, are preserved by the translated partner. -/
theorem translatedUnitPartner_exact_dyadic_iff (N x y : Rˣ) (j : ℕ) :
    ((2 : R) ^ j ∣ translatedUnitPartner N x - translatedUnitPartner N y) ∧
        ¬ (2 : R) ^ (j + 1) ∣ translatedUnitPartner N x - translatedUnitPartner N y ↔
      ((2 : R) ^ j ∣ (x : R) - (y : R)) ∧
        ¬ (2 : R) ^ (j + 1) ∣ (x : R) - (y : R) := by
  rw [translatedUnitPartner_dyadic_iff, translatedUnitPartner_dyadic_iff]

end KnownNReversibility

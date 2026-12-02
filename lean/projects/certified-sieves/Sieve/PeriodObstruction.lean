import Sieve.CertifiedPeriod

/-!
# Obstructions to shortening polynomial residue periods

These are necessary conditions for genuine polynomial-function periods at all
integer inputs, not only for acceptance by a coefficient checker. For an affine
polynomial an invertible slope forces every period to be a multiple of D. For a
quadratic polynomial the same conclusion follows when twice the leading
coefficient has a supplied modular inverse.

The positive-period lower bounds apply to the current evaluator's separate
polynomial-period requirements. They do not assert a lower bound for every
possible correction-only period or every possible floor-sum representation.
-/

namespace CertifiedSieve.PeriodObstruction

open IntegerPolynomial

/-- A genuine period of the polynomial's remainder function on all integers. -/
def HasModularPeriod (p : Poly) (D m : Int) : Prop :=
  ∀ x : Int, eval p (x + m) % D = eval p x % D

/-- Pointwise congruence implies divisibility of the corresponding difference. -/
theorem period_difference_divisible (p : Poly) (D m : Int)
    (period : HasModularPeriod p D m) (x : Int) :
    D ∣ eval p (x + m) - eval p x :=
  Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (period x))

/-- Cancellation uses an explicit modular inverse, without a coprimality API.
The identity remains valid for zero or negative moduli with Lean's remainder. -/
theorem dvd_of_modular_inverse (s inverse D m : Int)
    (unit : (inverse * s) % D = 1 % D) (divisible : D ∣ s * m) : D ∣ m := by
  have hz : (s * m) % D = 0 := Int.emod_eq_zero_of_dvd divisible
  have hproduct : ((inverse * s) * m) % D = 0 := by
    rw [Int.mul_assoc, Int.mul_emod inverse (s * m) D, hz,
      Int.mul_zero, Int.zero_emod]
  have hequal : ((inverse * s) * m) % D = m % D := by
    calc
      ((inverse * s) * m) % D = (1 % D * (m % D)) % D := by
        rw [Int.mul_emod, unit]
      _ = (1 * m) % D := (Int.mul_emod 1 m D).symm
      _ = m % D := by rw [Int.one_mul]
  exact Int.dvd_of_emod_eq_zero (hequal.symm.trans hproduct)

/-- Necessity for the actual affine function follows already by evaluating at
zero. Coefficients are listed in increasing degree order. -/
theorem affine_period_requires_divisibility (a c D m : Int)
    (period : HasModularPeriod [c, a] D m) : D ∣ a * m := by
  have h := period_difference_divisible [c, a] D m period 0
  have identity : eval [c, a] (0 + m) - eval [c, a] 0 = a * m := by
    simp only [eval, Int.mul_zero, Int.add_zero, Int.zero_mul, Int.zero_add]
    rw [Int.mul_comm m a]
    omega
  rwa [identity] at h

/-- An invertible affine slope prevents a positive period shorter than D. -/
theorem affine_period_multiple_of_modulus (a c D m inverse : Int)
    (unit : (inverse * a) % D = 1 % D)
    (period : HasModularPeriod [c, a] D m) : D ∣ m :=
  dvd_of_modular_inverse a inverse D m unit
    (affine_period_requires_divisibility a c D m period)

/-- Subtracting the two shift differences at inputs one and zero eliminates
both the linear coefficient and the constant, leaving 2*a*m. -/
theorem quadratic_difference_step (a b c m : Int) :
    (eval [c, b, a] (1 + m) - eval [c, b, a] 1) -
      (eval [c, b, a] (0 + m) - eval [c, b, a] 0) = 2 * a * m := by
  simp only [eval, Int.mul_zero, Int.add_zero, Int.zero_mul, Int.zero_add,
    Int.one_mul, Int.add_mul, Int.mul_add]
  rw [Int.mul_assoc, Int.mul_comm a m]
  omega

/-- A necessary condition for a true quadratic function period, independent
of whether any coefficient-based period checker accepts it. -/
theorem quadratic_period_requires_divisibility (a b c D m : Int)
    (period : HasModularPeriod [c, b, a] D m) : D ∣ 2 * a * m := by
  have first := period_difference_divisible [c, b, a] D m period 1
  have zeroth := period_difference_divisible [c, b, a] D m period 0
  have difference := Int.dvd_sub first zeroth
  rwa [quadratic_difference_step] at difference

/-- If 2*a has a supplied inverse modulo D, every genuine quadratic period
is a multiple of D. No primality assumption is needed. -/
theorem quadratic_period_multiple_of_modulus (a b c D m inverse : Int)
    (unit : (inverse * (2 * a)) % D = 1 % D)
    (period : HasModularPeriod [c, b, a] D m) : D ∣ m :=
  dvd_of_modular_inverse (2 * a) inverse D m unit
    (quadratic_period_requires_divisibility a b c D m period)

/-- The existing coefficient checker supplies a genuine function period. -/
theorem periodCheck_hasModularPeriod (p : Poly) (D : Int) (m : Nat)
    (accepted : CertifiedPeriod.periodCheck p D m = true) :
    HasModularPeriod p D (m : Int) :=
  CertifiedPeriod.periodCheck_sound p D m accepted

/-- The affine checker inherits the true-function obstruction as well. -/
theorem periodCheck_affine_multiple_of_modulus (a c D inverse : Int) (m : Nat)
    (unit : (inverse * a) % D = 1 % D)
    (accepted : CertifiedPeriod.periodCheck [c, a] D m = true) : D ∣ (m : Int) :=
  affine_period_multiple_of_modulus a c D (m : Int) inverse unit
    (periodCheck_hasModularPeriod [c, a] D m accepted)

/-- The obstruction therefore applies to the current checker as a corollary
of its soundness, rather than by analyzing a failed coefficient comparison. -/
theorem periodCheck_quadratic_multiple_of_modulus (a b c D inverse : Int) (m : Nat)
    (unit : (inverse * (2 * a)) % D = 1 % D)
    (accepted : CertifiedPeriod.periodCheck [c, b, a] D m = true) : D ∣ (m : Int) :=
  quadratic_period_multiple_of_modulus a b c D (m : Int) inverse unit
    (periodCheck_hasModularPeriod [c, b, a] D m accepted)

/-- A positive natural period of an affine function with invertible slope
cannot be shorter than its natural modulus. -/
theorem affine_period_lower_bound (a c inverse : Int) (D m : Nat)
    (unit : (inverse * a) % (D : Int) = 1 % (D : Int))
    (positive : 0 < m) (period : HasModularPeriod [c, a] (D : Int) (m : Int)) :
    D ≤ m :=
  Nat.le_of_dvd positive (Int.ofNat_dvd.mp
    (affine_period_multiple_of_modulus a c (D : Int) (m : Int) inverse unit period))

/-- This lower bound concerns genuine quadratic function periods, without
assuming that the supplied period is accepted by the checker. -/
theorem quadratic_period_lower_bound (a b c inverse : Int) (D m : Nat)
    (unit : (inverse * (2 * a)) % (D : Int) = 1 % (D : Int))
    (positive : 0 < m) (period : HasModularPeriod [c, b, a] (D : Int) (m : Int)) :
    D ≤ m :=
  Nat.le_of_dvd positive (Int.ofNat_dvd.mp
    (quadratic_period_multiple_of_modulus a b c (D : Int) (m : Int) inverse unit period))

theorem periodCheck_affine_lower_bound (a c inverse : Int) (D m : Nat)
    (unit : (inverse * a) % (D : Int) = 1 % (D : Int)) (positive : 0 < m)
    (accepted : CertifiedPeriod.periodCheck [c, a] (D : Int) m = true) : D ≤ m :=
  affine_period_lower_bound a c inverse D m unit positive
    (periodCheck_hasModularPeriod [c, a] (D : Int) m accepted)

/-- In the current evaluator, a positive certified period for this polynomial
therefore requires at least D correction positions, despite period reduction. -/
theorem periodCheck_quadratic_lower_bound (a b c inverse : Int) (D m : Nat)
    (unit : (inverse * (2 * a)) % (D : Int) = 1 % (D : Int)) (positive : 0 < m)
    (accepted : CertifiedPeriod.periodCheck [c, b, a] (D : Int) m = true) : D ≤ m :=
  quadratic_period_lower_bound a b c inverse D m unit positive
    (periodCheck_hasModularPeriod [c, b, a] (D : Int) m accepted)

/-- A concrete infinite family needs no inverse search: k+1 is an inverse of
two modulo 2*k+1. Every monic quadratic has no shorter positive function period
at any odd modulus, including odd composite moduli. -/
theorem monic_quadratic_odd_modulus_lower_bound (b c : Int) (k m : Nat)
    (positive : 0 < m)
    (period : HasModularPeriod [c, b, 1] ((2 * k + 1 : Nat) : Int) (m : Int)) :
    2 * k + 1 ≤ m := by
  apply quadratic_period_lower_bound 1 b c ((k : Int) + 1) (2 * k + 1) m
    ?_ positive period
  have identity : ((k : Int) + 1) * (2 * (1 : Int)) =
      1 + ((2 * k + 1 : Nat) : Int) := by omega
  rw [identity, Int.add_emod_self]

/-- The obstruction is sharp for this family: D itself is a period and every
positive natural period is at least D. -/
theorem monic_quadratic_odd_modulus_least_period (b c : Int) (k : Nat) :
    HasModularPeriod [c, b, 1] ((2 * k + 1 : Nat) : Int) ((2 * k + 1 : Nat) : Int) ∧
      ∀ m : Nat, 0 < m →
        HasModularPeriod [c, b, 1] ((2 * k + 1 : Nat) : Int) (m : Int) →
          2 * k + 1 ≤ m := by
  constructor
  · intro x
    exact eval_periodic_mod [c, b, 1] ((2 * k + 1 : Nat) : Int) x
  · intro m positive period
    exact monic_quadratic_odd_modulus_lower_bound b c k m positive period

end CertifiedSieve.PeriodObstruction

#print axioms CertifiedSieve.PeriodObstruction.period_difference_divisible
#print axioms CertifiedSieve.PeriodObstruction.dvd_of_modular_inverse
#print axioms CertifiedSieve.PeriodObstruction.affine_period_requires_divisibility
#print axioms CertifiedSieve.PeriodObstruction.affine_period_multiple_of_modulus
#print axioms CertifiedSieve.PeriodObstruction.quadratic_difference_step
#print axioms CertifiedSieve.PeriodObstruction.quadratic_period_requires_divisibility
#print axioms CertifiedSieve.PeriodObstruction.quadratic_period_multiple_of_modulus
#print axioms CertifiedSieve.PeriodObstruction.periodCheck_hasModularPeriod
#print axioms CertifiedSieve.PeriodObstruction.periodCheck_affine_multiple_of_modulus
#print axioms CertifiedSieve.PeriodObstruction.periodCheck_quadratic_multiple_of_modulus
#print axioms CertifiedSieve.PeriodObstruction.affine_period_lower_bound
#print axioms CertifiedSieve.PeriodObstruction.quadratic_period_lower_bound
#print axioms CertifiedSieve.PeriodObstruction.periodCheck_affine_lower_bound
#print axioms CertifiedSieve.PeriodObstruction.periodCheck_quadratic_lower_bound
#print axioms CertifiedSieve.PeriodObstruction.monic_quadratic_odd_modulus_lower_bound
#print axioms CertifiedSieve.PeriodObstruction.monic_quadratic_odd_modulus_least_period

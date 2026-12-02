import Sieve.Normalization
import Sieve.Periodic

/-!
# Accounting for the shifted quadratic collision expression

This module connects the exact floor-sum representation to the quadratic
congruence it counts. It does not provide a faster way to evaluate the count.
The complete correction total is an affine rescaling of the same unknown
count, so a claimed speedup must account for obtaining that total.

A separate telescoping example has a full correction period and a closed
prefix formula. It prevents a period obstruction from being mistaken for a
lower bound against every possible summation algorithm.
-/

namespace CertifiedSieve.CollisionAccounting

open IntegerPolynomial

def rowPolynomial (y : Int) : Poly := [-(y * y) - 2, 0, 1]

def rowValue (y : Int) (x : Nat) : Int :=
  (x : Int) * (x : Int) - y * y - 1

def rowIndicator (D y : Int) (x : Nat) : Int :=
  if rowValue y x % D = 0 then 1 else 0

def rowFloor (D y : Int) (x : Nat) : Int :=
  Cancellation.floorDiff (rowValue y x - 1) 1 D

def rowCorrection (D y : Int) : Nat → Int :=
  Periodic.correction (fun x => rowValue y x - 1) (fun _ => 1) D

theorem rowPolynomial_eval (y : Int) (x : Nat) :
    eval (rowPolynomial y) (x : Int) = rowValue y x - 1 := by
  simp only [rowPolynomial, eval, rowValue, Int.mul_zero, Int.add_zero,
    Int.mul_one, Int.zero_add]
  omega

theorem rowPolynomial_content_one (y : Int) :
    Normalization.coefficientGcd (rowPolynomial y) = 1 := by
  simp [rowPolynomial, Normalization.coefficientGcd]

/-- Even value-only fixed content is trivial: the values at 1 and 0 differ by 1. -/
theorem rowPolynomial_fixed_divisor (y d : Int)
    (divides : ∀ x : Int, d ∣ eval (rowPolynomial y) x) : d ∣ 1 := by
  have h := Int.dvd_sub (divides 1) (divides 0)
  have heq : eval (rowPolynomial y) 1 - eval (rowPolynomial y) 0 = 1 := by
    simp [rowPolynomial, eval]
    omega
  rwa [heq] at h

theorem rowFloor_eq_indicator (D y : Int) (positive : 0 < D) (x : Nat) :
    rowFloor D y x = rowIndicator D y x := by
  unfold rowFloor rowIndicator
  rw [Cancellation.single_step _ D positive]
  have h : rowValue y x - 1 + 1 = rowValue y x := by omega
  rw [h]

theorem prefix_constant (c : Int) (n : Nat) :
    Periodic.prefix (fun _ => c) n = (n : Int) * c := by
  induction n with
  | zero => simp [Periodic.prefix]
  | succ n ih => simp [Periodic.prefix, ih, Int.add_mul]

theorem prefix_subtract (f g : Nat → Int) (n : Nat) :
    Periodic.prefix (fun x => f x - g x) n =
      Periodic.prefix f n - Periodic.prefix g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Periodic.prefix_succ, ih]; omega

/-- Exact complete-period accounting; this equality is not an evaluation method. -/
theorem row_correction_total (D : Nat) (y : Int) (positive : 0 < D) :
    Periodic.prefix (rowCorrection (D : Int) y) D =
      (D : Int) * (Periodic.prefix (rowIndicator (D : Int) y) D - 1) := by
  have h := Periodic.prefix_floorDiff_correction
    (fun x => rowValue y x - 1) (fun _ => 1) (D : Int) D
  have hrow : Periodic.prefix
      (fun i => Cancellation.floorDiff (rowValue y i - 1) 1 (D : Int)) D =
      Periodic.prefix (rowIndicator (D : Int) y) D := by
    apply Periodic.prefix_congr
    intro i _
    exact rowFloor_eq_indicator (D : Int) y (by omega) i
  rw [hrow, prefix_constant] at h
  change (D : Int) * Periodic.prefix (rowIndicator (D : Int) y) D =
    (D : Int) * 1 + Periodic.prefix (rowCorrection (D : Int) y) D at h
  rw [Int.mul_sub, Int.mul_one]
  omega

def collisionCount (D : Nat) : Int :=
  Periodic.prefix (fun y =>
    Periodic.prefix (rowIndicator (D : Int) (y : Int)) D) D

def completeCorrection (D : Nat) : Int :=
  Periodic.prefix (fun y =>
    Periodic.prefix (rowCorrection (D : Int) (y : Int)) D) D

/-- The two-dimensional correction total retains exactly the original count. -/
theorem complete_correction_total (D : Nat) (positive : 0 < D) :
    completeCorrection D = (D : Int) * (collisionCount D - (D : Int)) := by
  unfold completeCorrection collisionCount
  calc
    Periodic.prefix (fun y =>
        Periodic.prefix (rowCorrection (D : Int) (y : Int)) D) D =
      Periodic.prefix (fun y => (D : Int) *
        (Periodic.prefix (rowIndicator (D : Int) (y : Int)) D - 1)) D := by
          apply Periodic.prefix_congr
          intro y _
          exact row_correction_total D (y : Int) positive
    _ = (D : Int) * Periodic.prefix (fun y =>
        Periodic.prefix (rowIndicator (D : Int) (y : Int)) D - 1) D :=
          Periodic.prefix_scale _ _ _
    _ = _ := by rw [prefix_subtract, prefix_constant, Int.mul_one]

theorem collision_count_from_correction (D : Nat) (positive : 0 < D) :
    collisionCount D = (D : Int) + completeCorrection D / (D : Int) := by
  rw [complete_correction_total D positive,
    Int.mul_ediv_cancel_left _ (show (D : Int) ≠ 0 by omega)]
  omega

def unitCarry (D : Int) (i : Nat) : Int :=
  Cancellation.floorDiff (i : Int) 1 D

def unitCorrection (D : Int) : Nat → Int :=
  Periodic.correction (fun i => (i : Int)) (fun _ => 1) D

/-- One division evaluates a prefix of arbitrary length, without a period table. -/
theorem unitCarry_prefix (D : Int) (n : Nat) :
    Periodic.prefix (unitCarry D) n = (n : Int) / D := by
  have h := Periodic.telescoping (fun i => (i : Int) / D) n
  simpa [unitCarry, Cancellation.floorDiff, Int.natCast_add] using h

theorem unitCarry_period_requires_divisibility (D m : Nat) (positive : 0 < D)
    (period : Periodic.HasPeriod (unitCarry (D : Int)) m) :
    (D : Int) ∣ (m : Int) := by
  have h := period (D - 1)
  unfold unitCarry at h
  rw [Cancellation.single_step _ _ (by omega),
    Cancellation.single_step _ _ (by omega)] at h
  have hstart : ((D - 1 : Nat) : Int) + 1 = (D : Int) := by omega
  have hshift : ((D - 1 + m : Nat) : Int) + 1 = (D : Int) + (m : Int) := by omega
  rw [hstart, hshift] at h
  simp only [Int.add_emod, Int.emod_self, Int.zero_add, Int.emod_emod,
    if_pos rfl] at h
  by_cases hz : (m : Int) % (D : Int) = 0
  · exact Int.dvd_iff_emod_eq_zero.mpr hz
  · simp [hz] at h

theorem unitCorrection_period_requires_divisibility (D m : Nat) (positive : 0 < D)
    (period : Periodic.HasPeriod (unitCorrection (D : Int)) m) :
    (D : Int) ∣ (m : Int) := by
  apply unitCarry_period_requires_divisibility D m positive
  intro i
  have hleft := Periodic.floorDiff_correction ((i + m : Nat) : Int) 1 (D : Int)
  have hright := Periodic.floorDiff_correction (i : Int) 1 (D : Int)
  have hp := period i
  change (((i + m : Nat) : Int) % (D : Int) -
    (((i + m : Nat) : Int) + 1) % (D : Int)) =
      (i : Int) % (D : Int) - ((i : Int) + 1) % (D : Int) at hp
  have heq : (D : Int) * unitCarry (D : Int) (i + m) =
      (D : Int) * unitCarry (D : Int) i := by
    unfold unitCarry
    omega
  exact (Int.mul_eq_mul_left_iff (show (D : Int) ≠ 0 by omega)).mp heq

end CertifiedSieve.CollisionAccounting

#print axioms CertifiedSieve.CollisionAccounting.rowPolynomial_eval
#print axioms CertifiedSieve.CollisionAccounting.rowPolynomial_content_one
#print axioms CertifiedSieve.CollisionAccounting.rowPolynomial_fixed_divisor
#print axioms CertifiedSieve.CollisionAccounting.rowFloor_eq_indicator
#print axioms CertifiedSieve.CollisionAccounting.prefix_constant
#print axioms CertifiedSieve.CollisionAccounting.prefix_subtract
#print axioms CertifiedSieve.CollisionAccounting.row_correction_total
#print axioms CertifiedSieve.CollisionAccounting.complete_correction_total
#print axioms CertifiedSieve.CollisionAccounting.collision_count_from_correction
#print axioms CertifiedSieve.CollisionAccounting.unitCarry_prefix
#print axioms CertifiedSieve.CollisionAccounting.unitCarry_period_requires_divisibility
#print axioms CertifiedSieve.CollisionAccounting.unitCorrection_period_requires_divisibility

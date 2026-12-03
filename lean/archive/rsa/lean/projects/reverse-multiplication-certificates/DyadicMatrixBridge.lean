import DyadicOrbitIsometry

/-!
# Actual walk iterates and dyadic matrix displacement

By Dom the Developer.

This connects the actual finite modular walk to the previously defined
matrix powers and dyadic coefficients. Denominators are proved invertible
from the actual unit-valued iterates, rather than assumed invertible.
No exact orbit cardinality or efficient factor selector is asserted.
-/

namespace KnownNReversibility.Dyadic

def walkMatrix {k : ℕ} (N : DyadicState k) : Matrix2 (DyadicRing k) :=
  conjugateForm ((N : DyadicRing k) + 1) 1 1

def matrixNumerator {k : ℕ} (N x : DyadicState k) (n : ℕ) : DyadicRing k :=
  let C := matPow (walkMatrix N) n
  C.1.1 * ((x : DyadicRing k) - 1) + C.1.2

def matrixDenominator {k : ℕ} (N x : DyadicState k) (n : ℕ) : DyadicRing k :=
  let C := matPow (walkMatrix N) n
  C.2.1 * ((x : DyadicRing k) - 1) + C.2.2

theorem matrixCoordinates_zero {k : ℕ} (N x : DyadicState k) :
    matrixNumerator N x 0 = (x : DyadicRing k) - 1 ∧
    matrixDenominator N x 0 = 1 := by
  simp [matrixNumerator, matrixDenominator, matPow, matOne]

/-- Exact matrix-coordinate update, with the centered variable `x-1`. -/
theorem matrixCoordinates_succ {k : ℕ} (N x : DyadicState k) (n : ℕ) :
    matrixNumerator N x (n + 1) =
      matrixNumerator N x n + ((N : DyadicRing k) + 1) * matrixDenominator N x n ∧
    matrixDenominator N x (n + 1) =
      matrixNumerator N x n + matrixDenominator N x n := by
  constructor <;>
    simp only [matrixNumerator, matrixDenominator, matPow, matMul, walkMatrix, conjugateForm] <;>
    ring

/-- Every actual iterate is represented by the matrix coordinates, and the
denominator is a unit. These two facts are established simultaneously. -/
theorem iterate_matrix_coordinates {k : ℕ} (N x : DyadicState k) (n : ℕ) :
    (((step N)^[n] x : DyadicRing k) - 1) * matrixDenominator N x n =
      matrixNumerator N x n ∧
    IsUnit (matrixDenominator N x n) := by
  induction n with
  | zero =>
    constructor
    · simp only [Function.iterate_zero_apply, (matrixCoordinates_zero N x).1,
        (matrixCoordinates_zero N x).2, mul_one]
    · rw [(matrixCoordinates_zero N x).2]
      exact isUnit_one
  | succ n ih =>
    let z := (step N)^[n] x
    have hd : matrixDenominator N x (n + 1) =
        (z : DyadicRing k) * matrixDenominator N x n := by
      rw [(matrixCoordinates_succ N x n).2, ← ih.1]
      dsimp only [z]
      ring
    constructor
    · rw [Function.iterate_succ_apply', coe_step, hd,
        (matrixCoordinates_succ N x n).1, ← ih.1]
      change (stepValue N z - 1) * ((z : DyadicRing k) * matrixDenominator N x n) =
        ((z : DyadicRing k) - 1) * matrixDenominator N x n +
          ((N : DyadicRing k) + 1) * matrixDenominator N x n
      have hz : (z : DyadicRing k) * ↑(z⁻¹) = 1 := z.val_inv
      calc
        (stepValue N z - 1) * ((z : DyadicRing k) * matrixDenominator N x n) =
            ((z : DyadicRing k) + (N : DyadicRing k) * ((z : DyadicRing k) * ↑(z⁻¹))) *
              matrixDenominator N x n := by
          unfold stepValue translatedUnitPartner
          ring
        _ = _ := by rw [hz]; ring
    · rw [hd]
      exact z.isUnit.mul ih.2

/-- In particular, every matrix denominator is invertible without an extra hypothesis. -/
theorem matrixDenominator_isUnit {k : ℕ} (N x : DyadicState k) (n : ℕ) :
    IsUnit (matrixDenominator N x n) := (iterate_matrix_coordinates N x n).2

/-- The denominator recurrence is multiplication by the current actual state. -/
theorem matrixDenominator_succ {k : ℕ} (N x : DyadicState k) (n : ℕ) :
    matrixDenominator N x (n + 1) =
      ((step N)^[n] x : DyadicRing k) * matrixDenominator N x n := by
  rw [(matrixCoordinates_succ N x n).2, ← (iterate_matrix_coordinates N x n).1]
  ring

/-- The existing natural dyadic coefficients represent the same powers in
every commutative semiring after casting. -/
theorem dyadicCoefficients_matrix_cast {R : Type*} [CommSemiring R] (A j : ℕ) :
    matPow (conjugateForm (A : R) 1 1) (2 ^ j) =
      conjugateForm (A : R) ((dyadicCoefficients A j).1 : R)
        ((dyadicCoefficients A j).2 : R) := by
  induction j with
  | zero => simp [dyadicCoefficients, matPow, matMul_one]
  | succ j ih =>
    have he : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; omega
    rw [he, matPow_add, ih, conjugateForm_square]
    simp only [dyadicCoefficients, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]

theorem walkMatrix_dyadic (k N j : ℕ) (hN : Odd N) :
    matPow (walkMatrix (ofOdd k N hN)) (2 ^ j) =
      conjugateForm ((N : DyadicRing k) + 1)
        ((dyadicCoefficients (N + 1) j).1 : DyadicRing k)
        ((dyadicCoefficients (N + 1) j).2 : DyadicRing k) := by
  simpa only [walkMatrix, coe_ofOdd, Nat.cast_add, Nat.cast_one] using
    (dyadicCoefficients_matrix_cast (R := DyadicRing k) (N + 1) j)

/-- Exact dyadic denominator for the actual walk. -/
theorem matrixDenominator_dyadic (k N j : ℕ) (hN : Odd N) (x : DyadicState k) :
    matrixDenominator (ofOdd k N hN) x (2 ^ j) =
      ((dyadicCoefficients (N + 1) j).1 : DyadicRing k) +
        ((dyadicCoefficients (N + 1) j).2 : DyadicRing k) * ((x : DyadicRing k) - 1) := by
  simp only [matrixDenominator, walkMatrix_dyadic k N j hN, conjugateForm]
  ring

/-- The denominator in the dyadic displacement formula is a proved unit. -/
theorem dyadicDenominator_isUnit (k N j : ℕ) (hN : Odd N) (x : DyadicState k) :
    IsUnit (((dyadicCoefficients (N + 1) j).1 : DyadicRing k) +
      ((dyadicCoefficients (N + 1) j).2 : DyadicRing k) * ((x : DyadicRing k) - 1)) := by
  rw [← matrixDenominator_dyadic k N j hN x]
  exact matrixDenominator_isUnit (ofOdd k N hN) x (2 ^ j)

/-- The actual `2^j`-step displacement has the claimed cleared denominator.
This is a bridge to the existing dyadic coefficient theorem, with no
assumption about the unknown orbit or its cardinality. -/
theorem iterate_dyadic_displacement (k N j : ℕ) (hN : Odd N) (x : DyadicState k) :
    (((step (ofOdd k N hN))^[2 ^ j] x : DyadicRing k) - (x : DyadicRing k)) *
      (((dyadicCoefficients (N + 1) j).1 : DyadicRing k) +
        ((dyadicCoefficients (N + 1) j).2 : DyadicRing k) * ((x : DyadicRing k) - 1)) =
    ((dyadicCoefficients (N + 1) j).2 : DyadicRing k) *
      orbitPolynomial (N : DyadicRing k) (x : DyadicRing k) := by
  let a : DyadicRing k := (dyadicCoefficients (N + 1) j).1
  let b : DyadicRing k := (dyadicCoefficients (N + 1) j).2
  let z : DyadicRing k := ((step (ofOdd k N hN))^[2 ^ j] x : DyadicRing k)
  have hc := (iterate_matrix_coordinates (ofOdd k N hN) x (2 ^ j)).1
  rw [matrixDenominator_dyadic k N j hN x] at hc
  simp only [matrixNumerator, walkMatrix_dyadic k N j hN, conjugateForm] at hc
  change (z - 1) * (a + b * ((x : DyadicRing k) - 1)) =
    a * ((x : DyadicRing k) - 1) + ((N : DyadicRing k) + 1) * b at hc
  change (z - (x : DyadicRing k)) * (a + b * ((x : DyadicRing k) - 1)) =
    b * orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)
  calc
    (z - (x : DyadicRing k)) * (a + b * ((x : DyadicRing k) - 1)) =
        (z - 1) * (a + b * ((x : DyadicRing k) - 1)) -
          ((x : DyadicRing k) - 1) * (a + b * ((x : DyadicRing k) - 1)) := by ring
    _ = a * ((x : DyadicRing k) - 1) + ((N : DyadicRing k) + 1) * b -
        ((x : DyadicRing k) - 1) * (a + b * ((x : DyadicRing k) - 1)) := by rw [hc]
    _ = _ := by unfold orbitPolynomial; ring

/-- Exact divisibility of an actual dyadic jump, after cancelling its proved
unit denominator. -/
theorem iterate_dyadic_divisibility_iff (k N j : ℕ) (hN : Odd N)
    (x : DyadicState k) (d : DyadicRing k) :
    d ∣ ((step (ofOdd k N hN))^[2 ^ j] x : DyadicRing k) - (x : DyadicRing k) ↔
    d ∣ ((dyadicCoefficients (N + 1) j).2 : DyadicRing k) *
      orbitPolynomial (N : DyadicRing k) (x : DyadicRing k) := by
  have hu := dyadicDenominator_isUnit k N j hN x
  rw [← hu.dvd_mul_right, iterate_dyadic_displacement k N j hN x]

end KnownNReversibility.Dyadic

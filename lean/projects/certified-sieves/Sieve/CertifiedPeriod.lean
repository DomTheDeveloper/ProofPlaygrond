import Sieve.BulkPolynomial

/-!
# Finite certificates for modular polynomial periods

`periodCheck p D m` checks that every coefficient of `p(x+m)-p(x)` is
zero modulo `D`. Acceptance therefore proves a period for every integer input,
including negative inputs. The checker does not sample values and does not
assert that the supplied period is minimal.

Coefficient divisibility is sufficient but not necessary for polynomial
functions to vanish modulo an integer modulus. The final counterexample
exhibits the failure of necessity already modulo two.
-/

namespace CertifiedSieve.CertifiedPeriod

open IntegerPolynomial

/-- A finite coefficientwise divisibility check; trailing zeros are allowed. -/
def coefficientsDivisible : Poly → Int → Bool
  | [], _ => true
  | c :: p, D => decide (c % D = 0) && coefficientsDivisible p D

/-- A sufficient certificate that two polynomial evaluations agree modulo D. -/
def congruenceCheck (p q : Poly) (D : Int) : Bool :=
  coefficientsDivisible (sub p q) D

/-- Certify a supplied period through the exact shifted coefficient residual. -/
def periodCheck (p : Poly) (D : Int) (m : Nat) : Bool :=
  congruenceCheck (shiftBy p (m : Int)) p D

theorem coefficientsDivisible_eq_true_iff (p : Poly) (D : Int) :
    coefficientsDivisible p D = true ↔ ∀ c, c ∈ p → D ∣ c := by
  induction p with
  | nil => simp [coefficientsDivisible]
  | cons c p ih =>
    simp [coefficientsDivisible, ih, Int.dvd_iff_emod_eq_zero]

/-- Soundness uses no sign or nonzero assumption on the modulus. -/
theorem coefficientsDivisible_sound (p : Poly) (D : Int)
    (accepted : coefficientsDivisible p D = true) (x : Int) :
    eval p x % D = 0 := by
  induction p with
  | nil => simp [eval]
  | cons c p ih =>
    have ha : c % D = 0 ∧ coefficientsDivisible p D = true := by
      simpa [coefficientsDivisible] using accepted
    simp only [eval, Int.add_emod, Int.mul_emod, ha.1, ih ha.2,
      Int.mul_zero, Int.zero_add, Int.zero_emod]

theorem congruenceCheck_sound (p q : Poly) (D : Int)
    (accepted : congruenceCheck p q D = true) (x : Int) :
    eval p x % D = eval q x % D := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have hz := coefficientsDivisible_sound (sub p q) D accepted x
  simpa only [eval_sub] using hz

theorem periodCheck_sound (p : Poly) (D : Int) (m : Nat)
    (accepted : periodCheck p D m = true) (x : Int) :
    eval p (x + (m : Int)) % D = eval p x % D := by
  have h := congruenceCheck_sound (shiftBy p (m : Int)) p D accepted x
  simpa only [eval_shiftBy] using h

/-- The two polynomial period certificates imply the correction sequence's
period. No period is inferred from a finite sample of sequence values. -/
theorem correction_period_of_checks (P E : Poly) (D m : Nat)
    (hP : periodCheck P (D : Int) m = true)
    (hE : periodCheck E (D : Int) m = true) :
    Periodic.HasPeriod (BulkPolynomial.remainderCorrection P E D) m := by
  intro n
  have hp := periodCheck_sound P (D : Int) m hP (n : Int)
  have he := periodCheck_sound E (D : Int) m hE (n : Int)
  unfold BulkPolynomial.remainderCorrection Periodic.correction BulkPolynomial.sequence
  simp only [Int.natCast_add]
  rw [Int.add_emod (eval P ((n : Int) + (m : Int)))
    (eval E ((n : Int) + (m : Int))) (D : Int),
    Int.add_emod (eval P (n : Int)) (eval E (n : Int)) (D : Int), hp, he]

/-- For an affine polynomial the check reduces to divisibility of slope times
period. This characterization holds for arbitrary signed coefficients/moduli. -/
theorem periodCheck_affine_iff (c b D : Int) (m : Nat) :
    periodCheck [c, b] D m = true ↔ (b * (m : Int)) % D = 0 := by
  have hc : c + ((m : Int) * b + -c) = b * (m : Int) := by
    rw [Int.mul_comm (m : Int) b]
    omega
  have hb : b + -b = 0 := by omega
  simp [periodCheck, congruenceCheck, shiftBy, add, shiftDegree,
    scale, sub, neg, coefficientsDivisible, Int.add_assoc, hc, hb]

/-- A universal accepted family: c+k*b*x has period m modulo k*m. -/
theorem affine_scaled_periodCheck (c b k : Int) (m : Nat) :
    periodCheck [c, k * b] (k * (m : Int)) m = true := by
  rw [periodCheck_affine_iff]
  have h : k * b * (m : Int) = (k * (m : Int)) * b := by ac_rfl
  rw [h]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_right _ _)

/-- Two such affine polynomials share the certified correction period m.
Applications using a positive period/modulus impose those conditions separately. -/
theorem affine_scaled_correction_period (c d b e : Int) (k m : Nat) :
    Periodic.HasPeriod
      (BulkPolynomial.remainderCorrection [c, (k : Int) * b]
        [d, (k : Int) * e] (k * m)) m := by
  apply correction_period_of_checks
  · simpa only [Int.natCast_mul] using affine_scaled_periodCheck c b (k : Int) m
  · simpa only [Int.natCast_mul] using affine_scaled_periodCheck d e (k : Int) m

/-- A closed certificate supplies period 2 for both polynomials modulo 12. -/
theorem shorter_period_certificates :
    periodCheck [1, 6, 3] 12 2 = true ∧
    periodCheck [-3, 6] 12 2 = true ∧ (2 : Nat) < 12 := by
  decide

theorem shorter_correction_period :
    Periodic.HasPeriod (BulkPolynomial.remainderCorrection [1, 6, 3] [-3, 6] 12) 2 :=
  correction_period_of_checks [1, 6, 3] [-3, 6] 12 2
    shorter_period_certificates.1 shorter_period_certificates.2.1

/-- This correction has period two but does not have period one. -/
theorem shorter_correction_not_period_one :
    ¬ Periodic.HasPeriod (BulkPolynomial.remainderCorrection [1, 6, 3] [-3, 6] 12) 1 := by
  intro h
  have hbad : BulkPolynomial.remainderCorrection [1, 6, 3] [-3, 6] 12 1 ≠
      BulkPolynomial.remainderCorrection [1, 6, 3] [-3, 6] 12 0 := by decide
  exact hbad (h 0)

/-- x(x-1) vanishes modulo two at every integer, while its coefficient check
fails. Consequently this finite certificate format is sufficient, not complete. -/
theorem coefficient_divisibility_not_necessary :
    (∀ x : Int, eval [0, -1, 1] x % 2 = 0) ∧
      coefficientsDivisible [0, -1, 1] 2 = false := by
  constructor
  · intro x
    have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have h := eval_congruent [0, -1, 1] 2 x (x % 2) (by simp)
    rcases hmod with hzero | hone
    · simpa [hzero, eval] using h
    · simpa [hone, eval] using h
  · decide

/-- The cubic x³-x is zero modulo two at every integer input. -/
theorem cubic_vanishes_mod_two (x : Int) : eval [0, -1, 0, 1] x % 2 = 0 := by
  have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have h := eval_congruent [0, -1, 0, 1] 2 x (x % 2) (by simp)
  rcases hmod with hzero | hone
  · simpa [hzero, eval] using h
  · simpa [hone, eval] using h

/-- A true period can be rejected: the difference polynomial 3x²+3x has odd
coefficients even though every one of its integer evaluations is even. -/
theorem period_certificate_not_complete :
    (∀ x : Int, eval [0, -1, 0, 1] (x + 1) % 2 = eval [0, -1, 0, 1] x % 2) ∧
      periodCheck [0, -1, 0, 1] 2 1 = false := by
  constructor
  · intro x
    rw [cubic_vanishes_mod_two (x + 1), cubic_vanishes_mod_two x]
  · decide

end CertifiedSieve.CertifiedPeriod

#print axioms CertifiedSieve.CertifiedPeriod.coefficientsDivisible_eq_true_iff
#print axioms CertifiedSieve.CertifiedPeriod.coefficientsDivisible_sound
#print axioms CertifiedSieve.CertifiedPeriod.congruenceCheck_sound
#print axioms CertifiedSieve.CertifiedPeriod.periodCheck_sound
#print axioms CertifiedSieve.CertifiedPeriod.correction_period_of_checks
#print axioms CertifiedSieve.CertifiedPeriod.periodCheck_affine_iff
#print axioms CertifiedSieve.CertifiedPeriod.affine_scaled_periodCheck
#print axioms CertifiedSieve.CertifiedPeriod.affine_scaled_correction_period
#print axioms CertifiedSieve.CertifiedPeriod.shorter_period_certificates
#print axioms CertifiedSieve.CertifiedPeriod.shorter_correction_period
#print axioms CertifiedSieve.CertifiedPeriod.shorter_correction_not_period_one
#print axioms CertifiedSieve.CertifiedPeriod.coefficient_divisibility_not_necessary
#print axioms CertifiedSieve.CertifiedPeriod.cubic_vanishes_mod_two
#print axioms CertifiedSieve.CertifiedPeriod.period_certificate_not_complete

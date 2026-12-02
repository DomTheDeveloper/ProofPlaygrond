import Sieve.BulkPolynomial

/-!
# True periods of the quadratic root indicator and its correction sequence

For a positive odd modulus `D`, every period of the indicator of `D | x^2-1`
is a multiple of `D`. This is a statement about actual sequence periodicity,
not about acceptance by a sufficient coefficient checker.

The two roots `+1` and `-1` suffice. In the natural-index API, `D-1` represents
the second root. Shifting both roots by a period gives divisibility of
`(m+1)^2-1` and `(m-1)^2-1`; subtracting gives `D | 4*m`. A supplied inverse
of four cancels the multiplier. For odd `D`, such a witness follows directly
from the two possible residues modulo four.

The floor increment for `P(x)=x^2-2` and `E(x)=1` is exactly this indicator.
The exact cancellation identity transfers true correction periods to and from
indicator periods. Thus allowing correction-only certificates cannot shorten
the period on this fixed quadratic row. No root search, factoring algorithm,
or computational complexity improvement is asserted.
-/

namespace CertifiedSieve.RootPeriod

/-- The natural-index indicator of the integer congruence `x^2 = 1 (mod D)`. -/
def rootIndicator (D n : Nat) : Int :=
  if ((n : Int) * (n : Int) - 1) % (D : Int) = 0 then 1 else 0

theorem rootIndicator_eq_one_iff (D n : Nat) :
    rootIndicator D n = 1 ↔ (D : Int) ∣ (n : Int) * (n : Int) - 1 := by
  simp [rootIndicator, Int.dvd_iff_emod_eq_zero]

theorem rootIndicator_one (D : Nat) : rootIndicator D 1 = 1 := by
  simp [rootIndicator]

/-- Congruent signed representatives have the same quadratic root condition. -/
theorem square_root_of_congruent (D x y : Int)
    (same : x % D = y % D) (root : D ∣ x * x - 1) : D ∣ y * y - 1 := by
  rw [Int.dvd_iff_emod_eq_zero] at root ⊢
  rw [Int.sub_emod, Int.mul_emod, same] at root
  rw [Int.sub_emod, Int.mul_emod]
  exact root

/-- No oddness assumption is needed before cancelling the factor four. -/
theorem rootIndicator_period_four_multiple (D m : Nat) (positive : 0 < D)
    (period : Periodic.HasPeriod (rootIndicator D) m) :
    (D : Int) ∣ 4 * (m : Int) := by
  have plus_value : rootIndicator D (1 + m) = 1 :=
    (period 1).trans (rootIndicator_one D)
  have plus : (D : Int) ∣ ((m : Int) + 1) * ((m : Int) + 1) - 1 := by
    have h := (rootIndicator_eq_one_iff D (1 + m)).mp plus_value
    have cast : ((1 + m : Nat) : Int) = (m : Int) + 1 := by omega
    simpa only [cast] using h
  have minus_residue : (D : Int) ∣
      ((D - 1 : Nat) : Int) * ((D - 1 : Nat) : Int) - 1 := by
    apply square_root_of_congruent (D : Int) (-1)
    · have cast : ((D - 1 : Nat) : Int) = -1 + (D : Int) := by omega
      rw [cast, Int.add_emod_self]
    · simp
  have minus_value : rootIndicator D (D - 1 + m) = 1 :=
    (period (D - 1)).trans ((rootIndicator_eq_one_iff D (D - 1)).mpr minus_residue)
  have minus : (D : Int) ∣ ((m : Int) - 1) * ((m : Int) - 1) - 1 := by
    apply square_root_of_congruent (D : Int) ((D - 1 + m : Nat) : Int)
    · have cast : ((D - 1 + m : Nat) : Int) = (m : Int) - 1 + (D : Int) := by omega
      rw [cast, Int.add_emod_self]
    · exact (rootIndicator_eq_one_iff D (D - 1 + m)).mp minus_value
  have difference := Int.dvd_sub plus minus
  have identity :
      (((m : Int) + 1) * ((m : Int) + 1) - 1) -
        (((m : Int) - 1) * ((m : Int) - 1) - 1) = 4 * (m : Int) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.one_mul, Int.mul_one]
    omega
  simpa only [identity] using difference

/-- Cancellation uses a finite inverse certificate and no primality premise. -/
theorem four_multiple_cancel (D n inverse : Int)
    (inverse_certificate : D ∣ inverse * 4 - 1)
    (multiple : D ∣ 4 * n) : D ∣ n := by
  have scaled : D ∣ inverse * (4 * n) :=
    Int.dvd_trans multiple (Int.dvd_mul_left inverse (4 * n))
  have error : D ∣ (inverse * 4 - 1) * n :=
    Int.dvd_trans inverse_certificate (Int.dvd_mul_right (inverse * 4 - 1) n)
  have difference := Int.dvd_sub scaled error
  have identity : inverse * (4 * n) - (inverse * 4 - 1) * n = n := by
    rw [Int.sub_mul, Int.one_mul, ← Int.mul_assoc]
    omega
  simpa only [identity] using difference

theorem rootIndicator_period_divides_of_inverse (D m : Nat) (positive : 0 < D)
    (inverse : Int) (inverse_certificate : (D : Int) ∣ inverse * 4 - 1)
    (period : Periodic.HasPeriod (rootIndicator D) m) : D ∣ m := by
  exact Int.ofNat_dvd.mp (four_multiple_cancel (D : Int) (m : Int) inverse
    inverse_certificate (rootIndicator_period_four_multiple D m positive period))

/-- Oddness supplies an inverse of four without a coprimality library.
The witnesses come from `D = 4*q+1` or `D = 4*q+3`. -/
theorem odd_supplies_four_inverse (D : Nat) (odd : D % 2 = 1) :
    ∃ inverse : Int, (D : Int) ∣ inverse * 4 - 1 := by
  have residue : (D : Int) % 4 = 1 ∨ (D : Int) % 4 = 3 := by omega
  rcases residue with one | three
  · refine ⟨-((D : Int) / 4), -1, ?_⟩
    omega
  · refine ⟨(D : Int) / 4 + 1, 1, ?_⟩
    omega

theorem rootIndicator_period_divides_odd (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) (period : Periodic.HasPeriod (rootIndicator D) m) :
    D ∣ m := by
  obtain ⟨inverse, certificate⟩ := odd_supplies_four_inverse D odd
  exact rootIndicator_period_divides_of_inverse D m positive inverse certificate period

/-- The concrete floor increment is precisely the quadratic root indicator. -/
theorem quadratic_floorDiff_eq_indicator (D : Nat) (positive : 0 < D) (n : Nat) :
    Cancellation.floorDiff (BulkPolynomial.sequence [-2, 0, 1] n)
      (BulkPolynomial.sequence [1] n) (D : Int) = rootIndicator D n := by
  have numerator : BulkPolynomial.sequence [-2, 0, 1] n =
      (n : Int) * (n : Int) - 2 := by
    simp only [BulkPolynomial.sequence, IntegerPolynomial.eval, Int.mul_zero,
      Int.add_zero, Int.mul_one, Int.zero_add]
    omega
  have offset : BulkPolynomial.sequence [1] n = 1 := by
    simp [BulkPolynomial.sequence, IntegerPolynomial.eval]
  rw [numerator, offset, Cancellation.single_step _ _ (by omega)]
  have identity : (n : Int) * (n : Int) - 2 + 1 = (n : Int) * (n : Int) - 1 := by omega
  rw [identity]
  rfl

theorem scaled_indicator_correction (D : Nat) (positive : 0 < D) (n : Nat) :
    (D : Int) * rootIndicator D n =
      1 + BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D n := by
  have identity := Periodic.floorDiff_correction
    (BulkPolynomial.sequence [-2, 0, 1] n) (BulkPolynomial.sequence [1] n) (D : Int)
  rw [quadratic_floorDiff_eq_indicator D positive n] at identity
  simpa [BulkPolynomial.remainderCorrection, Periodic.correction,
    BulkPolynomial.sequence, IntegerPolynomial.eval] using identity

/-- True correction periods and true root-indicator periods are equivalent.
The forward direction cancels the positive denominator in the exact identity. -/
theorem correction_hasPeriod_iff_indicator (D m : Nat) (positive : 0 < D) :
    Periodic.HasPeriod (BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D) m ↔
      Periodic.HasPeriod (rootIndicator D) m := by
  constructor
  · intro period n
    apply (Int.mul_eq_mul_left_iff (show (D : Int) ≠ 0 by omega)).mp
    rw [scaled_indicator_correction D positive (n + m),
      scaled_indicator_correction D positive n, period n]
  · intro period n
    have next := scaled_indicator_correction D positive (n + m)
    have previous := scaled_indicator_correction D positive n
    rw [period n] at next
    omega

theorem correction_period_divides_of_inverse (D m : Nat) (positive : 0 < D)
    (inverse : Int) (inverse_certificate : (D : Int) ∣ inverse * 4 - 1)
    (period : Periodic.HasPeriod
      (BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D) m) : D ∣ m :=
  rootIndicator_period_divides_of_inverse D m positive inverse inverse_certificate
    ((correction_hasPeriod_iff_indicator D m positive).mp period)

theorem correction_period_divides_odd (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1)
    (period : Periodic.HasPeriod
      (BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D) m) : D ∣ m :=
  rootIndicator_period_divides_odd D m positive odd
    ((correction_hasPeriod_iff_indicator D m positive).mp period)

/-- The obstruction is exact: for odd positive `D`, the true correction
periods are precisely multiples of `D`, including the vacuous zero period. -/
theorem correction_period_iff_divides (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) :
    Periodic.HasPeriod (BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D) m ↔
      D ∣ m := by
  constructor
  · exact correction_period_divides_odd D m positive odd
  · rintro ⟨k, rfl⟩ n
    simpa only [Nat.mul_comm] using Periodic.periodic_add_mul
      (BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D) D
      (BulkPolynomial.correction_period [-2, 0, 1] [1] D) k n

theorem rootIndicator_period_iff_divides (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) : Periodic.HasPeriod (rootIndicator D) m ↔ D ∣ m :=
  (correction_hasPeriod_iff_indicator D m positive).symm.trans
    (correction_period_iff_divides D m positive odd)

/-- No positive correction period shorter than the odd denominator exists. -/
theorem correction_period_lower_bound (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) (positive_period : 0 < m)
    (period : Periodic.HasPeriod
      (BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D) m) : D ≤ m :=
  Nat.le_of_dvd positive_period (correction_period_divides_odd D m positive odd period)

end CertifiedSieve.RootPeriod

#print axioms CertifiedSieve.RootPeriod.rootIndicator_eq_one_iff
#print axioms CertifiedSieve.RootPeriod.rootIndicator_one
#print axioms CertifiedSieve.RootPeriod.square_root_of_congruent
#print axioms CertifiedSieve.RootPeriod.rootIndicator_period_four_multiple
#print axioms CertifiedSieve.RootPeriod.four_multiple_cancel
#print axioms CertifiedSieve.RootPeriod.rootIndicator_period_divides_of_inverse
#print axioms CertifiedSieve.RootPeriod.odd_supplies_four_inverse
#print axioms CertifiedSieve.RootPeriod.rootIndicator_period_divides_odd
#print axioms CertifiedSieve.RootPeriod.quadratic_floorDiff_eq_indicator
#print axioms CertifiedSieve.RootPeriod.scaled_indicator_correction
#print axioms CertifiedSieve.RootPeriod.correction_hasPeriod_iff_indicator
#print axioms CertifiedSieve.RootPeriod.correction_period_divides_of_inverse
#print axioms CertifiedSieve.RootPeriod.correction_period_divides_odd
#print axioms CertifiedSieve.RootPeriod.correction_period_iff_divides
#print axioms CertifiedSieve.RootPeriod.rootIndicator_period_iff_divides
#print axioms CertifiedSieve.RootPeriod.correction_period_lower_bound

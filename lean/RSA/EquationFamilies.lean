import Std

/-!
# Integer equation families with a shared product

This module records exact algebraic dependencies behind weighted quadratic
families. It extends the identities in `RSA.ToothIdentities` and
`RSA.WindowGeometry` without importing their geometric hypotheses. All
parameters are integers; positivity or divisibility is stated when needed.

The shared-product theorem identifies discriminant *functions evaluated at
the same coordinate*. It does not identify the weighted coordinates attached
to different coefficient pairs. The coordinate-difference theorem records
the latter distinction explicitly.

The module contains identities and obstruction certificates, not a search
algorithm or a complexity claim.
-/

namespace RSA.EquationFamilies

/-- The weighted sum with the coefficient convention used by CoverageCore. -/
def weightedSum (a b p q : Int) : Int := a * q + b * p

/-- The corresponding signed weighted difference. -/
def weightedDifference (a b p q : Int) : Int := a * q - b * p

/-- A family is indexed by the product `multiplier`; `coordinate` is free. -/
def discriminant (N multiplier coordinate : Int) : Int :=
  coordinate ^ 2 - 4 * multiplier * N

/-- An integer square, including zero. -/
def IsSquare (value : Int) : Prop := ∃ root : Int, value = root ^ 2

theorem weighted_sum_add_difference (a b p q : Int) :
    weightedSum a b p q + weightedDifference a b p q = 2 * a * q := by
  unfold weightedSum weightedDifference
  grind

theorem weighted_sum_sub_difference (a b p q : Int) :
    weightedSum a b p q - weightedDifference a b p q = 2 * b * p := by
  unfold weightedSum weightedDifference
  grind

theorem weighted_discriminant_identity (a b p q : Int) :
    (weightedSum a b p q) ^ 2 - 4 * (a * b) * (p * q) =
      (weightedDifference a b p q) ^ 2 := by
  unfold weightedSum weightedDifference
  grind

theorem weighted_discriminant (N a b p q : Int) (hN : N = p * q) :
    discriminant N (a * b) (weightedSum a b p q) =
      (weightedDifference a b p q) ^ 2 := by
  subst N
  exact weighted_discriminant_identity a b p q

theorem weighted_polynomial (a b p q X : Int) :
    (X - a * q) * (X - b * p) =
      X ^ 2 - weightedSum a b p q * X + (a * b) * (p * q) := by
  unfold weightedSum
  grind

/-- Equal coefficient products give the same free-coordinate polynomial. -/
theorem shared_discriminant (N a b c d coordinate : Int)
    (hproduct : a * b = c * d) :
    discriminant N (a * b) coordinate = discriminant N (c * d) coordinate := by
  rw [hproduct]

theorem shared_discriminant_function (N a b c d : Int)
    (hproduct : a * b = c * d) :
    discriminant N (a * b) = discriminant N (c * d) := by
  rw [hproduct]

/-- Clearing denominators exposes the difference between distinct weighted
coordinates, even when their discriminant polynomials coincide. -/
theorem shared_product_coordinate_difference (M a b c d p q : Int)
    (hab : a * b = M) (hcd : c * d = M) :
    (a * c) * (weightedSum a b p q - weightedSum c d p q) =
      (a - c) * (q * a * c - M * p) := by
  unfold weightedSum
  grind

/-- If the first coefficients differ, coincident weighted coordinates force
an additional exact equation. No cancellation by `a` or `c` is assumed. -/
theorem shared_product_coordinate_coincidence (M a b c d p q : Int)
    (hab : a * b = M) (hcd : c * d = M) (hac : a ≠ c)
    (hsum : weightedSum a b p q = weightedSum c d p q) :
    q * a * c = M * p := by
  have h := shared_product_coordinate_difference M a b c d p q hab hcd
  rw [hsum] at h
  have hz : (a - c) * (q * a * c - M * p) = 0 := by grind
  have factors := Int.mul_eq_zero.mp hz
  omega

/-- For nonzero first coefficients the cleared equation is also sufficient. -/
theorem shared_product_coordinate_coincidence_iff (M a b c d p q : Int)
    (hab : a * b = M) (hcd : c * d = M) (ha : a ≠ 0) (hc : c ≠ 0) :
    weightedSum a b p q = weightedSum c d p q ↔
      a = c ∨ q * a * c = M * p := by
  have h := shared_product_coordinate_difference M a b c d p q hab hcd
  constructor
  · intro hs
    by_cases heq : a = c
    · exact Or.inl heq
    · exact Or.inr (shared_product_coordinate_coincidence M a b c d p q hab hcd heq hs)
  · intro hright
    have hz : (a * c) * (weightedSum a b p q - weightedSum c d p q) = 0 := by
      rcases hright with heq | heq <;> rw [heq] at h <;> grind
    have factors := Int.mul_eq_zero.mp hz
    rcases factors with hzero | hzero
    · have factors' := Int.mul_eq_zero.mp hzero
      exact False.elim (factors'.elim ha hc)
    · omega

/-- Bilinear polarization of two weighted sum/difference pairs. -/
theorem weighted_polarization (a b c d p q : Int) :
    weightedSum a b p q * weightedSum c d p q -
      weightedDifference a b p q * weightedDifference c d p q =
        2 * (a * d + b * c) * (p * q) := by
  unfold weightedSum weightedDifference
  grind

theorem weighted_determinant (a b c d p q : Int) :
    weightedSum a b p q * weightedDifference c d p q -
      weightedDifference a b p q * weightedSum c d p q =
        2 * (b * c - a * d) * (p * q) := by
  unfold weightedSum weightedDifference
  grind

theorem sum_gap_product (p q : Int) :
    (p + q) ^ 2 - (p - q) ^ 2 = 4 * (p * q) := by
  grind

theorem sum_product_polynomial (p q X : Int) :
    (X - p) * (X - q) = X ^ 2 - (p + q) * X + p * q := by
  grind

/-- Over the integers, sum and product determine an unordered pair. -/
theorem pair_eq_or_swap_of_sum_product (p q r s : Int)
    (hsum : p + q = r + s) (hproduct : p * q = r * s) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  have hz : (p - r) * (p - s) = 0 := by grind
  rcases Int.mul_eq_zero.mp hz with hzero | hzero
  · left
    omega
  · right
    omega

/-- A square discriminant alone does not supply integral coordinates;
the two displayed reconstruction equations provide that certificate. -/
theorem sum_gap_reconstruction (N S D p q : Int)
    (hp : 2 * p = S + D) (hq : 2 * q = S - D)
    (hdisc : S ^ 2 - 4 * N = D ^ 2) :
    p + q = S ∧ p - q = D ∧ p * q = N := by
  grind

theorem weighted_discriminant_isSquare (N a b p q : Int) (hN : N = p * q) :
    IsSquare (discriminant N (a * b) (weightedSum a b p q)) := by
  exact ⟨weightedDifference a b p q, weighted_discriminant N a b p q hN⟩

/-- A nonsquare discriminant excludes a claimed weighted coordinate. -/
theorem nonsquare_obstruction (N a b coordinate : Int)
    (hnonsquare : ¬ IsSquare (discriminant N (a * b) coordinate)) :
    ∀ p q : Int, N = p * q → coordinate ≠ weightedSum a b p q := by
  intro p q hN hcoordinate
  apply hnonsquare
  rw [hcoordinate]
  exact weighted_discriminant_isSquare N a b p q hN

/-- Local obstruction certificates use only residues. A modulus need not be
positive for soundness; useful finite enumeration normally assumes it is. -/
theorem residue_square_obstruction (value modulus : Int)
    (hlocal : ∀ root : Int, value % modulus ≠ root ^ 2 % modulus) :
    ¬ IsSquare value := by
  rintro ⟨root, hroot⟩
  exact hlocal root (congrArg (fun x : Int => x % modulus) hroot)

/-- Exact stationary-distance identity with every denominator cleared.
When `u` and `v` are nonzero, the hypothesis is the stationary equation for
`x ↦ a*x + b*N/x` at the rational center `u/v`. The integer identity itself
needs no division, nonvanishing hypothesis, or positivity assumption. -/
theorem stationary_distance_cleared (N a b p q u v : Int)
    (hN : N = p * q) (hstationary : a * u ^ 2 = b * N * v ^ 2) :
    v ^ 2 * q * weightedSum a b p q - 2 * a * u * v * q =
      a * (v * q - u) ^ 2 := by
  unfold weightedSum
  grind

/-- The symmetric power sum of two integer coordinates. -/
def powerSum (p q : Int) (k : Nat) : Int := p ^ k + q ^ k

@[simp] theorem powerSum_zero (p q : Int) : powerSum p q 0 = 2 := by
  simp [powerSum]

@[simp] theorem powerSum_one (p q : Int) : powerSum p q 1 = p + q := by
  simp [powerSum, Int.pow_one]

/-- A degree-two recurrence determines all symmetric power sums. -/
theorem powerSum_recurrence (p q : Int) (k : Nat) :
    powerSum p q (k + 2) =
      (p + q) * powerSum p q (k + 1) - (p * q) * powerSum p q k := by
  simp only [powerSum, Int.pow_succ]
  grind

/-- Equal first and second elementary symmetric polynomials determine every
power sum, without any assertion that the ordered coordinate pairs agree. -/
theorem powerSum_eq_of_sum_product (p q r s : Int)
    (hsum : p + q = r + s) (hproduct : p * q = r * s) (k : Nat) :
    powerSum p q k = powerSum r s k := by
  have pair (j : Nat) :
      powerSum p q j = powerSum r s j ∧
        powerSum p q (j + 1) = powerSum r s (j + 1) := by
    induction j with
    | zero => simp [hsum]
    | succ j ih =>
      constructor
      · exact ih.2
      · change powerSum p q (j + 2) = powerSum r s (j + 2)
        rw [powerSum_recurrence, powerSum_recurrence, hsum, hproduct, ih.1, ih.2]
  exact (pair k).1

/-- Specialization to weighted coordinates. The recurrence coefficients are
their weighted sum and the shared multiplier times the original product. -/
theorem weighted_powerSum_recurrence (a b p q : Int) (k : Nat) :
    powerSum (a * q) (b * p) (k + 2) =
      weightedSum a b p q * powerSum (a * q) (b * p) (k + 1) -
        ((a * b) * (p * q)) * powerSum (a * q) (b * p) k := by
  rw [powerSum_recurrence]
  unfold weightedSum
  grind

end RSA.EquationFamilies

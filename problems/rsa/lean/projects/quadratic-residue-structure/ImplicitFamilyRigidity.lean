module

public import ImplicitAffineFamily

/-!
# Phase-strip rigidity of implicit affine families

The endpoint interpolation theorem supplies a whole family from two block
certificates. These results constrain how far the family's weighted sum can
move. Every block with the same target, denominator step, and quotient drop
places that weighted sum in the same interval of width strictly less than
the denominator step.

Consequently a family with nonzero weighted-sum slope has fewer row steps
than its denominator step. Adjacent rows that tile one arithmetic progression
must instead have zero weighted-sum slope and admit one ordinary block
certificate. These are structural restrictions on the stated certificate
family, without a general lower bound for other certificate systems.
-/

@[expose] public section

namespace QuadraticResidueStructure

/-- A block certificate traps its nonnegative weighted sum between consecutive
square thresholds separated by the denominator step. -/
theorem affineBlock_certificate_phase_strip (N a h A B L : Int)
    (certificate : AffineDivisorExclusionCertificate N a h A B L) :
    0 ≤ A * h + B * a ∧
      (A * h + B * a) ^ 2 ≤ 4 * (B * h) * (N - 1) ∧
      4 * (B * h) * (N - 1) < (A * h + B * a + h) ^ 2 := by
  have quotientNonnegative : 0 ≤ A := by
    by_contra negative
    have nextNonpositive : A + 1 ≤ 0 := by omega
    have productNonpositive : (A + 1) * a ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg nextNonpositive
        (le_of_lt certificate.positiveOrigin)
    linarith [certificate.positiveTarget, certificate.leftUpper]
  have weightedNonnegative : 0 ≤ A * h + B * a :=
    add_nonneg
      (mul_nonneg quotientNonnegative (le_of_lt certificate.positiveStep))
      (mul_nonneg (le_of_lt certificate.positiveDrop)
        (le_of_lt certificate.positiveOrigin))
  have lower := (affineBlock_maximumBound_iff_weighted_sum N a h A B).mp
    certificate.maximumBound
  have scalePositive : 0 < 4 * (B * h) := by
    have := certificate.positiveDrop
    have := certificate.positiveStep
    positivity
  have targetBelow : N - 1 < (A + 1) * a := by
    linarith [certificate.leftUpper]
  have scaled := mul_lt_mul_of_pos_left targetBelow scalePositive
  have upper : 4 * (B * h) * (N - 1) < (A * h + B * a + h) ^ 2 := by
    nlinarith only [scaled, sq_nonneg (h * (A + 1) - B * a)]
  exact ⟨weightedNonnegative, lower, upper⟩

/-- Two certificates with the same target, denominator step, and quotient
drop have weighted sums differing by strictly less than that step. Their
origins, initial quotients, and lengths may all differ. -/
theorem affineBlock_weighted_sum_difference_lt_step
    (N a₁ a₂ h A₁ A₂ B L₁ L₂ : Int)
    (first : AffineDivisorExclusionCertificate N a₁ h A₁ B L₁)
    (second : AffineDivisorExclusionCertificate N a₂ h A₂ B L₂) :
    -h < (A₂ * h + B * a₂) - (A₁ * h + B * a₁) ∧
      (A₂ * h + B * a₂) - (A₁ * h + B * a₁) < h := by
  rcases affineBlock_certificate_phase_strip N a₁ h A₁ B L₁ first with
    ⟨firstNonnegative, firstLower, firstUpper⟩
  rcases affineBlock_certificate_phase_strip N a₂ h A₂ B L₂ second with
    ⟨secondNonnegative, secondLower, secondUpper⟩
  have stepNonnegative : 0 ≤ h := le_of_lt first.positiveStep
  have secondBelow : A₂ * h + B * a₂ < A₁ * h + B * a₁ + h :=
    (sq_lt_sq₀ secondNonnegative (add_nonneg firstNonnegative stepNonnegative)).mp
      (lt_of_le_of_lt secondLower firstUpper)
  have firstBelow : A₁ * h + B * a₁ < A₂ * h + B * a₂ + h :=
    (sq_lt_sq₀ firstNonnegative (add_nonneg secondNonnegative stepNonnegative)).mp
      (lt_of_le_of_lt firstLower secondUpper)
  constructor <;> linarith

/-- The total weighted-sum drift of a supplied endpoint family is strictly
smaller in absolute value than its within-row denominator step. -/
theorem affineFamily_weighted_drift_lt_step (N a h A B L u v R : Int)
    (endpoints : AffineFamilyEndpoints N a h A B L u v R) :
    |(B * u - h * v) * R| < h := by
  have difference := affineBlock_weighted_sum_difference_lt_step
    N a (a + u * R) h A (A - v * R) B L L endpoints.first endpoints.last
  have driftIdentity :
      ((A - v * R) * h + B * (a + u * R)) - (A * h + B * a) =
        (B * u - h * v) * R := by ring
  rw [driftIdentity] at difference
  exact abs_lt.mpr difference

/-- A nonzero integer weighted-sum slope bounds the number of row steps by
the within-row denominator step. -/
theorem affineFamily_row_length_lt_step_of_nonzero_slope (N a h A B L u v R : Int)
    (endpoints : AffineFamilyEndpoints N a h A B L u v R)
    (nonzeroSlope : B * u - h * v ≠ 0) :
    R < h := by
  have drift := affineFamily_weighted_drift_lt_step N a h A B L u v R endpoints
  rw [abs_mul, abs_of_pos endpoints.rowLengthPositive] at drift
  have slopePositive : 0 < |B * u - h * v| := abs_pos.mpr nonzeroSlope
  have slopeAtLeastOne : (1 : Int) ≤ |B * u - h * v| := by omega
  have rowLengthNonnegative : 0 ≤ R := le_of_lt endpoints.rowLengthPositive
  have rowLengthBound : R ≤ |B * u - h * v| * R := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right slopeAtLeastOne rowLengthNonnegative
  exact lt_of_le_of_lt rowLengthBound drift

/-- If each row starts exactly after the preceding row in one arithmetic
progression, its quotient step is forced to continue the same affine line. -/
theorem affineFamily_adjacent_quotient_step (N a h A B L u v R : Int)
    (endpoints : AffineFamilyEndpoints N a h A B L u v R)
    (adjacent : u = h * (L + 1)) :
    v = B * (L + 1) := by
  have drift := affineFamily_weighted_drift_lt_step N a h A B L u v R endpoints
  have driftIdentity :
      (B * u - h * v) * R = h * ((B * (L + 1) - v) * R) := by
    rw [adjacent]
    ring
  rw [driftIdentity, abs_mul, abs_of_pos endpoints.first.positiveStep] at drift
  have scaled : h * |(B * (L + 1) - v) * R| < h * 1 := by simpa using drift
  have productSmall : |(B * (L + 1) - v) * R| < (1 : Int) :=
    (mul_lt_mul_iff_right₀ endpoints.first.positiveStep).mp scaled
  have productZero : (B * (L + 1) - v) * R = 0 := Int.abs_lt_one_iff.mp productSmall
  have slopeZero : B * (L + 1) - v = 0 :=
    (mul_eq_zero.mp productZero).resolve_right (ne_of_gt endpoints.rowLengthPositive)
  omega

/-- An adjacent implicit family collapses to one longer ordinary block
certificate, with the same origin, initial quotient, and within-row steps. -/
theorem affineFamily_adjacent_single_block (N a h A B L u v R : Int)
    (endpoints : AffineFamilyEndpoints N a h A B L u v R)
    (adjacent : u = h * (L + 1)) :
    AffineDivisorExclusionCertificate N a h A B ((L + 1) * R + L) := by
  have quotientStep := affineFamily_adjacent_quotient_step N a h A B L u v R
    endpoints adjacent
  have lengthPositive : 0 < (L + 1) * R + L := by
    have := endpoints.first.positiveLength
    have := endpoints.rowLengthPositive
    positivity
  refine ⟨endpoints.first.positiveTarget, endpoints.first.positiveOrigin,
    endpoints.first.positiveStep, endpoints.first.positiveDrop, lengthPositive,
    endpoints.first.maximumBound, endpoints.first.leftUpper, ?_⟩
  have lastUpper := endpoints.last.rightUpper
  rw [adjacent, quotientStep] at lastUpper
  convert lastUpper using 1; ring

end QuadraticResidueStructure

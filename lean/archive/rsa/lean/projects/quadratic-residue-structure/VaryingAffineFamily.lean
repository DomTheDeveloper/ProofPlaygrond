module

public import ImplicitAffineFamily

/-!
# Finite certificates for rows with varying denominator steps and quotient drops

The row origin, denominator step, quotient intercept, and quotient drop vary
affinely. The weighted maximum condition becomes a quartic in the row index.
Five scalar Bernstein controls certify its nonnegativity throughout a finite
interval. Two endpoint block certificates control the upper brackets by
concavity, so every intermediate row receives an ordinary block certificate.

The supplied data contain no per-row or per-point correctness premise. This
is a sufficient finite certificate, without a general construction procedure,
coverage claim, or factoring complexity bound.
-/

@[expose] public section

namespace QuadraticResidueStructure

open scoped BigOperators

/-- Integer coefficients of a polynomial of degree at most four. -/
structure QuarticCoefficients where
  constantTerm : Int
  linear : Int
  quadratic : Int
  cubic : Int
  quartic : Int

/-- Evaluate the quartic in the ordinary monomial basis. -/
def quarticValue (coefficients : QuarticCoefficients) (r : Int) : Int :=
  coefficients.constantTerm + coefficients.linear * r + coefficients.quadratic * r ^ 2 +
    coefficients.cubic * r ^ 3 + coefficients.quartic * r ^ 4

/-- The five degree-four Bernstein controls on `[0,R]`, scaled by twelve
to keep every certificate entry integral. -/
structure QuarticBernsteinCertificate (coefficients : QuarticCoefficients) (R : Int) : Prop where
  controlZero : 0 ≤ 12 * coefficients.constantTerm
  controlOne : 0 ≤ 12 * coefficients.constantTerm + 3 * coefficients.linear * R
  controlTwo : 0 ≤ 12 * coefficients.constantTerm + 6 * coefficients.linear * R +
    2 * coefficients.quadratic * R ^ 2
  controlThree : 0 ≤ 12 * coefficients.constantTerm + 9 * coefficients.linear * R +
    6 * coefficients.quadratic * R ^ 2 + 3 * coefficients.cubic * R ^ 3
  controlFour : 0 ≤ 12 * (coefficients.constantTerm + coefficients.linear * R +
    coefficients.quadratic * R ^ 2 + coefficients.cubic * R ^ 3 +
    coefficients.quartic * R ^ 4)

/-- Exact integral Bernstein expansion; no approximation or sign premise
occurs in this polynomial identity. -/
theorem quartic_scaled_bernstein_identity (coefficients : QuarticCoefficients) (R r : Int) :
    12 * R ^ 4 * quarticValue coefficients r =
      (12 * coefficients.constantTerm) * (R - r) ^ 4 +
      4 * (12 * coefficients.constantTerm + 3 * coefficients.linear * R) * r * (R - r) ^ 3 +
      6 * (12 * coefficients.constantTerm + 6 * coefficients.linear * R +
        2 * coefficients.quadratic * R ^ 2) * r ^ 2 * (R - r) ^ 2 +
      4 * (12 * coefficients.constantTerm + 9 * coefficients.linear * R +
        6 * coefficients.quadratic * R ^ 2 + 3 * coefficients.cubic * R ^ 3) *
        r ^ 3 * (R - r) +
      (12 * (coefficients.constantTerm + coefficients.linear * R +
        coefficients.quadratic * R ^ 2 + coefficients.cubic * R ^ 3 +
        coefficients.quartic * R ^ 4)) * r ^ 4 := by
  unfold quarticValue
  ring

/-- Five nonnegative scalar controls certify every integer value of the
quartic on the supplied interval. -/
theorem quartic_nonnegative_of_bernstein (coefficients : QuarticCoefficients) (R r : Int)
    (certificate : QuarticBernsteinCertificate coefficients R)
    (lengthPositive : 0 < R) (indexNonnegative : 0 ≤ r) (indexAtMost : r ≤ R) :
    0 ≤ quarticValue coefficients r := by
  have remainingNonnegative : 0 ≤ R - r := by omega
  rcases certificate with ⟨controlZero, controlOne, controlTwo, controlThree, controlFour⟩
  have scaledNonnegative : 0 ≤ 12 * R ^ 4 * quarticValue coefficients r := by
    rw [quartic_scaled_bernstein_identity]
    positivity
  have scalePositive : 0 < 12 * R ^ 4 := by positivity
  by_contra negative
  have valueNegative : quarticValue coefficients r < 0 := by omega
  have productNegative := mul_neg_of_pos_of_neg scalePositive valueNegative
  omega

/-- Coefficients of the varying-row weighted margin. The three intermediate
values are the coefficients of the quadratic weighted sum. -/
def varyingAffineMarginCoefficients (N a h A B u v w z : Int) : QuarticCoefficients :=
  let s0 := A * h + B * a
  let s1 := A * w - h * v + B * u + a * z
  let s2 := z * u - w * v
  { constantTerm := 4 * (N - 1) * B * h - s0 ^ 2
    linear := 4 * (N - 1) * (B * w + h * z) - 2 * s0 * s1
    quadratic := 4 * (N - 1) * w * z - s1 ^ 2 - 2 * s0 * s2
    cubic := -2 * s1 * s2
    quartic := -s2 ^ 2 }

/-- The explicitly supplied quartic is exactly the weighted maximum margin
for the row with parameters `a+u*r`, `h+w*r`, `A-v*r`, and `B+z*r`. -/
theorem varyingAffineMarginCoefficients_eval (N a h A B u v w z r : Int) :
    quarticValue (varyingAffineMarginCoefficients N a h A B u v w z) r =
      4 * ((B + z * r) * (h + w * r)) * (N - 1) -
        ((A - v * r) * (h + w * r) + (B + z * r) * (a + u * r)) ^ 2 := by
  dsimp [quarticValue, varyingAffineMarginCoefficients]
  ring

/-- Finite scalar data certifying the varying-step family. The first and
last rows are ordinary block certificates. Five quartic controls replace
any premise asserting correctness at every intermediate row. -/
structure VaryingAffineFamilyCertificate (N a h A B L u v w z R : Int) : Prop where
  originStepNonnegative : 0 ≤ u
  quotientStepNonnegative : 0 ≤ v
  denominatorStepNonnegative : 0 ≤ w
  rowLengthPositive : 0 < R
  rightQuotientStepNonnegative : 0 ≤ v + z * L
  first : AffineDivisorExclusionCertificate N a h A B L
  last : AffineDivisorExclusionCertificate
    N (a + u * R) (h + w * R) (A - v * R) (B + z * R) L
  marginControls : QuarticBernsteinCertificate
    (varyingAffineMarginCoefficients N a h A B u v w z) R

/-- Every intermediate varying-step row receives an ordinary affine block
certificate from the supplied finite data. -/
theorem varyingAffineFamily_row_certificate (N a h A B L u v w z R r : Int)
    (certificate : VaryingAffineFamilyCertificate N a h A B L u v w z R)
    (rowNonnegative : 0 ≤ r) (rowAtMost : r ≤ R) :
    AffineDivisorExclusionCertificate
      N (a + u * r) (h + w * r) (A - v * r) (B + z * r) L := by
  have firstCurvatureNonnegative : 0 ≤ u * v :=
    mul_nonneg certificate.originStepNonnegative certificate.quotientStepNonnegative
  have rightOriginStepNonnegative : 0 ≤ u + w * L :=
    add_nonneg certificate.originStepNonnegative
      (mul_nonneg certificate.denominatorStepNonnegative
        (le_of_lt certificate.first.positiveLength))
  have rightQuotientStepNonnegative : 0 ≤ v + z * L :=
    certificate.rightQuotientStepNonnegative
  have rightCurvatureNonnegative : 0 ≤ (v + z * L) * (u + w * L) :=
    mul_nonneg rightQuotientStepNonnegative rightOriginStepNonnegative
  refine ⟨certificate.first.positiveTarget, ?_, ?_, ?_, certificate.first.positiveLength,
    ?_, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg certificate.first.positiveOrigin
      (mul_nonneg certificate.originStepNonnegative rowNonnegative)
  · exact add_pos_of_pos_of_nonneg certificate.first.positiveStep
      (mul_nonneg certificate.denominatorStepNonnegative rowNonnegative)
  · by_cases driftNonnegative : 0 ≤ z
    · exact add_pos_of_pos_of_nonneg certificate.first.positiveDrop
        (mul_nonneg driftNonnegative rowNonnegative)
    · have driftNonpositive : z ≤ 0 := by omega
      have scaledRows := mul_le_mul_of_nonpos_left rowAtMost driftNonpositive
      have lastDrop := certificate.last.positiveDrop
      linarith only [scaledRows, lastDrop]
  · apply (affineBlock_maximumBound_iff_weighted_sum N (a + u * r) (h + w * r)
      (A - v * r) (B + z * r)).mpr
    have margin := quartic_nonnegative_of_bernstein
      (varyingAffineMarginCoefficients N a h A B u v w z) R r certificate.marginControls
      certificate.rowLengthPositive rowNonnegative rowAtMost
    rw [varyingAffineMarginCoefficients_eval] at margin
    exact sub_nonneg.mp margin
  · have lastExpanded :
        N < (A + 1) * a + ((A + 1) * u - v * a) * R - (u * v) * R * R := by
      convert certificate.last.leftUpper using 1; ring
    have inside := concave_quadratic_gt_of_endpoints ((A + 1) * a)
      ((A + 1) * u - v * a) (u * v) N R r firstCurvatureNonnegative
      certificate.rowLengthPositive rowNonnegative rowAtMost certificate.first.leftUpper
      lastExpanded
    convert inside using 1; ring
  · have lastExpanded :
        N < (A - B * L + 1) * (a + h * L) +
          ((A - B * L + 1) * (u + w * L) - (v + z * L) * (a + h * L)) * R -
          ((v + z * L) * (u + w * L)) * R * R := by
      convert certificate.last.rightUpper using 1; ring
    have inside := concave_quadratic_gt_of_endpoints ((A - B * L + 1) * (a + h * L))
      ((A - B * L + 1) * (u + w * L) - (v + z * L) * (a + h * L))
      ((v + z * L) * (u + w * L)) N R r rightCurvatureNonnegative
      certificate.rowLengthPositive rowNonnegative rowAtMost certificate.first.rightUpper
      lastExpanded
    convert inside using 1; ring

/-- Every denominator represented by a finitely certified varying-step
family is excluded, with no distinctness assumption on the index map. -/
theorem varyingAffineFamily_excludes (N a h A B L u v w z R r j : Int)
    (certificate : VaryingAffineFamilyCertificate N a h A B L u v w z R)
    (rowNonnegative : 0 ≤ r) (rowAtMost : r ≤ R)
    (indexNonnegative : 0 ≤ j) (indexAtMost : j ≤ L) :
    ¬(a + u * r + (h + w * r) * j) ∣ N := by
  have rowCertificate := varyingAffineFamily_row_certificate N a h A B L u v w z R r
    certificate rowNonnegative rowAtMost
  simpa only [affineBlockDenominator] using
    affineBlock_certificate_excludes N (a + u * r) (h + w * r) (A - v * r) (B + z * r)
      L j rowCertificate indexNonnegative indexAtMost

/-- Both neighboring quotients throughout the varying-step rectangle are
given by the same bilinear expression in the row and column indices. -/
theorem varyingAffineFamily_paired_quotients (N a h A B L u v w z R r j : Int)
    (certificate : VaryingAffineFamilyCertificate N a h A B L u v w z R)
    (rowNonnegative : 0 ≤ r) (rowAtMost : r ≤ R)
    (indexNonnegative : 0 ≤ j) (indexAtMost : j ≤ L) :
    N / (a + u * r + (h + w * r) * j) = A - v * r - (B + z * r) * j ∧
      (N - 1) / (a + u * r + (h + w * r) * j) = A - v * r - (B + z * r) * j := by
  have rowCertificate := varyingAffineFamily_row_certificate N a h A B L u v w z R r
    certificate rowNonnegative rowAtMost
  simpa only [affineBlockDenominator, affineBlockQuotient] using
    affineBlock_certificate_paired_quotients N (a + u * r) (h + w * r) (A - v * r)
      (B + z * r) L j rowCertificate indexNonnegative indexAtMost

/-- An exact indexed paired-boundary aggregate. Repeated denominators are
permitted because each represented contribution is zero. -/
theorem varyingAffineFamily_boundary_sum_eq_zero (N a h A B L u v w z R : Int)
    (certificate : VaryingAffineFamilyCertificate N a h A B L u v w z R)
    (indices : Finset (Int × Int))
    (bounded : ∀ pair ∈ indices, 0 ≤ pair.1 ∧ pair.1 ≤ R ∧
      0 ≤ pair.2 ∧ pair.2 ≤ L) :
    (∑ pair ∈ indices,
      (N / (a + u * pair.1 + (h + w * pair.1) * pair.2) -
        (N - 1) / (a + u * pair.1 + (h + w * pair.1) * pair.2))) = 0 := by
  apply Finset.sum_eq_zero
  intro pair member
  rcases bounded pair member with ⟨rowNonnegative, rowAtMost, indexNonnegative, indexAtMost⟩
  rcases varyingAffineFamily_paired_quotients N a h A B L u v w z R pair.1 pair.2
    certificate rowNonnegative rowAtMost indexNonnegative indexAtMost with ⟨current, previous⟩
  rw [current, previous]
  exact sub_self _

/-- A fixed varying-step and varying-drop example. Its four rows represent
`(19,21)`, `(20,23)`, `(21,25)`, and `(22,27)`. The value 21 occurs twice.
The five scaled controls are `5328, 4680, 720, 3492, 22068`. -/
theorem varyingAffineFamily_example_certificate :
    VaryingAffineFamilyCertificate 835 19 2 43 4 1 1 2 1 1 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  · constructor <;> norm_num [varyingAffineMarginCoefficients]

/-- Excluded denominators may still contribute a prime factor to their
product: neither 6 nor 7 divides 129, but their product shares the factor 3.
This is a fixed arithmetic example of the distinction. -/
theorem affineBlock_example_shared_prime_support :
    AffineDivisorExclusionCertificate 129 6 1 21 3 1 ∧
      Nat.gcd 129 (6 * 7) = 3 := by
  constructor
  · constructor <;> norm_num
  · norm_num

end QuadraticResidueStructure

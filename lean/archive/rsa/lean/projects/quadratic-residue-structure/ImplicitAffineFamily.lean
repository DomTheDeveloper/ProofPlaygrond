module

public import AffineBlockCertificate

/-!
# Endpoint certificates for an implicit affine family

Keep the target, within-row step, quotient drop, and final index fixed.
Let successive row origins increase affinely and their initial quotients
decrease affinely. Two endpoint block certificates then certify every
intermediate row. The discriminant condition becomes a bound on the square
of an affine function; the two upper-cell conditions are concave quadratics.

The family certificate contains only two block certificates and scalar sign
conditions. It contains no premise asserting correctness at every row.
The resulting exclusion and paired-boundary statements concern all represented
indices, including overlaps. No inexpensive complete cover or algorithm for
constructing the endpoint certificates is supplied.
-/

@[expose] public section

namespace QuadraticResidueStructure

open scoped BigOperators

/-- The maximum-product condition is equivalently a bound on the weighted
sum, rather than the weighted difference. No sign hypothesis is needed for
this polynomial identity. -/
theorem affineBlock_maximumBound_iff_weighted_sum (N a h A B : Int) :
    (A * h - B * a) ^ 2 ≤ 4 * (B * h) * (N - 1 - A * a) ↔
      (A * h + B * a) ^ 2 ≤ 4 * (B * h) * (N - 1) := by
  constructor <;> intro bound <;> nlinarith only [bound]

/-- An affine function's square stays below a common endpoint bound on the
integer interval between those endpoints. The affine slope may have either
sign. -/
theorem affine_square_le_of_endpoints (origin slope bound R r : Int)
    (lengthPositive : 0 < R) (indexNonnegative : 0 ≤ r) (indexAtMost : r ≤ R)
    (first : origin ^ 2 ≤ bound) (last : (origin + slope * R) ^ 2 ≤ bound) :
    (origin + slope * r) ^ 2 ≤ bound := by
  have leftAbove : (-1 : Int) < bound - origin ^ 2 := by omega
  have rightAbove :
      (-1 : Int) < (bound - origin ^ 2) + (-2 * origin * slope) * R -
        slope ^ 2 * R * R := by
    nlinarith only [last]
  have inside := concave_quadratic_gt_of_endpoints
    (bound - origin ^ 2) (-2 * origin * slope) (slope ^ 2) (-1) R r
    (sq_nonneg slope) lengthPositive indexNonnegative indexAtMost leftAbove rightAbove
  have insideNonnegative :
      0 ≤ (bound - origin ^ 2) + (-2 * origin * slope) * r -
        slope ^ 2 * r * r := by omega
  nlinarith only [insideNonnegative]

/-- Compact supplied data for the entire affine family. The two block
certificates are the first and last rows; no intermediate-row premise occurs. -/
structure AffineFamilyEndpoints (N a h A B L u v R : Int) : Prop where
  originStepNonnegative : 0 ≤ u
  quotientStepNonnegative : 0 ≤ v
  rowLengthPositive : 0 < R
  first : AffineDivisorExclusionCertificate N a h A B L
  last : AffineDivisorExclusionCertificate N (a + u * R) h (A - v * R) B L

/-- Two endpoint block certificates imply a certificate at every intermediate
row of the affine family. This supplies a universal conclusion from finite
endpoint conditions, not from a supplied universal correctness assumption. -/
theorem affineFamily_certificate_of_endpoints (N a h A B L u v R r : Int)
    (endpoints : AffineFamilyEndpoints N a h A B L u v R)
    (rowNonnegative : 0 ≤ r) (rowAtMost : r ≤ R) :
    AffineDivisorExclusionCertificate N (a + u * r) h (A - v * r) B L := by
  have curvatureNonnegative : 0 ≤ u * v :=
    mul_nonneg endpoints.originStepNonnegative endpoints.quotientStepNonnegative
  refine ⟨endpoints.first.positiveTarget, ?_, endpoints.first.positiveStep,
    endpoints.first.positiveDrop, endpoints.first.positiveLength, ?_, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg endpoints.first.positiveOrigin
      (mul_nonneg endpoints.originStepNonnegative rowNonnegative)
  · apply (affineBlock_maximumBound_iff_weighted_sum N (a + u * r) h (A - v * r) B).mpr
    have first := (affineBlock_maximumBound_iff_weighted_sum N a h A B).mp
      endpoints.first.maximumBound
    have last := (affineBlock_maximumBound_iff_weighted_sum N (a + u * R) h
      (A - v * R) B).mp endpoints.last.maximumBound
    have lastExpanded :
        (A * h + B * a + (B * u - h * v) * R) ^ 2 ≤ 4 * (B * h) * (N - 1) := by
      convert last using 1; ring
    have inside := affine_square_le_of_endpoints (A * h + B * a)
      (B * u - h * v) (4 * (B * h) * (N - 1)) R r
      endpoints.rowLengthPositive rowNonnegative rowAtMost first lastExpanded
    convert inside using 1; ring
  · have lastExpanded :
        N < (A + 1) * a + ((A + 1) * u - v * a) * R - (u * v) * R * R := by
      convert endpoints.last.leftUpper using 1; ring
    have inside := concave_quadratic_gt_of_endpoints ((A + 1) * a)
      ((A + 1) * u - v * a) (u * v) N R r curvatureNonnegative
      endpoints.rowLengthPositive rowNonnegative rowAtMost
      endpoints.first.leftUpper lastExpanded
    convert inside using 1; ring
  · have lastExpanded :
        N < (A - B * L + 1) * (a + h * L) +
          ((A - B * L + 1) * u - v * (a + h * L)) * R - (u * v) * R * R := by
      convert endpoints.last.rightUpper using 1; ring
    have inside := concave_quadratic_gt_of_endpoints ((A - B * L + 1) * (a + h * L))
      ((A - B * L + 1) * u - v * (a + h * L)) (u * v) N R r
      curvatureNonnegative endpoints.rowLengthPositive rowNonnegative rowAtMost
      endpoints.first.rightUpper lastExpanded
    convert inside using 1; ring

/-- Every represented denominator in the implicit family is excluded.
Different row/index pairs may represent the same denominator. -/
theorem affineFamily_excludes (N a h A B L u v R r j : Int)
    (endpoints : AffineFamilyEndpoints N a h A B L u v R)
    (rowNonnegative : 0 ≤ r) (rowAtMost : r ≤ R)
    (indexNonnegative : 0 ≤ j) (indexAtMost : j ≤ L) :
    ¬(a + u * r + h * j) ∣ N := by
  have certificate := affineFamily_certificate_of_endpoints N a h A B L u v R r
    endpoints rowNonnegative rowAtMost
  simpa [affineBlockDenominator] using
    affineBlock_certificate_excludes N (a + u * r) h (A - v * r) B L j
      certificate indexNonnegative indexAtMost

/-- Both neighboring quotients are given by the same affine expression
throughout the implicitly certified rectangle of row/index pairs. -/
theorem affineFamily_paired_quotients (N a h A B L u v R r j : Int)
    (endpoints : AffineFamilyEndpoints N a h A B L u v R)
    (rowNonnegative : 0 ≤ r) (rowAtMost : r ≤ R)
    (indexNonnegative : 0 ≤ j) (indexAtMost : j ≤ L) :
    N / (a + u * r + h * j) = A - v * r - B * j ∧
      (N - 1) / (a + u * r + h * j) = A - v * r - B * j := by
  have certificate := affineFamily_certificate_of_endpoints N a h A B L u v R r
    endpoints rowNonnegative rowAtMost
  simpa [affineBlockDenominator, affineBlockQuotient] using
    affineBlock_certificate_paired_quotients N (a + u * r) h (A - v * r) B L j
      certificate indexNonnegative indexAtMost

/-- The entire indexed paired boundary is exactly zero. This mathematical
aggregate identity permits overlaps because each represented contribution
vanishes. It does not claim an algorithm for constructing the endpoints. -/
theorem affineFamily_boundary_sum_eq_zero (N a h A B L u v R : Int)
    (endpoints : AffineFamilyEndpoints N a h A B L u v R)
    (indices : Finset (Int × Int))
    (bounded : ∀ pair ∈ indices, 0 ≤ pair.1 ∧ pair.1 ≤ R ∧
      0 ≤ pair.2 ∧ pair.2 ≤ L) :
    (∑ pair ∈ indices,
      (N / (a + u * pair.1 + h * pair.2) -
        (N - 1) / (a + u * pair.1 + h * pair.2))) = 0 := by
  apply Finset.sum_eq_zero
  intro pair member
  rcases bounded pair member with ⟨rowNonnegative, rowAtMost, indexNonnegative, indexAtMost⟩
  rcases affineFamily_paired_quotients N a h A B L u v R pair.1 pair.2 endpoints
    rowNonnegative rowAtMost indexNonnegative indexAtMost with ⟨current, previous⟩
  rw [current, previous]
  exact sub_self _

/-- A fixed arithmetic example with a nonconstant weighted sum: the three
rows represent denominators `(21, 24)`, `(22, 25)`, and `(23, 26)`.
Here `B * u - h * v = 1`, so the family does not merely translate one
affine quotient line. Only the first and last row certificates are supplied. -/
theorem affineFamily_example_endpoints :
    AffineFamilyEndpoints 692 21 3 32 4 1 1 1 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · constructor <;> norm_num
  · constructor <;> norm_num

end QuadraticResidueStructure

module

public import DivisorBoundary

/-!
# Finite arithmetic certificates for affine blocks

An affine denominator sequence and a decreasing affine quotient sequence have
a concave quadratic product. One completed-square inequality bounds that
product by `N - 1` everywhere. Two strict endpoint inequalities, together with
concavity, place `N` below the next multiple throughout the finite block.
These finitely many scalar conditions therefore exclude every denominator
in the block, even when all associated quotients differ.

The certificate is supplied and verified mathematically. No procedure for
finding certificates, covering a search domain, or recovering factors is
constructed; no complexity bound for such tasks is asserted.
-/

@[expose] public section

namespace QuadraticResidueStructure

/-- The denominator at an integer block index. -/
def affineBlockDenominator (a h j : Int) : Int := a + h * j

/-- The candidate quotient at an integer block index. -/
def affineBlockQuotient (A B j : Int) : Int := A - B * j

/-- A finite collection of scalar conditions certifying the entire block.
There is no hidden per-index exclusion premise. -/
structure AffineDivisorExclusionCertificate (N a h A B L : Int) : Prop where
  positiveTarget : 0 < N
  positiveOrigin : 0 < a
  positiveStep : 0 < h
  positiveDrop : 0 < B
  positiveLength : 0 < L
  maximumBound : (A * h - B * a) ^ 2 ≤ 4 * (B * h) * (N - 1 - A * a)
  leftUpper : N < (A + 1) * a
  rightUpper : N < (A - B * L + 1) * (a + h * L)

/-- Completing the square gives a global upper bound for a concave quadratic.
The scalar discriminant inequality is sufficient, not necessary. -/
theorem concave_quadratic_le_of_discriminant (base slope curvature bound x : Int)
    (positive : 0 < curvature)
    (discriminant : slope ^ 2 ≤ 4 * curvature * (bound - base)) :
    base + slope * x - curvature * x * x ≤ bound := by
  have completed :
      4 * curvature * (bound - (base + slope * x - curvature * x * x)) =
        (2 * curvature * x - slope) ^ 2 +
          (4 * curvature * (bound - base) - slope ^ 2) := by ring
  have productNonnegative :
      0 ≤ 4 * curvature * (bound - (base + slope * x - curvature * x * x)) := by
    rw [completed]
    exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr discriminant)
  have factorPositive : 0 < 4 * curvature := by positivity
  have gapNonnegative : 0 ≤ bound - (base + slope * x - curvature * x * x) := by
    by_contra negative
    have productNegative :
        4 * curvature * (bound - (base + slope * x - curvature * x * x)) < 0 :=
      mul_neg_of_pos_of_neg factorPositive (by omega)
    omega
  linarith

/-- A concave quadratic strictly above a bound at both endpoints stays
strictly above that bound at every integer index between them. -/
theorem concave_quadratic_gt_of_endpoints (base slope curvature bound L j : Int)
    (nonnegative : 0 ≤ curvature) (lengthPositive : 0 < L)
    (indexNonnegative : 0 ≤ j) (indexAtMost : j ≤ L)
    (leftAbove : bound < base)
    (rightAbove : bound < base + slope * L - curvature * L * L) :
    bound < base + slope * j - curvature * j * j := by
  have remainingNonnegative : 0 ≤ L - j := by omega
  have leftWeighted : (L - j) * (bound + 1) ≤ (L - j) * base :=
    mul_le_mul_of_nonneg_left (by omega) remainingNonnegative
  have rightWeighted :
      j * (bound + 1) ≤ j * (base + slope * L - curvature * L * L) :=
    mul_le_mul_of_nonneg_left (by omega) indexNonnegative
  have correctionNonnegative : 0 ≤ L * curvature * j * (L - j) :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt lengthPositive) nonnegative)
      indexNonnegative) remainingNonnegative
  have chord :
      L * (base + slope * j - curvature * j * j) =
        (L - j) * base + j * (base + slope * L - curvature * L * L) +
          L * curvature * j * (L - j) := by ring
  have weighted :
      L * (bound + 1) ≤ L * (base + slope * j - curvature * j * j) := by
    calc
      L * (bound + 1) = (L - j) * (bound + 1) + j * (bound + 1) := by ring
      _ ≤ (L - j) * base + j * (base + slope * L - curvature * L * L) :=
        add_le_add leftWeighted rightWeighted
      _ ≤ (L - j) * base + j * (base + slope * L - curvature * L * L) +
          L * curvature * j * (L - j) := le_add_of_nonneg_right correctionNonnegative
      _ = L * (base + slope * j - curvature * j * j) := chord.symm
  have atLeast : bound + 1 ≤ base + slope * j - curvature * j * j := by
    by_contra below
    have opposite :
        L * (base + slope * j - curvature * j * j) < L * (bound + 1) :=
      mul_lt_mul_of_pos_left (by omega) lengthPositive
    omega
  omega

/-- The scalar certificate brackets the target strictly between successive
multiples of every positive denominator in the block. -/
theorem affineBlock_certificate_brackets (N a h A B L j : Int)
    (certificate : AffineDivisorExclusionCertificate N a h A B L)
    (indexNonnegative : 0 ≤ j) (indexAtMost : j ≤ L) :
    0 < affineBlockDenominator a h j ∧
      affineBlockQuotient A B j * affineBlockDenominator a h j < N ∧
      N < (affineBlockQuotient A B j + 1) * affineBlockDenominator a h j := by
  have curvaturePositive : 0 < B * h :=
    mul_pos certificate.positiveDrop certificate.positiveStep
  have lower := concave_quadratic_le_of_discriminant (A * a) (A * h - B * a)
    (B * h) (N - 1) j curvaturePositive certificate.maximumBound
  have lowerForm :
      affineBlockQuotient A B j * affineBlockDenominator a h j =
        A * a + (A * h - B * a) * j - (B * h) * j * j := by
    unfold affineBlockQuotient affineBlockDenominator
    ring
  have rightAbove :
      N < (A + 1) * a + ((A + 1) * h - B * a) * L - (B * h) * L * L := by
    convert certificate.rightUpper using 1; ring
  have upper := concave_quadratic_gt_of_endpoints ((A + 1) * a)
    ((A + 1) * h - B * a) (B * h) N L j (le_of_lt curvaturePositive)
    certificate.positiveLength indexNonnegative indexAtMost certificate.leftUpper rightAbove
  have upperForm :
      (affineBlockQuotient A B j + 1) * affineBlockDenominator a h j =
        (A + 1) * a + ((A + 1) * h - B * a) * j - (B * h) * j * j := by
    unfold affineBlockQuotient affineBlockDenominator
    ring
  constructor
  · unfold affineBlockDenominator
    exact add_pos_of_pos_of_nonneg certificate.positiveOrigin
      (mul_nonneg (le_of_lt certificate.positiveStep) indexNonnegative)
  constructor
  · rw [lowerForm]
    omega
  · rwa [upperForm]

/-- The finite scalar certificate excludes every denominator in the block.
Its proof needs no enumeration and makes no equality-of-quotients assumption. -/
theorem affineBlock_certificate_excludes (N a h A B L j : Int)
    (certificate : AffineDivisorExclusionCertificate N a h A B L)
    (indexNonnegative : 0 ≤ j) (indexAtMost : j ≤ L) :
    ¬affineBlockDenominator a h j ∣ N := by
  rcases affineBlock_certificate_brackets N a h A B L j certificate
    indexNonnegative indexAtMost with ⟨positive, lower, upper⟩
  apply (Int.exists_lt_and_lt_iff_not_dvd N positive).mp
  exact ⟨affineBlockQuotient A B j,
    by simpa only [mul_comm] using lower,
    by simpa only [mul_comm] using upper⟩

/-- Both neighboring integer quotients equal the supplied affine quotient.
Thus a whole block can share a certificate without sharing a quotient value. -/
theorem affineBlock_certificate_paired_quotients (N a h A B L j : Int)
    (certificate : AffineDivisorExclusionCertificate N a h A B L)
    (indexNonnegative : 0 ≤ j) (indexAtMost : j ≤ L) :
    N / affineBlockDenominator a h j = affineBlockQuotient A B j ∧
      (N - 1) / affineBlockDenominator a h j = affineBlockQuotient A B j := by
  rcases affineBlock_certificate_brackets N a h A B L j certificate
    indexNonnegative indexAtMost with ⟨positive, lower, upper⟩
  have expanded : N < affineBlockQuotient A B j * affineBlockDenominator a h j +
      affineBlockDenominator a h j := by
    simpa only [add_mul, one_mul] using upper
  constructor
  · apply (Int.ediv_eq_iff_of_pos positive).mpr
    exact ⟨le_of_lt lower, expanded⟩
  · apply (Int.ediv_eq_iff_of_pos positive).mpr
    exact ⟨by omega, by omega⟩

/-- A concrete supplied certificate: denominators 10, 11, 12 and respective
candidate quotients 24, 22, 20. The target is the small integer 247. -/
theorem affineBlock_example_certificate :
    AffineDivisorExclusionCertificate 247 10 1 24 2 2 := by
  constructor <;> norm_num

/-- The three-denominator example obtains its exclusions from the same
general scalar certificate, rather than individual divisibility checks. -/
theorem affineBlock_example_excludes (d : Int) (lower : 10 ≤ d) (upper : d ≤ 12) :
    ¬d ∣ 247 := by
  have result := affineBlock_certificate_excludes 247 10 1 24 2 2 (d - 10)
    affineBlock_example_certificate (by omega) (by omega)
  simpa [affineBlockDenominator] using result

/-- An explicit symbolic family has certificates for arbitrarily long blocks.
The constructed targets are not asserted to be semiprimes. The existence of
these particular blocks supplies no complete-cover or certificate-search bound. -/
theorem affineBlock_family_certificate (L : Int) (positive : 0 < L) :
    let a := L ^ 2 + 2
    let A := a + 2 * L
    let N := (a + L) ^ 2 + 1
    AffineDivisorExclusionCertificate N a 1 A 1 L := by
  dsimp
  constructor
  · positivity
  · positivity
  · norm_num
  · norm_num
  · exact positive
  · apply le_of_eq
    ring
  · nlinarith
  · nlinarith [sq_nonneg L]

/-- Every denominator in the constructed family is positive, lies strictly
below the square-root cutoff, and is excluded by the scalar certificate. -/
theorem affineBlock_family_excludes_below_square (L j : Int) (positive : 0 < L)
    (indexNonnegative : 0 ≤ j) (indexAtMost : j ≤ L) :
    let a := L ^ 2 + 2
    let N := (a + L) ^ 2 + 1
    0 < a + j ∧ (a + j) ^ 2 < N ∧ ¬(a + j) ∣ N := by
  dsimp
  have denominatorPositive : 0 < L ^ 2 + 2 + j := by positivity
  have upperNonnegative : 0 ≤ 2 * (L ^ 2 + 2) + L + j := by positivity
  have squareComparison :
      0 ≤ (L - j) * (2 * (L ^ 2 + 2) + L + j) :=
    mul_nonneg (sub_nonneg.mpr indexAtMost) upperNonnegative
  have excluded := affineBlock_certificate_excludes ((L ^ 2 + 2 + L) ^ 2 + 1)
    (L ^ 2 + 2) 1 (L ^ 2 + 2 + 2 * L) 1 L j
    (affineBlock_family_certificate L positive) indexNonnegative indexAtMost
  refine ⟨denominatorPositive, ?_, ?_⟩
  · nlinarith
  · simpa [affineBlockDenominator] using excluded

/-- Across the symbolic block, both neighboring quotients equal `a + 2*L - j`.
These values decrease by one at each consecutive index while the same finite
scalar certificate excludes the entire block. -/
theorem affineBlock_family_paired_quotients (L j : Int) (positive : 0 < L)
    (indexNonnegative : 0 ≤ j) (indexAtMost : j ≤ L) :
    let a := L ^ 2 + 2
    let N := (a + L) ^ 2 + 1
    N / (a + j) = a + 2 * L - j ∧
      (N - 1) / (a + j) = a + 2 * L - j := by
  have result := affineBlock_certificate_paired_quotients ((L ^ 2 + 2 + L) ^ 2 + 1)
    (L ^ 2 + 2) 1 (L ^ 2 + 2 + 2 * L) 1 L j
    (affineBlock_family_certificate L positive) indexNonnegative indexAtMost
  simpa [affineBlockDenominator, affineBlockQuotient] using result

end QuadraticResidueStructure

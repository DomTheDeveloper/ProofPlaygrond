module

public import AffineBlockCertificate

/-!
# Size limits of the specified affine certificates

The completed-square certificate and its strict endpoint bounds jointly limit
the number of represented indices. If all denominators lie at or below `t`,
then the last index `L` satisfies `L^2 < 4*t`. A clipped prefix obeys the same
bound, including a zero-length prefix representing only its initial point.

These are necessary bounds for this particular certificate form. They do not
bound other arithmetic representations, certificate families, or factoring
algorithms. `L` is a last index, so a full block represents `L + 1` positions.
-/

@[expose] public section

namespace QuadraticResidueStructure

/-- Curvature and both strict endpoint inequalities bound the last index of
every block admitted by the supplied certificate form. -/
theorem affineBlock_certificate_size_bound (N a h A B L : Int)
    (certificate : AffineDivisorExclusionCertificate N a h A B L) :
    (B * h) * L ^ 2 ≤ 2 * (a + (a + h * L)) - 8 := by
  let b : Int := B * h
  let c : Int := A * h - B * a
  let S : Int := N - 1 - A * a
  have curvaturePositive : 0 < b :=
    mul_pos certificate.positiveDrop certificate.positiveStep
  have leftEndpoint : N + 1 ≤ (A + 1) * a := by
    have upper := certificate.leftUpper
    omega
  have rightEndpoint : N + 1 ≤ (A - B * L + 1) * (a + h * L) := by
    have upper := certificate.rightUpper
    omega
  have leftBound : S ≤ a - 2 := by
    dsimp [S]
    nlinarith only [leftEndpoint]
  have rightBound : S - c * L + b * L ^ 2 ≤ a + h * L - 2 := by
    dsimp [S, c, b]
    nlinarith only [rightEndpoint]
  have discriminant : c ^ 2 ≤ 4 * b * S := certificate.maximumBound
  have productNonnegative : 0 ≤ b * (4 * S - 2 * c * L + b * L ^ 2) := by
    calc
      0 ≤ (4 * b * S - c ^ 2) + (b * L - c) ^ 2 :=
        add_nonneg (sub_nonneg.mpr discriminant) (sq_nonneg _)
      _ = b * (4 * S - 2 * c * L + b * L ^ 2) := by ring
  have innerNonnegative : 0 ≤ 4 * S - 2 * c * L + b * L ^ 2 := by
    by_contra negative
    have opposite : b * (4 * S - 2 * c * L + b * L ^ 2) < 0 :=
      mul_neg_of_pos_of_neg curvaturePositive (by omega)
    omega
  have bound : b * L ^ 2 ≤ 2 * (a + (a + h * L)) - 8 := by
    nlinarith only [leftBound, rightBound, innerNonnegative]
  exact bound

/-- A nonempty clipped prefix inherits a certificate. Its new right endpoint
is justified by the original universal bracket theorem, not assumed. -/
theorem affineBlock_certificate_prefix (N a h A B L m : Int)
    (certificate : AffineDivisorExclusionCertificate N a h A B L)
    (prefixPositive : 0 < m) (prefixAtMost : m ≤ L) :
    AffineDivisorExclusionCertificate N a h A B m := by
  refine ⟨certificate.positiveTarget, certificate.positiveOrigin,
    certificate.positiveStep, certificate.positiveDrop, prefixPositive,
    certificate.maximumBound, certificate.leftUpper, ?_⟩
  have bracket := affineBlock_certificate_brackets N a h A B L m certificate
    (le_of_lt prefixPositive) prefixAtMost
  simpa [affineBlockQuotient, affineBlockDenominator] using bracket.2.2

/-- The same curvature bound applies to any clipped prefix. The case `m = 0`
is treated directly because the certificate structure requires positive length. -/
theorem affineBlock_certificate_prefix_size_bound (N a h A B L m : Int)
    (certificate : AffineDivisorExclusionCertificate N a h A B L)
    (prefixNonnegative : 0 ≤ m) (prefixAtMost : m ≤ L) :
    (B * h) * m ^ 2 ≤ 2 * (a + (a + h * m)) - 8 := by
  by_cases zero : m = 0
  · subst m
    rcases affineBlock_certificate_brackets N a h A B L 0 certificate
      (by omega) prefixAtMost with ⟨_, lower, upper⟩
    simp only [affineBlockQuotient, affineBlockDenominator, mul_zero, sub_zero,
      add_zero] at lower upper
    have leftStep : A * a + 1 ≤ N := by omega
    have rightStep : N + 1 ≤ (A + 1) * a := by omega
    norm_num
    nlinarith only [leftStep, rightStep]
  · exact affineBlock_certificate_size_bound N a h A B m
      (affineBlock_certificate_prefix N a h A B L m certificate
        (by omega) prefixAtMost)

/-- If a clipped prefix ends at or below `t`, its last index has square
strictly less than `4*t`. Positive integer curvature is at least one. -/
theorem affineBlock_certificate_prefix_sq_lt (N a h A B L m t : Int)
    (certificate : AffineDivisorExclusionCertificate N a h A B L)
    (prefixNonnegative : 0 ≤ m) (prefixAtMost : m ≤ L)
    (cutoff : a + h * m ≤ t) :
    m ^ 2 < 4 * t := by
  have size := affineBlock_certificate_prefix_size_bound N a h A B L m certificate
    prefixNonnegative prefixAtMost
  have curvaturePositive : 0 < B * h :=
    mul_pos certificate.positiveDrop certificate.positiveStep
  have curvatureAtLeastOne : 1 ≤ B * h := by omega
  have squareBound : m ^ 2 ≤ (B * h) * m ^ 2 := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right curvatureAtLeastOne (sq_nonneg m)
  have originAtMost : a ≤ t := by
    have stepNonnegative : 0 ≤ h * m :=
      mul_nonneg (le_of_lt certificate.positiveStep) prefixNonnegative
    linarith only [cutoff, stepNonnegative]
  nlinarith only [size, squareBound, originAtMost, cutoff]

/-- The full block obeys the same cutoff bound. Since indices run from zero
to `L`, the number of represented positions is `L + 1`. -/
theorem affineBlock_certificate_sq_lt (N a h A B L t : Int)
    (certificate : AffineDivisorExclusionCertificate N a h A B L)
    (cutoff : a + h * L ≤ t) :
    L ^ 2 < 4 * t := by
  exact affineBlock_certificate_prefix_sq_lt N a h A B L L t certificate
    (le_of_lt certificate.positiveLength) (le_refl L) cutoff

/-- The explicit family reaches the same square-root order in the cutoff:
its cutoff is between `L^2` and `4*L^2`, while its target lies strictly
between the consecutive squares `t^2` and `(t + 1)^2`. This is a statement
about the constructed family, not a uniform existence assertion for other targets. -/
theorem affineBlock_family_cutoff_scale (L : Int) (positive : 0 < L) :
    let t := L ^ 2 + L + 2
    let N := t ^ 2 + 1
    L ^ 2 ≤ t ∧ t ≤ 4 * L ^ 2 ∧ t ^ 2 < N ∧ N < (t + 1) ^ 2 := by
  dsimp
  have residual : 0 ≤ (L - 1) * (3 * L + 2) :=
    mul_nonneg (by omega) (by omega)
  have cutoffPositive : 0 < L ^ 2 + L + 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [positive]
  · nlinarith only [residual]
  · omega
  · nlinarith only [cutoffPositive]

end QuadraticResidueStructure

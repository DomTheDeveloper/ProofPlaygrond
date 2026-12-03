module

public import ImplicitAffineFamily
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max

/-!
# Width of a group with fixed affine steps

The scalar bounds extracted from an affine block place every represented
point in a narrow weighted-sum strip. Even if the original block extends
above the square-root cutoff, one represented point below that cutoff forces
the denominator step to be at most twice the quotient drop.

For any finite set of distinct represented denominators at or below `t`,
where `t^2 ≤ N`, sharing the same `N`, `h`, and `B`, its cardinality has
square strictly less than `16*t`. The proof uses integer polynomial
inequalities. It counts distinct denominators, not indexed occurrences.
This is a restriction on this certificate representation and supplies no
lower bound for other arithmetic representations or algorithms.
-/

@[expose] public section

namespace QuadraticResidueStructure

/-- Pointwise scalar consequences of an affine block certificate. These
bounds are extracted by a theorem; no new universal certificate premise is
added to the endpoint family. -/
structure CertifiedAffinePoint (N h B d q : Int) : Prop where
  positiveTarget : 0 < N
  positiveStep : 0 < h
  positiveDrop : 0 < B
  positiveDenominator : 0 < d
  upperProduct : N < (q + 1) * d
  weightedMaximum : (q * h + B * d) ^ 2 ≤ 4 * (B * h) * (N - 1)

/-- Every represented point of a block has the required scalar bounds. -/
theorem affineBlock_certificate_point (N a h A B L j : Int)
    (certificate : AffineDivisorExclusionCertificate N a h A B L)
    (indexNonnegative : 0 ≤ j) (indexAtMost : j ≤ L) :
    CertifiedAffinePoint N h B (a + h * j) (A - B * j) := by
  have brackets := affineBlock_certificate_brackets N a h A B L j certificate
    indexNonnegative indexAtMost
  refine ⟨certificate.positiveTarget, certificate.positiveStep,
    certificate.positiveDrop, ?_, ?_, ?_⟩
  · simpa only [affineBlockDenominator] using brackets.1
  · simpa only [affineBlockDenominator, affineBlockQuotient] using brackets.2.2
  · have maximum := (affineBlock_maximumBound_iff_weighted_sum N a h A B).mp
      certificate.maximumBound
    convert maximum using 1; ring

/-- Every represented point puts its weighted sum in the same strip. -/
theorem certifiedAffinePoint_phase_strip (N h B d q : Int)
    (point : CertifiedAffinePoint N h B d q) :
    0 ≤ q * h + B * d ∧
      (q * h + B * d) ^ 2 ≤ 4 * (B * h) * (N - 1) ∧
      4 * (B * h) * (N - 1) < (q * h + B * d + h) ^ 2 := by
  have quotientNonnegative : 0 ≤ q := by
    by_contra negative
    have nextNonpositive : q + 1 ≤ 0 := by omega
    have productNonpositive : (q + 1) * d ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg nextNonpositive
        (le_of_lt point.positiveDenominator)
    linarith only [point.positiveTarget, point.upperProduct, productNonpositive]
  have weightedNonnegative : 0 ≤ q * h + B * d :=
    add_nonneg
      (mul_nonneg quotientNonnegative (le_of_lt point.positiveStep))
      (mul_nonneg (le_of_lt point.positiveDrop)
        (le_of_lt point.positiveDenominator))
  have scalePositive : 0 < 4 * (B * h) := by
    have := point.positiveDrop
    have := point.positiveStep
    positivity
  have targetBelow : N - 1 < (q + 1) * d := by linarith only [point.upperProduct]
  have scaled := mul_lt_mul_of_pos_left targetBelow scalePositive
  refine ⟨weightedNonnegative, point.weightedMaximum, ?_⟩
  nlinarith only [scaled, sq_nonneg (h * (q + 1) - B * d)]

/-- The same completed-square inequality bounds displacement from the
weighted center by the denominator's own cell width. -/
theorem certifiedAffinePoint_curvature_bound (N h B d q : Int)
    (point : CertifiedAffinePoint N h B d q) :
    (q * h - B * d) ^ 2 ≤ 4 * (B * h) * (d - 2) := by
  have scaleNonnegative : 0 ≤ 4 * (B * h) := by
    have := point.positiveDrop
    have := point.positiveStep
    positivity
  have upperGap : N - 1 - q * d ≤ d - 2 := by
    have upperStrict := point.upperProduct
    have upper : N + 1 ≤ (q + 1) * d := by omega
    nlinarith only [upper]
  have scaled := mul_le_mul_of_nonneg_left upperGap scaleNonnegative
  nlinarith only [point.weightedMaximum, scaled]

/-- Every point admitted by these scalar bounds has denominator at least two. -/
theorem certifiedAffinePoint_denominator_at_least_two (N h B d q : Int)
    (point : CertifiedAffinePoint N h B d q) :
    2 ≤ d := by
  have curvature := certifiedAffinePoint_curvature_bound N h B d q point
  have scalePositive : 0 < 4 * (B * h) := by
    have := point.positiveDrop
    have := point.positiveStep
    positivity
  by_contra tooSmall
  have negative : d - 2 < 0 := by omega
  have productNegative := mul_neg_of_pos_of_neg scalePositive negative
  nlinarith only [curvature, productNegative, sq_nonneg (q * h - B * d)]

/-- One represented point below the square root forces `h ≤ 2*B`.
The block containing the point may extend above the square-root cutoff. -/
theorem certifiedAffinePoint_step_le_twice_drop (N h B d q : Int)
    (point : CertifiedAffinePoint N h B d q) (belowRoot : d ^ 2 ≤ N) :
    h ≤ 2 * B := by
  have quotientAtLeast : d ≤ q := by
    by_contra tooSmall
    have nextAtMost : q + 1 ≤ d := by omega
    have productAtMost := mul_le_mul_of_nonneg_right nextAtMost
      (le_of_lt point.positiveDenominator)
    nlinarith only [belowRoot, point.upperProduct, productAtMost]
  by_contra tooLarge
  let x : Int := h - 2 * B
  have xPositive : 0 < x := by dsimp [x]; omega
  have centerLower : (B + x) * d ≤ q * h - B * d := by
    have scaled := mul_le_mul_of_nonneg_right quotientAtLeast
      (le_of_lt point.positiveStep)
    dsimp [x]
    nlinarith only [scaled]
  have lowerNonnegative : 0 ≤ (B + x) * d := by
    have := point.positiveDrop
    have := point.positiveDenominator
    positivity
  have squareLower : ((B + x) * d) ^ 2 ≤ (q * h - B * d) ^ 2 :=
    (sq_le_sq₀ lowerNonnegative (le_trans lowerNonnegative centerLower)).mpr centerLower
  have firstNonnegative : 0 ≤ B ^ 2 * (d - 4) ^ 2 :=
    mul_nonneg (sq_nonneg B) (sq_nonneg (d - 4))
  have middlePositive : 0 < 2 * B * x * ((d - 1) ^ 2 + 3) := by
    have := point.positiveDrop
    positivity
  have lastNonnegative : 0 ≤ x ^ 2 * d ^ 2 :=
    mul_nonneg (sq_nonneg x) (sq_nonneg d)
  have residualPositive :
      0 < B ^ 2 * (d - 4) ^ 2 + 2 * B * x * ((d - 1) ^ 2 + 3) + x ^ 2 * d ^ 2 := by
    linarith only [firstNonnegative, middlePositive, lastNonnegative]
  have identity :
      ((B + x) * d) ^ 2 - 4 * (B * h) * (d - 2) =
        B ^ 2 * (d - 4) ^ 2 + 2 * B * x * ((d - 1) ^ 2 + 3) + x ^ 2 * d ^ 2 := by
    dsimp [x]
    ring
  have curvature := certifiedAffinePoint_curvature_bound N h B d q point
  nlinarith only [squareLower, residualPositive, identity, curvature]

/-- Weighted sums of two represented points with common steps differ by
strictly less than the denominator step. -/
theorem certifiedAffinePoint_weighted_difference (N h B d₁ d₂ q₁ q₂ : Int)
    (first : CertifiedAffinePoint N h B d₁ q₁)
    (second : CertifiedAffinePoint N h B d₂ q₂) :
    -h < (q₂ * h + B * d₂) - (q₁ * h + B * d₁) ∧
      (q₂ * h + B * d₂) - (q₁ * h + B * d₁) < h := by
  rcases certifiedAffinePoint_phase_strip N h B d₁ q₁ first with
    ⟨firstNonnegative, firstLower, firstUpper⟩
  rcases certifiedAffinePoint_phase_strip N h B d₂ q₂ second with
    ⟨secondNonnegative, secondLower, secondUpper⟩
  have stepNonnegative := le_of_lt first.positiveStep
  have secondBelow : q₂ * h + B * d₂ < q₁ * h + B * d₁ + h :=
    (sq_lt_sq₀ secondNonnegative (add_nonneg firstNonnegative stepNonnegative)).mp
      (lt_of_le_of_lt secondLower firstUpper)
  have firstBelow : q₁ * h + B * d₁ < q₂ * h + B * d₂ + h :=
    (sq_lt_sq₀ firstNonnegative (add_nonneg secondNonnegative stepNonnegative)).mp
      (lt_of_le_of_lt firstLower secondUpper)
  constructor <;> linarith only [firstBelow, secondBelow]

/-- The inclusive span between any two represented denominators below a
square-root cutoff has square less than `16*t`. Ordering is unnecessary for
this algebraic statement; ordered endpoints give the usual inclusive width. -/
theorem certifiedAffinePoint_span_sq_lt (N h B d₁ d₂ q₁ q₂ t : Int)
    (first : CertifiedAffinePoint N h B d₁ q₁)
    (second : CertifiedAffinePoint N h B d₂ q₂)
    (firstCutoff : d₁ ≤ t) (secondCutoff : d₂ ≤ t) (cutoffSquare : t ^ 2 ≤ N) :
    (d₂ - d₁ + 1) ^ 2 < 16 * t := by
  have cutoffNonnegative : 0 ≤ t := by linarith only [first.positiveDenominator, firstCutoff]
  have firstSquare : d₁ ^ 2 ≤ t ^ 2 :=
    (sq_le_sq₀ (le_of_lt first.positiveDenominator) cutoffNonnegative).mpr firstCutoff
  have stepBound := certifiedAffinePoint_step_le_twice_drop N h B d₁ q₁ first
    (le_trans firstSquare cutoffSquare)
  have denominatorBound := certifiedAffinePoint_denominator_at_least_two N h B d₁ q₁ first
  have cutoffAtLeastTwo : 2 ≤ t := le_trans denominatorBound firstCutoff
  have scaleNonnegative : 0 ≤ 4 * (B * h) := by
    have := first.positiveDrop
    have := first.positiveStep
    positivity
  have firstCurvature : (q₁ * h - B * d₁) ^ 2 ≤ 4 * (B * h) * (t - 2) :=
    le_trans (certifiedAffinePoint_curvature_bound N h B d₁ q₁ first)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right firstCutoff 2) scaleNonnegative)
  have secondCurvature : (q₂ * h - B * d₂) ^ 2 ≤ 4 * (B * h) * (t - 2) :=
    le_trans (certifiedAffinePoint_curvature_bound N h B d₂ q₂ second)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right secondCutoff 2) scaleNonnegative)
  let e : Int := (q₂ * h + B * d₂) - (q₁ * h + B * d₁)
  let c₁ : Int := q₁ * h - B * d₁
  let c₂ : Int := q₂ * h - B * d₂
  have drift := certifiedAffinePoint_weighted_difference N h B d₁ d₂ q₁ q₂ first second
  have phaseNonnegative : 0 ≤ e + 2 * B := by dsimp [e]; omega
  have phaseBelow : e + 2 * B < 4 * B := by dsimp [e]; omega
  have phaseSquare : (e + 2 * B) ^ 2 < 16 * B ^ 2 := by
    have dropNonnegative : 0 ≤ 4 * B := by
      have := first.positiveDrop
      positivity
    have squared := (sq_lt_sq₀ phaseNonnegative dropNonnegative).mpr phaseBelow
    nlinarith only [squared]
  have centerDifference : (c₁ - c₂) ^ 2 ≤ 16 * (B * h) * (t - 2) := by
    dsimp [c₁, c₂]
    nlinarith only [firstCurvature, secondCurvature,
      sq_nonneg ((q₁ * h - B * d₁) + (q₂ * h - B * d₂))]
  have multiplierNonnegative : 0 ≤ 16 * B * (t - 2) := by
    have := first.positiveDrop
    have : 0 ≤ t - 2 := by omega
    positivity
  have curvatureScale : 16 * (B * h) * (t - 2) ≤ 32 * B ^ 2 * (t - 2) := by
    have scaled := mul_le_mul_of_nonneg_left stepBound multiplierNonnegative
    nlinarith only [scaled]
  have spanIdentity : 2 * B * (d₂ - d₁ + 1) = (e + 2 * B) + (c₁ - c₂) := by
    dsimp [e, c₁, c₂]
    ring
  have sumSquare : (2 * B * (d₂ - d₁ + 1)) ^ 2 ≤
      2 * (e + 2 * B) ^ 2 + 2 * (c₁ - c₂) ^ 2 := by
    rw [spanIdentity]
    nlinarith only [sq_nonneg ((e + 2 * B) - (c₁ - c₂))]
  have squarePositive : 0 < B ^ 2 := by
    have := first.positiveDrop
    positivity
  have scaledSpan : (4 * B ^ 2) * (d₂ - d₁ + 1) ^ 2 < (4 * B ^ 2) * (16 * t) := by
    nlinarith only [phaseSquare, centerDifference, curvatureScale, sumSquare, squarePositive]
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < 4 * B ^ 2)).mp scaledSpan

/-- The ordinary squared distance obeys the same bound, in either order. -/
theorem certifiedAffinePoint_distance_sq_lt (N h B d₁ d₂ q₁ q₂ t : Int)
    (first : CertifiedAffinePoint N h B d₁ q₁)
    (second : CertifiedAffinePoint N h B d₂ q₂)
    (firstCutoff : d₁ ≤ t) (secondCutoff : d₂ ≤ t) (cutoffSquare : t ^ 2 ≤ N) :
    (d₂ - d₁) ^ 2 < 16 * t := by
  by_cases ordered : d₁ ≤ d₂
  · have span := certifiedAffinePoint_span_sq_lt N h B d₁ d₂ q₁ q₂ t first second
      firstCutoff secondCutoff cutoffSquare
    nlinarith only [span, ordered]
  · have span := certifiedAffinePoint_span_sq_lt N h B d₂ d₁ q₂ q₁ t second first
      secondCutoff firstCutoff cutoffSquare
    have reverse : d₂ ≤ d₁ := by omega
    nlinarith only [span, reverse]

/-- Any finite set of distinct certified denominators below the root has
cardinality squared below `16*t`. Taking a set removes repeated occurrences. -/
theorem certifiedAffinePoint_distinct_card_sq_lt (N h B t : Int) (denominators : Finset Int)
    (cutoffPositive : 0 < t) (cutoffSquare : t ^ 2 ≤ N)
    (bounded : ∀ d ∈ denominators, d ≤ t)
    (certified : ∀ d ∈ denominators, ∃ q, CertifiedAffinePoint N h B d q) :
    (denominators.card : Int) ^ 2 < 16 * t := by
  by_cases nonempty : denominators.Nonempty
  · let lo := denominators.min' nonempty
    let hi := denominators.max' nonempty
    have loMember : lo ∈ denominators := Finset.min'_mem denominators nonempty
    have hiMember : hi ∈ denominators := Finset.max'_mem denominators nonempty
    rcases certified lo loMember with ⟨qlo, first⟩
    rcases certified hi hiMember with ⟨qhi, second⟩
    have span := certifiedAffinePoint_span_sq_lt N h B lo hi qlo qhi t first second
      (bounded lo loMember) (bounded hi hiMember) cutoffSquare
    have included : denominators ⊆ Finset.Icc lo hi := by
      intro d member
      exact Finset.mem_Icc.mpr
        ⟨Finset.min'_le denominators d member, Finset.le_max' denominators d member⟩
    have ordered : lo ≤ hi := Finset.min'_le_max' denominators nonempty
    have cardBound : (denominators.card : Int) ≤ hi - lo + 1 := by
      have cardLe := Finset.card_le_card included
      have castLe : (denominators.card : Int) ≤ ((Finset.Icc lo hi).card : Int) :=
        Int.ofNat_le.mpr cardLe
      rw [Int.card_Icc_of_le lo hi (by omega : lo ≤ hi + 1)] at castLe
      omega
    have cardNonnegative : 0 ≤ (denominators.card : Int) := by positivity
    have spanNonnegative : 0 ≤ hi - lo + 1 := by omega
    have squareBound := (sq_le_sq₀ cardNonnegative spanNonnegative).mpr cardBound
    exact lt_of_le_of_lt squareBound span
  · have empty : denominators = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    subst denominators
    simp only [Finset.card_empty, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0)]
    linarith only [cutoffPositive]

/-- The distinct represented denominators of a whole endpoint family, clipped
at `t`. The image operation removes repetitions before cardinality is taken. -/
def affineFamilyClippedDenominators (a h L u R t : Int) : Finset Int :=
  (((Finset.Icc (0 : Int) R).product (Finset.Icc (0 : Int) L)).image
    (fun pair => a + u * pair.1 + h * pair.2)).filter (fun d => d ≤ t)

/-- A supplied endpoint family cannot exceed the same distinct-coverage
bound, even when some rows extend above the square-root cutoff. No
injectivity or pointwise-correctness premise is required. -/
theorem affineFamily_clipped_distinct_card_sq_lt (N a h A B L u v R t : Int)
    (endpoints : AffineFamilyEndpoints N a h A B L u v R)
    (cutoffPositive : 0 < t) (cutoffSquare : t ^ 2 ≤ N) :
    ((affineFamilyClippedDenominators a h L u R t).card : Int) ^ 2 < 16 * t := by
  apply certifiedAffinePoint_distinct_card_sq_lt N h B t
    (affineFamilyClippedDenominators a h L u R t) cutoffPositive cutoffSquare
  · intro d member
    exact (Finset.mem_filter.mp member).2
  · intro d member
    rcases Finset.mem_filter.mp member with ⟨imageMember, _⟩
    rcases Finset.mem_image.mp imageMember with ⟨⟨r, j⟩, pairMember, rfl⟩
    rcases Finset.mem_product.mp pairMember with ⟨rowMember, indexMember⟩
    rcases Finset.mem_Icc.mp rowMember with ⟨rowNonnegative, rowAtMost⟩
    rcases Finset.mem_Icc.mp indexMember with ⟨indexNonnegative, indexAtMost⟩
    have rowCertificate := affineFamily_certificate_of_endpoints N a h A B L u v R r
      endpoints rowNonnegative rowAtMost
    exact ⟨A - v * r - B * j,
      affineBlock_certificate_point N (a + u * r) h (A - v * r) B L j rowCertificate
        indexNonnegative indexAtMost⟩

/-- The factor two in the clipped step bound is necessary: this valid block
has one point below the root but its denominator step exceeds its drop. -/
theorem affineBlock_clipped_step_counterexample :
    AffineDivisorExclusionCertificate 19 4 2 4 1 1 ∧
      (4 : Int) ^ 2 ≤ 19 ∧ (1 : Int) < 2 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  constructor <;> norm_num

end QuadraticResidueStructure

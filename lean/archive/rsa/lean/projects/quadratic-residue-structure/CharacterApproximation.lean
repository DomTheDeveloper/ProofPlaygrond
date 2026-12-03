module

public import IncompleteSums

/-!
# Certified character estimates and exact finite acceptance decisions

The exact identity is `2 A = L + S + Z`, where `A` counts modular square
acceptances, `L` is the number of supplied indices, `S` is the incomplete
quadratic-character sum, and `Z` is the exact zero-discriminant correction.
Supplied rational bounds on `S` give count bounds. An approximation with
strict error less than one separates the even integers `2 A` at threshold
one. Inclusive unit error cannot always distinguish zero from one acceptance.

These are conditional mathematical certificates. They neither produce a
character approximation nor bound its computation, certification, or zero-term
cost. Modular acceptance is not integer-square acceptance or factor recovery.
Repeated field coordinates retain their supplied index multiplicity.

The final independent lemmas show cancellation of a shared bias in two
approximations. Only the difference of their residual errors matters. They
assume the stated strict half-unit difference accuracy; they do not supply it.
-/

@[expose] public section

namespace QuadraticResidueStructure

section IntegerSeparation

/-- A strict unit approximation to the doubled natural count separates zero
from positive counts at the rational midpoint `1`. -/
theorem doubled_count_nonempty_iff {count : Nat} {estimate : Rat}
    (accurate : |estimate - 2 * (count : Rat)| < 1) :
    0 < count ↔ 1 < estimate := by
  obtain ⟨lower, upper⟩ := abs_lt.mp accurate
  constructor
  · intro positive
    have one : 1 ≤ count := by omega
    have oneRat : (1 : Rat) ≤ count := by exact_mod_cast one
    linarith
  · intro above
    by_contra notPositive
    have zero : count = 0 := by omega
    rw [zero] at upper
    norm_num at upper
    linarith

/-- Under the same strict accuracy, an estimate below the midpoint certifies
the exact zero count. -/
theorem doubled_count_zero_iff {count : Nat} {estimate : Rat}
    (accurate : |estimate - 2 * (count : Rat)| < 1) :
    count = 0 ↔ estimate < 1 := by
  constructor
  · intro zero
    subst count
    simpa using (abs_lt.mp accurate).2
  · intro below
    by_contra nonzero
    have positive : 0 < count := Nat.pos_of_ne_zero nonzero
    have above := (doubled_count_nonempty_iff accurate).mp positive
    linarith

/-- The midpoint itself is impossible under strict unit accuracy. -/
theorem doubled_count_estimate_ne_one {count : Nat} {estimate : Rat}
    (accurate : |estimate - 2 * (count : Rat)| < 1) :
    estimate ≠ 1 := by
  intro boundary
  rcases Nat.eq_zero_or_pos count with zero | positive
  · have below := (doubled_count_zero_iff accurate).mp zero
    linarith
  · have above := (doubled_count_nonempty_iff accurate).mp positive
    linarith

/-- Two natural counts consistent with the same strict unit approximation
to their doubled values must agree. -/
theorem doubled_count_unique {first second : Nat} {estimate : Rat}
    (firstAccurate : |estimate - 2 * (first : Rat)| < 1)
    (secondAccurate : |estimate - 2 * (second : Rat)| < 1) :
    first = second := by
  obtain ⟨firstLower, firstUpper⟩ := abs_lt.mp firstAccurate
  obtain ⟨secondLower, secondUpper⟩ := abs_lt.mp secondAccurate
  rcases lt_trichotomy first second with less | equal | greater
  · have separated : first + 1 ≤ second := by omega
    have separatedRat : (first : Rat) + 1 ≤ second := by exact_mod_cast separated
    linarith
  · exact equal
  · have separated : second + 1 ≤ first := by omega
    have separatedRat : (second : Rat) + 1 ≤ first := by exact_mod_cast separated
    linarith

/-- At inclusive unit error the same estimate is compatible with the
different counts zero and one. -/
theorem doubled_unit_error_ambiguous :
    ∃ (first second : Nat) (estimate : Rat), first ≠ second ∧
      |estimate - 2 * (first : Rat)| ≤ 1 ∧
      |estimate - 2 * (second : Rat)| ≤ 1 := by
  refine ⟨0, 1, 1, ?_⟩
  norm_num

/-- No classifier receiving only such an inclusive-error estimate can
correctly decide zero for every compatible natural count. -/
theorem no_zero_classifier_of_unit_error :
    ¬ ∃ classify : Rat → Bool, ∀ (count : Nat) (estimate : Rat),
      |estimate - 2 * (count : Rat)| ≤ 1 →
      (classify estimate = true ↔ count = 0) := by
  rintro ⟨classify, correct⟩
  have zero := correct 0 1 (by norm_num)
  have one := correct 1 1 (by norm_num)
  have classified := zero.mpr rfl
  have impossible := one.mp classified
  omega

/-- A strict half-unit approximation separates the integer zero from every
nonzero integer, including negative integers. -/
theorem integer_zero_iff_of_error_lt_half {value : Int} {estimate : Rat}
    (accurate : |estimate - (value : Rat)| < 1 / 2) :
    value = 0 ↔ |estimate| < 1 / 2 := by
  obtain ⟨lower, upper⟩ := abs_lt.mp accurate
  constructor
  · intro zero
    subst value
    simpa using accurate
  · intro nearZero
    obtain ⟨estimateLower, estimateUpper⟩ := abs_lt.mp nearZero
    rcases lt_trichotomy value 0 with negative | zero | positive
    · have separated : value ≤ -1 := by omega
      have separatedRat : (value : Rat) ≤ -1 := by exact_mod_cast separated
      linarith
    · exact zero
    · have separated : 1 ≤ value := by omega
      have separatedRat : (1 : Rat) ≤ value := by exact_mod_cast separated
      linarith

/-- With strict half-unit accuracy, nonzero is characterized by lying
strictly outside the central half-unit interval. -/
theorem integer_nonzero_iff_of_error_lt_half {value : Int} {estimate : Rat}
    (accurate : |estimate - (value : Rat)| < 1 / 2) :
    value ≠ 0 ↔ 1 / 2 < |estimate| := by
  obtain ⟨lower, upper⟩ := abs_lt.mp accurate
  constructor
  · intro nonzero
    rcases lt_trichotomy value 0 with negative | zero | positive
    · have separated : value ≤ -1 := by omega
      have separatedRat : (value : Rat) ≤ -1 := by exact_mod_cast separated
      have nonpositive : estimate ≤ 0 := by linarith
      rw [abs_of_nonpos nonpositive]
      linarith
    · exact (nonzero zero).elim
    · have separated : 1 ≤ value := by omega
      have separatedRat : (1 : Rat) ≤ value := by exact_mod_cast separated
      have nonnegative : 0 ≤ estimate := by linarith
      rw [abs_of_nonneg nonnegative]
      linarith
  · intro outside zero
    have inside := (integer_zero_iff_of_error_lt_half accurate).mp zero
    linarith

/-- A strict half-unit estimate determines its exact integer uniquely. -/
theorem integer_unique_of_error_lt_half {first second : Int} {estimate : Rat}
    (firstAccurate : |estimate - (first : Rat)| < 1 / 2)
    (secondAccurate : |estimate - (second : Rat)| < 1 / 2) :
    first = second := by
  obtain ⟨firstLower, firstUpper⟩ := abs_lt.mp firstAccurate
  obtain ⟨secondLower, secondUpper⟩ := abs_lt.mp secondAccurate
  rcases lt_trichotomy first second with less | equal | greater
  · have separated : first + 1 ≤ second := by omega
    have separatedRat : (first : Rat) + 1 ≤ second := by exact_mod_cast separated
    linarith
  · exact equal
  · have separated : second + 1 ≤ first := by omega
    have separatedRat : (second : Rat) + 1 ≤ first := by exact_mod_cast separated
    linarith

end IntegerSeparation

section IndexedCertificates

variable {ι F : Type*} [Field F] [Fintype F]

private theorem indexed_acceptance_balance_rat (coordinates : ι → F)
    (indices : Finset ι) (K : F) :
    (2 : Rat) * indexedAcceptedCount coordinates indices K =
      (indices.card : Rat) + (incompleteQuadraticSum coordinates indices K : Rat) +
        (indexedZeroCount coordinates indices K : Rat) := by
  exact_mod_cast indexed_acceptance_balance coordinates indices K

/-- Rational enclosures of the character sum give enclosures of the exact
modular-survivor count. The zero correction remains exact. -/
theorem indexed_acceptance_bounds (coordinates : ι → F) (indices : Finset ι)
    (K : F) (lower upper : Rat)
    (lowerBound : lower ≤ (incompleteQuadraticSum coordinates indices K : Rat))
    (upperBound : (incompleteQuadraticSum coordinates indices K : Rat) ≤ upper) :
    ((indices.card : Rat) + lower + (indexedZeroCount coordinates indices K : Rat)) / 2 ≤
        (indexedAcceptedCount coordinates indices K : Rat) ∧
      (indexedAcceptedCount coordinates indices K : Rat) ≤
        ((indices.card : Rat) + upper + (indexedZeroCount coordinates indices K : Rat)) / 2 := by
  have balance := indexed_acceptance_balance_rat coordinates indices K
  constructor <;> linarith

/-- Positivity is existence of an accepted supplied index. Repeated field
coordinates retain their index multiplicity. -/
theorem indexed_accepted_count_pos_iff (coordinates : ι → F) (indices : Finset ι) (K : F) :
    0 < indexedAcceptedCount coordinates indices K ↔
      ∃ i ∈ indices, Accepts K (coordinates i) := by
  classical
  change 0 < (indices.filter (fun i => Accepts K (coordinates i))).card ↔ _
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i, member⟩
    exact ⟨i, (Finset.mem_filter.mp member).1, (Finset.mem_filter.mp member).2⟩
  · rintro ⟨i, member, accepted⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨member, accepted⟩⟩

/-- A certified lower endpoint above zero proves nonemptiness. Sub-unit
error is unnecessary when this lower bound already has enough margin. -/
theorem indexed_nonempty_of_character_lower_bound (coordinates : ι → F)
    (indices : Finset ι) (K : F) (lower : Rat)
    (lowerBound : lower ≤ (incompleteQuadraticSum coordinates indices K : Rat))
    (positive : 0 < (indices.card : Rat) + lower +
      (indexedZeroCount coordinates indices K : Rat)) :
    ∃ i ∈ indices, Accepts K (coordinates i) := by
  have balance := indexed_acceptance_balance_rat coordinates indices K
  have positiveCount : (0 : Rat) < indexedAcceptedCount coordinates indices K := by
    linarith
  apply (indexed_accepted_count_pos_iff coordinates indices K).mp
  exact_mod_cast positiveCount

/-- An upper endpoint strictly below the next possible doubled count `2`
proves the exact zero count. -/
theorem indexed_empty_of_character_upper_bound (coordinates : ι → F)
    (indices : Finset ι) (K : F) (upper : Rat)
    (upperBound : (incompleteQuadraticSum coordinates indices K : Rat) ≤ upper)
    (belowNext : (indices.card : Rat) + upper +
      (indexedZeroCount coordinates indices K : Rat) < 2) :
    indexedAcceptedCount coordinates indices K = 0 := by
  have balance := indexed_acceptance_balance_rat coordinates indices K
  by_contra nonzero
  have one : 1 ≤ indexedAcceptedCount coordinates indices K := by omega
  have oneRat : (1 : Rat) ≤ indexedAcceptedCount coordinates indices K := by
    exact_mod_cast one
  linarith

/-- When size and zero correction are exact, the doubled count inherits
exactly the character estimate's additive error. -/
theorem indexed_doubled_count_approx_error (coordinates : ι → F)
    (indices : Finset ι) (K : F) (approximateSum : Rat) :
    |(indices.card : Rat) + approximateSum + (indexedZeroCount coordinates indices K : Rat) -
        2 * (indexedAcceptedCount coordinates indices K : Rat)| =
      |approximateSum - (incompleteQuadraticSum coordinates indices K : Rat)| := by
  have balance := indexed_acceptance_balance_rat coordinates indices K
  congr 1
  linarith

/-- Strict character-sum error below one decides modular nonemptiness at
the midpoint of the doubled-count lattice. No estimate is supplied here. -/
theorem indexed_nonempty_iff_approx_gt_one (coordinates : ι → F)
    (indices : Finset ι) (K : F) (approximateSum : Rat)
    (accurate : |approximateSum - (incompleteQuadraticSum coordinates indices K : Rat)| < 1) :
    (∃ i ∈ indices, Accepts K (coordinates i)) ↔
      1 < (indices.card : Rat) + approximateSum + (indexedZeroCount coordinates indices K : Rat) := by
  have countAccurate :
      |(indices.card : Rat) + approximateSum + (indexedZeroCount coordinates indices K : Rat) -
        2 * (indexedAcceptedCount coordinates indices K : Rat)| < 1 := by
    rw [indexed_doubled_count_approx_error]
    exact accurate
  exact (indexed_accepted_count_pos_iff coordinates indices K).symm.trans
    (doubled_count_nonempty_iff countAccurate)

/-- The complementary exact-empty decision from the supplied estimate. -/
theorem indexed_empty_iff_approx_lt_one (coordinates : ι → F)
    (indices : Finset ι) (K : F) (approximateSum : Rat)
    (accurate : |approximateSum - (incompleteQuadraticSum coordinates indices K : Rat)| < 1) :
    indexedAcceptedCount coordinates indices K = 0 ↔
      (indices.card : Rat) + approximateSum + (indexedZeroCount coordinates indices K : Rat) < 1 := by
  apply doubled_count_zero_iff
  rw [indexed_doubled_count_approx_error]
  exact accurate

/-- Any natural count fitting this strict-precision certificate is the
exact count. This is uniqueness, not a count-evaluation algorithm. -/
theorem indexed_count_eq_of_unit_approximation (coordinates : ι → F)
    (indices : Finset ι) (K : F) (approximateSum : Rat) (candidate : Nat)
    (accurate : |approximateSum - (incompleteQuadraticSum coordinates indices K : Rat)| < 1)
    (candidateFits :
      |(indices.card : Rat) + approximateSum + (indexedZeroCount coordinates indices K : Rat) -
        2 * (candidate : Rat)| < 1) :
    indexedAcceptedCount coordinates indices K = candidate := by
  apply doubled_count_unique ?_ candidateFits
  rw [indexed_doubled_count_approx_error]
  exact accurate

/-- A coarse absolute character bound suffices when size plus the exact
zero correction exceeds that bound. -/
theorem indexed_nonempty_of_character_abs_bound (coordinates : ι → F)
    (indices : Finset ι) (K : F) (bound : Rat)
    (sumBound : |(incompleteQuadraticSum coordinates indices K : Rat)| ≤ bound)
    (margin : bound < (indices.card : Rat) + (indexedZeroCount coordinates indices K : Rat)) :
    ∃ i ∈ indices, Accepts K (coordinates i) := by
  apply indexed_nonempty_of_character_lower_bound coordinates indices K (-bound)
  · exact (abs_le.mp sumBound).1
  · linarith

end IndexedCertificates

section PrimeIntervals

/-- A certified character lower bound gives a square-accepted residue in
the supplied natural interval. The interval may exceed a prime period, and
the exact zero term retains multiplicity. No integer-square claim follows. -/
theorem interval_nonempty_of_character_lower_bound (p : Nat) [Fact p.Prime]
    (K : ZMod p) (a b : Nat) (lower : Rat)
    (lowerBound : lower ≤
      (incompleteQuadraticSum (fun i : Nat => (i : ZMod p)) (Finset.Ico a b) K : Rat))
    (positive : 0 < ((b - a : Nat) : Rat) + lower +
      (indexedZeroCount (fun i : Nat => (i : ZMod p)) (Finset.Ico a b) K : Rat)) :
    ∃ i, a ≤ i ∧ i < b ∧ Accepts K (i : ZMod p) := by
  have positive' : 0 < ((Finset.Ico a b).card : Rat) + lower +
      (indexedZeroCount (fun i : Nat => (i : ZMod p)) (Finset.Ico a b) K : Rat) := by
    simpa only [Nat.card_Ico] using positive
  obtain ⟨i, member, accepted⟩ := indexed_nonempty_of_character_lower_bound
    (fun i : Nat => (i : ZMod p)) (Finset.Ico a b) K lower lowerBound positive'
  exact ⟨i, (Finset.mem_Ico.mp member).1, (Finset.mem_Ico.mp member).2, accepted⟩

/-- The strict unit-accuracy decision for natural intervals, including
empty or reversed intervals through truncated natural length. -/
theorem interval_nonempty_iff_approx_gt_one (p : Nat) [Fact p.Prime]
    (K : ZMod p) (a b : Nat) (approximateSum : Rat)
    (accurate : |approximateSum -
      (incompleteQuadraticSum (fun i : Nat => (i : ZMod p)) (Finset.Ico a b) K : Rat)| < 1) :
    (∃ i, a ≤ i ∧ i < b ∧ Accepts K (i : ZMod p)) ↔
      1 < ((b - a : Nat) : Rat) + approximateSum +
        (indexedZeroCount (fun i : Nat => (i : ZMod p)) (Finset.Ico a b) K : Rat) := by
  simpa only [Finset.mem_Ico, Nat.card_Ico, and_assoc] using
    indexed_nonempty_iff_approx_gt_one (fun i : Nat => (i : ZMod p))
      (Finset.Ico a b) K approximateSum accurate

end PrimeIntervals

section PairedErrors

/-- Keeping both strict half-unit estimates fixes both integer endpoints
and therefore their difference, even without a half-unit difference bound. -/
theorem paired_prefix_difference_unique (first second otherFirst otherSecond : Int)
    (approxFirst approxSecond : Rat)
    (firstAccurate : |approxFirst - (first : Rat)| < 1 / 2)
    (secondAccurate : |approxSecond - (second : Rat)| < 1 / 2)
    (otherFirstFits : |approxFirst - (otherFirst : Rat)| < 1 / 2)
    (otherSecondFits : |approxSecond - (otherSecond : Rat)| < 1 / 2) :
    first - second = otherFirst - otherSecond := by
  have firstEqual := integer_unique_of_error_lt_half firstAccurate otherFirstFits
  have secondEqual := integer_unique_of_error_lt_half secondAccurate otherSecondFits
  omega

/-- Independent quarter-unit residual bounds are sufficient for strict
half-unit accuracy of their difference; correlated errors can do better. -/
theorem difference_error_lt_half_of_quarter_bounds {errorFirst errorSecond : Rat}
    (firstSmall : |errorFirst| < 1 / 4) (secondSmall : |errorSecond| < 1 / 4) :
    |errorFirst - errorSecond| < 1 / 2 := by
  obtain ⟨firstLower, firstUpper⟩ := abs_lt.mp firstSmall
  obtain ⟨secondLower, secondUpper⟩ := abs_lt.mp secondSmall
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Subtracting first can discard useful lattice information. The estimate
pairs `(5/4, 3/4)` and `(3/4, 1/4)` both have difference `1/2`, while their
uniquely determined integer pairs `(1,1)` and `(1,0)` have differences `0`
and `1`. All individual errors are `1/4`, strictly below `1/2`. -/
theorem no_difference_classifier_of_individual_half_accuracy :
    ¬ ∃ classify : Rat → Bool,
      ∀ (first second : Int) (approxFirst approxSecond : Rat),
        |approxFirst - (first : Rat)| < 1 / 2 →
        |approxSecond - (second : Rat)| < 1 / 2 →
        (classify (approxFirst - approxSecond) = true ↔ first = second) := by
  rintro ⟨classify, correct⟩
  have same := correct 1 1 (5 / 4) (3 / 4) (by norm_num) (by norm_num)
  have distinct := correct 1 0 (3 / 4) (1 / 4) (by norm_num) (by norm_num)
  norm_num at same distinct
  simp_all

/-- The shared bias cancels exactly. Neither individual residual error is
assumed small. -/
theorem paired_difference_error (first second : Int)
    (approxFirst approxSecond bias errorFirst errorSecond : Rat)
    (firstExpansion : approxFirst = (first : Rat) + bias + errorFirst)
    (secondExpansion : approxSecond = (second : Rat) + bias + errorSecond) :
    (approxFirst - approxSecond) - ((first - second : Int) : Rat) =
      errorFirst - errorSecond := by
  rw [firstExpansion, secondExpansion, Int.cast_sub]
  ring

/-- A certified half-unit bound on the error difference decides equality
of the two exact integers from the difference of their approximations. -/
theorem paired_difference_zero_iff (first second : Int)
    (approxFirst approxSecond bias errorFirst errorSecond : Rat)
    (firstExpansion : approxFirst = (first : Rat) + bias + errorFirst)
    (secondExpansion : approxSecond = (second : Rat) + bias + errorSecond)
    (differenceAccurate : |errorFirst - errorSecond| < 1 / 2) :
    first = second ↔ |approxFirst - approxSecond| < 1 / 2 := by
  have accurate : |(approxFirst - approxSecond) - ((first - second : Int) : Rat)| < 1 / 2 := by
    rw [paired_difference_error first second approxFirst approxSecond bias errorFirst errorSecond
      firstExpansion secondExpansion]
    exact differenceAccurate
  simpa only [sub_eq_zero] using integer_zero_iff_of_error_lt_half accurate

/-- The complementary strict decision, valid even when the exact difference
is negative. -/
theorem paired_difference_nonzero_iff (first second : Int)
    (approxFirst approxSecond bias errorFirst errorSecond : Rat)
    (firstExpansion : approxFirst = (first : Rat) + bias + errorFirst)
    (secondExpansion : approxSecond = (second : Rat) + bias + errorSecond)
    (differenceAccurate : |errorFirst - errorSecond| < 1 / 2) :
    first ≠ second ↔ 1 / 2 < |approxFirst - approxSecond| := by
  have accurate : |(approxFirst - approxSecond) - ((first - second : Int) : Rat)| < 1 / 2 := by
    rw [paired_difference_error first second approxFirst approxSecond bias errorFirst errorSecond
      firstExpansion secondExpansion]
    exact differenceAccurate
  simpa only [sub_ne_zero] using integer_nonzero_iff_of_error_lt_half accurate

end PairedErrors

end QuadraticResidueStructure

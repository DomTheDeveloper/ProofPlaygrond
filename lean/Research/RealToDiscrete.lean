import Research.DiscreteToReal
import Research.ExactWorstCase

/-!
# Literal real L bounds imply discrete leading-cube bounds

Author: Dom the Developer

The chosen envelope is the exact worst time of the original machine. Strict
leading-constant slack absorbs logarithmic rounding and fixed multipliers.
This bridge does not construct a factoring machine or an efficient evaluator
for the semantic worst-time function.
-/

namespace Research.RealToDiscrete

open RSAMap.MachineModel RSAMap.ExecutionComparison RSAMap.Rates RSAMap.Goals
open Better.RealTargets Research.ExactWorstCase Research.DiscreteToReal

/-- A cube-root normalization of the discrete leading-cube expression. -/
noncomputable def discreteShape (bits : Nat) : ℝ :=
  ((bits : ℝ) * (bitLength bits : ℝ) ^ (2 : Nat)) ^ (1 / 3 : ℝ) * Real.log 2

theorem discreteShape_nonnegative (bits : Nat) : 0 ≤ discreteShape bits := by
  unfold discreteShape
  positivity

theorem discreteShape_cube (bits : Nat) :
    discreteShape bits ^ (3 : Nat) =
      (bits : ℝ) * (bitLength bits : ℝ) ^ (2 : Nat) * Real.log 2 ^ (3 : Nat) := by
  rw [discreteShape, mul_pow, cube_root_cube _ (by positivity)]

/-- The normalization grows at least as fast as binary length. -/
theorem bitLength_log_two_le_discreteShape (bits : Nat) :
    (bitLength bits : ℝ) * Real.log 2 ≤ discreteShape bits := by
  apply le_of_pow_le_pow_left₀ (by decide : (3 : Nat) ≠ 0)
    (discreteShape_nonnegative bits)
  rw [mul_pow, discreteShape_cube]
  have lengthLe : (bitLength bits : ℝ) ≤ (bits : ℝ) := by
    exact_mod_cast bitLength_le_self bits
  have product := mul_le_mul_of_nonneg_right lengthLe
    (sq_nonneg (bitLength bits : ℝ))
  have cubeBound : (bitLength bits : ℝ) ^ (3 : Nat) ≤
      (bits : ℝ) * (bitLength bits : ℝ) ^ (2 : Nat) := by nlinarith
  exact mul_le_mul_of_nonneg_right cubeBound (by positivity)

/-- Cubing the two-thirds real power gives an ordinary square. -/
theorem two_thirds_cube (x : ℝ) (nonnegative : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ (3 : Nat) = x ^ (2 : Nat) := by
  rw [← Real.rpow_mul_natCast nonnegative]
  norm_num [Real.rpow_two]

/-- Natural logarithm is bounded by binary length with the exact base factor. -/
theorem log_le_bitLength_log_two (n : Nat) (positive : 0 < n) :
    Real.log (n : ℝ) ≤ (bitLength n : ℝ) * Real.log 2 := by
  have valuePositive : (0 : ℝ) < n := by exact_mod_cast positive
  have upper : (n : ℝ) ≤ (2 : ℝ) ^ bitLength n := by
    exact_mod_cast (Nat.le_of_lt (bitLength_upper n))
  simpa only [Real.log_pow] using Real.log_le_log valuePositive upper

/-- The real log-log shape has an exact cubic upper bound in binary length. -/
theorem real_shape_le_discreteShape {input : List Bool}
    (canonical : Canonical input)
    (large : Real.exp (Real.exp 1) ≤ (decode input : ℝ)) :
    (Real.log (decode input : ℝ)) ^ (1 / 3 : ℝ) *
      (Real.log (Real.log (decode input : ℝ))) ^ (2 / 3 : ℝ) ≤
        discreteShape input.length := by
  have logLarge : Real.exp 1 ≤ Real.log (decode input : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) large
  have logPositive : 0 < Real.log (decode input : ℝ) :=
    (Real.exp_pos _).trans_le logLarge
  have loglogLarge : 1 ≤ Real.log (Real.log (decode input : ℝ)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) logLarge
  have loglogNonnegative : 0 ≤ Real.log (Real.log (decode input : ℝ)) := by linarith
  have valuePositive : (0 : ℝ) < decode input :=
    (Real.exp_pos _).trans_le large
  have valueUpper : (decode input : ℝ) ≤ (2 : ℝ) ^ input.length := by
    exact_mod_cast (Nat.le_of_lt (decode_lt_pow_length input))
  have logUpper := Real.log_le_log valuePositive valueUpper
  rw [Real.log_pow] at logUpper
  have logTwo : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have logLeLength : Real.log (decode input : ℝ) ≤ (input.length : ℝ) := by
    have h := mul_le_mul_of_nonneg_left logTwo (by positivity : (0 : ℝ) ≤ input.length)
    nlinarith
  have loglogUpper : Real.log (Real.log (decode input : ℝ)) ≤
      (bitLength input.length : ℝ) * Real.log 2 :=
    (Real.log_le_log logPositive logLeLength).trans
      (log_le_bitLength_log_two input.length (canonical_length_pos canonical))
  apply le_of_pow_le_pow_left₀ (by decide : (3 : Nat) ≠ 0)
    (discreteShape_nonnegative input.length)
  rw [mul_pow, cube_root_cube _ logPositive.le, two_thirds_cube _ loglogNonnegative,
    discreteShape_cube]
  have squared := pow_le_pow_left₀ loglogNonnegative loglogUpper 2
  have multiplied := mul_le_mul logUpper squared (by positivity) (by positivity)
  simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm, pow_succ, pow_zero, mul_one, one_mul]
    using multiplied

/-- A positive leading-constant gap absorbs every fixed additive log charge. -/
theorem eventually_constant_le_discreteShape (charge gap : ℝ) (positiveGap : 0 < gap) :
    ∃ threshold : Nat, ∀ bits : Nat, threshold ≤ bits →
      charge ≤ gap * discreteShape bits := by
  have logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, KLarge⟩ := exists_nat_ge (charge / (gap * Real.log 2))
  refine ⟨2 ^ K, ?_⟩
  intro bits large
  have bitsLarge : K ≤ bitLength bits := by
    have h := bitLength_mono large
    rw [bitLength_two_pow] at h
    omega
  have castLarge : (K : ℝ) ≤ (bitLength bits : ℝ) := by exact_mod_cast bitsLarge
  have charged : charge ≤ gap * ((bitLength bits : ℝ) * Real.log 2) := by
    have h := (div_le_iff₀ (mul_pos positiveGap logTwo)).mp (KLarge.trans castLarge)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  exact charged.trans (mul_le_mul_of_nonneg_left
    (bitLength_log_two_le_discreteShape bits) positiveGap.le)

/-- The binary runtime cube of one execution inherits an arbitrarily small
strict increase of the real leading coefficient. -/
theorem execution_leading_cube {input : List Bool} {steps : Nat} {C c q : ℝ}
    (canonical : Canonical input) (positiveSteps : 0 < steps)
    (positiveC : 0 < C) (positivec : 0 < c)
    (large : Real.exp (Real.exp 1) ≤ (decode input : ℝ))
    (absorbed : Real.log C + Real.log 2 ≤ (q - c) * discreteShape input.length)
    (timeBound : (steps : ℝ) ≤ C * L (1 / 3) c (decode input)) :
    (bitLength steps : ℝ) ^ (3 : Nat) ≤
      q ^ (3 : Nat) * (input.length : ℝ) * (bitLength input.length : ℝ) ^ (2 : Nat) := by
  have logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have realSteps : (0 : ℝ) < steps := by exact_mod_cast positiveSteps
  have logged := Real.log_le_log realSteps timeBound
  rw [Real.log_mul positiveC.ne' (L_positive (1 / 3) c (decode input)).ne',
    L, Real.log_exp] at logged
  have binaryBound := bitLength_mul_log_two_le steps positiveSteps
  have shapeBound := real_shape_le_discreteShape canonical large
  have coefficientBound := mul_le_mul_of_nonneg_left shapeBound positivec.le
  have bitBound : (bitLength steps : ℝ) * Real.log 2 ≤ q * discreteShape input.length := by
    norm_num at logged
    nlinarith
  have cubed := pow_le_pow_left₀ (by positivity) bitBound 3
  rw [mul_pow, mul_pow, discreteShape_cube] at cubed
  have cancellation :
      (bitLength steps : ℝ) ^ (3 : Nat) * Real.log 2 ^ (3 : Nat) ≤
        (q ^ (3 : Nat) * (input.length : ℝ) *
          (bitLength input.length : ℝ) ^ (2 : Nat)) * Real.log 2 ^ (3 : Nat) := by
    simpa only [mul_assoc] using cubed
  exact (mul_le_mul_iff_left₀ (pow_pos logTwo 3)).mp (by
    simpa only [mul_comm] using cancellation)

/-- A strict real cube margin contains a rational cube, hence a natural
numerator and denominator for the discrete rate predicate. -/
theorem exists_rational_cube_margin_for_reference (c : ℝ) (numerator denominator : Nat)
    (positiveNumerator : 0 < numerator) (positiveDenominator : 0 < denominator)
    (below : c ^ (3 : Nat) < (numerator : ℝ) / (denominator : ℝ)) :
    ∃ (q : ℝ) (a b : Nat), c < q ∧ 0 < b ∧ denominator * a < numerator * b ∧
      q ^ (3 : Nat) = (a : ℝ) / (b : ℝ) := by
  have positiveRealNumerator : (0 : ℝ) < numerator := by exact_mod_cast positiveNumerator
  have positiveRealDenominator : (0 : ℝ) < denominator := by exact_mod_cast positiveDenominator
  obtain ⟨q, positiveq, cubeAbove, cubeBelow⟩ :=
    exists_rat_pow_btwn (n := 3) (by decide) below
      (div_pos positiveRealNumerator positiveRealDenominator)
  have positiveRealq : (0 : ℝ) < q := by exact_mod_cast positiveq
  have above : c < (q : ℝ) := lt_of_pow_lt_pow_left₀ 3 positiveRealq.le cubeAbove
  let a : Nat := q.num.natAbs ^ 3
  let b : Nat := q.den ^ 3
  have positiveb : 0 < b := pow_pos q.pos _
  have castPositiveb : (0 : ℝ) < b := by exact_mod_cast positiveb
  have nonnegativeNumerator := Rat.num_nonneg.mpr positiveq.le
  have numeratorCast : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    have cast := congrArg (fun z : ℤ => (z : ℝ))
      (Int.natAbs_of_nonneg nonnegativeNumerator)
    simpa only [Int.cast_natCast] using cast
  have ratio : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, numeratorCast]
  have ratioCube : (q : ℝ) ^ (3 : Nat) = (a : ℝ) / (b : ℝ) := by
    dsimp [a, b]
    push_cast
    rw [ratio, div_pow]
  have rationalBelow : denominator * a < numerator * b := by
    rw [ratioCube] at cubeBelow
    have cross := (div_lt_div_iff₀ castPositiveb positiveRealDenominator).mp cubeBelow
    exact_mod_cast (show (denominator : ℝ) * a < numerator * b by nlinarith)
  exact ⟨q, a, b, above, positiveb, rationalBelow, ratioCube⟩

/-- The conventional cube is one instance of the general rational margin. -/
theorem exists_rational_cube_margin (c : ℝ) (below : c ^ (3 : Nat) < (64 : ℝ) / 9) :
    ∃ (q : ℝ) (a b : Nat), c < q ∧ 0 < b ∧ 9 * a < 64 * b ∧
      q ^ (3 : Nat) = (a : ℝ) / (b : ℝ) :=
  exists_rational_cube_margin_for_reference c 64 9 (by decide) (by decide) below

/-- Every positive rational reference above the real leading cube bounds the
same exact worst-time function; it is independent of the chosen reference. -/
theorem realL13_implies_exactWorst_rate {M : Machine} (correct : Correct M)
    {c : ℝ} (positivec : 0 < c) (numerator denominator : Nat)
    (positiveNumerator : 0 < numerator) (positiveDenominator : 0 < denominator)
    (cubeBelow : c ^ (3 : Nat) < (numerator : ℝ) / (denominator : ℝ))
    (realBound : FactorsWithinRealL M (1 / 3) c) :
    LeadingRateBelow numerator denominator (exactWorstTime M correct) := by
  obtain ⟨q, a, b, gap, positiveb, rationalBelow, rationalCube⟩ :=
    exists_rational_cube_margin_for_reference c numerator denominator
      positiveNumerator positiveDenominator cubeBelow
  obtain ⟨_, C, positiveC, oldThreshold, executions⟩ := realBound
  obtain ⟨slackThreshold, absorb⟩ :=
    eventually_constant_le_discreteShape (Real.log C + Real.log 2) (q - c) (sub_pos.mpr gap)
  obtain ⟨numericThreshold, numericLarge⟩ := exists_nat_ge (Real.exp (Real.exp 1))
  refine ⟨positiveDenominator, a, b, positiveb, rationalBelow,
    max oldThreshold (max slackThreshold numericThreshold), ?_⟩
  intro bits large
  have worst := exactWorstTime_spec correct bits
  rcases worst.2 with zero | ⟨input, admitted, length, attained⟩
  · simp only [zero, bitLength_zero]
    exact Nat.zero_le _
  · have oldLarge : oldThreshold ≤ input.length := by
      have h := (Nat.le_max_left _ _).trans large
      omega
    have slackLarge : slackThreshold ≤ input.length := by
      have h := (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans large)
      omega
    have numericLength : numericThreshold ≤ input.length := by
      have h := (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans large)
      omega
    have lengthLeValue : input.length ≤ decode input := by
      rw [canonical_length_eq_bitLength admitted.1]
      exact bitLength_le_self _
    have castNumeric : (numericThreshold : ℝ) ≤ (decode input : ℝ) := by
      exact_mod_cast numericLength.trans lengthLeValue
    obtain ⟨steps, execution, upper⟩ := executions input admitted oldLarge
    have same := factor_execution_time_unique attained execution
    have actualBound : (exactWorstTime M correct bits : ℝ) ≤
        C * L (1 / 3) c (decode input) := by simpa only [same] using upper
    have cube := execution_leading_cube admitted.1
      (factor_execution_positive admitted.1 attained) positiveC positivec
      (numericLarge.trans castNumeric) (absorb input.length slackLarge) actualBound
    rw [length, rationalCube] at cube
    have castPositiveb : (0 : ℝ) < b := by exact_mod_cast positiveb
    have quotientBound : (bitLength (exactWorstTime M correct bits) : ℝ) ^ (3 : Nat) ≤
        ((a : ℝ) * bits * (bitLength bits : ℝ) ^ (2 : Nat)) / (b : ℝ) := by
      calc
        (bitLength (exactWorstTime M correct bits) : ℝ) ^ (3 : Nat) ≤
            ((a : ℝ) / (b : ℝ)) * bits * (bitLength bits : ℝ) ^ (2 : Nat) := cube
        _ = ((a : ℝ) * bits * (bitLength bits : ℝ) ^ (2 : Nat)) / (b : ℝ) := by ring
    have multiplied := (le_div_iff₀ castPositiveb).mp quotientBound
    exact_mod_cast (show (b : ℝ) * (bitLength (exactWorstTime M correct bits) : ℝ) ^ (3 : Nat) ≤
      (a : ℝ) * bits * (bitLength bits : ℝ) ^ (2 : Nat) by
        simpa only [mul_comm] using multiplied)

/-- The general real-to-discrete bridge, preserving the same fixed machine.
The exact worst-time envelope handles all finite exceptional input sizes. -/
theorem real_to_discrete_bridge : Better.RealTargets.RealToDiscreteBridge := by
  intro M c positivec cubeBelow realBound
  exact ⟨exactWorstTime M realBound.1, factorsWithin_exactWorstTime realBound.1,
    realL13_implies_exactWorst_rate realBound.1 positivec 64 9
      (by decide) (by decide) cubeBelow realBound⟩

/-- Every-positive real coefficients give one common exact runtime envelope
meeting every positive rational discrete reference. -/
theorem everyPositiveReal_implies_zeroLeading
    (h : EveryPositiveL13Constant) : RSAMap.StrongerTarget.StrongerConjecture := by
  obtain ⟨M, realBounds⟩ := h
  let correct : Correct M := (realBounds 1 (by norm_num)).1
  refine ⟨M, exactWorstTime M correct, factorsWithin_exactWorstTime correct, ?_⟩
  intro numerator denominator positiveNumerator positiveDenominator
  have positiveRealNumerator : (0 : ℝ) < numerator := by exact_mod_cast positiveNumerator
  have positiveRealDenominator : (0 : ℝ) < denominator := by exact_mod_cast positiveDenominator
  let reference : ℝ := (numerator : ℝ) / (denominator : ℝ)
  have positiveReference : 0 < reference := div_pos positiveRealNumerator positiveRealDenominator
  let c : ℝ := (reference / 2) ^ (1 / 3 : ℝ)
  have positivec : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have cubeBelow : c ^ (3 : Nat) < (numerator : ℝ) / (denominator : ℝ) := by
    rw [show c ^ (3 : Nat) = reference / 2 from cube_root_cube _ (by positivity)]
    change reference / 2 < reference
    linarith
  exact realL13_implies_exactWorst_rate correct positivec numerator denominator
    positiveNumerator positiveDenominator cubeBelow (realBounds c positivec)

/-- Both zero-leading formulations quantify one machine and one semantic
runtime function, with only the thresholds depending on the requested margin. -/
theorem zeroLeading_iff_everyPositiveReal :
    RSAMap.StrongerTarget.StrongerConjecture ↔ EveryPositiveL13Constant :=
  ⟨zeroLeading_implies_everyPositiveReal, everyPositiveReal_implies_zeroLeading⟩

end Research.RealToDiscrete

#print axioms Research.RealToDiscrete.discreteShape_nonnegative
#print axioms Research.RealToDiscrete.discreteShape_cube
#print axioms Research.RealToDiscrete.bitLength_log_two_le_discreteShape
#print axioms Research.RealToDiscrete.two_thirds_cube
#print axioms Research.RealToDiscrete.log_le_bitLength_log_two
#print axioms Research.RealToDiscrete.real_shape_le_discreteShape
#print axioms Research.RealToDiscrete.eventually_constant_le_discreteShape
#print axioms Research.RealToDiscrete.execution_leading_cube
#print axioms Research.RealToDiscrete.exists_rational_cube_margin_for_reference
#print axioms Research.RealToDiscrete.exists_rational_cube_margin
#print axioms Research.RealToDiscrete.realL13_implies_exactWorst_rate
#print axioms Research.RealToDiscrete.real_to_discrete_bridge
#print axioms Research.RealToDiscrete.everyPositiveReal_implies_zeroLeading
#print axioms Research.RealToDiscrete.zeroLeading_iff_everyPositiveReal

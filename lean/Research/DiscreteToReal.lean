import Research.PolynomialLBridge
import Mathlib.Tactic.Linarith

/-!
# From discrete leading cubes to literal real L bounds

Author: Dom the Developer

The strict leading-constant margin absorbs binary rounding and the difference
between input length and its logarithm. All three factors of `log 2` cancel in
the cubic comparison. The same fixed machine and actual executions are retained.
-/

namespace Research.DiscreteToReal

open RSAMap.MachineModel RSAMap.ExecutionComparison RSAMap.Rates RSAMap.Goals
open Better.RealTargets

/-- The binary length overestimates the natural logarithm by at most one bit. -/
theorem bitLength_mul_log_two_le (n : Nat) (positive : 0 < n) :
    (bitLength n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) + Real.log 2 := by
  have nonzero : n ≠ 0 := Nat.ne_of_gt positive
  have lower : (2 : ℝ) ^ n.log2 ≤ (n : ℝ) := by
    exact_mod_cast Nat.log2_self_le nonzero
  have logged := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ n.log2) lower
  rw [Real.log_pow] at logged
  simp only [bitLength, nonzero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  nlinarith

/-- Binary input length differs from `log N / log 2` by at most one. -/
theorem canonical_length_mul_log_two_le {input : List Bool}
    (canonical : Canonical input) :
    (input.length : ℝ) * Real.log 2 ≤ Real.log (decode input : ℝ) + Real.log 2 := by
  have lower : (2 : ℝ) ^ (input.length - 1) ≤ (decode input : ℝ) := by
    exact_mod_cast canonical_lower_bound canonical
  have logged := Real.log_le_log (by positivity :
    (0 : ℝ) < 2 ^ (input.length - 1)) lower
  rw [Real.log_pow] at logged
  have lengthPositive := canonical_length_pos canonical
  have castLength : (input.length : ℝ) = ((input.length - 1 : Nat) : ℝ) + 1 := by
    exact_mod_cast (show input.length = (input.length - 1) + 1 by omega)
  rw [castLength]
  nlinarith

/-- Any fixed multiplicative slack absorbs both binary rounding errors. -/
theorem eventually_log_scale_bounds (scale : ℝ) (larger : 1 < scale) :
    ∃ threshold : Nat, ∀ input : List Bool,
      Canonical input → threshold ≤ input.length →
        (input.length : ℝ) * Real.log 2 ≤ scale * Real.log (decode input : ℝ) ∧
        (bitLength input.length : ℝ) * Real.log 2 ≤
          scale * Real.log (Real.log (decode input : ℝ)) ∧
        0 ≤ Real.log (decode input : ℝ) ∧
        0 ≤ Real.log (Real.log (decode input : ℝ)) := by
  have logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have slack : 0 < scale - 1 := by linarith
  have positiveScale : 0 < (3 : ℝ) / Real.log 2 := by positivity
  let K : ℝ := Real.log (3 / Real.log 2) + Real.log 2
  let cutoff : ℝ := max (Real.exp (Real.log 2 / (scale - 1)))
    (Real.exp (Real.exp (max 1 (K / (scale - 1)))))
  obtain ⟨naturalCutoff, aboveCutoff⟩ := exists_nat_ge cutoff
  refine ⟨max 2 naturalCutoff, ?_⟩
  intro input canonical large
  have twoBits : 2 ≤ input.length := (Nat.le_max_left _ _).trans large
  have numericLength : naturalCutoff ≤ input.length :=
    (Nat.le_max_right _ _).trans large
  have lengthLeValue : input.length ≤ decode input := by
    rw [canonical_length_eq_bitLength canonical]
    exact bitLength_le_self _
  have numericValue : (naturalCutoff : ℝ) ≤ (decode input : ℝ) := by
    exact_mod_cast numericLength.trans lengthLeValue
  have valueCutoff : cutoff ≤ (decode input : ℝ) := aboveCutoff.trans numericValue
  have firstExp : Real.exp (Real.log 2 / (scale - 1)) ≤ (decode input : ℝ) :=
    (le_max_left _ _).trans valueCutoff
  have firstLog : Real.log 2 / (scale - 1) ≤ Real.log (decode input : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) firstExp
  have secondExp : Real.exp (Real.exp (max 1 (K / (scale - 1)))) ≤
      (decode input : ℝ) := (le_max_right _ _).trans valueCutoff
  have secondLog : Real.exp (max 1 (K / (scale - 1))) ≤
      Real.log (decode input : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) secondExp
  have secondLogLog : max 1 (K / (scale - 1)) ≤
      Real.log (Real.log (decode input : ℝ)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) secondLog
  have logPositive : 0 < Real.log (decode input : ℝ) :=
    (Real.exp_pos _).trans_le secondLog
  have loglogPositive : 0 < Real.log (Real.log (decode input : ℝ)) := by
    have := (le_max_left 1 (K / (scale - 1))).trans secondLogLog
    linarith
  have firstSlack : Real.log 2 ≤ (scale - 1) * Real.log (decode input : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ slack).mp firstLog
  have firstBound := canonical_length_mul_log_two_le canonical
  have secondSlack : K ≤ (scale - 1) * Real.log (Real.log (decode input : ℝ)) := by
    have h := (le_max_right 1 (K / (scale - 1))).trans secondLogLog
    simpa only [mul_comm] using (div_le_iff₀ slack).mp h
  have logarithmicLength := canonical_length_add_one_le_log canonical twoBits
  have positiveLength : (0 : ℝ) < input.length := by exact_mod_cast (by omega : 0 < input.length)
  have lengthBound : (input.length : ℝ) ≤
      (3 / Real.log 2) * Real.log (decode input : ℝ) := by
    push_cast at logarithmicLength
    linarith
  have logLength := Real.log_le_log positiveLength lengthBound
  rw [Real.log_mul positiveScale.ne' logPositive.ne'] at logLength
  have bitLengthBound := bitLength_mul_log_two_le input.length (by omega)
  refine ⟨?_, ?_, logPositive.le, loglogPositive.le⟩
  · nlinarith
  · dsimp [K] at secondSlack
    linarith

/-- Cubing a nonnegative real cube root recovers its argument. -/
theorem cube_root_cube (x : ℝ) (nonnegative : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ (3 : Nat) = x := by
  simpa [one_div] using Real.rpow_inv_natCast_pow nonnegative (by decide : (3 : Nat) ≠ 0)

/-- Two positive leading constants can be chosen strictly inside any cube margin. -/
theorem exists_cube_margin (rate : ℝ) (nonnegative : 0 ≤ rate)
    (below : rate < (64 : ℝ) / 9) :
    ∃ inner outer : ℝ, 0 < inner ∧ inner < outer ∧
      rate ≤ inner ^ (3 : Nat) ∧ outer ^ (3 : Nat) < (64 : ℝ) / 9 := by
  let innerCube : ℝ := (rate + (64 : ℝ) / 9) / 2
  let outerCube : ℝ := (innerCube + (64 : ℝ) / 9) / 2
  have innerPositive : 0 < innerCube := by dsimp [innerCube]; linarith
  have outerPositive : 0 < outerCube := by dsimp [outerCube]; linarith
  have rateInner : rate < innerCube := by dsimp [innerCube]; linarith
  have innerOuter : innerCube < outerCube := by dsimp [innerCube, outerCube]; linarith
  have outerBelow : outerCube < (64 : ℝ) / 9 := by dsimp [innerCube, outerCube]; linarith
  refine ⟨innerCube ^ (1 / 3 : ℝ), outerCube ^ (1 / 3 : ℝ),
    Real.rpow_pos_of_pos innerPositive _,
    Real.rpow_lt_rpow innerPositive.le innerOuter (by norm_num), ?_, ?_⟩
  · rw [cube_root_cube innerCube innerPositive.le]
    exact rateInner.le
  · rw [cube_root_cube outerCube outerPositive.le]
    exact outerBelow

/-- A supplied positive real constant leaves room for an interior cube bound. -/
theorem exists_cube_inside (rate outer : ℝ) (nonnegative : 0 ≤ rate)
    (positive : 0 < outer) (below : rate < outer ^ (3 : Nat)) :
    ∃ inner : ℝ, 0 < inner ∧ inner < outer ∧ rate ≤ inner ^ (3 : Nat) := by
  let cube : ℝ := (rate + outer ^ (3 : Nat)) / 2
  have cubePositive : 0 < cube := by
    have outerCubePositive := pow_pos positive 3
    dsimp [cube]
    linarith
  have rateCube : rate < cube := by dsimp [cube]; linarith
  have cubeBelow : cube < outer ^ (3 : Nat) := by dsimp [cube]; linarith
  let inner : ℝ := cube ^ (1 / 3 : ℝ)
  have innerPositive : 0 < inner := Real.rpow_pos_of_pos cubePositive _
  have innerCube : inner ^ (3 : Nat) = cube := cube_root_cube cube cubePositive.le
  have innerBelow : inner < outer := by
    by_contra notBelow
    have comparison := pow_le_pow_left₀ positive.le (le_of_not_gt notBelow) 3
    rw [innerCube] at comparison
    linarith
  exact ⟨inner, innerPositive, innerBelow, by rw [innerCube]; exact rateCube.le⟩

/-- The cube of the real L13 exponent has no fractional powers. -/
theorem L13_exponent_cube (c x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (c * x ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ)) ^ (3 : Nat) =
      c ^ (3 : Nat) * x * y ^ (2 : Nat) := by
  have second : (y ^ (2 / 3 : ℝ)) ^ (3 : Nat) = y ^ (2 : Nat) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  rw [mul_pow, mul_pow, cube_root_cube x hx, second]

/-- Any rational leading cube strictly below a supplied positive real constant's
cube yields that literal L13 bound, for the same machine and runtime envelope. -/
theorem rational_cube_trace_bound_implies_realL13 {M : Machine} {T : Nat → Nat}
    (executions : FactorsWithin M T) (a b : Nat) (denominatorPositive : 0 < b)
    (bound : ∃ threshold : Nat, ∀ bits : Nat, threshold ≤ bits →
      b * bitLength (T bits) ^ 3 ≤ a * bits * bitLength bits ^ 2)
    (outer : ℝ) (outerPositive : 0 < outer)
    (margin : (a : ℝ) / (b : ℝ) < outer ^ (3 : Nat)) :
    FactorsWithinRealL M (1 / 3) outer := by
  obtain ⟨threshold, discreteBound⟩ := bound
  have denominatorReal : (0 : ℝ) < b := by exact_mod_cast denominatorPositive
  let rationalRate : ℝ := (a : ℝ) / (b : ℝ)
  have rateNonnegative : 0 ≤ rationalRate := by dsimp [rationalRate]; positivity
  obtain ⟨inner, innerPositive, innerOuter, rateInner⟩ :=
    exists_cube_inside rationalRate outer rateNonnegative outerPositive margin
  let scale : ℝ := outer / inner
  have scaleLarge : 1 < scale := (one_lt_div innerPositive).mpr innerOuter
  have scalePositive : 0 < scale := by linarith
  have scaleProduct : inner * scale = outer := by
    dsimp [scale]
    field_simp
  obtain ⟨logThreshold, logarithmicBounds⟩ := eventually_log_scale_bounds scale scaleLarge
  refine ⟨factorsWithin_correct executions, 1, by norm_num, max threshold logThreshold, ?_⟩
  intro input admitted large
  have discreteLarge : threshold ≤ input.length := (Nat.le_max_left _ _).trans large
  have logLarge : logThreshold ≤ input.length := (Nat.le_max_right _ _).trans large
  obtain ⟨lengthBound, digitBound, logNonnegative, loglogNonnegative⟩ :=
    logarithmicBounds input admitted.1 logLarge
  let k : Nat := bitLength (T input.length)
  let ell : Nat := bitLength input.length
  let x : ℝ := Real.log (decode input : ℝ)
  let y : ℝ := Real.log (Real.log (decode input : ℝ))
  have hx : 0 ≤ x := logNonnegative
  have hy : 0 ≤ y := loglogNonnegative
  have logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have integerCube := discreteBound input.length discreteLarge
  have realCube : (b : ℝ) * (k : ℝ) ^ (3 : Nat) ≤
      (a : ℝ) * (input.length : ℝ) * (ell : ℝ) ^ (2 : Nat) := by
    exact_mod_cast integerCube
  have normalized : (k : ℝ) ^ (3 : Nat) ≤
      rationalRate * (input.length : ℝ) * (ell : ℝ) ^ (2 : Nat) := by
    calc
      (k : ℝ) ^ (3 : Nat) ≤
          ((a : ℝ) * (input.length : ℝ) * (ell : ℝ) ^ (2 : Nat)) / (b : ℝ) := by
        apply (le_div_iff₀ denominatorReal).mpr
        simpa only [mul_comm] using realCube
      _ = rationalRate * (input.length : ℝ) * (ell : ℝ) ^ (2 : Nat) := by
        dsimp [rationalRate]
        ring
  have enlarged : (k : ℝ) ^ (3 : Nat) ≤
      inner ^ (3 : Nat) * (input.length : ℝ) * (ell : ℝ) ^ (2 : Nat) :=
    normalized.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right rateInner (Nat.cast_nonneg _)) (sq_nonneg _))
  have cubeBound : ((k : ℝ) * Real.log 2) ^ (3 : Nat) ≤
      outer ^ (3 : Nat) * x * y ^ (2 : Nat) := by
    calc
      ((k : ℝ) * Real.log 2) ^ (3 : Nat) =
          (k : ℝ) ^ (3 : Nat) * (Real.log 2) ^ (3 : Nat) := mul_pow _ _ _
      _ ≤ (inner ^ (3 : Nat) * (input.length : ℝ) * (ell : ℝ) ^ (2 : Nat)) *
          (Real.log 2) ^ (3 : Nat) :=
        mul_le_mul_of_nonneg_right enlarged (pow_nonneg logTwo.le _)
      _ = inner ^ (3 : Nat) * ((input.length : ℝ) * Real.log 2) *
          ((ell : ℝ) * Real.log 2) ^ (2 : Nat) := by ring
      _ ≤ inner ^ (3 : Nat) * (scale * x) * (scale * y) ^ (2 : Nat) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left lengthBound (pow_nonneg innerPositive.le _))
          (pow_le_pow_left₀ (by positivity) digitBound 2)
          (sq_nonneg _) (by positivity)
      _ = (inner * scale) ^ (3 : Nat) * x * y ^ (2 : Nat) := by ring
      _ = outer ^ (3 : Nat) * x * y ^ (2 : Nat) := by rw [scaleProduct]
  have exponentNonnegative : 0 ≤ outer * x ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ) :=
    mul_nonneg (mul_nonneg outerPositive.le (Real.rpow_nonneg hx _)) (Real.rpow_nonneg hy _)
  have exponentBound : (k : ℝ) * Real.log 2 ≤
      outer * x ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (3 : Nat) ≠ 0) exponentNonnegative
    rw [L13_exponent_cube outer x y hx hy]
    exact cubeBound
  obtain ⟨steps, finish, trace, halt, factors, within⟩ :=
    executions input admitted.1 admitted.2
  have execution : FactorExecution M input steps := ⟨finish, trace, halt, factors⟩
  have positiveSteps : (0 : ℝ) < steps := by
    exact_mod_cast factor_execution_positive admitted.1 execution
  have stepsPower : (steps : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (within.trans (Nat.le_of_lt (bitLength_upper (T input.length))))
  have logSteps := Real.log_le_log positiveSteps stepsPower
  rw [Real.log_pow] at logSteps
  refine ⟨steps, execution, ?_⟩
  simp only [one_mul, L]
  change (steps : ℝ) ≤ Real.exp (outer * x ^ (1 / 3 : ℝ) * y ^ (1 - 1 / 3 : ℝ))
  rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num]
  calc
    (steps : ℝ) = Real.exp (Real.log (steps : ℝ)) := (Real.exp_log positiveSteps).symm
    _ ≤ Real.exp (outer * x ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ)) :=
      Real.exp_le_exp.mpr (logSteps.trans exponentBound)

/-- The general forward bridge is proved, preserving the original machine. -/
theorem discrete_to_real_bridge : DiscreteToRealBridge := by
  intro M T executions rate
  obtain ⟨_referencePositive, a, b, denominatorPositive, margin, threshold, discreteBound⟩ := rate
  have denominatorReal : (0 : ℝ) < b := by exact_mod_cast denominatorPositive
  let rationalRate : ℝ := (a : ℝ) / (b : ℝ)
  have rateNonnegative : 0 ≤ rationalRate := by dsimp [rationalRate]; positivity
  have rateBelow : rationalRate < (64 : ℝ) / 9 := by
    apply (div_lt_iff₀ denominatorReal).mpr
    have realMargin : (9 : ℝ) * (a : ℝ) < 64 * (b : ℝ) := by exact_mod_cast margin
    nlinarith
  obtain ⟨inner, outer, innerPositive, innerOuter, rateInner, outerMargin⟩ :=
    exists_cube_margin rationalRate rateNonnegative rateBelow
  have outerPositive : 0 < outer := innerPositive.trans innerOuter
  have rateOuter : rationalRate < outer ^ (3 : Nat) :=
    rateInner.trans_lt (pow_lt_pow_left₀ innerOuter innerPositive.le (by decide))
  exact ⟨outer, outerPositive, outerMargin,
    rational_cube_trace_bound_implies_realL13 executions a b denominatorPositive
      ⟨threshold, discreteBound⟩ outer outerPositive rateOuter⟩

/-- One zero-leading discrete envelope supplies every positive real constant;
the machine and the envelope are fixed before the constant is selected. -/
theorem zeroLeading_trace_bound_implies_everyPositiveReal {M : Machine} {T : Nat → Nat}
    (executions : FactorsWithin M T)
    (rate : RSAMap.StrongerTarget.ZeroLeadingL13Rate T)
    (c : ℝ) (positive : 0 < c) : FactorsWithinRealL M (1 / 3) c := by
  have cubePositive : 0 < c ^ (3 : Nat) := pow_pos positive _
  obtain ⟨denominator, large⟩ := exists_nat_gt (1 / c ^ (3 : Nat))
  have denominatorReal : (0 : ℝ) < denominator :=
    (div_pos (by norm_num : (0 : ℝ) < 1) cubePositive).trans large
  have denominatorPositive : 0 < denominator := by exact_mod_cast denominatorReal
  have referenceSmall : 1 / (denominator : ℝ) < c ^ (3 : Nat) := by
    apply (div_lt_iff₀ denominatorReal).mpr
    have scaled := (div_lt_iff₀ cubePositive).mp large
    nlinarith
  obtain ⟨_, a, b, bPositive, margin, threshold, bound⟩ :=
    rate 1 denominator (by decide) denominatorPositive
  have bReal : (0 : ℝ) < b := by exact_mod_cast bPositive
  have realMargin : (denominator : ℝ) * (a : ℝ) < (b : ℝ) := by
    exact_mod_cast (show denominator * a < b by simpa only [Nat.one_mul] using margin)
  have belowReference : (a : ℝ) / (b : ℝ) < 1 / (denominator : ℝ) := by
    apply (div_lt_div_iff₀ bReal denominatorReal).mpr
    nlinarith
  exact rational_cube_trace_bound_implies_realL13 executions a b bPositive
    ⟨threshold, bound⟩ c positive (belowReference.trans referenceSmall)

/-- The stronger discrete existence question implies its every-positive-real
counterpart with the exact same fixed witness machine. -/
theorem zeroLeading_implies_everyPositiveReal
    (h : RSAMap.StrongerTarget.StrongerConjecture) : EveryPositiveL13Constant := by
  obtain ⟨M, T, executions, rate⟩ := h
  exact ⟨M, fun c positive =>
    zeroLeading_trace_bound_implies_everyPositiveReal executions rate c positive⟩

end Research.DiscreteToReal

#print axioms Research.DiscreteToReal.bitLength_mul_log_two_le
#print axioms Research.DiscreteToReal.canonical_length_mul_log_two_le
#print axioms Research.DiscreteToReal.eventually_log_scale_bounds
#print axioms Research.DiscreteToReal.cube_root_cube
#print axioms Research.DiscreteToReal.exists_cube_margin
#print axioms Research.DiscreteToReal.exists_cube_inside
#print axioms Research.DiscreteToReal.L13_exponent_cube
#print axioms Research.DiscreteToReal.rational_cube_trace_bound_implies_realL13
#print axioms Research.DiscreteToReal.discrete_to_real_bridge
#print axioms Research.DiscreteToReal.zeroLeading_trace_bound_implies_everyPositiveReal
#print axioms Research.DiscreteToReal.zeroLeading_implies_everyPositiveReal

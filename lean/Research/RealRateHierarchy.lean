import Research.PolynomialLBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The literal real L-notation hierarchy

Author: Dom the Developer

The analytic comparisons in this module preserve one fixed machine and its
actual execution traces. They relate conditional runtime targets and do not
construct a factoring algorithm.
-/

open Filter
open RSAMap.MachineModel RSAMap.Rates RSAMap.ExecutionComparison RSAMap.Goals

namespace Better.RealTargets

/-- A smaller power of log N eventually beats every positive coefficient at a
larger power, including the log-log factors in literal L-notation. -/
theorem exponent_shape_eventually_le {alpha beta c d : ℝ}
    (exponentGap : alpha < beta) (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop,
      c * x ^ alpha * (Real.log x) ^ (1 - alpha) ≤
        d * x ^ beta * (Real.log x) ^ (1 - beta) := by
  have comparison :=
    (isLittleO_log_rpow_rpow_atTop (beta - alpha)
      (sub_pos.mpr exponentGap)).bound (div_pos hd hc)
  filter_upwards [comparison, eventually_gt_atTop (1 : ℝ)] with x bound hx
  have xPositive : 0 < x := lt_trans zero_lt_one hx
  have logPositive : 0 < Real.log x := Real.log_pos hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg logPositive.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg xPositive.le _)] at bound
  calc
    c * x ^ alpha * (Real.log x) ^ (1 - alpha) =
        (c * (x ^ alpha * (Real.log x) ^ (1 - beta))) *
          (Real.log x) ^ (beta - alpha) := by
      rw [show 1 - alpha = (1 - beta) + (beta - alpha) by ring,
        Real.rpow_add logPositive]
      ring
    _ ≤ (c * (x ^ alpha * (Real.log x) ^ (1 - beta))) *
        ((d / c) * x ^ (beta - alpha)) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = (c * (d / c)) * (x ^ alpha * x ^ (beta - alpha)) *
        (Real.log x) ^ (1 - beta) := by ring
    _ = d * x ^ beta * (Real.log x) ^ (1 - beta) := by
      rw [mul_comm c (d / c), div_mul_cancel₀ _ hc.ne',
        ← Real.rpow_add xPositive]
      congr 2
      congr 1
      ring

/-- The analytic comparison is an eventual pointwise inequality on literal
L-envelopes; its threshold depends on the two exponents and coefficients. -/
theorem L_eventually_le_of_exponent_lt {alpha beta c d : ℝ}
    (exponentGap : alpha < beta) (hc : 0 < c) (hd : 0 < d) :
    ∃ threshold : Nat, ∀ N : Nat, threshold ≤ N → L alpha c N ≤ L beta d N := by
  obtain ⟨x₀, after⟩ := Filter.eventually_atTop.mp
    (exponent_shape_eventually_le exponentGap hc hd)
  obtain ⟨threshold, thresholdLarge⟩ := exists_nat_ge (Real.exp x₀)
  refine ⟨threshold, ?_⟩
  intro N large
  have numericLarge : (threshold : ℝ) ≤ (N : ℝ) := by exact_mod_cast large
  have logLarge : x₀ ≤ Real.log (N : ℝ) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos x₀) (thresholdLarge.trans numericLarge)
  exact Real.exp_le_exp.mpr (after _ logLarge)

/-- Transport a literal L-bound to any larger exponent with any positive
coefficient, using the same machine, executions and external multiplicative constant. -/
theorem realL_bound_mono_exponent {M : Machine} {alpha beta c d : ℝ}
    (bound : FactorsWithinRealL M alpha c)
    (exponentGap : alpha < beta) (hc : 0 < c) (hd : 0 < d) :
    FactorsWithinRealL M beta d := by
  obtain ⟨correct, C, positiveC, oldThreshold, executions⟩ := bound
  obtain ⟨numericThreshold, comparison⟩ :=
    L_eventually_le_of_exponent_lt exponentGap hc hd
  refine ⟨correct, C, positiveC, max oldThreshold numericThreshold, ?_⟩
  intro input inputOK large
  have oldLarge : oldThreshold ≤ input.length := (Nat.le_max_left _ _).trans large
  have numericLarge : numericThreshold ≤ decode input := by
    have lengthLeValue : input.length ≤ decode input := by
      rw [canonical_length_eq_bitLength inputOK.1]
      exact bitLength_le_self _
    exact ((Nat.le_max_right _ _).trans large).trans lengthLeValue
  obtain ⟨steps, execution, timeBound⟩ := executions input inputOK oldLarge
  exact ⟨steps, execution, timeBound.trans
    (mul_le_mul_of_nonneg_left (comparison _ numericLarge) positiveC.le)⟩

/-- A single machine at an exponent below 1/3 satisfies every positive
L[1/3] coefficient. The machine is chosen before the requested coefficient. -/
theorem smallerExponent_implies_everyPositiveL13
    (h : SmallerLExponent) : EveryPositiveL13Constant := by
  obtain ⟨M, alpha, c, _, exponentGap, positiveC, bound⟩ := h
  exact ⟨M, fun d hd => realL_bound_mono_exponent bound exponentGap positiveC hd⟩

theorem smallerExponent_implies_conventional
    (h : SmallerLExponent) : BetterThanConventionalL13 :=
  everyPositive_implies_conventional (smallerExponent_implies_everyPositiveL13 h)

/-- At exponent zero, literal L-notation is exactly a power of log N. -/
theorem L_zero_nat (k N : Nat) (large : 1 < (N : ℝ)) :
    L 0 (k : ℝ) N = (Real.log (N : ℝ)) ^ k := by
  simp only [L, Real.rpow_zero, mul_one, sub_zero, Real.rpow_one,
    Real.exp_nat_mul, Real.exp_log (Real.log_pos large)]

/-- A polynomial bound on actual traces yields an exponent-zero L-bound,
with a strictly positive integral logarithmic exponent. -/
theorem polynomial_trace_bound_implies_realL_zero {M : Machine} {T : Nat → Nat}
    (executions : FactorsWithin M T) (rate : PolynomialTime T) :
    ∃ k : Nat, FactorsWithinRealL M 0 ((k + 1 : Nat) : ℝ) := by
  obtain ⟨C, k, positiveC, threshold, bound⟩ := rate
  have logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have positiveRealC : (0 : ℝ) < C := by exact_mod_cast positiveC
  refine ⟨k, factorsWithin_correct executions,
    (C : ℝ) * (3 / Real.log 2) ^ (k + 1), by positivity,
    max threshold 2, ?_⟩
  intro input inputOK large
  have oldLarge : threshold ≤ input.length := (Nat.le_max_left _ _).trans large
  have twoBits : 2 ≤ input.length := (Nat.le_max_right _ _).trans large
  have lengthLeValue : input.length ≤ decode input := by
    rw [canonical_length_eq_bitLength inputOK.1]
    exact bitLength_le_self _
  have valueLarge : 1 < (decode input : ℝ) := by
    have : 1 < decode input := by omega
    exact_mod_cast this
  obtain ⟨steps, finish, trace, halt, factors, stepBound⟩ :=
    executions input inputOK.1 inputOK.2
  have polynomialBound : steps ≤ C * (input.length + 1) ^ (k + 1) := by
    exact (stepBound.trans (bound _ oldLarge)).trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (by omega)))
  have realBound : (steps : ℝ) ≤ (C : ℝ) * ((input.length + 1 : Nat) : ℝ) ^ (k + 1) := by
    exact_mod_cast polynomialBound
  refine ⟨steps, ⟨finish, trace, halt, factors⟩, ?_⟩
  calc
    (steps : ℝ) ≤ (C : ℝ) * ((input.length + 1 : Nat) : ℝ) ^ (k + 1) := realBound
    _ ≤ (C : ℝ) * ((3 / Real.log 2) * Real.log (decode input : ℝ)) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (canonical_length_add_one_le_log inputOK.1 twoBits) (k + 1)) positiveRealC.le
    _ = ((C : ℝ) * (3 / Real.log 2) ^ (k + 1)) *
        L 0 ((k + 1 : Nat) : ℝ) (decode input) := by
      rw [L_zero_nat _ _ valueLarge, mul_pow]
      ring

/-- Polynomial-time factoring, if it exists, already supplies the smaller
exponent target with alpha = 0, on the same machine. -/
theorem polynomial_implies_smallerExponent
    (h : RSAMap.Goals.PolynomialConjecture) : SmallerLExponent := by
  obtain ⟨M, T, executions, rate⟩ := h
  obtain ⟨k, bound⟩ := polynomial_trace_bound_implies_realL_zero executions rate
  exact ⟨M, 0, ((k + 1 : Nat) : ℝ), by norm_num, by norm_num, by positivity, bound⟩

end Better.RealTargets

#print axioms Better.RealTargets.exponent_shape_eventually_le
#print axioms Better.RealTargets.L_eventually_le_of_exponent_lt
#print axioms Better.RealTargets.realL_bound_mono_exponent
#print axioms Better.RealTargets.smallerExponent_implies_everyPositiveL13
#print axioms Better.RealTargets.smallerExponent_implies_conventional
#print axioms Better.RealTargets.L_zero_nat
#print axioms Better.RealTargets.polynomial_trace_bound_implies_realL_zero
#print axioms Better.RealTargets.polynomial_implies_smallerExponent

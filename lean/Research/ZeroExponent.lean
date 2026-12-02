import Research.ExactWorstCase
import Research.RealRateHierarchy

/-!
# Exponent-zero L bounds are exactly polynomial trace bounds

Author: Dom the Developer

The reverse implication uses the semantic exact worst-time envelope. Classical
choice names already-existing finite maxima; it does not supply an algorithm
for factoring or for efficiently evaluating the runtime envelope. The same
machine and its actual executions are preserved in both directions.
-/

namespace Better.RealTargets

open RSAMap.MachineModel RSAMap.Rates RSAMap.ExecutionComparison RSAMap.Goals
open Research.ExactWorstCase

/-- Natural logarithm of a canonically encoded positive integer is at most
its binary input length. The nonsharp constant keeps the estimate elementary. -/
theorem log_decode_le_length {input : List Bool} (canonical : Canonical input) :
    Real.log (decode input : ℝ) ≤ (input.length : ℝ) := by
  have positiveValue : 0 < decode input := by
    have lower := canonical_lower_bound canonical
    have positive := Nat.two_pow_pos (input.length - 1)
    omega
  have realPositive : (0 : ℝ) < decode input := by exact_mod_cast positiveValue
  have upper : (decode input : ℝ) ≤ (2 : ℝ) ^ input.length := by
    exact_mod_cast (Nat.le_of_lt (decode_lt_pow_length input))
  have logUpper := Real.log_le_log realPositive upper
  rw [Real.log_pow] at logUpper
  have logTwo : Real.log (2 : ℝ) ≤ 1 := by
    have estimate := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  calc
    Real.log (decode input : ℝ) ≤ (input.length : ℝ) * Real.log 2 := logUpper
    _ ≤ (input.length : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left logTwo (by positivity)
    _ = (input.length : ℝ) := mul_one _

/-- A real exponent-zero L envelope is bounded by an integral power of length. -/
theorem L_zero_le_length_pow {input : List Bool} (canonical : Canonical input)
    (large : 2 ≤ input.length) {c : ℝ} (hc : 0 ≤ c) (k : Nat) (hk : c ≤ (k : ℝ)) :
    L 0 c (decode input) ≤ ((input.length + 1 : Nat) : ℝ) ^ k := by
  have lengthLeValue : input.length ≤ decode input := by
    rw [canonical_length_eq_bitLength canonical]
    exact bitLength_le_self _
  have valueLarge : 1 < (decode input : ℝ) := by
    exact_mod_cast (show 1 < decode input by omega)
  have logPositive : 0 < Real.log (decode input : ℝ) := Real.log_pos valueLarge
  have baseUpper : Real.log (decode input : ℝ) ≤ ((input.length + 1 : Nat) : ℝ) := by
    have h := log_decode_le_length canonical
    push_cast
    linarith
  have baseOne : (1 : ℝ) ≤ ((input.length + 1 : Nat) : ℝ) := by
    exact_mod_cast (show 1 ≤ input.length + 1 by omega)
  calc
    L 0 c (decode input) = (Real.log (decode input : ℝ)) ^ c := by
      simp only [L, Real.rpow_zero, mul_one, sub_zero, Real.rpow_one]
      rw [Real.rpow_def_of_pos logPositive]
      congr 1
      exact mul_comm _ _
    _ ≤ (((input.length + 1 : Nat) : ℝ)) ^ c :=
      Real.rpow_le_rpow logPositive.le baseUpper hc
    _ ≤ (((input.length + 1 : Nat) : ℝ)) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le baseOne hk
    _ = ((input.length + 1 : Nat) : ℝ) ^ k := Real.rpow_natCast _ _

/-- Every exponent-zero real L bound has a polynomial envelope for the same
fixed machine. Small sizes use its exact finite maximum, without a free oracle. -/
theorem realL_zero_implies_polynomial_bound {M : Machine} {c : ℝ}
    (positiveC : 0 < c) (realBound : FactorsWithinRealL M 0 c) :
    ∃ T : Nat → Nat, FactorsWithin M T ∧ PolynomialTime T := by
  obtain ⟨correct, C, scalePositive, threshold, executions⟩ := realBound
  obtain ⟨k, integralExponent⟩ := exists_nat_ge c
  obtain ⟨K, integralScale⟩ := exists_nat_ge C
  have positiveK : 0 < K := by exact_mod_cast scalePositive.trans_le integralScale
  refine ⟨exactWorstTime M correct, factorsWithin_exactWorstTime correct,
    K, k, positiveK, max threshold 2, ?_⟩
  intro bits large
  have worst := exactWorstTime_spec correct bits
  rcases worst.2 with zero | ⟨input, admitted, length, attained⟩
  · rw [zero]
    exact Nat.zero_le _
  · have atThreshold : threshold ≤ input.length := by
      have : threshold ≤ bits := (Nat.le_max_left _ _).trans large
      omega
    have twoBits : 2 ≤ input.length := by
      have : 2 ≤ bits := (Nat.le_max_right _ _).trans large
      omega
    obtain ⟨steps, execution, upper⟩ := executions input admitted atThreshold
    have same := factor_execution_time_unique attained execution
    have envelope := L_zero_le_length_pow admitted.1 twoBits positiveC.le k integralExponent
    have realUpper : (exactWorstTime M correct bits : ℝ) ≤
        (K : ℝ) * ((bits + 1 : Nat) : ℝ) ^ k := by
      calc
        (exactWorstTime M correct bits : ℝ) = (steps : ℝ) := by rw [same]
        _ ≤ C * L 0 c (decode input) := upper
        _ ≤ C * ((input.length + 1 : Nat) : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left envelope scalePositive.le
        _ ≤ (K : ℝ) * ((input.length + 1 : Nat) : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right integralScale (by positivity)
        _ = (K : ℝ) * ((bits + 1 : Nat) : ℝ) ^ k := by rw [length]
    exact_mod_cast realUpper

/-- On one fixed machine, polynomial traces and a positive exponent-zero
literal L envelope are equivalent. Neither side exhibits a machine by itself. -/
theorem polynomial_bound_iff_realL_zero (M : Machine) :
    (∃ T : Nat → Nat, FactorsWithin M T ∧ PolynomialTime T) ↔
      ∃ c : ℝ, 0 < c ∧ FactorsWithinRealL M 0 c := by
  constructor
  · rintro ⟨T, executions, rate⟩
    obtain ⟨k, bound⟩ := polynomial_trace_bound_implies_realL_zero executions rate
    exact ⟨((k + 1 : Nat) : ℝ), by positivity, bound⟩
  · rintro ⟨c, positive, bound⟩
    exact realL_zero_implies_polynomial_bound positive bound

/-- An exact reformulation of the polynomial factoring existence question. -/
theorem polynomial_iff_exists_realL_zero :
    PolynomialConjecture ↔
      ∃ (M : Machine) (c : ℝ), 0 < c ∧ FactorsWithinRealL M 0 c := by
  constructor
  · rintro ⟨M, T, executions, rate⟩
    obtain ⟨c, positive, bound⟩ :=
      (polynomial_bound_iff_realL_zero M).mp ⟨T, executions, rate⟩
    exact ⟨M, c, positive, bound⟩
  · rintro ⟨M, c, positive, bound⟩
    obtain ⟨T, executions, rate⟩ :=
      (polynomial_bound_iff_realL_zero M).mpr ⟨c, positive, bound⟩
    exact ⟨M, T, executions, rate⟩

end Better.RealTargets

#print axioms Better.RealTargets.log_decode_le_length
#print axioms Better.RealTargets.L_zero_le_length_pow
#print axioms Better.RealTargets.realL_zero_implies_polynomial_bound
#print axioms Better.RealTargets.polynomial_bound_iff_realL_zero
#print axioms Better.RealTargets.polynomial_iff_exists_realL_zero

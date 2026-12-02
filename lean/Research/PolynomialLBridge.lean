import RSAMap.RealLTargets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial trace bounds imply every positive literal L[1/3] bound

Author: Dom the Developer

This module closes the polynomial special case of the real-rate bridge. It
preserves the same fixed machine and its actual execution traces. All factoring
existence conclusions remain conditional on polynomial-time factoring; no
factoring machine or unconditional speedup is asserted here.
-/

open RSAMap.MachineModel RSAMap.Rates RSAMap.ExecutionComparison RSAMap.Goals

namespace Better.RealTargets

/-- An explicit Taylor-term estimate bounds every polynomial by a scaled
exponential of a cube root, for every nonnegative argument. -/
theorem polynomial_le_scaled_exp_cubeRoot (k : Nat) (c : ℝ) (hc : 0 < c)
    (x : ℝ) (hx : 0 ≤ x) :
    x ^ k ≤ ((Nat.factorial (3 * k) : ℝ) / c ^ (3 * k)) *
      Real.exp (c * x ^ (1 / 3 : ℝ)) := by
  have powers : (x ^ (1 / 3 : ℝ)) ^ (3 * k : Nat) = x ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    have exponent : (1 / 3 : ℝ) * ((3 * k : Nat) : ℝ) = (k : ℝ) := by
      push_cast
      ring
    rw [exponent, Real.rpow_natCast]
  have factorialPositive : (0 : ℝ) < Nat.factorial (3 * k) := by positivity
  have taylor := Real.pow_div_factorial_le_exp (c * x ^ (1 / 3 : ℝ))
    (mul_nonneg hc.le (Real.rpow_nonneg hx _)) (3 * k)
  rw [mul_pow, powers] at taylor
  calc
    x ^ k ≤ (Real.exp (c * x ^ (1 / 3 : ℝ)) *
        (Nat.factorial (3 * k) : ℝ)) / c ^ (3 * k) := by
      apply (le_div_iff₀ (pow_pos hc _)).mpr
      simpa only [mul_comm] using (div_le_iff₀ factorialPositive).mp taylor
    _ = ((Nat.factorial (3 * k) : ℝ) / c ^ (3 * k)) *
        Real.exp (c * x ^ (1 / 3 : ℝ)) := by ring

/-- The literal real L[1/3,c] envelope dominates every power of log N, with
an explicit multiplier and a universal numerical threshold exp(exp 1). -/
theorem log_pow_le_scaled_L13 (k : Nat) (c : ℝ) (hc : 0 < c) (N : Nat)
    (large : Real.exp (Real.exp 1) ≤ (N : ℝ)) :
    (Real.log (N : ℝ)) ^ k ≤
      ((Nat.factorial (3 * k) : ℝ) / c ^ (3 * k)) * L (1 / 3) c N := by
  have logLarge : Real.exp 1 ≤ Real.log (N : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) large
  have logNonneg : 0 ≤ Real.log (N : ℝ) := (Real.exp_pos 1).le.trans logLarge
  have loglogLarge : 1 ≤ Real.log (Real.log (N : ℝ)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) logLarge
  have expBound : Real.exp (c * (Real.log (N : ℝ)) ^ (1 / 3 : ℝ)) ≤
      L (1 / 3) c N := by
    apply Real.exp_le_exp.mpr
    exact le_mul_of_one_le_right
      (mul_nonneg hc.le (Real.rpow_nonneg logNonneg _))
      (Real.one_le_rpow loglogLarge (by norm_num))
  exact (polynomial_le_scaled_exp_cubeRoot k c hc _ logNonneg).trans
    (mul_le_mul_of_nonneg_left expBound (by positivity))

/-- For canonical binary inputs of at least two bits, length is logarithmic
in the decoded integer. The harmless factor three also absorbs `length + 1`. -/
theorem canonical_length_add_one_le_log {input : List Bool}
    (canonical : Canonical input) (large : 2 ≤ input.length) :
    ((input.length + 1 : Nat) : ℝ) ≤
      (3 / Real.log 2) * Real.log (decode input : ℝ) := by
  have logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lower : (2 : ℝ) ^ (input.length - 1) ≤ (decode input : ℝ) := by
    exact_mod_cast canonical_lower_bound canonical
  have logLower := Real.log_le_log (by positivity :
    (0 : ℝ) < 2 ^ (input.length - 1)) lower
  rw [Real.log_pow] at logLower
  have lengthBound : input.length + 1 ≤ 3 * (input.length - 1) := by omega
  calc
    ((input.length + 1 : Nat) : ℝ) ≤ 3 * ((input.length - 1 : Nat) : ℝ) := by
      exact_mod_cast lengthBound
    _ = (3 / Real.log 2) * (((input.length - 1 : Nat) : ℝ) * Real.log 2) := by
      field_simp [logTwo.ne']
    _ ≤ (3 / Real.log 2) * Real.log (decode input : ℝ) :=
      mul_le_mul_of_nonneg_left logLower (by positivity)

/-- A polynomial bound on actual executions implies a literal real L[1/3,c]
bound for every c > 0, preserving the exact same machine and executions. -/
theorem polynomial_trace_bound_implies_realL13 {M : Machine} {T : Nat → Nat}
    (executions : FactorsWithin M T) (rate : PolynomialTime T)
    (c : ℝ) (hc : 0 < c) : FactorsWithinRealL M (1 / 3) c := by
  obtain ⟨C, k, positiveC, threshold, bound⟩ := rate
  obtain ⟨numericThreshold, numericLarge⟩ := exists_nat_ge (Real.exp (Real.exp 1))
  have logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have positiveRealC : (0 : ℝ) < C := by exact_mod_cast positiveC
  have positiveScale : 0 < (3 : ℝ) / Real.log 2 := by positivity
  have positiveTaylorScale : 0 < (Nat.factorial (3 * k) : ℝ) / c ^ (3 * k) := by
    positivity
  refine ⟨factorsWithin_correct executions,
    ((C : ℝ) * (3 / Real.log 2) ^ k) *
      ((Nat.factorial (3 * k) : ℝ) / c ^ (3 * k)), by positivity,
    max threshold (max 2 numericThreshold), ?_⟩
  intro input inputOK large
  have oldThreshold : threshold ≤ input.length :=
    (Nat.le_max_left _ _).trans large
  have twoBits : 2 ≤ input.length :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans large)
  have numericLength : numericThreshold ≤ input.length :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans large)
  have lengthLeValue : input.length ≤ decode input := by
    rw [canonical_length_eq_bitLength inputOK.1]
    exact bitLength_le_self _
  have numericValue : (numericThreshold : ℝ) ≤ (decode input : ℝ) := by
    exact_mod_cast numericLength.trans lengthLeValue
  have envelope := log_pow_le_scaled_L13 k c hc (decode input)
    (numericLarge.trans numericValue)
  have logarithmicLength := canonical_length_add_one_le_log inputOK.1 twoBits
  obtain ⟨steps, finish, trace, halt, factors, stepBound⟩ :=
    executions input inputOK.1 inputOK.2
  have polynomialBound : steps ≤ C * (input.length + 1) ^ k :=
    stepBound.trans (bound input.length oldThreshold)
  have realBound : (steps : ℝ) ≤ (C : ℝ) * ((input.length + 1 : Nat) : ℝ) ^ k := by
    exact_mod_cast polynomialBound
  refine ⟨steps, ⟨finish, trace, halt, factors⟩, ?_⟩
  calc
    (steps : ℝ) ≤ (C : ℝ) * ((input.length + 1 : Nat) : ℝ) ^ k := realBound
    _ ≤ (C : ℝ) * ((3 / Real.log 2) * Real.log (decode input : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) logarithmicLength k) positiveRealC.le
    _ = ((C : ℝ) * (3 / Real.log 2) ^ k) * (Real.log (decode input : ℝ)) ^ k := by
      rw [mul_pow]
      ring
    _ ≤ ((C : ℝ) * (3 / Real.log 2) ^ k) *
        (((Nat.factorial (3 * k) : ℝ) / c ^ (3 * k)) * L (1 / 3) c (decode input)) :=
      mul_le_mul_of_nonneg_left envelope (by positivity)
    _ = (((C : ℝ) * (3 / Real.log 2) ^ k) *
        ((Nat.factorial (3 * k) : ℝ) / c ^ (3 * k))) *
          L (1 / 3) c (decode input) := by ring

/-- Conditional implication only: a polynomial factoring machine, if it exists,
is one fixed witness for every positive literal L[1/3] constant. -/
theorem polynomial_implies_everyPositiveL13
    (h : RSAMap.Goals.PolynomialConjecture) : EveryPositiveL13Constant := by
  obtain ⟨M, T, executions, rate⟩ := h
  exact ⟨M, fun c hc => polynomial_trace_bound_implies_realL13 executions rate c hc⟩

/-- The polynomial special case does not require the general open discrete-to-real bridge. -/
theorem polynomial_implies_conventional_realL13
    (h : RSAMap.Goals.PolynomialConjecture) : BetterThanConventionalL13 :=
  everyPositive_implies_conventional (polynomial_implies_everyPositiveL13 h)

end Better.RealTargets

#print axioms Better.RealTargets.polynomial_le_scaled_exp_cubeRoot
#print axioms Better.RealTargets.log_pow_le_scaled_L13
#print axioms Better.RealTargets.canonical_length_add_one_le_log
#print axioms Better.RealTargets.polynomial_trace_bound_implies_realL13
#print axioms Better.RealTargets.polynomial_implies_everyPositiveL13
#print axioms Better.RealTargets.polynomial_implies_conventional_realL13

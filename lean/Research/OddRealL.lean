import Research.OddReduction
import Research.PolynomialLBridge

/-!
# Extending an odd-semiprime bound at a fixed real L coefficient

Author: Dom the Developer

The parity completion preserves every odd execution exactly. Its even branch
takes twice the input length. For each positive coefficient at exponent 1/3,
one multiplicative constant absorbs this even branch while keeping the same
coefficient. The completed machine is independent of the coefficient.
-/

namespace Research.OddRealL

open RSAMap.MachineModel RSAMap.ExecutionComparison RSAMap.Goals RSAMap.Rates
open Better.RealTargets Research.OddReduction

/-- Correctness on all odd admitted inputs, with an eventual literal real bound. -/
def OddFactorsWithinRealL13 (M : Machine) (c : ℝ) : Prop :=
  (∀ input, Admissible input → decode input % 2 = 1 →
    ∃ steps, FactorExecution M input steps) ∧
  ∃ C : ℝ, 0 < C ∧ ∃ threshold : Nat, ∀ input, Admissible input →
    decode input % 2 = 1 → threshold ≤ input.length →
      ∃ steps, FactorExecution M input steps ∧
        (steps : ℝ) ≤ C * L (1 / 3) c (decode input)

private theorem even_time_envelope (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ threshold : Nat, ∀ input : List Bool,
      Canonical input → threshold ≤ input.length →
      ((2 * input.length : Nat) : ℝ) ≤ K * L (1 / 3) c (decode input) := by
  obtain ⟨cutoff, numeric⟩ := exists_nat_ge (Real.exp (Real.exp 1))
  have logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let scale : ℝ := 2 * (3 / Real.log 2)
  have hscale : 0 < scale := by dsimp [scale]; positivity
  let taylor : ℝ := (Nat.factorial (3 * 1) : ℝ) / c ^ (3 * 1 : Nat)
  have htaylor : 0 < taylor := by dsimp [taylor]; positivity
  refine ⟨scale * taylor, mul_pos hscale htaylor, max cutoff 2, ?_⟩
  intro input canonical size
  have threshold := (Nat.le_max_left cutoff 2).trans size
  have twoBits := (Nat.le_max_right cutoff 2).trans size
  have bitsLeValue : input.length ≤ decode input := by
    rw [canonical_length_eq_bitLength canonical]
    exact bitLength_le_self _
  have largeValue : (cutoff : ℝ) ≤ (decode input : ℝ) := by
    exact_mod_cast threshold.trans bitsLeValue
  have logBound : Real.log (decode input : ℝ) ≤ taylor * L (1 / 3) c (decode input) := by
    simpa only [pow_one, taylor] using
      log_pow_le_scaled_L13 1 c hc (decode input) (numeric.trans largeValue)
  have lengthBound := canonical_length_add_one_le_log canonical twoBits
  have lengthLe : (input.length : ℝ) ≤ ((input.length + 1 : Nat) : ℝ) := by
    exact_mod_cast Nat.le_succ input.length
  calc
    ((2 * input.length : Nat) : ℝ) ≤ scale * Real.log (decode input : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, scale, mul_assoc] using
        mul_le_mul_of_nonneg_left (lengthLe.trans lengthBound) (by norm_num : 0 ≤ (2 : ℝ))
    _ ≤ scale * (taylor * L (1 / 3) c (decode input)) :=
      mul_le_mul_of_nonneg_left logBound hscale.le
    _ = _ := (mul_assoc _ _ _).symm

/-- Restricting a full-domain execution bound to the odd promise. -/
theorem restrict_to_odd {M : Machine} {c : ℝ} (h : FactorsWithinRealL M (1 / 3) c) :
    OddFactorsWithinRealL13 M c := by
  obtain ⟨correct, C, hC, threshold, bound⟩ := h
  exact ⟨fun input admitted _ => correct input admitted,
    C, hC, threshold, fun input admitted _ large => bound input admitted large⟩

/-- Apply a fixed parity completion while keeping the same positive coefficient. -/
theorem complete_within {M : Machine} {c : ℝ} (hc : 0 < c)
    (h : OddFactorsWithinRealL13 M c) : FactorsWithinRealL (complete M) (1 / 3) c := by
  obtain ⟨correct, C, hC, threshold, bound⟩ := h
  obtain ⟨K, hK, cutoff, evenBound⟩ := even_time_envelope c hc
  refine ⟨?_, max K C, hK.trans_le (le_max_left _ _), max cutoff threshold, ?_⟩
  · intro input admitted
    by_cases odd : decode input % 2 = 1
    · obtain ⟨steps, run⟩ := correct input admitted odd
      exact ⟨steps, lift_odd odd run⟩
    · exact ⟨_, run_even M admitted (by omega)⟩
  · intro input admitted large
    have pos := (L_positive (1 / 3) c (decode input)).le
    by_cases odd : decode input % 2 = 1
    · obtain ⟨steps, run, time⟩ :=
        bound input admitted odd ((Nat.le_max_right _ _).trans large)
      exact ⟨steps, lift_odd odd run,
        time.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) pos)⟩
    · exact ⟨_, run_even M admitted (by omega),
        (evenBound input admitted.1 ((Nat.le_max_left _ _).trans large)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) pos)⟩

/-- At each positive coefficient, the odd-only and full-domain existence goals agree. -/
theorem all_iff_odd (c : ℝ) (hc : 0 < c) :
    (∃ M, FactorsWithinRealL M (1 / 3) c) ↔ ∃ M, OddFactorsWithinRealL13 M c := by
  exact ⟨fun ⟨M, h⟩ => ⟨M, restrict_to_odd h⟩,
    fun ⟨M, h⟩ => ⟨complete M, complete_within hc h⟩⟩

#print axioms restrict_to_odd
#print axioms complete_within
#print axioms all_iff_odd

end Research.OddRealL

import Research.PrimeBridge
import RSAMap.RateGoals
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Unbounded inputs and the unconditional output-size barrier

Author: Dom the Developer

The machine promise has arbitrarily long canonical inputs: encode `2 * p`
for sufficiently large primes `p > 2`. Consequently the existing output-size
floor excludes every sublinear trace envelope, not just logarithmic ones.
These results concern the declared finite-bandwidth machine and explicit factor
outputs. They do not rule out linear-time factoring or prove a superlinear
factoring lower bound.
-/

namespace Research.UnboundedInputs

open RSAMap.MachineModel RSAMap.ExecutionComparison RSAMap.Rates RSAMap.Goals

/-- Every positive natural has a canonical little-endian binary representation. -/
theorem exists_canonical_encoding (n : Nat) (positive : 0 < n) :
    ∃ bits : List Bool, Canonical bits ∧ decode bits = n := by
  revert positive
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro positive
      by_cases one : n = 1
      · subst n
        exact ⟨[true], Canonical.one, rfl⟩
      have halfPositive : 0 < n / 2 := by omega
      have halfSmaller : n / 2 < n := Nat.div_lt_self positive (by decide)
      obtain ⟨bits, canonical, decoded⟩ := ih (n / 2) halfSmaller halfPositive
      have remainder : n % 2 < 2 := Nat.mod_lt n (by decide)
      have division := Nat.mod_add_div n 2
      by_cases even : n % 2 = 0
      · refine ⟨false :: bits, Canonical.cons false canonical, ?_⟩
        simp only [decode, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, decoded]
        omega
      · refine ⟨true :: bits, Canonical.cons true canonical, ?_⟩
        simp only [decode, ↓reduceIte, decoded]
        omega

/-- The promise used by the complexity questions has arbitrarily long inputs. -/
theorem unbounded_semiprime_input_lengths : UnboundedSemiprimeInputLengths := by
  intro bound
  obtain ⟨p, large, prime⟩ := Nat.exists_infinite_primes (max 3 (2 ^ bound))
  have aboveTwo : 2 < p := by have := Nat.le_max_left 3 (2 ^ bound); omega
  have abovePower : 2 ^ bound ≤ p := (Nat.le_max_right _ _).trans large
  obtain ⟨bits, canonical, decoded⟩ := exists_canonical_encoding (p * 2) (by omega)
  refine ⟨bits, canonical, ?_, ?_⟩
  · rw [decoded]
    apply (Research.PrimeBridge.semiprime_iff (p * 2)).mpr
    exact ⟨p, 2, prime, Nat.prime_two, aboveTwo, rfl⟩
  · have upper := decode_lt_pow_length bits
    rw [decoded] at upper
    by_contra tooShort
    have lengthBound : bits.length ≤ bound := by omega
    have powerBound : 2 ^ bits.length ≤ 2 ^ bound :=
      Nat.pow_le_pow_right (by decide) lengthBound
    omega

/-- A useful nonvacuity form for execution comparisons. -/
theorem exists_large_admissible (bound : Nat) :
    ∃ input : List Bool, Admissible input ∧ bound ≤ input.length := by
  obtain ⟨input, canonical, semiprime, large⟩ := unbounded_semiprime_input_lengths bound
  exact ⟨input, ⟨canonical, semiprime⟩, large⟩

/-- No infinitude hypothesis remains in the logarithmic-in-bit-length exclusion. -/
theorem no_log_digits_factoring : ¬ LogDigitsConjecture :=
  unbounded_inputs_exclude_logDigits unbounded_semiprime_input_lengths

/-- Discrete `o(b)`: every fixed positive multiple is eventually at most `b`.
The threshold may depend on the multiple, but never on the later input. -/
def SublinearTime (T : Nat → Nat) : Prop :=
  ∀ scale : Nat, 0 < scale → ∃ threshold : Nat,
    ∀ bits : Nat, threshold ≤ bits → scale * T bits ≤ bits

/-- Every correct explicit-output runtime envelope fails the sublinear test. -/
theorem no_sublinear_bound {M : Machine} {T : Nat → Nat}
    (correct : FactorsWithin M T) : ¬ SublinearTime T := by
  intro sublinear
  obtain ⟨threshold, small⟩ := sublinear 3 (by decide)
  obtain ⟨input, canonical, semiprime, large⟩ :=
    unbounded_semiprime_input_lengths threshold
  have floor := bound_has_linear_floor correct canonical semiprime
  have upper := small input.length large
  have positive := canonical_length_pos canonical
  omega

/-- The global sublinear existence question has a negative answer in this model. -/
theorem no_sublinear_factoring :
    ¬ ∃ (M : Machine) (T : Nat → Nat), FactorsWithin M T ∧ SublinearTime T := by
  rintro ⟨M, T, correct, rate⟩
  exact no_sublinear_bound correct rate

/-- Exact deterministic comparisons cannot declare a machine faster than itself. -/
theorem no_eventual_self_speedup (M : Machine) :
    ¬ EventuallyStrictlyFaster M M := by
  rintro ⟨threshold, faster⟩
  obtain ⟨input, admitted, large⟩ := exists_large_admissible threshold
  obtain ⟨a, b, first, second, smaller⟩ := faster input admitted large
  have same := factor_execution_time_unique first second
  omega

/-- Therefore an exact eventual speed comparison is asymmetric. -/
theorem eventual_speedup_asymmetric {first second : Machine}
    (faster : EventuallyStrictlyFaster first second) :
    ¬ EventuallyStrictlyFaster second first := by
  intro reverse
  exact no_eventual_self_speedup first (strictlyFaster_trans faster reverse)

/-- If a linear-time reference exists, the output-size floor forbids a little-o
improvement over it. This is conditional optimality, not a linear-time algorithm. -/
theorem linear_reference_has_no_littleO_speedup {reference candidate : Machine}
    {T : Nat → Nat} (correct : FactorsWithin reference T) (linear : LinearTime T) :
    ¬ LittleOSpeedup candidate reference := by
  intro speedup
  obtain ⟨C, _positiveC, linearThreshold, linearBound⟩ := linear
  obtain ⟨speedThreshold, speedBound⟩ := speedup (4 * C + 1) (by omega)
  obtain ⟨input, admitted, large⟩ :=
    exists_large_admissible (max linearThreshold speedThreshold)
  have largeLinear : linearThreshold ≤ input.length :=
    (Nat.le_max_left _ _).trans large
  have largeSpeed : speedThreshold ≤ input.length :=
    (Nat.le_max_right _ _).trans large
  obtain ⟨candidateSteps, referenceSteps, candidateRun, referenceRun, speed⟩ :=
    speedBound input admitted largeSpeed
  obtain ⟨boundedSteps, finish, trace, halt, factors, within⟩ :=
    correct input admitted.1 admitted.2
  have same := factor_execution_time_unique referenceRun
    ⟨finish, trace, halt, factors⟩
  have referenceUpper : referenceSteps ≤ C * (input.length + 1) := by
    rw [same]
    exact within.trans (linearBound input.length largeLinear)
  have lengthPositive := canonical_length_pos admitted.1
  have stepsPositive := factor_execution_positive admitted.1 candidateRun
  obtain ⟨candidateFinish, candidateTrace, _candidateHalt, candidateFactors⟩ := candidateRun
  have floor := bit_length_le_twice_steps admitted.1 candidateTrace candidateFactors.2.2.2
  have upper : (4 * C + 1) * candidateSteps ≤ C * (2 * input.length) :=
    (speed.trans referenceUpper).trans (Nat.mul_le_mul_left C (by omega))
  have lower : C * (2 * input.length) ≤ (4 * C) * candidateSteps := by
    calc
      C * (2 * input.length) = (2 * C) * input.length := by ac_rfl
      _ ≤ (2 * C) * (2 * candidateSteps) := Nat.mul_le_mul_left (2 * C) floor
      _ = (4 * C) * candidateSteps := by simp [Nat.mul_comm, Nat.mul_left_comm]
  have impossible := upper.trans lower
  simp only [Nat.add_mul, Nat.one_mul] at impossible
  omega

end Research.UnboundedInputs

#print axioms Research.UnboundedInputs.exists_canonical_encoding
#print axioms Research.UnboundedInputs.unbounded_semiprime_input_lengths
#print axioms Research.UnboundedInputs.exists_large_admissible
#print axioms Research.UnboundedInputs.no_log_digits_factoring
#print axioms Research.UnboundedInputs.no_sublinear_bound
#print axioms Research.UnboundedInputs.no_sublinear_factoring
#print axioms Research.UnboundedInputs.no_eventual_self_speedup
#print axioms Research.UnboundedInputs.eventual_speedup_asymmetric
#print axioms Research.UnboundedInputs.linear_reference_has_no_littleO_speedup

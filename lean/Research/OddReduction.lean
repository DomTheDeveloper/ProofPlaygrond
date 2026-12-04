import Research.EvenFactorMachine
import Research.ParityDispatch
import RSAMap.ExecutionComparison
import RSAMap.StrongerTarget

/-!
# Completing an odd-semiprime factor machine

Author: Dom the Developer

The input carries its parity in the first stack symbol. The transition table
can select a branch and execute its first instruction in the same transition.
The odd branch keeps its exact halting time. The even branch takes twice the
input length and writes both ordered factors.
-/

namespace Research.OddReduction

open RSAMap.MachineModel RSAMap.ExecutionComparison RSAMap.Rates RSAMap.Goals

/-- A trace bound on every canonical odd distinct-semiprime input. -/
def OddFactorsWithin (M : Machine) (T : Nat → Nat) : Prop :=
  ∀ input, Admissible input → decode input % 2 = 1 →
    ∃ steps, FactorExecution M input steps ∧ steps ≤ T input.length

/-- A fixed odd-input machine with the requested rate. -/
def OddFactorsWithRate (rate : (Nat → Nat) → Prop) : Prop :=
  ∃ M T, OddFactorsWithin M T ∧ rate T

def complete (M : Machine) : Machine :=
  ParityDispatch.machine EvenFactorMachine.machine M

theorem lift_odd {M : Machine} {input : List Bool} {steps : Nat}
    (odd : decode input % 2 = 1) (run : FactorExecution M input steps) :
    FactorExecution (complete M) input steps := by
  have head : input.head? = some true := by
    cases input with
    | nil => simp [decode] at odd
    | cons bit tail => cases bit <;> simp_all [decode]
  obtain ⟨finish, trace, halt, factors⟩ := run
  obtain ⟨out, trace', halt', left, right⟩ :=
    ParityDispatch.run_odd EvenFactorMachine.machine M head trace halt
  exact ⟨out, trace', halt', by simpa only [left, right] using factors⟩

theorem run_even (M : Machine) {input : List Bool} (admitted : Admissible input)
    (even : 2 ∣ decode input) : FactorExecution (complete M) input (2 * input.length) := by
  have head : input.head? = some false := by
    cases input with
    | nil => have h := canonical_length_pos admitted.1; simp at h
    | cons bit tail =>
      cases bit with
      | false => rfl
      | true => simp [decode] at even; omega
  obtain ⟨finish, trace, halt, factors⟩ := EvenFactorMachine.even_factors admitted.1 admitted.2 even
  obtain ⟨out, trace', halt', left, right⟩ :=
    ParityDispatch.run_even EvenFactorMachine.machine M head trace halt
  exact ⟨out, trace', halt', by simpa only [left, right] using factors⟩

theorem restrict_to_odd {M : Machine} {T : Nat → Nat} (h : FactorsWithin M T) :
    OddFactorsWithin M T := by
  intro input admitted _
  obtain ⟨s, f, run, halt, factors, bound⟩ := h input admitted.1 admitted.2
  exact ⟨s, ⟨f, run, halt, factors⟩, bound⟩

/-- The maximum charges only the branch actually executed. -/
theorem complete_within {M : Machine} {T : Nat → Nat} (h : OddFactorsWithin M T) :
    FactorsWithin (complete M) (fun b => max (T b) (2 * b)) := by
  intro input canonical semi
  have admitted : Admissible input := ⟨canonical, semi⟩
  by_cases even : 2 ∣ decode input
  · obtain ⟨f, run, halt, factors⟩ := run_even M admitted even
    exact ⟨_, f, run, halt, factors, Nat.le_max_right _ _⟩
  · have odd : decode input % 2 = 1 := by omega
    obtain ⟨s, trace, bound⟩ := h input admitted odd
    obtain ⟨f, run, halt, factors⟩ := lift_odd odd trace
    exact ⟨s, f, run, halt, factors, Nat.le_trans bound (Nat.le_max_left _ _)⟩

private theorem linear_extend {T : Nat → Nat} (h : LinearTime T) :
    LinearTime (fun b => max (T b) (2 * b)) := by
  obtain ⟨C, _, d, hT⟩ := h
  refine ⟨max C 2, by omega, d, ?_⟩
  intro b hb
  apply Nat.max_le.mpr
  constructor
  · exact Nat.le_trans (hT b hb) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
  · exact Nat.mul_le_mul (Nat.le_max_right _ _) (by omega)

private theorem polynomial_extend {T : Nat → Nat} (h : PolynomialTime T) :
    PolynomialTime (fun b => max (T b) (2 * b)) := by
  obtain ⟨C, k, _, d, hT⟩ := h
  refine ⟨max C 2, max k 1, by omega, d, ?_⟩
  intro b hb
  apply Nat.max_le.mpr
  constructor
  · exact Nat.le_trans (hT b hb) (Nat.mul_le_mul (Nat.le_max_left _ _)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)))
  · have hpow : (b+1)^1 ≤ (b+1)^(max k 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    simp only [Nat.pow_one] at hpow
    exact Nat.mul_le_mul (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_succ _) hpow)

private theorem leading_extend {T : Nat → Nat} {numerator denominator : Nat}
    (h : LeadingRateBelow numerator denominator T) :
    LeadingRateBelow numerator denominator (fun b => max (T b) (2 * b)) := by
  obtain ⟨denPos, a, w, wPos, strict, threshold, hT⟩ := h
  have positive : 0 < numerator := by
    cases numerator with
    | zero => simp at strict
    | succ => omega
  -- Use a positive witness numerator so the even branch fits the same ratio.
  have witness : ∃ A W : Nat, 0 < A ∧ 0 < W ∧ denominator * A < numerator * W ∧
      ∀ b, threshold ≤ b →
        W * bitLength (T b) ^ 3 ≤ A * b * bitLength b ^ 2 := by
    by_cases zero : a = 0
    · refine ⟨1, denominator + 1, by decide, by omega, ?_, ?_⟩
      · simpa using Nat.lt_of_lt_of_le (Nat.lt_succ_self denominator)
          (Nat.le_mul_of_pos_left (denominator + 1) positive)
      · intro b hb
        have bound := hT b hb
        simp [zero] at bound
        have nonzeroWeight := Nat.le_mul_of_pos_left (bitLength (T b) ^ 3) wPos
        have empty : bitLength (T b) ^ 3 = 0 := by omega
        simp [empty]
    · exact ⟨a, w, by omega, wPos, strict, hT⟩
  obtain ⟨A, W, aPos, wPos', strict', bound⟩ := witness
  have poly : PolynomialTime (fun b => 2*b) :=
    RSAMap.Rates.linear_implies_polynomial ⟨2, by decide, 0, by intro b _; exact Nat.mul_le_mul_left 2 (Nat.le_succ b)⟩
  obtain ⟨evenThreshold, evenBound⟩ := RSAMap.StrongerTarget.polynomial_weighted_cube_bound poly W
  refine ⟨denPos, A, W, wPos', strict', max threshold evenThreshold, ?_⟩
  intro b hb
  change W * bitLength (max (T b) (2*b)) ^ 3 ≤ A * b * bitLength b ^ 2
  by_cases bigger : 2*b ≤ T b
  · rw [Nat.max_eq_left bigger]
    exact bound b (by omega)
  · rw [Nat.max_eq_right (by omega : T b ≤ 2*b)]
    exact Nat.le_trans (evenBound b (by omega)) (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left b aPos))

private theorem withRate_iff_odd {rate : (Nat → Nat) → Prop}
    (extend : ∀ {T : Nat → Nat}, rate T → rate (fun b => max (T b) (2 * b))) :
    FactorsWithRate rate ↔ OddFactorsWithRate rate := by
  constructor
  · rintro ⟨M, T, h, hr⟩
    exact ⟨M, T, restrict_to_odd h, hr⟩
  · rintro ⟨M, T, h, hr⟩
    exact ⟨complete M, _, complete_within h, extend hr⟩

theorem polynomial_iff_odd : PolynomialConjecture ↔ OddFactorsWithRate PolynomialTime :=
  withRate_iff_odd polynomial_extend

theorem linear_iff_odd : LinearConjecture ↔ OddFactorsWithRate LinearTime :=
  withRate_iff_odd linear_extend

/-- The reduction works at every rational reference for the discrete L target. -/
theorem leading_iff_odd (num den : Nat) :
    FactorsWithRate (LeadingRateBelow num den) ↔ OddFactorsWithRate (LeadingRateBelow num den) :=
  withRate_iff_odd leading_extend

end Research.OddReduction

#print axioms Research.OddReduction.lift_odd
#print axioms Research.OddReduction.run_even
#print axioms Research.OddReduction.complete_within
#print axioms Research.OddReduction.polynomial_iff_odd
#print axioms Research.OddReduction.linear_iff_odd

#print axioms Research.OddReduction.leading_iff_odd

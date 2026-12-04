import Research.EvenSemiprimeMachine
import RSAMap.ParityDispatch
import RSAMap.RateGoals

/-!
# Reducing the master factoring targets to odd semiprimes

Author: Dom the Developer

A uniform parity dispatch adds one transition before running the odd-input
candidate or the verified even-input machine. This preserves polynomial bit time.
-/

namespace Research.OddReduction

open RSAMap.MachineModel RSAMap.ExecutionComparison RSAMap.Rates RSAMap.Goals

/-- Canonical odd distinct semiprimes, recognized by the low input bit. -/
def OddAdmissible (input : List Bool) : Prop :=
  Admissible input ∧ input.head? = some true

def CorrectOnOdd (M : Machine) : Prop :=
  ∀ input, OddAdmissible input → ∃ steps, FactorExecution M input steps

def PolynomialOnOdd : Prop :=
  ∃ (M : Machine) (T : Nat → Nat), PolynomialTime T ∧
    ∀ input, OddAdmissible input → ∃ steps, FactorExecution M input steps ∧
      steps ≤ T input.length

abbrev extend (odd : Machine) : Machine :=
  RSAMap.ParityDispatch.dispatch EvenSemiprimeMachine.machine odd

private theorem even_of_not_odd {input : List Bool} (admitted : Admissible input)
    (notOdd : input.head? ≠ some true) : EvenSemiprimeMachine.domain input := by
  refine ⟨admitted, ?_⟩
  cases input with
  | nil => cases admitted.1
  | cons bit bits =>
    cases bit
    · exact ⟨decode bits, by simp [decode]⟩
    · exact (notOdd rfl).elim

theorem run_odd {M : Machine} {input : List Bool} {steps : Nat}
    (odd : OddAdmissible input) (run : FactorExecution M input steps) :
    FactorExecution (extend M) input (steps + 1) := by
  apply RSAMap.ParityDispatch.factorExecution_dispatch_on_head
  simpa only [ite_eq_left odd.2] using run

theorem run_even (M : Machine) {input : List Bool} (admitted : Admissible input)
    (notOdd : input.head? ≠ some true) :
    FactorExecution (extend M) input (2 * input.length) := by
  have run := EvenSemiprimeMachine.factor_execution (even_of_not_odd admitted notOdd)
  have lift := RSAMap.ParityDispatch.factorExecution_dispatch_on_head
    EvenSemiprimeMachine.machine M (input := input) (steps := 2 * input.length - 1)
    (by simpa only [ite_eq_right notOdd] using run)
  have nonempty := canonical_length_pos admitted.1
  have time : 2 * input.length - 1 + 1 = 2 * input.length := by omega
  exact time ▸ lift

theorem extend_correct {M : Machine} (correct : CorrectOnOdd M) :
    Correct (extend M) := by
  intro input admitted
  by_cases odd : input.head? = some true
  · obtain ⟨steps, run⟩ := correct input ⟨admitted, odd⟩
    exact ⟨steps + 1, run_odd ⟨admitted, odd⟩ run⟩
  · exact ⟨2 * input.length, run_even M admitted odd⟩

/-- A polynomial solver for odd inputs extends to every input in the master promise. -/
theorem polynomial_iff_odd : PolynomialConjecture ↔ PolynomialOnOdd := by
  constructor
  · rintro ⟨M, T, bound, rate⟩
    refine ⟨M, T, rate, ?_⟩
    rintro input ⟨⟨canonical, semiprime⟩, _⟩
    obtain ⟨steps, finish, run, halted, factors, fits⟩ := bound input canonical semiprime
    exact ⟨steps, ⟨finish, run, halted, factors⟩, fits⟩
  · rintro ⟨M, T, ⟨C, k, _, threshold, rate⟩, bound⟩
    refine ⟨extend M, fun b => T b + 2 * (b + 1), ?_, ?_⟩
    · intro input canonical semiprime
      by_cases odd : input.head? = some true
      · obtain ⟨steps, run, fits⟩ := bound input ⟨⟨canonical, semiprime⟩, odd⟩
        obtain ⟨finish, trace, halted, factors⟩ := run_odd ⟨⟨canonical, semiprime⟩, odd⟩ run
        exact ⟨steps + 1, finish, trace, halted, factors, by
          change steps + 1 ≤ T input.length + 2 * (input.length + 1)
          omega⟩
      · obtain ⟨finish, trace, halted, factors⟩ := run_even M ⟨canonical, semiprime⟩ odd
        exact ⟨2 * input.length, finish, trace, halted, factors, by
          change 2 * input.length ≤ T input.length + 2 * (input.length + 1)
          omega⟩
    · refine ⟨C + 2, max k 1, by omega, threshold, ?_⟩
      intro b large
      have old := rate b large
      change T b ≤ C * (b + 1) ^ k at old
      change T b + 2 * (b + 1) ≤ (C + 2) * (b + 1) ^ max k 1
      have powK : (b + 1) ^ k ≤ (b + 1) ^ max k 1 :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have powOne : b + 1 ≤ (b + 1) ^ max k 1 := by
        simpa only [Nat.pow_one] using
          Nat.pow_le_pow_right (n := b + 1) (by omega) (Nat.le_max_right k 1)
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.le_trans old (Nat.mul_le_mul_left C powK))
        (Nat.mul_le_mul_left 2 powOne)

end Research.OddReduction

#print axioms Research.OddReduction.polynomial_iff_odd

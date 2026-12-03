import RSAMap.ExecutionComparison

/-!
# Executable bounded runs with exact transition counts

Author: Dom the Developer

`runFor` executes the existing finite-control bit machine for at most a supplied
number of successful transitions. A final halt inspection is not a transition,
matching `Runs`: an already halted configuration succeeds even with zero fuel.
The returned time is the actual number of transitions, not the supplied budget.

The soundness and completeness theorems connect this terminating interpreter to
the project's machine semantics. They supply neither a factoring machine nor a
bound on the host implementation's bit cost. `FactorsInFuel` additionally checks
the mathematical output specification; it is a proposition, not an uncharged
primality-testing instruction in the simulated machine.
-/

namespace RSAMap.BoundedExecution

open MachineModel ExecutionComparison

/-- Execute at most `fuel` transitions, returning the exact time and final
configuration only when the simulated machine has halted. -/
def runFor (M : Machine) : Nat → Config M → Option (Nat × Config M)
  | 0, start =>
      match step M start with
      | none => some (0, start)
      | some _ => none
  | fuel + 1, start =>
      match step M start with
      | none => some (0, start)
      | some next =>
          (runFor M fuel next).map (fun result => (result.1 + 1, result.2))

theorem runFor_of_halted {M : Machine} {start : Config M} (fuel : Nat)
    (halt : Halted M start) : runFor M fuel start = some (0, start) := by
  change step M start = none at halt
  cases fuel <;> simp [runFor, halt]

theorem runFor_zero_of_active {M : Machine} {start next : Config M}
    (active : step M start = some next) : runFor M 0 start = none := by
  simp [runFor, active]

/-- Every returned result is an exact halting trace within the supplied fuel. -/
theorem runFor_sound {M : Machine} {fuel steps : Nat} {start finish : Config M}
    (result : runFor M fuel start = some (steps, finish)) :
    steps ≤ fuel ∧ Runs M steps start finish ∧ Halted M finish := by
  induction fuel generalizing start steps finish with
  | zero =>
      cases active : step M start with
      | none =>
          simp only [runFor, active, Option.some.injEq, Prod.mk.injEq] at result
          obtain ⟨rfl, rfl⟩ := result
          exact ⟨Nat.le_refl _, Runs.zero _, active⟩
      | some next => simp [runFor, active] at result
  | succ fuel ih =>
      cases active : step M start with
      | none =>
          simp only [runFor, active, Option.some.injEq, Prod.mk.injEq] at result
          obtain ⟨rfl, rfl⟩ := result
          exact ⟨Nat.zero_le _, Runs.zero _, active⟩
      | some next =>
          cases rest : runFor M fuel next with
          | none => simp [runFor, active, rest] at result
          | some pair =>
              obtain ⟨time, final⟩ := pair
              simp only [runFor, active, rest, Option.map_some, Option.some.injEq,
                Prod.mk.injEq] at result
              obtain ⟨rfl, rfl⟩ := result
              obtain ⟨bound, trace, halt⟩ := ih rest
              exact ⟨Nat.succ_le_succ bound, Runs.succ active trace, halt⟩

/-- Every halting trace is returned when its exact transition count fits. -/
theorem runFor_complete {M : Machine} {fuel steps : Nat} {start finish : Config M}
    (trace : Runs M steps start finish) (halt : Halted M finish)
    (bound : steps ≤ fuel) : runFor M fuel start = some (steps, finish) := by
  induction trace generalizing fuel with
  | zero => exact runFor_of_halted fuel halt
  | @succ steps start next finish active trace ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have fits : steps ≤ fuel := by omega
          simp only [runFor, active, ih halt fits, Option.map_some]

/-- The executable interpreter and the inductive semantics describe exactly the
same successful bounded computations. -/
theorem runFor_eq_some_iff {M : Machine} {fuel steps : Nat} {start finish : Config M} :
    runFor M fuel start = some (steps, finish) ↔
      steps ≤ fuel ∧ Runs M steps start finish ∧ Halted M finish := by
  constructor
  · exact runFor_sound
  · rintro ⟨bound, trace, halt⟩
    exact runFor_complete trace halt bound

/-- Failure of a bounded simulation means there is no halting trace within that
budget; it does not establish nontermination for larger budgets. -/
theorem runFor_eq_none_iff {M : Machine} {fuel : Nat} {start : Config M} :
    runFor M fuel start = none ↔
      ¬ ∃ steps finish, steps ≤ fuel ∧ Runs M steps start finish ∧ Halted M finish := by
  constructor
  · intro failed successful
    obtain ⟨steps, finish, bound, trace, halt⟩ := successful
    have result := runFor_complete trace halt bound
    rw [failed] at result
    cases result
  · intro absent
    cases result : runFor M fuel start with
    | none => rfl
    | some pair =>
        obtain ⟨steps, finish⟩ := pair
        exact False.elim (absent ⟨steps, finish, runFor_sound result⟩)

/-- Extra fuel preserves both the exact halting time and the final state. -/
theorem runFor_mono {M : Machine} {small large steps : Nat} {start finish : Config M}
    (result : runFor M small start = some (steps, finish)) (fuel : small ≤ large) :
    runFor M large start = some (steps, finish) := by
  obtain ⟨bound, trace, halt⟩ := runFor_sound result
  exact runFor_complete trace halt (Nat.le_trans bound fuel)

/-- Any two successful budgets return the same exact computation. -/
theorem runFor_results_unique {M : Machine} {a b leftTime rightTime : Nat}
    {start left right : Config M}
    (first : runFor M a start = some (leftTime, left))
    (second : runFor M b start = some (rightTime, right)) :
    leftTime = rightTime ∧ left = right := by
  obtain ⟨_, firstTrace, firstHalt⟩ := runFor_sound first
  obtain ⟨_, secondTrace, secondHalt⟩ := runFor_sound second
  exact halting_runs_unique firstTrace firstHalt secondTrace secondHalt

/-- A known exact halting computation cannot finish under a smaller budget. -/
theorem runFor_eq_none_of_lt {M : Machine} {fuel steps : Nat} {start finish : Config M}
    (trace : Runs M steps start finish) (halt : Halted M finish)
    (tooSmall : fuel < steps) : runFor M fuel start = none := by
  apply runFor_eq_none_iff.mpr
  rintro ⟨otherSteps, otherFinish, bound, otherTrace, otherHalt⟩
  have same := (halting_runs_unique trace halt otherTrace otherHalt).1
  omega

/-- Once an exact halting trace is known, every budget has a precise outcome. -/
theorem runFor_succeeds_iff {M : Machine} {fuel steps : Nat} {start finish : Config M}
    (trace : Runs M steps start finish) (halt : Halted M finish) :
    (∃ result, runFor M fuel start = some result) ↔ steps ≤ fuel := by
  constructor
  · rintro ⟨⟨otherSteps, otherFinish⟩, result⟩
    obtain ⟨bound, otherTrace, otherHalt⟩ := runFor_sound result
    have same := (halting_runs_unique trace halt otherTrace otherHalt).1
    omega
  · intro bound
    exact ⟨(steps, finish), runFor_complete trace halt bound⟩

/-- A bounded actual execution with mathematically correct ordered factors.
The factor specification is evidence about the output, not an extra oracle. -/
def FactorsInFuel (M : Machine) (input : List Bool) (fuel : Nat) : Prop :=
  ∃ steps finish,
    runFor M fuel (initial M input) = some (steps, finish) ∧
    OrderedFactors (decode input) (decode finish.left) (decode finish.right)

theorem factorsInFuel_iff {M : Machine} {input : List Bool} {fuel : Nat} :
    FactorsInFuel M input fuel ↔
      ∃ steps, steps ≤ fuel ∧ FactorExecution M input steps := by
  constructor
  · rintro ⟨steps, finish, result, factors⟩
    obtain ⟨bound, trace, halt⟩ := runFor_sound result
    exact ⟨steps, bound, finish, trace, halt, factors⟩
  · rintro ⟨steps, bound, finish, trace, halt, factors⟩
    exact ⟨steps, finish, runFor_complete trace halt bound, factors⟩

theorem factorsInFuel_mono {M : Machine} {input : List Bool} {small large : Nat}
    (result : FactorsInFuel M input small) (bound : small ≤ large) :
    FactorsInFuel M input large := by
  obtain ⟨steps, finish, run, factors⟩ := result
  exact ⟨steps, finish, runFor_mono run bound, factors⟩

/-- A supplied bound has the original semantics exactly when all admitted
inputs pass the bounded-execution specification under that bound. -/
theorem factorsWithin_iff_runFor {M : Machine} {T : Nat → Nat} :
    FactorsWithin M T ↔
      ∀ input, Admissible input → FactorsInFuel M input (T input.length) := by
  constructor
  · intro bound input valid
    obtain ⟨steps, finish, trace, halt, factors, fits⟩ := bound input valid.1 valid.2
    exact ⟨steps, finish, runFor_complete trace halt fits, factors⟩
  · intro bounded input canonical semiprime
    obtain ⟨steps, finish, result, factors⟩ := bounded input ⟨canonical, semiprime⟩
    obtain ⟨fits, trace, halt⟩ := runFor_sound result
    exact ⟨steps, finish, trace, halt, factors, fits⟩

/-- Every successful bounded factor execution inherits the output bandwidth floor. -/
theorem factorsInFuel_output_floor {M : Machine} {input : List Bool} {fuel : Nat}
    (canonical : Canonical input) (result : FactorsInFuel M input fuel) :
    input.length ≤ 2 * fuel := by
  obtain ⟨steps, finish, run, factors⟩ := result
  obtain ⟨bound, trace, _⟩ := runFor_sound run
  exact Nat.le_trans (bit_length_le_twice_steps canonical trace factors.2.2.2)
    (Nat.mul_le_mul_left 2 bound)

theorem not_factorsInFuel_of_below_output_floor {M : Machine} {input : List Bool}
    {fuel : Nat} (canonical : Canonical input) (tooSmall : 2 * fuel < input.length) :
    ¬ FactorsInFuel M input fuel := by
  intro success
  have lower := factorsInFuel_output_floor canonical success
  omega

end RSAMap.BoundedExecution

#print axioms RSAMap.BoundedExecution.runFor_of_halted
#print axioms RSAMap.BoundedExecution.runFor_zero_of_active
#print axioms RSAMap.BoundedExecution.runFor_sound
#print axioms RSAMap.BoundedExecution.runFor_complete
#print axioms RSAMap.BoundedExecution.runFor_eq_some_iff
#print axioms RSAMap.BoundedExecution.runFor_eq_none_iff
#print axioms RSAMap.BoundedExecution.runFor_mono
#print axioms RSAMap.BoundedExecution.runFor_results_unique
#print axioms RSAMap.BoundedExecution.runFor_eq_none_of_lt
#print axioms RSAMap.BoundedExecution.runFor_succeeds_iff
#print axioms RSAMap.BoundedExecution.factorsInFuel_iff
#print axioms RSAMap.BoundedExecution.factorsInFuel_mono
#print axioms RSAMap.BoundedExecution.factorsWithin_iff_runFor
#print axioms RSAMap.BoundedExecution.factorsInFuel_output_floor
#print axioms RSAMap.BoundedExecution.not_factorsInFuel_of_below_output_floor

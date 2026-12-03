import RSAMap.BoundedExecution

/-!
# Kernel-checked boundary examples for the bounded interpreter

Author: Dom the Developer

These examples distinguish immediate halting, exhausted fuel, genuine
nontermination, and correct factor output. `emitSix` is deliberately a constant
two-transition demonstration: it outputs 3 and 2 on every input. Its failure on
15 is proved too. No general factoring algorithm is claimed by these tests.
-/

namespace Research.BoundedExecutionTests

open RSAMap.MachineModel RSAMap.ExecutionComparison RSAMap.BoundedExecution

private theorem two_is_prime : Prime 2 := by
  refine ⟨by decide, ?_⟩
  rintro divisor ⟨multiple, product⟩
  have positive : 0 < multiple := by
    by_cases zero : multiple = 0
    · simp [zero] at product
    · omega
  have bound : divisor ≤ 2 := by
    calc
      divisor ≤ divisor * multiple := Nat.le_mul_of_pos_right divisor positive
      _ = 2 := product.symm
  have nonzero : divisor ≠ 0 := by
    intro zero
    simp [zero] at product
  omega

private theorem three_is_prime : Prime 3 := by
  refine ⟨by decide, ?_⟩
  rintro divisor ⟨multiple, product⟩
  have positive : 0 < multiple := by
    by_cases zero : multiple = 0
    · simp [zero] at product
    · omega
  have bound : divisor ≤ 3 := by
    calc
      divisor ≤ divisor * multiple := Nat.le_mul_of_pos_right divisor positive
      _ = 3 := product.symm
  have nonzero : divisor ≠ 0 := by
    intro zero
    simp [zero] at product
  by_cases two : divisor = 2
  · subst divisor
    omega
  · omega

def haltImmediately : Machine where
  states := 0
  start := 0
  transition := fun _ _ _ _ => .halt

theorem zero_fuel_accepts_halted (input : List Bool) :
    runFor haltImmediately 0 (initial haltImmediately input) =
      some (0, initial haltImmediately input) := rfl

theorem larger_budget_does_not_inflate_time (input : List Bool) (fuel : Nat) :
    runFor haltImmediately fuel (initial haltImmediately input) =
      some (0, initial haltImmediately input) :=
  runFor_of_halted fuel rfl

def endless : Machine where
  states := 0
  start := 0
  transition := fun _ _ _ _ => .proceed 0 .stay .stay .stay none none

theorem zero_fuel_rejects_active (input : List Bool) :
    runFor endless 0 (initial endless input) = none := rfl

theorem loop_exhausts_every_budget (fuel : Nat) (input : List Bool) :
    runFor endless fuel (initial endless input) = none := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      change (runFor endless fuel (initial endless input)).map _ = none
      rw [ih]
      rfl

theorem loop_has_no_halting_trace (input : List Bool) (steps : Nat)
    (finish : Config endless) :
    ¬ (Runs endless steps (initial endless input) finish ∧ Halted endless finish) := by
  rintro ⟨trace, halt⟩
  have result := runFor_complete trace halt (Nat.le_refl steps)
  rw [loop_exhausts_every_budget] at result
  cases result

/-- A fixed finite machine emitting the already known pair (3,2). -/
def emitSix : Machine where
  states := 2
  start := 0
  transition := fun state _ _ _ =>
    match state.val with
    | 0 => .proceed 1 .stay .stay .stay (some true) (some true)
    | 1 => .proceed 2 .stay .stay .stay (some true) (some false)
    | _ => .halt

def sixFinal (input : List Bool) : Config emitSix where
  state := 2
  first := input
  second := []
  third := []
  left := [true, true]
  right := [false, true]

theorem one_transition_is_insufficient (input : List Bool) :
    runFor emitSix 1 (initial emitSix input) = none := rfl

theorem two_transitions_return_exact_time (input : List Bool) :
    runFor emitSix 2 (initial emitSix input) = some (2, sixFinal input) := rfl

theorem extra_fuel_preserves_two_step_result (input : List Bool) :
    runFor emitSix 7 (initial emitSix input) = some (2, sixFinal input) :=
  runFor_mono (two_transitions_return_exact_time input) (by decide)

theorem six_is_factored_in_two_transitions :
    FactorsInFuel emitSix [false, true, true] 2 := by
  refine ⟨2, sixFinal [false, true, true], rfl, ?_⟩
  change OrderedFactors 6 3 2
  exact ⟨three_is_prime, two_is_prime, by decide, rfl⟩

theorem constant_pair_does_not_factor_fifteen (fuel : Nat) :
    ¬ FactorsInFuel emitSix [true, true, true, true] fuel := by
  rintro ⟨steps, finish, result, factors⟩
  have same := runFor_results_unique result
    (two_transitions_return_exact_time [true, true, true, true])
  have product := factors.2.2.2
  rw [same.2] at product
  change 3 * 2 = 15 at product
  omega

end Research.BoundedExecutionTests

#print axioms Research.BoundedExecutionTests.zero_fuel_accepts_halted
#print axioms Research.BoundedExecutionTests.larger_budget_does_not_inflate_time
#print axioms Research.BoundedExecutionTests.zero_fuel_rejects_active
#print axioms Research.BoundedExecutionTests.loop_exhausts_every_budget
#print axioms Research.BoundedExecutionTests.loop_has_no_halting_trace
#print axioms Research.BoundedExecutionTests.one_transition_is_insufficient
#print axioms Research.BoundedExecutionTests.two_transitions_return_exact_time
#print axioms Research.BoundedExecutionTests.extra_fuel_preserves_two_step_result
#print axioms Research.BoundedExecutionTests.six_is_factored_in_two_transitions
#print axioms Research.BoundedExecutionTests.constant_pair_does_not_factor_fifteen

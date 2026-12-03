import RSAMap.MachineModel

/-!
# A finite-control factor machine for even semiprimes

Author: Dom the Developer

The machine drops the low zero and copies the remaining input to its left
output in little-endian order, using a second stack to reverse it first.
It emits the two binary digits of 2 on the right during phase changes.
For an even admissible input of length `b` its halting trace has exactly
`2 * b` transitions, including every stack movement and output bit.
-/

namespace Research.EvenFactorMachine

open RSAMap.MachineModel

/-- State 0 checks the low bit, state 1 pushes the suffix onto the second stack,
and state 2 pops this stack into the left output. -/
def machine : Machine where
  states := 2
  start := 0
  transition state first second _ :=
    match state.val, first, second with
    | 0, some false, _ => .proceed 1 .pop .stay .stay none (some true)
    | 1, some bit, _ => .proceed 1 .pop (.push bit) .stay none none
    | 1, none, _ => .proceed 2 .stay .stay .stay none (some false)
    | 2, _, some bit => .proceed 2 .stay .pop .stay (some bit) none
    | _, _, _ => .halt

private def scanning (input stack : List Bool) : Config machine :=
  ⟨1, input, stack, [], [], [true]⟩

private def emitting (stack output : List Bool) : Config machine :=
  ⟨2, [], stack, [], output, [false, true]⟩

private theorem emit_run (stack output : List Bool) :
    Runs machine stack.length (emitting stack output)
      (emitting [] (stack.reverse ++ output)) := by
  induction stack generalizing output with
  | nil => exact Runs.zero _
  | cons bit stack ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      (Runs.succ (show step machine (emitting (bit :: stack) output) =
        some (emitting stack (bit :: output)) from rfl) (ih (bit :: output)))

private theorem scan_run (input stack : List Bool) :
    Runs machine (2 * input.length + stack.length + 1) (scanning input stack)
      (emitting [] (stack.reverse ++ input)) := by
  induction input generalizing stack with
  | nil =>
    simpa using
      (Runs.succ (show step machine (scanning [] stack) =
        some (emitting stack []) from rfl) (emit_run stack []))
  | cons bit input ih =>
    have run := Runs.succ
      (show step machine (scanning (bit :: input) stack) =
        some (scanning input (bit :: stack)) from rfl) (ih (bit :: stack))
    have count : 2 * (bit :: input).length + stack.length + 1 =
        (2 * input.length + (bit :: stack).length + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [count]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using run

/-- Exact trace, including literal output streams, for any input with a low zero. -/
theorem zero_head_trace (bits : List Bool) :
    ∃ finish : Config machine,
      Runs machine (2 * (false :: bits).length) (initial machine (false :: bits)) finish ∧
      Halted machine finish ∧ finish.left = bits ∧ finish.right = [false, true] := by
  refine ⟨emitting [] bits, ?_, rfl, rfl, rfl⟩
  have run := Runs.succ (show step machine (initial machine (false :: bits)) =
    some (scanning bits []) from rfl) (scan_run bits [])
  simpa [Nat.mul_add] using run

private theorem smaller_factor_two {p q value : Nat}
    (factors : OrderedFactors value p q) (even : 2 ∣ value) : q = 2 := by
  obtain ⟨hp, hq, hqp, rfl⟩ := factors
  have odd_p : ¬ 2 ∣ p := by
    intro h
    rcases hp.2 2 h with one | two
    · omega
    · have := hq.1; omega
  have odd_rem : p % 2 = 1 := by omega
  have remainder : (p * q) % 2 = 0 := Nat.mod_eq_zero_of_dvd even
  rw [Nat.mul_mod, odd_rem, Nat.one_mul, Nat.mod_mod] at remainder
  rcases hq.2 2 (Nat.dvd_of_mod_eq_zero remainder) with one | two <;> omega

/-- The machine halts correctly on every canonical even distinct semiprime. -/
theorem even_factors {input : List Bool} (canonical : Canonical input)
    (semi : Semiprime (decode input)) (even : 2 ∣ decode input) :
    ∃ finish : Config machine,
      Runs machine (2 * input.length) (initial machine input) finish ∧
      Halted machine finish ∧ OrderedFactors (decode input) (decode finish.left)
        (decode finish.right) := by
  cases input with
  | nil => cases canonical
  | cons head bits =>
    cases head with
    | true =>
      simp [decode] at even
      omega
    | false =>
      obtain ⟨p, q, factors⟩ := semi
      obtain rfl := smaller_factor_two factors even
      have product := factors.2.2.2
      simp [decode] at product
      have hp : p = decode bits := by omega
      obtain ⟨finish, run, halted, left, right⟩ := zero_head_trace bits
      refine ⟨finish, run, halted, ?_⟩
      rw [left, right, ← hp]
      exact factors

#print axioms zero_head_trace
#print axioms even_factors

end Research.EvenFactorMachine

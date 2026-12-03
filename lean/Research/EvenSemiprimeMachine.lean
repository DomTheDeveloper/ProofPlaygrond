import RSAMap.PatternQuestions

/-!
# An exact finite-control construction for even semiprimes

Author: Dom the Developer

On a canonical even distinct semiprime, the first input bit is zero and the
remaining word encodes the larger prime. The machine transfers that word to
the second stack, then emits it most-significant bit first because the output
streams prepend. It produces the constant smaller factor 2 in parallel.
-/

namespace Research.EvenSemiprimeMachine

open RSAMap.MachineModel RSAMap.ExecutionComparison RSAMap.PatternQuestions

/-- Three control states: consume the low zero, reverse the word, emit it. -/
def machine : Machine where
  states := 2
  start := 0
  transition state first second _ :=
    match state.val with
    | 0 =>
        match first with
        | some false => .proceed 1 .pop .stay .stay none (some true)
        | _ => .halt
    | 1 =>
        match first, second with
        | some bit, _ => .proceed 1 .pop (.push bit) .stay none none
        | none, some bit => .proceed 2 .stay .pop .stay (some bit) (some false)
        | none, none => .halt
    | _ =>
        match second with
        | some bit => .proceed 2 .stay .pop .stay (some bit) none
        | none => .halt

private def transferring (remaining buffer : List Bool) : Config machine where
  state := 1
  first := remaining
  second := buffer
  third := []
  left := []
  right := [true]

private def emitting (buffer output : List Bool) : Config machine where
  state := 2
  first := []
  second := buffer
  third := []
  left := output
  right := [false, true]

private theorem transfer_run (remaining buffer : List Bool) :
    Runs machine remaining.length (transferring remaining buffer)
      (transferring [] (remaining.reverse ++ buffer)) := by
  induction remaining generalizing buffer with
  | nil => exact Runs.zero _
  | cons bit remaining ih =>
      have first : step machine (transferring (bit :: remaining) buffer) =
          some (transferring remaining (bit :: buffer)) := rfl
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        using Runs.succ first (ih (bit :: buffer))

private theorem emit_run (buffer output : List Bool) :
    Runs machine buffer.length (emitting buffer output)
      (emitting [] (buffer.reverse ++ output)) := by
  induction buffer generalizing output with
  | nil => exact Runs.zero _
  | cons bit buffer ih =>
      have first : step machine (emitting (bit :: buffer) output) =
          some (emitting buffer (bit :: output)) := rfl
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        using Runs.succ first (ih (bit :: output))

private theorem emit_from_transfer (buffer : List Bool) (nonempty : buffer ≠ []) :
    Runs machine buffer.length (transferring [] buffer) (emitting [] buffer.reverse) := by
  cases buffer with
  | nil => exact (nonempty rfl).elim
  | cons bit buffer =>
      have first : step machine (transferring [] (bit :: buffer)) =
          some (emitting buffer [bit]) := rfl
      simpa only [List.length_cons, List.reverse_cons] using
        Runs.succ first (emit_run buffer [bit])

/-- Exact trace for the nonempty payload, including both output streams. -/
theorem execution (bits : List Bool) (nonempty : bits ≠ []) :
    ∃ finish : Config machine,
      Runs machine (2 * (false :: bits).length - 1) (initial machine (false :: bits)) finish ∧
      Halted machine finish ∧ finish.left = bits ∧ finish.right = [false, true] := by
  have first : step machine (initial machine (false :: bits)) =
      some (transferring bits []) := rfl
  have transfer := Runs.succ first (transfer_run bits [])
  have reverseNonempty : bits.reverse ≠ [] := by simpa using nonempty
  have emit := emit_from_transfer bits.reverse reverseNonempty
  have combined := runs_append (by simpa only [List.append_nil] using transfer) emit
  have steps : (bits.length + 1) + bits.reverse.length = 2 * (false :: bits).length - 1 := by
    simp only [List.length_reverse, List.length_cons]
    omega
  rw [steps, List.reverse_reverse] at combined
  exact ⟨emitting [] bits, combined, rfl, rfl, rfl⟩

/-- The even portion of the canonical distinct-semiprime promise. -/
def domain : Domain := fun input => Admissible input ∧ 2 ∣ decode input

private theorem two_dvd_mul {p q : Nat} (even : 2 ∣ p * q) : 2 ∣ p ∨ 2 ∣ q := by
  have remainder := Nat.mod_eq_zero_of_dvd even
  by_cases left : p % 2 = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero left)
  by_cases right : q % 2 = 0
  · exact Or.inr (Nat.dvd_of_mod_eq_zero right)
  have leftOdd : p % 2 = 1 := by omega
  have rightOdd : q % 2 = 1 := by omega
  rw [Nat.mul_mod p q 2, leftOdd, rightOdd] at remainder
  contradiction

private theorem factor_two {N p q : Nat} (factors : OrderedFactors N p q)
    (even : 2 ∣ N) : q = 2 := by
  obtain ⟨hp, hq, order, product⟩ := factors
  rw [← product] at even
  rcases two_dvd_mul even with left | right
  · rcases hp.2 _ left with one | same <;> have := hq.1 <;> omega
  · rcases hq.2 _ right with one | same <;> omega

/-- On the even promise, the emitted words are the ordered factors. -/
theorem factor_execution {input : List Bool} (admitted : domain input) :
    FactorExecution machine input (2 * input.length - 1) := by
  obtain ⟨⟨canonical, p, q, factors⟩, even⟩ := admitted
  cases input with
  | nil => cases canonical
  | cons bit bits =>
      cases bit
      · have nonempty : bits ≠ [] := by
          intro empty
          subst bits
          cases canonical with
          | cons _ tail => cases tail
        have qTwo := factor_two factors even
        obtain ⟨hp, hq, order, product⟩ := factors
        subst q
        have value : decode (false :: bits) = decode bits * 2 := by
          simp [decode, Nat.mul_comm]
        have payload : decode bits = p :=
          Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (value.symm.trans product.symm)
        obtain ⟨finish, run, halted, left, right⟩ := execution bits nonempty
        refine ⟨finish, run, halted, ?_⟩
        rw [left, right, payload]
        exact ⟨hp, hq, order, product⟩
      · have remainder := Nat.mod_eq_zero_of_dvd even
        change (1 + 2 * decode bits) % 2 = 0 at remainder
        omega

/-- The even promise has a linear method in the master bit-machine model. -/
theorem has_linear_method : HasLinearMethod domain factorSpec := by
  refine ⟨machine, fun b => 2 * b, ?_, ?_⟩
  · intro input admitted
    exact ⟨2 * input.length - 1, factor_execution admitted, Nat.sub_le ..⟩
  · exact ⟨2, by decide, 0, fun b _ => Nat.mul_le_mul_left 2 (Nat.le_succ b)⟩

end Research.EvenSemiprimeMachine

#print axioms Research.EvenSemiprimeMachine.execution
#print axioms Research.EvenSemiprimeMachine.factor_execution
#print axioms Research.EvenSemiprimeMachine.has_linear_method

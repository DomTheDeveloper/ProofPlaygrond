import PrimeGraph.MachineModel

/-! An explicit-output lower bound. By Dom the Developer.
Scope: the fixed finite-bandwidth machine in MachineModel. -/
namespace PrimeGraph.OutputLowerBound
open MachineModel

def outputBits {M : Machine} (c : Config M) : Nat := c.left.length + c.right.length

theorem emit_length_le (bit : Option Bool) (bits : List Bool) :
    (emit bit bits).length ≤ bits.length + 1 := by
  cases bit <;> simp [emit]

theorem step_output_bound {M : Machine} {c next : Config M}
    (h : step M c = some next) : outputBits next ≤ outputBits c + 2 := by
  cases hi : M.transition c.state c.first.head? c.second.head? c.third.head? with
  | halt => simp [step, hi] at h
  | proceed state first second third left right =>
      simp only [step, hi, Option.some.injEq] at h
      subst next
      have hl := emit_length_le left c.left
      have hr := emit_length_le right c.right
      simp only [outputBits]
      omega

theorem runs_output_bound {M : Machine} {steps : Nat} {start finish : Config M}
    (h : Runs M steps start finish) : outputBits finish ≤ outputBits start + 2 * steps := by
  induction h with
  | zero => simp
  | succ first _ ih =>
      have hs := step_output_bound first
      omega

theorem initial_output_bound {M : Machine} {input : List Bool}
    {steps : Nat} {finish : Config M}
    (h : Runs M steps (initial M input) finish) : outputBits finish ≤ 2 * steps := by
  simpa [initial, outputBits] using runs_output_bound h

theorem canonical_length_pos {bits : List Bool} (h : Canonical bits) : 0 < bits.length := by
  cases h <;> simp

theorem canonical_lower_bound {bits : List Bool} (h : Canonical bits) :
    2 ^ (bits.length - 1) ≤ decode bits := by
  induction h with
  | one => decide
  | @cons bit bits tail ih =>
      have hp := canonical_length_pos tail
      have he : bits.length = (bits.length - 1) + 1 := by omega
      have hpow : 2 ^ bits.length = 2 ^ (bits.length - 1) * 2 := by
        calc
          2 ^ bits.length = 2 ^ ((bits.length - 1) + 1) := congrArg (2 ^ ·) he
          _ = 2 ^ (bits.length - 1) * 2 := Nat.pow_succ _ _
      simp only [List.length_cons, Nat.add_sub_cancel, decode]
      rw [hpow]
      cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;> omega

theorem decoded_product_lt_pow_lengths (left right : List Bool) :
    decode left * decode right < 2 ^ (left.length + right.length) := by
  have hl := decode_lt_pow_length left
  have hr := decode_lt_pow_length right
  have hp : 0 < 2 ^ left.length := Nat.pow_pos (by decide)
  calc
    decode left * decode right ≤ 2 ^ left.length * decode right :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hl)
    _ < 2 ^ left.length * 2 ^ right.length := Nat.mul_lt_mul_of_pos_left hr hp
    _ = 2 ^ (left.length + right.length) := (Nat.pow_add _ _ _).symm

theorem factor_output_volume {input left right : List Bool}
    (canonical : Canonical input)
    (product : decode left * decode right = decode input) :
    input.length ≤ left.length + right.length := by
  have upper := decoded_product_lt_pow_lengths left right
  rw [product] at upper
  by_cases h : input.length ≤ left.length + right.length
  · exact h
  · have lengths : left.length + right.length ≤ input.length - 1 := by omega
    have powers : 2 ^ (left.length + right.length) ≤ 2 ^ (input.length - 1) :=
      Nat.pow_le_pow_right (by decide) lengths
    have lower := canonical_lower_bound canonical
    omega

theorem bit_length_le_twice_steps {M : Machine} {input : List Bool}
    {steps : Nat} {finish : Config M}
    (canonical : Canonical input)
    (run : Runs M steps (initial M input) finish)
    (product : decode finish.left * decode finish.right = decode input) :
    input.length ≤ 2 * steps := by
  exact Nat.le_trans (factor_output_volume canonical product) (initial_output_bound run)

theorem every_factoring_bound_has_linear_floor {M : Machine} {bound : Nat → Nat}
    (correct : FactorsWithin M bound) {input : List Bool}
    (hc : Canonical input) (hs : Semiprime (decode input)) :
    input.length ≤ 2 * bound input.length := by
  obtain ⟨steps, finish, run, _, factors, timeBound⟩ := correct input hc hs
  have floor := bit_length_le_twice_steps hc run factors.2.2.2
  exact Nat.le_trans floor (Nat.mul_le_mul_left 2 timeBound)

end PrimeGraph.OutputLowerBound

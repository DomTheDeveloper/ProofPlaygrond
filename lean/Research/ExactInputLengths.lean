import Research.UnboundedInputs
import Research.ExactWorstCase
import Mathlib.NumberTheory.Bertrand

/-!
# Exact admissible lengths and per-length execution floors

Author: Dom the Developer

The fixed-machine factoring promise admits a canonical input of every length
at least three, and admits none of the smaller lengths. Bertrand's theorem
supplies a prime in a suitable dyadic interval; doubling that prime gives the
required distinct-semiprime input.

Consequently every correct explicit-output runtime envelope has its linear
output floor at every length at least three. In fact the larger factor in
the doubled-prime witnesses needs at least `bits - 1` emitted bits, strengthening
the worst-case floor to `bits - 1` transitions. Exact worst times are positive
precisely at the admitted lengths, and are attained there by actual executions.

The witnesses used to prove nonemptiness are even semiprimes. This module does
not establish hardness of balanced odd inputs, a superlinear lower bound, or
an efficient algorithm for constructing or factoring general inputs.
-/

namespace Research.ExactInputLengths

open RSAMap.MachineModel RSAMap.ExecutionComparison
open Research.UnboundedInputs Research.ExactWorstCase

/-- The smallest product of two distinct primes is six. -/
theorem semiprime_ge_six {N : Nat} (semiprime : Semiprime N) : 6 ≤ N := by
  obtain ⟨p, q, primeP, primeQ, ordered, product⟩ := semiprime
  have lowerQ : 2 ≤ q := primeQ.1
  have lowerP : 3 ≤ p := by omega
  calc
    6 = 3 * 2 := rfl
    _ ≤ p * q := Nat.mul_le_mul lowerP lowerQ
    _ = N := product

/-- No canonical admitted input fits into zero, one, or two bits. -/
theorem admissible_length_ge_three {input : List Bool}
    (admitted : Admissible input) : 3 ≤ input.length := by
  have lower := semiprime_ge_six admitted.2
  have upper := decode_lt_pow_length input
  by_contra tooShort
  have lengthBound : input.length ≤ 2 := by omega
  have powerBound : 2 ^ input.length ≤ 4 := by
    calc
      2 ^ input.length ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) lengthBound
      _ = 4 := rfl
  omega

/-- A positive integer cannot lie in two different binary-length bands. -/
theorem bitBand_length_unique {a b value : Nat}
    (first : BitBand a value) (second : BitBand b value) : a = b := by
  rcases lt_trichotomy a b with smaller | equal | larger
  · have powers : 2 ^ a ≤ 2 ^ (b - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have lower := second.2.1
    have upper := first.2.2
    omega
  · exact equal
  · have powers : 2 ^ b ≤ 2 ^ (a - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have lower := first.2.1
    have upper := second.2.2
    omega

/-- The canonical encoding has the exact length certified by its value band. -/
theorem canonical_length_of_bitBand {input : List Bool} {bits : Nat}
    (canonical : Canonical input) (band : BitBand bits (decode input)) :
    input.length = bits :=
  bitBand_length_unique (canonical_bit_band canonical) band

/-- Bertrand supplies a prime strictly above two in each needed dyadic band.
Using the predecessor of the lower endpoint makes the upper endpoint strict. -/
theorem prime_in_dyadic_band (bits : Nat) (large : 4 ≤ bits) :
    ∃ p : Nat, Nat.Prime p ∧ 2 < p ∧
      2 ^ (bits - 2) ≤ p ∧ p < 2 ^ (bits - 1) := by
  have lowerFour : 4 ≤ 2 ^ (bits - 2) := by
    calc
      4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (bits - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨p, prime, lower, upper⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 ^ (bits - 2) - 1) (by omega)
  have nextPower : 2 ^ (bits - 1) = 2 ^ (bits - 2) * 2 := by
    rw [show bits - 1 = (bits - 2) + 1 by omega, Nat.pow_succ]
  refine ⟨p, prime, by omega, by omega, ?_⟩
  rw [nextPower]
  omega

/-- A doubled prime gives a distinct-semiprime value in every band from three on. -/
theorem exists_prime_double_in_band (bits : Nat) (large : 3 ≤ bits) :
    ∃ p : Nat, Nat.Prime p ∧ 2 < p ∧ BitBand bits (p * 2) := by
  by_cases first : bits = 3
  · subst bits
    exact ⟨3, by decide, by decide, by decide⟩
  · obtain ⟨p, prime, aboveTwo, lower, upper⟩ :=
      prime_in_dyadic_band bits (by omega)
    have lowerPower : 2 ^ (bits - 1) = 2 ^ (bits - 2) * 2 := by
      rw [show bits - 1 = (bits - 2) + 1 by omega, Nat.pow_succ]
    have upperPower : 2 ^ bits = 2 ^ (bits - 1) * 2 := by
      rw [show bits = (bits - 1) + 1 by omega, Nat.pow_succ]
    refine ⟨p, prime, aboveTwo, by omega, ?_, ?_⟩
    · rw [lowerPower]
      omega
    · rw [upperPower]
      omega

/-- Nonemptiness is proved at each exact length, rather than along a subsequence. -/
theorem exists_admissible_prime_double_exact_length (bits : Nat) (large : 3 ≤ bits) :
    ∃ (p : Nat) (input : List Bool), Nat.Prime p ∧ 2 < p ∧
      Admissible input ∧ input.length = bits ∧ decode input = p * 2 := by
  obtain ⟨p, prime, aboveTwo, band⟩ := exists_prime_double_in_band bits large
  obtain ⟨input, canonical, decoded⟩ :=
    exists_canonical_encoding (p * 2) (by omega)
  have encodedBand : BitBand bits (decode input) := by
    simpa only [decoded] using band
  refine ⟨p, input, prime, aboveTwo, ⟨canonical, ?_⟩,
    canonical_length_of_bitBand canonical encodedBand, decoded⟩
  rw [decoded]
  exact (Research.PrimeBridge.semiprime_iff (p * 2)).mpr
    ⟨p, 2, prime, Nat.prime_two, aboveTwo, rfl⟩

/-- Every length at least three has an admitted canonical input. -/
theorem exists_admissible_exact_length (bits : Nat) (large : 3 ≤ bits) :
    ∃ input : List Bool, Admissible input ∧ input.length = bits := by
  obtain ⟨p, input, prime, aboveTwo, admitted, length, decoded⟩ :=
    exists_admissible_prime_double_exact_length bits large
  exact ⟨input, admitted, length⟩

/-- The admitted lengths are exactly three, four, five, and all larger lengths. -/
theorem nonemptySize_iff (bits : Nat) : NonemptySize bits ↔ 3 ≤ bits := by
  constructor
  · rintro ⟨input, admitted, length⟩
    simpa only [length] using admissible_length_ge_three admitted
  · exact exists_admissible_exact_length bits

/-- Each transition emits at most one bit on the larger-factor stream. -/
theorem step_left_length_bound {M : Machine} {start finish : Config M}
    (transition : step M start = some finish) :
    finish.left.length ≤ start.left.length + 1 := by
  cases instruction : M.transition start.state start.first.head?
      start.second.head? start.third.head? with
  | halt => simp [step, instruction] at transition
  | proceed state first second third left right =>
      simp only [step, instruction, Option.some.injEq] at transition
      subst finish
      exact emit_length_le left start.left

/-- The larger-factor stream is bounded by its actual transition count. -/
theorem runs_left_length_bound {M : Machine} {steps : Nat} {start finish : Config M}
    (run : Runs M steps start finish) :
    finish.left.length ≤ start.left.length + steps := by
  induction run with
  | zero => simp
  | succ first _ ih =>
      have bound := step_left_length_bound first
      omega

/-- For a doubled prime, the larger ordered prime factor is that prime itself. -/
theorem ordered_factor_of_prime_double {p a b : Nat}
    (prime : Nat.Prime p) (factors : OrderedFactors (p * 2) a b) : a = p := by
  have aboveTwo : 2 < a := by
    have lower := factors.2.1.1
    have ordered := factors.2.2.1
    omega
  have primeA : Nat.Prime a := (Research.PrimeBridge.prime_iff_natPrime a).mp factors.1
  have divides : a ∣ p * 2 := by
    rw [← factors.2.2.2]
    exact Nat.dvd_mul_right a b
  rcases primeA.dvd_mul.mp divides with dividesP | dividesTwo
  · rcases (Nat.dvd_prime prime).mp dividesP with one | equal
    · omega
    · exact equal
  · rcases (Nat.dvd_prime Nat.prime_two).mp dividesTwo with one | two <;> omega

/-- The larger output for a doubled prime occupies at least input length minus one. -/
theorem prime_double_execution_floor {M : Machine} {input : List Bool} {p steps : Nat}
    (canonical : Canonical input) (prime : Nat.Prime p)
    (decoded : decode input = p * 2) (execution : FactorExecution M input steps) :
    input.length - 1 ≤ steps := by
  obtain ⟨finish, run, _halt, factors⟩ := execution
  have larger : decode finish.left = p := ordered_factor_of_prime_double prime
    (by simpa only [decoded] using factors)
  have outputUpper := decode_lt_pow_length finish.left
  have inputUpper : decode input < 2 ^ (finish.left.length + 1) := by
    rw [decoded, Nat.pow_succ]
    rw [larger] at outputUpper
    omega
  have lower := canonical_lower_bound canonical
  have lengthBound : input.length - 1 < finish.left.length + 1 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lower.trans_lt inputUpper)
  have outputBound := runs_left_length_bound run
  simp only [initial, List.length_nil, Nat.zero_add] at outputBound
  omega

/-- At every admitted length, the doubled-prime witness forces at least b-1 steps. -/
theorem factorsWithin_strong_output_floor_every_length {M : Machine} {T : Nat → Nat}
    (correct : FactorsWithin M T) (bits : Nat) (large : 3 ≤ bits) :
    bits - 1 ≤ T bits := by
  obtain ⟨p, input, prime, _aboveTwo, admitted, length, decoded⟩ :=
    exists_admissible_prime_double_exact_length bits large
  obtain ⟨steps, finish, run, halt, factors, bounded⟩ :=
    correct input admitted.1 admitted.2
  have floor := prime_double_execution_floor admitted.1 prime decoded
    ⟨finish, run, halt, factors⟩
  simpa only [length] using floor.trans bounded

/-- Every certified envelope pays the output floor at every admitted length. -/
theorem factorsWithin_output_floor_every_length {M : Machine} {T : Nat → Nat}
    (correct : FactorsWithin M T) (bits : Nat) (large : 3 ≤ bits) :
    bits ≤ 2 * T bits := by
  obtain ⟨input, admitted, length⟩ := exists_admissible_exact_length bits large
  simpa only [length] using bound_has_linear_floor correct admitted.1 admitted.2

/-- A certified exact worst time has the same per-length explicit-output floor. -/
theorem worstTime_output_floor {M : Machine} {bits time : Nat}
    (worst : WorstTime M bits time) (large : 3 ≤ bits) : bits ≤ 2 * time := by
  obtain ⟨input, admitted, length⟩ := exists_admissible_exact_length bits large
  obtain ⟨steps, ⟨finish, run, _halt, factors⟩, bounded⟩ :=
    worst.1 input admitted length
  have floor := bit_length_le_twice_steps admitted.1 run factors.2.2.2
  omega

/-- Exact worst times inherit the stronger single-stream output floor. -/
theorem worstTime_strong_output_floor {M : Machine} {bits time : Nat}
    (worst : WorstTime M bits time) (large : 3 ≤ bits) : bits - 1 ≤ time := by
  obtain ⟨p, input, prime, _aboveTwo, admitted, length, decoded⟩ :=
    exists_admissible_prime_double_exact_length bits large
  obtain ⟨steps, execution, bounded⟩ := worst.1 input admitted length
  have floor := prime_double_execution_floor admitted.1 prime decoded execution
  simpa only [length] using floor.trans bounded

/-- Positive exact worst time is equivalent to an admitted input length. -/
theorem worstTime_positive_iff {M : Machine} {bits time : Nat}
    (worst : WorstTime M bits time) : 0 < time ↔ 3 ≤ bits := by
  constructor
  · intro positive
    by_contra small
    have empty : ¬ NonemptySize bits := by
      simpa only [nonemptySize_iff] using small
    have zero := (worstTime_zero_iff_empty worst).mpr empty
    omega
  · intro large
    exact worstTime_positive worst ((nonemptySize_iff bits).mpr large)

/-- The semantic exact worst-time function obeys the floor at every length. -/
theorem exactWorstTime_output_floor {M : Machine} (correct : Correct M)
    (bits : Nat) (large : 3 ≤ bits) :
    bits ≤ 2 * exactWorstTime M correct bits :=
  worstTime_output_floor (exactWorstTime_spec correct bits) large

/-- Every correct machine has worst-case time at least b-1 for each b ≥ 3. -/
theorem exactWorstTime_strong_output_floor {M : Machine} (correct : Correct M)
    (bits : Nat) (large : 3 ≤ bits) :
    bits - 1 ≤ exactWorstTime M correct bits :=
  worstTime_strong_output_floor (exactWorstTime_spec correct bits) large

/-- A correct machine has positive exact worst time at precisely the lengths ≥ 3. -/
theorem exactWorstTime_positive_iff {M : Machine} (correct : Correct M) (bits : Nat) :
    0 < exactWorstTime M correct bits ↔ 3 ≤ bits :=
  worstTime_positive_iff (exactWorstTime_spec correct bits)

/-- Zero exact worst time occurs only at the three empty sizes. -/
theorem exactWorstTime_zero_iff {M : Machine} (correct : Correct M) (bits : Nat) :
    exactWorstTime M correct bits = 0 ↔ bits < 3 := by
  rw [worstTime_zero_iff_empty (exactWorstTime_spec correct bits), nonemptySize_iff]
  omega

/-- At every length ≥ 3, the exact maximum is attained by an actual admitted run. -/
theorem exactWorstTime_attained_every_length {M : Machine} (correct : Correct M)
    (bits : Nat) (large : 3 ≤ bits) :
    ∃ input : List Bool, Admissible input ∧ input.length = bits ∧
      FactorExecution M input (exactWorstTime M correct bits) :=
  worstTime_attained (exactWorstTime_spec correct bits) ((nonemptySize_iff bits).mpr large)

end Research.ExactInputLengths

#print axioms Research.ExactInputLengths.semiprime_ge_six
#print axioms Research.ExactInputLengths.admissible_length_ge_three
#print axioms Research.ExactInputLengths.bitBand_length_unique
#print axioms Research.ExactInputLengths.canonical_length_of_bitBand
#print axioms Research.ExactInputLengths.prime_in_dyadic_band
#print axioms Research.ExactInputLengths.exists_prime_double_in_band
#print axioms Research.ExactInputLengths.exists_admissible_prime_double_exact_length
#print axioms Research.ExactInputLengths.exists_admissible_exact_length
#print axioms Research.ExactInputLengths.nonemptySize_iff
#print axioms Research.ExactInputLengths.step_left_length_bound
#print axioms Research.ExactInputLengths.runs_left_length_bound
#print axioms Research.ExactInputLengths.ordered_factor_of_prime_double
#print axioms Research.ExactInputLengths.prime_double_execution_floor
#print axioms Research.ExactInputLengths.factorsWithin_strong_output_floor_every_length
#print axioms Research.ExactInputLengths.factorsWithin_output_floor_every_length
#print axioms Research.ExactInputLengths.worstTime_output_floor
#print axioms Research.ExactInputLengths.worstTime_strong_output_floor
#print axioms Research.ExactInputLengths.worstTime_positive_iff
#print axioms Research.ExactInputLengths.exactWorstTime_output_floor
#print axioms Research.ExactInputLengths.exactWorstTime_strong_output_floor
#print axioms Research.ExactInputLengths.exactWorstTime_positive_iff
#print axioms Research.ExactInputLengths.exactWorstTime_zero_iff
#print axioms Research.ExactInputLengths.exactWorstTime_attained_every_length

import Research.UnboundedInputs
import Mathlib.NumberTheory.Bertrand

/-! # Bit lengths of products of two distinct primes

By Dom the Developer. The admitted machine inputs include products with factor 2.
-/
namespace Research.AdmissibleSizes

open RSAMap.MachineModel RSAMap.ExecutionComparison

private theorem nonempty_of_band {bits : Nat} (N : Nat) (positive : 0 < N)
    (semiprime : Semiprime N) (band : BitBand bits N) : NonemptySize bits := by
  obtain ⟨input, canonical, decoded⟩ :=
    Research.UnboundedInputs.exists_canonical_encoding N positive
  refine ⟨input, ⟨canonical, ?_⟩, ?_⟩
  · rw [decoded]
    exact semiprime
  · obtain ⟨_, lower, upper⟩ := band
    have left := canonical_lower_bound canonical
    have right := decode_lt_pow_length input
    rw [decoded] at left right
    by_cases short : input.length < bits
    · have bound : (2 : Nat) ^ input.length ≤ 2 ^ (bits - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · by_contra different
      have bound : (2 : Nat) ^ bits ≤ 2 ^ (input.length - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega

theorem nonemptySize_iff_three_le (bits : Nat) : NonemptySize bits ↔ 3 ≤ bits := by
  constructor
  · rintro ⟨input, admitted, length⟩
    obtain ⟨p, q, pp, pq, _, product⟩ :=
      (Research.PrimeBridge.semiprime_iff _).mp admitted.2
    have lower : 4 ≤ p * q := Nat.mul_le_mul pp.two_le pq.two_le
    have upper := decode_lt_pow_length input
    rw [length] at upper
    by_contra small
    have powers : (2 : Nat) ^ bits ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro large
    by_cases three : bits = 3
    · subst bits
      apply nonempty_of_band 6 (by decide)
      · exact (Research.PrimeBridge.semiprime_iff 6).mpr
          ⟨3, 2, by decide, by decide, by decide, rfl⟩
      · exact ⟨by decide, by decide, by decide⟩
    · let k := bits - 4
      have size : bits = k + 4 := by dsimp [k]; omega
      rw [size]
      have four : 4 ≤ (2 : Nat) ^ (k + 2) :=
        (show (2 : Nat)^2 ≤ 2^(k+2) from
          Nat.pow_le_pow_right (by decide) (show 2 ≤ k+2 by omega))
      obtain ⟨p, prime, above, below⟩ :=
        Nat.exists_prime_lt_and_le_two_mul (2 ^ (k + 2) - 1) (by omega)
      have threePow : (2 : Nat) ^ (k + 3) = 2 ^ (k + 2) * 2 := pow_succ _ _
      have fourPow : (2 : Nat) ^ (k + 4) = 2 ^ (k + 3) * 2 := pow_succ _ _
      apply nonempty_of_band (p * 2) (by omega)
      · exact (Research.PrimeBridge.semiprime_iff _).mpr
          ⟨p, 2, prime, Nat.prime_two, by omega, rfl⟩
      · refine ⟨by omega, ?_, ?_⟩
        · change 2 ^ (k + 3) ≤ p * 2
          omega
        · omega

theorem output_floor_at_every_size {M : Machine} {T : Nat → Nat}
    (correct : FactorsWithin M T) {bits : Nat} (large : 3 ≤ bits) : bits ≤ 2 * T bits := by
  obtain ⟨input, admitted, rfl⟩ := (nonemptySize_iff_three_le bits).mpr large
  exact bound_has_linear_floor correct admitted.1 admitted.2

end Research.AdmissibleSizes

#print axioms Research.AdmissibleSizes.nonemptySize_iff_three_le
#print axioms Research.AdmissibleSizes.output_floor_at_every_size

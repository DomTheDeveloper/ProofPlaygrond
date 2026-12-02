import RSAMap.ExecutionComparison
import Mathlib.Data.Nat.Prime.Basic

/-!
# Connecting the machine promise to Mathlib primality

Author: Dom the Developer

The earlier Std-only machine model defines primality by its divisors. Mathlib's
`Nat.prime_def` identifies exactly the same property. These lemmas transport
correctness predicates; they do not implement primality testing, factor recovery,
or any machine-time reduction.
-/

namespace Research.PrimeBridge

open RSAMap.MachineModel RSAMap.ExecutionComparison

theorem prime_iff_natPrime (p : Nat) :
    RSAMap.MachineModel.Prime p ↔ Nat.Prime p :=
  Nat.prime_def.symm

theorem orderedFactors_iff (N p q : Nat) :
    OrderedFactors N p q ↔
      Nat.Prime p ∧ Nat.Prime q ∧ q < p ∧ p * q = N := by
  simp only [OrderedFactors, prime_iff_natPrime]

theorem semiprime_iff (N : Nat) :
    Semiprime N ↔ ∃ p q : Nat,
      Nat.Prime p ∧ Nat.Prime q ∧ q < p ∧ p * q = N := by
  simp only [Semiprime, orderedFactors_iff]

theorem admissible_iff (input : List Bool) :
    Admissible input ↔ Canonical input ∧ ∃ p q : Nat,
      Nat.Prime p ∧ Nat.Prime q ∧ q < p ∧ p * q = decode input := by
  simp only [Admissible, semiprime_iff]

end Research.PrimeBridge

#print axioms Research.PrimeBridge.prime_iff_natPrime
#print axioms Research.PrimeBridge.orderedFactors_iff
#print axioms Research.PrimeBridge.semiprime_iff
#print axioms Research.PrimeBridge.admissible_iff

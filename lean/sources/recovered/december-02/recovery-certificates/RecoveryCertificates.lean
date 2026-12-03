import Std

/-!
# Exact factor certificates and necessary modular conditions

This module is independent of a search implementation. A checked factor pair
certifies a nontrivial integer decomposition, without asserting primality of
either factor. A modular filter is a necessary condition for a supplied square
witness. It has no false negatives for that equation; it may have false positives.

All arithmetic is exact over `Nat`. The equation `a*a = k*n + b*b` avoids any
implicit truncated-subtraction premise. No theorem gives a search-time bound,
guarantees that a bounded search contains a witness, or proves a speedup.
-/

namespace RecoveryCertificates

def FactorPair (n p q : Nat) : Prop := 1 < p ∧ 1 < q ∧ p * q = n

def checkFactor (n p q : Nat) : Bool := decide (1 < p ∧ 1 < q ∧ p * q = n)

theorem checkFactor_iff (n p q : Nat) :
    checkFactor n p q = true ↔ FactorPair n p q := by
  simp [checkFactor, FactorPair]

/-- An accepted pair gives two proper divisors, without a primality claim. -/
theorem checkFactor_sound (n p q : Nat) (accepted : checkFactor n p q = true) :
    1 < p ∧ p < n ∧ p ∣ n ∧ 1 < q ∧ q < n ∧ q ∣ n := by
  rcases (checkFactor_iff n p q).mp accepted with ⟨hp, hq, product⟩
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have pless : p < n := by
    rw [← product]
    simpa using Nat.mul_lt_mul_of_pos_left hq hp0
  have qless : q < n := by
    rw [← product]
    simpa using Nat.mul_lt_mul_of_pos_right hp hq0
  refine ⟨hp, pless, ?_, hq, qless, ?_⟩
  · exact ⟨q, product.symm⟩
  · exact ⟨p, by simpa [Nat.mul_comm] using product.symm⟩

def SquareWitness (n k a b : Nat) : Prop := a * a = k * n + b * b

/-- Exact finite necessary-condition test for a square witness modulo `m`. -/
def residuePass (m n k a : Nat) : Bool :=
  (List.range m).any (fun r => decide (a * a % m = (k * n + r * r) % m))

/-- Every integer witness passes every positive-modulus test. -/
theorem witness_passes_residue (m n k a b : Nat) (positive : 0 < m)
    (witness : SquareWitness n k a b) : residuePass m n k a = true := by
  simp only [residuePass, List.any_eq_true, decide_eq_true_eq, List.mem_range]
  refine ⟨b % m, Nat.mod_lt b positive, ?_⟩
  calc
    a * a % m = (k * n + b * b) % m := congrArg (fun x => x % m) witness
    _ = (k * n + (b % m) * (b % m)) % m := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

/-- A failed necessary condition excludes every square witness at this `a`. -/
theorem residue_rejection_excludes_witness (m n k a : Nat) (positive : 0 < m)
    (rejected : residuePass m n k a = false) :
    ∀ b, ¬ SquareWitness n k a b := by
  intro b witness
  have passed := witness_passes_residue m n k a b positive witness
  rw [rejected] at passed
  contradiction

def passesAll (moduli : List Nat) (n k a : Nat) : Bool :=
  moduli.all (fun m => residuePass m n k a)

/-- Arbitrary finite conjunctions preserve every witness when moduli are positive. -/
theorem witness_passes_all (moduli : List Nat) (n k a b : Nat)
    (positive : ∀ m ∈ moduli, 0 < m) (witness : SquareWitness n k a b) :
    passesAll moduli n k a = true := by
  simp only [passesAll, List.all_eq_true]
  intro m member
  exact witness_passes_residue m n k a b (positive m member) witness

/-- Membership depends only on the residue of the tested coordinate. -/
theorem residuePass_periodic (m n k a : Nat) :
    residuePass m n k (a % m) = residuePass m n k a := by
  simp only [residuePass]
  congr 1
  funext r
  simp only [Nat.mul_mod, Nat.mod_mod]

def allowedResidues (m n k : Nat) : List Nat :=
  (List.range m).filter (fun r => residuePass m n k r)

/-- Materializing one period also preserves the residue of every exact witness. -/
theorem witness_mem_allowedResidues (m n k a b : Nat) (positive : 0 < m)
    (witness : SquareWitness n k a b) : a % m ∈ allowedResidues m n k := by
  simp only [allowedResidues, List.mem_filter, List.mem_range]
  refine ⟨Nat.mod_lt a positive, ?_⟩
  rw [residuePass_periodic]
  exact witness_passes_residue m n k a b positive witness

end RecoveryCertificates

#print axioms RecoveryCertificates.checkFactor_iff
#print axioms RecoveryCertificates.checkFactor_sound
#print axioms RecoveryCertificates.witness_passes_residue
#print axioms RecoveryCertificates.residue_rejection_excludes_witness
#print axioms RecoveryCertificates.witness_passes_all
#print axioms RecoveryCertificates.residuePass_periodic
#print axioms RecoveryCertificates.witness_mem_allowedResidues

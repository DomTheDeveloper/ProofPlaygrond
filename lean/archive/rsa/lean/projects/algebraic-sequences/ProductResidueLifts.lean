import ProductResidues

/-!
# Conditional positive lifts of the product-only XOR identity

Public byline: Dom the Developer.

These theorems hold for arbitrary odd natural operands. The first lift
identifies four low XOR bits when the product is 3 or 5 modulo 8. The
second identifies five low XOR bits when the product is 3 or 13 modulo 16.
The final two statements derive operand oddness from the product condition.

Neither lift is asserted for all odd product residues. No primality,
operand-width, graph construction, or factor-recovery theorem is claimed.
The proofs enumerate the finite odd residue classes and are checked by
Lean's kernel; they do not use native_decide or added axioms.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace DomTheDeveloper.ProductResidueLifts

theorem odd_mod_sixteen_cases (n : Nat) (hn : n % 2 = 1) :
    n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨
    n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13 ∨ n % 16 = 15 := by
  omega

theorem odd_mod_thirtytwo_cases (n : Nat) (hn : n % 2 = 1) :
    n % 32 = 1 ∨ n % 32 = 3 ∨ n % 32 = 5 ∨ n % 32 = 7 ∨
    n % 32 = 9 ∨ n % 32 = 11 ∨ n % 32 = 13 ∨ n % 32 = 15 ∨
    n % 32 = 17 ∨ n % 32 = 19 ∨ n % 32 = 21 ∨ n % 32 = 23 ∨
    n % 32 = 25 ∨ n % 32 = 27 ∨ n % 32 = 29 ∨ n % 32 = 31 := by
  omega

theorem xor_residues_sixteen_of_product_mod_eight (p q : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1)
    (h : (p * q) % 8 = 3 ∨ (p * q) % 8 = 5) :
    (p % 16) ^^^ (q % 16) = (p * q) % 16 - 1 := by
  have hp8 : p % 8 = (p % 16) % 8 := by omega
  have hq8 : q % 8 = (q % 16) % 8 := by omega
  rw [Nat.mul_mod, hp8, hq8] at h
  rw [Nat.mul_mod]
  rcases odd_mod_sixteen_cases p hp with hp16 | hp16 | hp16 | hp16 |
    hp16 | hp16 | hp16 | hp16 <;>
    rcases odd_mod_sixteen_cases q hq with hq16 | hq16 | hq16 | hq16 |
      hq16 | hq16 | hq16 | hq16 <;>
    simp_all

theorem xor_mod_sixteen_of_product_mod_eight (p q : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1)
    (h : (p * q) % 8 = 3 ∨ (p * q) % 8 = 5) :
    (p ^^^ q) % 16 = (p * q) % 16 - 1 := by
  have hmod : (p ^^^ q) % 16 = (p % 16) ^^^ (q % 16) := by
    simpa using (Nat.xor_mod_two_pow (a := p) (b := q) (n := 4))
  rw [hmod]
  exact xor_residues_sixteen_of_product_mod_eight p q hp hq h

theorem xor_residues_thirtytwo_of_product_mod_sixteen (p q : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1)
    (h : (p * q) % 16 = 3 ∨ (p * q) % 16 = 13) :
    (p % 32) ^^^ (q % 32) = (p * q) % 32 - 1 := by
  have hp16 : p % 16 = (p % 32) % 16 := by omega
  have hq16 : q % 16 = (q % 32) % 16 := by omega
  rw [Nat.mul_mod, hp16, hq16] at h
  rw [Nat.mul_mod]
  rcases odd_mod_thirtytwo_cases p hp with hp32 | hp32 | hp32 | hp32 |
    hp32 | hp32 | hp32 | hp32 | hp32 | hp32 | hp32 | hp32 |
    hp32 | hp32 | hp32 | hp32 <;>
    rcases odd_mod_thirtytwo_cases q hq with hq32 | hq32 | hq32 | hq32 |
      hq32 | hq32 | hq32 | hq32 | hq32 | hq32 | hq32 | hq32 |
      hq32 | hq32 | hq32 | hq32 <;>
    simp_all

theorem xor_mod_thirtytwo_of_product_mod_sixteen (p q : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1)
    (h : (p * q) % 16 = 3 ∨ (p * q) % 16 = 13) :
    (p ^^^ q) % 32 = (p * q) % 32 - 1 := by
  have hmod : (p ^^^ q) % 32 = (p % 32) ^^^ (q % 32) := by
    simpa using (Nat.xor_mod_two_pow (a := p) (b := q) (n := 5))
  rw [hmod]
  exact xor_residues_thirtytwo_of_product_mod_sixteen p q hp hq h

theorem xor_mod_sixteen_from_product_residue (p q : Nat)
    (h : (p * q) % 8 = 3 ∨ (p * q) % 8 = 5) :
    (p ^^^ q) % 16 = (p * q) % 16 - 1 := by
  have hodd : (p * q) % 2 = 1 := by rcases h with h | h <;> omega
  obtain ⟨hp, hq⟩ := (ProductResidues.product_odd_iff p q).mp hodd
  exact xor_mod_sixteen_of_product_mod_eight p q hp hq h

theorem xor_mod_thirtytwo_from_product_residue (p q : Nat)
    (h : (p * q) % 16 = 3 ∨ (p * q) % 16 = 13) :
    (p ^^^ q) % 32 = (p * q) % 32 - 1 := by
  have hodd : (p * q) % 2 = 1 := by rcases h with h | h <;> omega
  obtain ⟨hp, hq⟩ := (ProductResidues.product_odd_iff p q).mp hodd
  exact xor_mod_thirtytwo_of_product_mod_sixteen p q hp hq h

end DomTheDeveloper.ProductResidueLifts

#print axioms DomTheDeveloper.ProductResidueLifts.odd_mod_sixteen_cases
#print axioms DomTheDeveloper.ProductResidueLifts.odd_mod_thirtytwo_cases
#print axioms DomTheDeveloper.ProductResidueLifts.xor_residues_sixteen_of_product_mod_eight
#print axioms DomTheDeveloper.ProductResidueLifts.xor_mod_sixteen_of_product_mod_eight
#print axioms DomTheDeveloper.ProductResidueLifts.xor_residues_thirtytwo_of_product_mod_sixteen
#print axioms DomTheDeveloper.ProductResidueLifts.xor_mod_thirtytwo_of_product_mod_sixteen
#print axioms DomTheDeveloper.ProductResidueLifts.xor_mod_sixteen_from_product_residue
#print axioms DomTheDeveloper.ProductResidueLifts.xor_mod_thirtytwo_from_product_residue

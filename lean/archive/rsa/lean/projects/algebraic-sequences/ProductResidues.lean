import Std

/-!
# Product residues constrain the low residues of both operands

Public byline: Dom the Developer.

These are general theorems about natural numbers, with no primality or
bit-width assumptions. The three equivalences assume that both operands
are odd, as does the identity relating their low three XOR bits to the
product residue. The final three implications also derive oddness from
the given product residue, so their only hypothesis is that residue.

These results constrain unknown operands without selecting their values.
They do not formalize bit positions, graph joining layers, construction
of factor labels, or any factor-recovery algorithm.
-/

set_option autoImplicit false

namespace DomTheDeveloper.ProductResidues

theorem odd_mod_four_cases (n : Nat) (hn : n % 2 = 1) :
    n % 4 = 1 ∨ n % 4 = 3 := by
  omega

theorem odd_mod_eight_cases (n : Nat) (hn : n % 2 = 1) :
    n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by
  omega

theorem product_odd_iff (p q : Nat) :
    (p * q) % 2 = 1 ↔ p % 2 = 1 ∧ q % 2 = 1 := by
  have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rw [Nat.mul_mod]
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp [hp, hq]

theorem product_mod_four_eq_three_iff (p q : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1) :
    (p * q) % 4 = 3 ↔ p % 4 ≠ q % 4 := by
  rw [Nat.mul_mod]
  rcases odd_mod_four_cases p hp with hp4 | hp4 <;>
    rcases odd_mod_four_cases q hq with hq4 | hq4 <;>
    simp [hp4, hq4]

theorem product_mod_eight_eq_five_iff (p q : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1) :
    (p * q) % 8 = 5 ↔ p % 4 = q % 4 ∧ p % 8 ≠ q % 8 := by
  have hp4 : p % 4 = (p % 8) % 4 := by omega
  have hq4 : q % 4 = (q % 8) % 4 := by omega
  rw [Nat.mul_mod, hp4, hq4]
  rcases odd_mod_eight_cases p hp with hp8 | hp8 | hp8 | hp8 <;>
    rcases odd_mod_eight_cases q hq with hq8 | hq8 | hq8 | hq8 <;>
    simp [hp8, hq8]

theorem product_mod_eight_eq_one_iff (p q : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1) :
    (p * q) % 8 = 1 ↔ p % 8 = q % 8 := by
  rw [Nat.mul_mod]
  rcases odd_mod_eight_cases p hp with hp8 | hp8 | hp8 | hp8 <;>
    rcases odd_mod_eight_cases q hq with hq8 | hq8 | hq8 | hq8 <;>
    simp [hp8, hq8]

theorem xor_residues_eight_eq_product_residue_sub_one (p q : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1) :
    (p % 8) ^^^ (q % 8) = (p * q) % 8 - 1 := by
  rw [Nat.mul_mod]
  rcases odd_mod_eight_cases p hp with hp8 | hp8 | hp8 | hp8 <;>
    rcases odd_mod_eight_cases q hq with hq8 | hq8 | hq8 | hq8 <;>
    simp [hp8, hq8]

theorem xor_mod_eight_eq_product_residue_sub_one (p q : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1) :
    (p ^^^ q) % 8 = (p * q) % 8 - 1 := by
  have hmod : (p ^^^ q) % 8 = (p % 8) ^^^ (q % 8) := by
    simpa using (Nat.xor_mod_two_pow (a := p) (b := q) (n := 3))
  rw [hmod]
  exact xor_residues_eight_eq_product_residue_sub_one p q hp hq

theorem residues_of_product_mod_four_eq_three (p q : Nat)
    (h : (p * q) % 4 = 3) :
    p % 2 = 1 ∧ q % 2 = 1 ∧ p % 4 ≠ q % 4 := by
  have hodd : (p * q) % 2 = 1 := by omega
  obtain ⟨hp, hq⟩ := (product_odd_iff p q).mp hodd
  exact ⟨hp, hq, (product_mod_four_eq_three_iff p q hp hq).mp h⟩

theorem residues_of_product_mod_eight_eq_five (p q : Nat)
    (h : (p * q) % 8 = 5) :
    p % 2 = 1 ∧ q % 2 = 1 ∧ p % 4 = q % 4 ∧ p % 8 ≠ q % 8 := by
  have hodd : (p * q) % 2 = 1 := by omega
  obtain ⟨hp, hq⟩ := (product_odd_iff p q).mp hodd
  exact ⟨hp, hq, (product_mod_eight_eq_five_iff p q hp hq).mp h⟩

theorem residues_of_product_mod_eight_eq_one (p q : Nat)
    (h : (p * q) % 8 = 1) :
    p % 2 = 1 ∧ q % 2 = 1 ∧ p % 8 = q % 8 := by
  have hodd : (p * q) % 2 = 1 := by omega
  obtain ⟨hp, hq⟩ := (product_odd_iff p q).mp hodd
  exact ⟨hp, hq, (product_mod_eight_eq_one_iff p q hp hq).mp h⟩

end DomTheDeveloper.ProductResidues

#print axioms DomTheDeveloper.ProductResidues.odd_mod_four_cases
#print axioms DomTheDeveloper.ProductResidues.odd_mod_eight_cases
#print axioms DomTheDeveloper.ProductResidues.product_odd_iff
#print axioms DomTheDeveloper.ProductResidues.product_mod_four_eq_three_iff
#print axioms DomTheDeveloper.ProductResidues.product_mod_eight_eq_five_iff
#print axioms DomTheDeveloper.ProductResidues.product_mod_eight_eq_one_iff
#print axioms DomTheDeveloper.ProductResidues.xor_residues_eight_eq_product_residue_sub_one
#print axioms DomTheDeveloper.ProductResidues.xor_mod_eight_eq_product_residue_sub_one
#print axioms DomTheDeveloper.ProductResidues.residues_of_product_mod_four_eq_three
#print axioms DomTheDeveloper.ProductResidues.residues_of_product_mod_eight_eq_five
#print axioms DomTheDeveloper.ProductResidues.residues_of_product_mod_eight_eq_one

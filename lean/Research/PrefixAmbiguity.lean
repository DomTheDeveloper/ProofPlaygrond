import Mathlib.Data.Nat.Prime.Defs

/-!
# Ambiguous next bits of ordered prime factors

By Dom the Developer.

Bit positions start at zero. Both experiments expose every factor bit except bit 4.
The first exposes the low six product bits. The second exposes every product bit
outside positions 7 and 8.
-/

namespace Research.PrefixAmbiguity

/-- Ordered seven-bit prime factors with a `b`-bit product. -/
def Admissible (b p q : Nat) : Prop :=
  p.Prime ∧ q.Prime ∧ 64 ≤ q ∧ q < p ∧ p < 128 ∧
  2 ^ (b - 1) ≤ p * q ∧ p * q < 2 ^ b

/-- Bits above and below position 4. -/
def factorView (n : Nat) : Nat × Nat := (n / 32, n % 16)

def factorBits (p q : Nat) : Nat × Nat := ((p / 16) % 2, (q / 16) % 2)

/-- Bits above and below positions 7 and 8. -/
def productView (n : Nat) : Nat × Nat := (n / 512, n % 128)

theorem conversation_witness :
    Admissible 13 73 67 ∧ Admissible 13 89 83 ∧
    73 * 67 = 4891 ∧ 89 * 83 = 7387 ∧
    factorView 73 = factorView 89 ∧ factorView 67 = factorView 83 ∧
    4891 % 64 = 27 ∧ 7387 % 64 = 27 ∧
    factorBits 73 67 = (0, 0) ∧ factorBits 89 83 = (1, 1) := by
  unfold Admissible
  decide

theorem no_six_bit_decoder :
    ¬ ∃ f : ((Nat × Nat) × (Nat × Nat) × Nat) → Nat × Nat,
      ∀ p q, Admissible 13 p q →
        f (factorView p, factorView q, (p * q) % 64) = factorBits p q := by
  rintro ⟨f, hf⟩
  have h₁ := hf 73 67 conversation_witness.1
  have h₂ := hf 89 83 conversation_witness.2.1
  change f ((2, 9), (2, 3), 27) = (0, 0) at h₁
  change f ((2, 9), (2, 3), 27) = (1, 1) at h₂
  exact (by decide : (0, 0) ≠ ((1, 1) : Nat × Nat)) (h₁.symm.trans h₂)

theorem two_hidden_product_bits_witness :
    Admissible 14 113 73 ∧ Admissible 14 97 89 ∧
    113 * 73 = 8249 ∧ 97 * 89 = 8633 ∧
    factorView 113 = factorView 97 ∧ factorView 73 = factorView 89 ∧
    productView 8249 = productView 8633 ∧
    factorBits 113 73 = (1, 0) ∧ factorBits 97 89 = (0, 1) := by
  unfold Admissible
  decide

/-- Revealing twelve of the fourteen product bits still permits both orientations. -/
theorem no_decoder_with_two_hidden_product_bits :
    ¬ ∃ f : ((Nat × Nat) × (Nat × Nat) × (Nat × Nat)) → Nat × Nat,
      ∀ p q, Admissible 14 p q →
        f (factorView p, factorView q, productView (p * q)) = factorBits p q := by
  rintro ⟨f, hf⟩
  have h₁ := hf 113 73 two_hidden_product_bits_witness.1
  have h₂ := hf 97 89 two_hidden_product_bits_witness.2.1
  change f ((3, 1), (2, 9), (16, 57)) = (1, 0) at h₁
  change f ((3, 1), (2, 9), (16, 57)) = (0, 1) at h₂
  exact (by decide : (1, 0) ≠ ((0, 1) : Nat × Nat)) (h₁.symm.trans h₂)

#print axioms conversation_witness
#print axioms no_six_bit_decoder
#print axioms two_hidden_product_bits_witness
#print axioms no_decoder_with_two_hidden_product_bits

end Research.PrefixAmbiguity

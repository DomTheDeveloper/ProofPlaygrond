module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# A cheap character whose order is three

In the field Z/7Z the map a ↦ a² is a multiplicative character with nonzero
values in the order-three subgroup {1, 2, 4}.  Identifying 2 with a complex cube
root of unity gives the usual cubic Dirichlet character.  Computing this map
requires only reduction modulo 7 and one multiplication, independently of any
factorization of the input.  No bit-complexity model is formalized here.
-/

@[expose] public section

namespace Crossings

/-- An order-three finite-field-valued character, extended by zero at multiples of 7. -/
def cubicCharacter (a : ℕ) : ZMod 7 := (a : ZMod 7) ^ 2

theorem cubic_character_product (p q : ℕ) :
    cubicCharacter (p * q) = cubicCharacter p * cubicCharacter q := by
  simp [cubicCharacter, mul_pow]

theorem cubic_character_depends_on_residue (a : ℕ) :
    cubicCharacter (a % 7) = cubicCharacter a := by
  simp [cubicCharacter]

/-- All nonzero character values are third roots of unity. -/
theorem cubic_character_cube (a : ℕ) (ha : (a : ZMod 7) ≠ 0) :
    cubicCharacter a ^ 3 = 1 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa [cubicCharacter, ← pow_mul] using ZMod.pow_card_sub_one_eq_one ha

/-- The character is genuinely nonquadratic: its value at 3 does not square to 1. -/
theorem cubic_character_not_quadratic : cubicCharacter 3 ^ 2 ≠ 1 := by
  decide

theorem cubic_character_table :
    cubicCharacter 0 = 0 ∧ cubicCharacter 1 = 1 ∧ cubicCharacter 2 = 4 ∧
    cubicCharacter 3 = 2 ∧ cubicCharacter 4 = 2 ∧ cubicCharacter 5 = 4 ∧
    cubicCharacter 6 = 1 := by
  decide

end Crossings

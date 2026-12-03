import Std

/-!
# Elementary XOR transport identities

Public byline: Dom the Developer.

These lemmas concern supplied natural-number bit words and supplied masks.
They do not construct unknown arithmetic labels from a product, and do not
formalize the full two-path graph classification.
-/

set_option autoImplicit false

namespace DomTheDeveloper.GraphTransport

theorem xor_involutive (x mask : Nat) : (x ^^^ mask) ^^^ mask = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xor_left_self (x y : Nat) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor_injective (mask x y : Nat) (h : x ^^^ mask = y ^^^ mask) :
    x = y := by
  have h' := congrArg (fun z : Nat => z ^^^ mask) h
  simpa only [xor_involutive] using h'

theorem xor_rectangle (a b c d : Nat) :
    (a ^^^ b = c ^^^ d) ↔ (a ^^^ c = b ^^^ d) := by
  constructor
  all_goals
    intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hb := congrArg (fun n : Nat => n.testBit i) h
    simp only [Nat.testBit_xor] at hb ⊢
    cases ha : a.testBit i <;> cases hc : c.testBit i <;>
      cases hd : d.testBit i <;> cases he : b.testBit i <;> simp_all

theorem common_mask_iff (p q p' q' : Nat) :
    (p ^^^ p' = q ^^^ q') ↔ (p ^^^ q = p' ^^^ q') := by
  exact xor_rectangle p p' q q'

theorem shared_mask_exists_iff (p q p' q' : Nat) :
    (∃ mask : Nat, p ^^^ mask = p' ∧ q ^^^ mask = q') ↔
      p ^^^ q = p' ^^^ q' := by
  constructor
  · intro h
    obtain ⟨mask, hp, hq⟩ := h
    apply (common_mask_iff p q p' q').mp
    rw [← hp, ← hq, xor_left_self, xor_left_self]
  · intro h
    have hm : p ^^^ p' = q ^^^ q' := (common_mask_iff p q p' q').mpr h
    refine ⟨p ^^^ p', xor_left_self p p', ?_⟩
    rw [hm, xor_left_self]

theorem xor_preserves_bit_bound (p mask b : Nat)
    (hp : p < 2 ^ b) (hm : mask < 2 ^ b) : p ^^^ mask < 2 ^ b := by
  exact Nat.xor_lt_two_pow hp hm

end DomTheDeveloper.GraphTransport

#print axioms DomTheDeveloper.GraphTransport.xor_involutive
#print axioms DomTheDeveloper.GraphTransport.xor_left_self
#print axioms DomTheDeveloper.GraphTransport.xor_injective
#print axioms DomTheDeveloper.GraphTransport.xor_rectangle
#print axioms DomTheDeveloper.GraphTransport.common_mask_iff
#print axioms DomTheDeveloper.GraphTransport.shared_mask_exists_iff
#print axioms DomTheDeveloper.GraphTransport.xor_preserves_bit_bound

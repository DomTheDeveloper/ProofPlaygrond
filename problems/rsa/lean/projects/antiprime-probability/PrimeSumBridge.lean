import SumCRT
import SumSieve

/-! Cardinal agreement of the finite sum image and the Chinese remainder formulation. -/
namespace Antiprime.ModularSieve

/-- The CRT sieve's subtype has exactly the explicit prime-modulus count. -/
theorem prime_allowed_sum_card (p N : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hc : (N : ZMod p) ≠ 0) :
    2 * (Nat.card (AllowedSum (ZMod p) (N : ZMod p)) : ℤ) = (p : ℤ) + legendreSym p N := by
  let e : ↥(sumSieve (N : ZMod p)) ≃ AllowedSum (ZMod p) (N : ZMod p) :=
    { toFun := fun x => ⟨x.val,(mem_sumSieve_iff hc).mp x.property⟩
      invFun := fun x => ⟨x.val,(mem_sumSieve_iff hc).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact prime_sum_card p N hp hc

end Antiprime.ModularSieve

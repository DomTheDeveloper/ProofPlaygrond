import FactoringLean.Combined
import FactoringLean.Checks
import Mathlib.Tactic.NormNum.Prime

namespace FactoringLean.Lehman

/-- All four primitive directions can occur for a single balanced prime product. -/
theorem four_attained : (primitives 8009 4271 9).card = 4 := by
  let S : Finset (ℕ × ℕ) := {(2,1),(13,7),(15,8),(17,9)}
  have hcard : S.card = 4 := by decide
  have hsub : S ⊆ primitives 8009 4271 9 := by
    simp only [S,Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_primitives]
    unfold PairOK Band
    decide +kernel
  apply Nat.le_antisymm (at_most_four (p:=8009) (q:=4271) (Q:=9) (by decide) (by decide) (by decide))
  calc 4 = S.card := hcard.symm
       _ ≤ _ := Finset.card_le_card hsub

theorem sharp_input : 8009*4271=(34206439 : ℕ) ∧ Nat.Prime 8009 ∧ Nat.Prime 4271 ∧
    (2*9 : ℕ)^6 ≤ 34206439 ∧ 34206439 < (2*(9+1) : ℕ)^6 := by norm_num

end FactoringLean.Lehman

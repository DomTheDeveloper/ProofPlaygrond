import RSA.ProductHulls
import RSA.PrefixScores
import RSA.Sawtooth
import RSA.Questions
namespace RSA.FiniteEvidence
theorem small_row_witness : 43*47 < 53*43 ∧ 53*43 < 47*53 ∧
    43*47 < 61*37 ∧ 61*37 < 47*53 ∧ 53 < 59 ∧ 59 < 61 := by decide
def cellHits (left right : Nat) (chooseRight : Bool) : Nat := if chooseRight then right else left
theorem cell_upper (a b : Nat) (choice : Bool) : cellHits a b choice ≤ max a b := by
  cases choice
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _
theorem cell_optimal (a b : Nat) : cellHits a b (decide (a < b)) = max a b := by
  by_cases h : a < b <;> simp [cellHits, h] <;> omega
theorem exact_rule_needs_constant_fibers {α β γ : Type}
    (obs : α → β) (label : α → γ) (guess : β → γ)
    (exactRule : ∀ a, guess (obs a) = label a) : RSA.Questions.ObservationDetermines obs label := by
  intro a b h
  exact (exactRule a).symm.trans ((congrArg guess h).trans (exactRule b))
theorem public_prime_and :
    let bit26 := fun q : Nat => RSA.ProductHulls.bit (30073815041*q) 26
    (bit26 65537,bit26 5,bit26 32833,bit26 16453) = (0,0,0,1) := by decide
theorem different_heads {α : Type} {a b : α} (ha : a ≠ b) (xs ys : List α) :
    a::xs ≠ b::ys := by
  intro eq
  exact ha (List.cons.inj eq).1
theorem exponent_collision :
    (2 + 5) % 16 = (10 + 13) % 16 ∧ (2 ^^^ 5 : Nat) = (10 ^^^ 13) ∧ 5 < 8 ∧ 8 ≤ 13 := by decide
end RSA.FiniteEvidence

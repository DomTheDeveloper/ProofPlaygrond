import Research.ContractionMixedBound
import Research.ContractionRigidity

/-!
# Sharp integer penalties for mixed pieces

Author: Dom the Developer

The all-size mixing inequality forces an integer budget at least two greater
than the support cardinality. For cardinality at least nine the excess is at
least three. Hence a full cover with fewer than t+1 pieces has aggregate budget
at least 2^t+2. The uniform extra two is attained by a one-piece cover at t=1.
These statements concern the numerical support model and its integer budgets.
-/

namespace Research.ContractionIntegerGap

open Finset Research.ContractionCover Research.ContractionBudget
  Research.ContractionMixedBound Research.ContractionRigidity

private theorem mixed_budget_coefficient (t : ℕ)
    (support : Finset (Finset (Fin t))) (r : ℕ)
    (mixed : ∃ A ∈ support, ∃ B ∈ support, A.card ≠ B.card)
    (cap : dimensionProduct t support ≤ 448 ^ t * r ^ 2) :
    7 * support.card ^ 2 + 36 * (support.card - 1) ≤ 7 * r ^ 2 := by
  apply Nat.le_of_mul_le_mul_left (c := 448 ^ t) _ (Nat.pow_pos (by decide))
  calc
    448 ^ t * (7 * support.card ^ 2 + 36 * (support.card - 1)) ≤
        7 * dimensionProduct t support := mixed_dimension_bound_of_exists t support mixed
    _ ≤ 7 * (448 ^ t * r ^ 2) := Nat.mul_le_mul_left 7 cap
    _ = 448 ^ t * (7 * r ^ 2) := by ring

/-- Every mixed support needs at least two extra integer budget units. -/
theorem mixed_budget_gap_two (t : ℕ) (support : Finset (Finset (Fin t))) (r : ℕ)
    (mixed : ∃ A ∈ support, ∃ B ∈ support, A.card ≠ B.card)
    (cap : dimensionProduct t support ≤ 448 ^ t * r ^ 2) :
    support.card + 2 ≤ r := by
  have coefficient := mixed_budget_coefficient t support r mixed cap
  obtain ⟨A, hA, B, hB, different⟩ := mixed
  have differentLabels : A ≠ B := fun equal => different (congrArg Finset.card equal)
  have many : 1 < support.card := Finset.one_lt_card.mpr ⟨A, hA, B, hB, differentLabels⟩
  by_contra tooSmall
  have small : r ≤ support.card + 1 := by omega
  have square : r ^ 2 ≤ support.card ^ 2 + 2 * support.card + 1 := by
    calc
      r ^ 2 ≤ (support.card + 1) ^ 2 := Nat.pow_le_pow_left small 2
      _ = support.card ^ 2 + 2 * support.card + 1 := by ring
  omega

/-- At cardinality nine and above, the required integer excess is at least three. -/
theorem mixed_budget_gap_three_of_large (t : ℕ)
    (support : Finset (Finset (Fin t))) (r : ℕ)
    (mixed : ∃ A ∈ support, ∃ B ∈ support, A.card ≠ B.card)
    (cap : dimensionProduct t support ≤ 448 ^ t * r ^ 2)
    (large : 9 ≤ support.card) :
    support.card + 3 ≤ r := by
  have coefficient := mixed_budget_coefficient t support r mixed cap
  by_contra tooSmall
  have small : r ≤ support.card + 2 := by omega
  have square : r ^ 2 ≤ support.card ^ 2 + 4 * support.card + 4 := by
    calc
      r ^ 2 ≤ (support.card + 2) ^ 2 := Nat.pow_le_pow_left small 2
      _ = support.card ^ 2 + 4 * support.card + 4 := by ring
  omega

/-- A full cover with too few pieces pays at least two extra aggregate units. -/
theorem cover_budget_gap_two_of_too_few {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t))) (budget : ι → ℕ)
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct t (support i) ≤ 448 ^ t * (budget i) ^ 2)
    (few : pieces.card < t + 1) :
    2 ^ t + 2 ≤ ∑ i ∈ pieces, budget i := by
  classical
  obtain ⟨j, hj, mixed⟩ := exists_mixed_of_too_few_pieces t pieces support cover few
  have charged := mixed_budget_gap_two t (support j) (budget j) mixed (cap j hj)
  have localBound : ∀ i ∈ pieces, (support i).card ≤ budget i :=
    fun i hi => card_le_budget_of_product_cap t (support i) (budget i) (cap i hi)
  have sumBound :
      (∑ i ∈ pieces, ((support i).card + if i = j then 2 else 0)) ≤
        ∑ i ∈ pieces, budget i := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases same : i = j
    · subst i
      simpa using charged
    · simpa [same] using localBound i hi
  have bonus : (∑ i ∈ pieces, (support i).card) + 2 ≤
      ∑ i ∈ pieces, budget i := by
    simpa [Finset.sum_add_distrib, hj] using sumBound
  have coverage := full_cover_card_sum_lower t pieces support cover
  omega

/-- The uniform aggregate excess two is attained at t=1, so it cannot be
replaced by a larger universal additive integer constant. -/
theorem two_gap_sharp :
    ∃ (support : Unit → Finset (Finset (Fin 1))) (budget : Unit → ℕ),
      (∀ Q : Finset (Fin 1), ∃ i ∈ (Finset.univ : Finset Unit), Q ∈ support i) ∧
      (∀ i ∈ (Finset.univ : Finset Unit),
        dimensionProduct 1 (support i) ≤ 448 ^ 1 * (budget i) ^ 2) ∧
      (Finset.univ : Finset Unit).card < 1 + 1 ∧
      (∑ i ∈ (Finset.univ : Finset Unit), budget i) = 2 ^ 1 + 2 := by
  refine ⟨fun _ => Finset.univ, fun _ => 4, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

end Research.ContractionIntegerGap

#print axioms Research.ContractionIntegerGap.mixed_budget_gap_two
#print axioms Research.ContractionIntegerGap.mixed_budget_gap_three_of_large
#print axioms Research.ContractionIntegerGap.cover_budget_gap_two_of_too_few
#print axioms Research.ContractionIntegerGap.two_gap_sharp

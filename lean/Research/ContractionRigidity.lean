import Research.ContractionBoundary
import Research.ContractionSlack
import Mathlib.Data.Set.Pairwise.Basic

/-!
# Rigidity and the exact piece count at the optimum aggregate budget

Author: Dom the Developer

If a full support cover has integer caps `P(S_i) ≤ 448^t * r_i^2` and
`sum r_i = 2^t`, every budget equals its support cardinality, every support
has a single grade, and the supports are pairwise disjoint. At least `t + 1`
nonempty pieces are necessary. Cardinality layers attain that count and budget.
With fewer than `t + 1` pieces, the integer aggregate budget is at least
`2^t + 1`.

All statements concern the explicit numerical support-dimension model. They
are not runtime lower bounds for factoring or for arbitrary tensor methods.
-/

namespace Research.ContractionRigidity

open Finset Research.ContractionCover Research.ContractionConstruction
  Research.ContractionBudget Research.ContractionSlack Research.ContractionBoundary

/-- Every admissible grade occurs among the subset labels. -/
theorem exists_label_of_grade {t w : ℕ} (hw : w ≤ t) :
    ∃ Q : Finset (Fin t), Q.card = w := by
  obtain ⟨Q, _, cardinality⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin t))) (by simpa using hw)
  exact ⟨Q, cardinality⟩

/-- A homogeneous support represents at most one grade. -/
theorem homogeneous_grade_image_card_le_one (t : ℕ) (S : Finset (Finset (Fin t)))
    (homogeneous : ∀ A ∈ S, ∀ B ∈ S, A.card = B.card) :
    (S.image Finset.card).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hb
  exact homogeneous A hA B hB

/-- Covering all labels with homogeneous supports requires all `t + 1` grades. -/
theorem homogeneous_cover_piece_count {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t)))
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (homogeneous : ∀ i ∈ pieces, ∀ A ∈ support i, ∀ B ∈ support i, A.card = B.card) :
    t + 1 ≤ pieces.card := by
  have gradeCover : Finset.range (t + 1) ⊆
      pieces.biUnion (fun i => (support i).image Finset.card) := by
    intro w hw
    have weightBound : w ≤ t := by have := Finset.mem_range.mp hw; omega
    obtain ⟨Q, cardinality⟩ := exists_label_of_grade weightBound
    obtain ⟨i, hi, member⟩ := cover Q
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨Q, member, cardinality⟩⟩
  have count := (Finset.card_le_card gradeCover).trans
    (Finset.card_biUnion_le_card_mul pieces (fun i => (support i).image Finset.card) 1
      (fun i hi => homogeneous_grade_image_card_le_one t (support i) (homogeneous i hi)))
  simpa using count

/-- Empty slots do not count toward the necessary number of grades. -/
theorem homogeneous_cover_nonempty_piece_count {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t)))
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (homogeneous : ∀ i ∈ pieces, ∀ A ∈ support i, ∀ B ∈ support i, A.card = B.card) :
    t + 1 ≤ (pieces.filter fun i => support i ≠ ∅).card := by
  apply homogeneous_cover_piece_count t _ support
  · intro Q
    obtain ⟨i, hi, member⟩ := cover Q
    have nonempty : support i ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨Q, member⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, nonempty⟩, member⟩
  · intro i hi
    exact homogeneous i (Finset.mem_filter.mp hi).1

/-- A cover with too few pieces must mix two distinct grades in some piece. -/
theorem exists_mixed_of_too_few_pieces {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t)))
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (few : pieces.card < t + 1) :
    ∃ i ∈ pieces, ∃ A ∈ support i, ∃ B ∈ support i, A.card ≠ B.card := by
  by_contra noMixed
  have homogeneous : ∀ i ∈ pieces, ∀ A ∈ support i, ∀ B ∈ support i, A.card = B.card := by
    intro i hi A hA B hB
    by_contra different
    exact noMixed ⟨i, hi, A, hA, B, hB, different⟩
  have necessary := homogeneous_cover_piece_count t pieces support cover homogeneous
  omega

/-- A full cover always has total support cardinality at least the label count. -/
theorem full_cover_card_sum_lower {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t)))
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i) :
    2 ^ t ≤ ∑ i ∈ pieces, (support i).card := by
  have fullCover : (Finset.univ : Finset (Finset (Fin t))) ⊆ pieces.biUnion support := by
    intro Q _
    exact Finset.mem_biUnion.mpr (cover Q)
  have count := covered_card_le_sum_budgets Finset.univ pieces support
    (fun i => (support i).card) fullCover (fun _ _ => le_rfl)
  simpa only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using count

/-- At the aggregate optimum, the sum of support cardinalities is exact. -/
theorem optimal_support_card_sum {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t))) (budget : ι → ℕ)
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct t (support i) ≤ 448 ^ t * (budget i) ^ 2)
    (optimum : (∑ i ∈ pieces, budget i) = 2 ^ t) :
    (∑ i ∈ pieces, (support i).card) = 2 ^ t := by
  have lower := full_cover_card_sum_lower t pieces support cover
  have upper := Finset.sum_le_sum
    (fun i hi => card_le_budget_of_product_cap t (support i) (budget i) (cap i hi))
  rw [optimum] at upper
  exact le_antisymm upper lower

/-- There is no unused budget in any piece at the optimum. -/
theorem optimal_budget_eq_card {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t))) (budget : ι → ℕ)
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct t (support i) ≤ 448 ^ t * (budget i) ^ 2)
    (optimum : (∑ i ∈ pieces, budget i) = 2 ^ t) :
    ∀ i ∈ pieces, budget i = (support i).card := by
  have lower : ∀ i ∈ pieces, (support i).card ≤ budget i :=
    fun i hi => card_le_budget_of_product_cap t (support i) (budget i) (cap i hi)
  have equalSums : (∑ i ∈ pieces, (support i).card) = ∑ i ∈ pieces, budget i :=
    (optimal_support_card_sum t pieces support budget cover cap optimum).trans optimum.symm
  intro i hi
  exact ((Finset.sum_eq_sum_iff_of_le lower).mp equalSums i hi).symm

/-- Exact aggregate budget forces every support to be homogeneous. -/
theorem optimal_support_homogeneous {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t))) (budget : ι → ℕ)
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct t (support i) ≤ 448 ^ t * (budget i) ^ 2)
    (optimum : (∑ i ∈ pieces, budget i) = 2 ^ t) :
    ∀ i ∈ pieces, ∀ A ∈ support i, ∀ B ∈ support i, A.card = B.card := by
  intro i hi
  apply (support_dimension_eq_iff_uniform_grade t (support i)).mp
  have upper := cap i hi
  rw [optimal_budget_eq_card t pieces support budget cover cap optimum i hi] at upper
  exact le_antisymm upper (support_dimension_bound t (support i))

/-- Equality between union cardinality and the sum characterizes no overlap.
This direction suffices for the optimal-cover theorem. -/
theorem pairwise_disjoint_of_union_card_eq_sum {α ι : Type*} [DecidableEq α]
    (pieces : Finset ι) (support : ι → Finset α) :
    (pieces.biUnion support).card = (∑ i ∈ pieces, (support i).card) →
      (pieces : Set ι).PairwiseDisjoint support := by
  classical
  induction pieces using Finset.induction_on with
  | empty => simp
  | @insert a rest notMember ih =>
      intro exactCard
      rw [Finset.biUnion_insert, Finset.sum_insert notMember] at exactCard
      have restBound : (rest.biUnion support).card ≤ ∑ i ∈ rest, (support i).card :=
        Finset.card_biUnion_le
      have unionBound := Finset.card_union_le (support a) (rest.biUnion support)
      have restExact : (rest.biUnion support).card = ∑ i ∈ rest, (support i).card := by omega
      have separated : Disjoint (support a) (rest.biUnion support) :=
        Finset.card_union_eq_card_add_card.mp (by omega)
      have each := (Finset.disjoint_biUnion_right (support a) rest support).mp separated
      simpa only [Finset.coe_insert] using
        (ih restExact).insert (fun i hi _ => each i hi)

/-- An optimum full cover cannot contain overlapping supports. -/
theorem optimal_support_pairwise_disjoint {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t))) (budget : ι → ℕ)
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct t (support i) ≤ 448 ^ t * (budget i) ^ 2)
    (optimum : (∑ i ∈ pieces, budget i) = 2 ^ t) :
    (pieces : Set ι).PairwiseDisjoint support := by
  have complete : pieces.biUnion support = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro Q
    exact Finset.mem_biUnion.mpr (cover Q)
  apply pairwise_disjoint_of_union_card_eq_sum pieces support
  calc
    (pieces.biUnion support).card = 2 ^ t := by rw [complete]; simp
    _ = ∑ i ∈ pieces, (support i).card :=
      (optimal_support_card_sum t pieces support budget cover cap optimum).symm

theorem optimal_cover_piece_count {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t))) (budget : ι → ℕ)
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct t (support i) ≤ 448 ^ t * (budget i) ^ 2)
    (optimum : (∑ i ∈ pieces, budget i) = 2 ^ t) :
    t + 1 ≤ pieces.card :=
  homogeneous_cover_piece_count t pieces support cover
    (optimal_support_homogeneous t pieces support budget cover cap optimum)

/-- Full rigidity, including a lower bound on the nonempty pieces alone. -/
theorem optimal_cover_rigidity {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t))) (budget : ι → ℕ)
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct t (support i) ≤ 448 ^ t * (budget i) ^ 2)
    (optimum : (∑ i ∈ pieces, budget i) = 2 ^ t) :
    (∀ i ∈ pieces, budget i = (support i).card) ∧
    (∀ i ∈ pieces, ∀ A ∈ support i, ∀ B ∈ support i, A.card = B.card) ∧
    (pieces : Set ι).PairwiseDisjoint support ∧
    t + 1 ≤ (pieces.filter fun i => support i ≠ ∅).card := by
  have homogeneous := optimal_support_homogeneous t pieces support budget cover cap optimum
  exact ⟨optimal_budget_eq_card t pieces support budget cover cap optimum, homogeneous,
    optimal_support_pairwise_disjoint t pieces support budget cover cap optimum,
    homogeneous_cover_nonempty_piece_count t pieces support cover homogeneous⟩

/-- Fewer pieces force a strict integer excess over the optimum total budget. -/
theorem budget_gap_of_too_few_pieces {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t))) (budget : ι → ℕ)
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct t (support i) ≤ 448 ^ t * (budget i) ^ 2)
    (few : pieces.card < t + 1) :
    2 ^ t + 1 ≤ ∑ i ∈ pieces, budget i := by
  have lower := crossing_budget_bound t pieces support budget cover cap
  by_contra small
  have optimum : (∑ i ∈ pieces, budget i) = 2 ^ t := by omega
  have count := optimal_cover_piece_count t pieces support budget cover cap optimum
  omega

/-- Piece counts admitting an optimum-budget cover in the numerical model. -/
def OptimalPieceCount (t m : ℕ) : Prop :=
  ∃ (ι : Type) (pieces : Finset ι) (support : ι → Finset (Finset (Fin t))) (budget : ι → ℕ),
    pieces.card = m ∧
    (∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i) ∧
    (∀ i ∈ pieces, dimensionProduct t (support i) ≤ 448 ^ t * (budget i) ^ 2) ∧
    (∑ i ∈ pieces, budget i) = 2 ^ t

/-- Cardinality layers attain the lower bound on piece count as well as budget. -/
theorem optimal_piece_count_attained (t : ℕ) : OptimalPieceCount t (t + 1) := by
  exact ⟨ℕ, Finset.range (t + 1), layer t, fun w => (layer t w).card,
    layers_count t, layers_cover t, (fun w _ => (layer_product t w).le), layers_card_sum t⟩

/-- The exact minimum number of pieces attaining total integer budget `2^t`
is `t + 1`. This includes `t = 0`. -/
theorem minimum_optimal_piece_count (t : ℕ) :
    IsLeast {m : ℕ | OptimalPieceCount t m} (t + 1) := by
  refine ⟨optimal_piece_count_attained t, ?_⟩
  intro m feasible
  obtain ⟨ι, pieces, support, budget, count, cover, cap, optimum⟩ := feasible
  have necessary := optimal_cover_piece_count t pieces support budget cover cap optimum
  simpa only [count] using necessary

end Research.ContractionRigidity

#print axioms Research.ContractionRigidity.exists_label_of_grade
#print axioms Research.ContractionRigidity.homogeneous_grade_image_card_le_one
#print axioms Research.ContractionRigidity.homogeneous_cover_piece_count
#print axioms Research.ContractionRigidity.homogeneous_cover_nonempty_piece_count
#print axioms Research.ContractionRigidity.exists_mixed_of_too_few_pieces
#print axioms Research.ContractionRigidity.full_cover_card_sum_lower
#print axioms Research.ContractionRigidity.optimal_support_card_sum
#print axioms Research.ContractionRigidity.optimal_budget_eq_card
#print axioms Research.ContractionRigidity.optimal_support_homogeneous
#print axioms Research.ContractionRigidity.pairwise_disjoint_of_union_card_eq_sum
#print axioms Research.ContractionRigidity.optimal_support_pairwise_disjoint
#print axioms Research.ContractionRigidity.optimal_cover_piece_count
#print axioms Research.ContractionRigidity.optimal_cover_rigidity
#print axioms Research.ContractionRigidity.budget_gap_of_too_few_pieces
#print axioms Research.ContractionRigidity.optimal_piece_count_attained
#print axioms Research.ContractionRigidity.minimum_optimal_piece_count

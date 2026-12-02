import Research.ContractionConstruction
import Research.ContractionBudget

/-!
# Attained boundaries for the explicit support-dimension model

Author: Dom the Developer

Cardinality layers attain the minimum aggregate integer budget. First-owner
refinement removes overlaps without increasing the maximum dimension product.
Singletons attain the minimum uniform cap when piece count is unrestricted.
These are finite numerical support results, not machine-time bounds.
-/

namespace Research.ContractionBoundary

open Finset Research.ContractionCover Research.ContractionConstruction
  Research.ContractionBudget

/-- An executable layer construction with exact local and aggregate budgets. -/
theorem layer_budget_construction (t : ℕ) :
    ∃ (support : ℕ → Finset (Finset (Fin t))) (budget : ℕ → ℕ),
      (∀ Q : Finset (Fin t), ∃ w ∈ Finset.range (t + 1), Q ∈ support w) ∧
      (∀ w ∈ Finset.range (t + 1),
        dimensionProduct t (support w) = 448 ^ t * (budget w) ^ 2) ∧
      (∑ w ∈ Finset.range (t + 1), budget w) = 2 ^ t := by
  exact ⟨layer t, fun w => (layer t w).card, layers_cover t,
    (fun w _ => layer_product t w), layers_card_sum t⟩

/-- Every covering family's admissible integer budget is at least the layer
construction's exact budget. -/
theorem layer_budget_is_optimal {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t))) (budget : ι → ℕ)
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct t (support i) ≤ 448 ^ t * (budget i) ^ 2) :
    (∑ w ∈ Finset.range (t + 1), (layer t w).card) ≤ ∑ i ∈ pieces, budget i := by
  rw [layers_card_sum]
  exact crossing_budget_bound t pieces support budget cover cap

/-- Overlap does not improve uniform-cap feasibility. Empty slots are allowed,
so both sides describe at most m nonempty pieces. -/
theorem cover_iff_disjoint_cover (t m R : ℕ) :
    (∃ support : Fin m → Finset (Finset (Fin t)),
      (∀ Q : Finset (Fin t), ∃ i, Q ∈ support i) ∧
      ∀ i, dimensionProduct t (support i) ≤ R) ↔
    (∃ support : Fin m → Finset (Finset (Fin t)),
      (Pairwise fun i j => Disjoint (support i) (support j)) ∧
      (∀ Q : Finset (Fin t), ∃ i, Q ∈ support i) ∧
      ∀ i, dimensionProduct t (support i) ≤ R) := by
  constructor
  · rintro ⟨support, cover, cap⟩
    refine ⟨disjointSupport support, disjointSupport_pairwise support, ?_, ?_⟩
    · intro Q
      exact disjointSupport_covers support Q (cover Q)
    · intro i
      exact (dimensionProduct_mono t (disjointSupport_subset support i)).trans (cap i)
  · rintro ⟨support, _, cover, cap⟩
    exact ⟨support, cover, cap⟩

/-- A nonempty piece forces the uniform cap to cover at least one label. -/
theorem crossing_cap_floor {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t))) (R : ℕ)
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct t (support i) ≤ R) :
    448 ^ t ≤ R := by
  obtain ⟨i, hi, member⟩ := cover ∅
  have one : 1 ≤ (support i).card := Finset.one_le_card.mpr ⟨∅, member⟩
  calc
    448 ^ t = 448 ^ t * 1 ^ 2 := by simp
    _ ≤ 448 ^ t * (support i).card ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left one 2)
    _ ≤ dimensionProduct t (support i) := support_dimension_bound t (support i)
    _ ≤ R := cap i hi

/-- Singletons attain the exact feasible cap floor when piece count is free. -/
theorem unrestricted_cover_cap_iff (t R : ℕ) :
    (∃ (ι : Type) (pieces : Finset ι) (support : ι → Finset (Finset (Fin t))),
      (∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i) ∧
      ∀ i ∈ pieces, dimensionProduct t (support i) ≤ R) ↔
    448 ^ t ≤ R := by
  constructor
  · rintro ⟨ι, pieces, support, cover, cap⟩
    exact crossing_cap_floor t pieces support R cover cap
  · intro bound
    refine ⟨Finset (Fin t), Finset.univ, fun Q => {Q}, singleton_cover t, ?_⟩
    intro Q _
    exact (singleton_product t Q).le.trans bound

end Research.ContractionBoundary

#print axioms Research.ContractionBoundary.layer_budget_construction
#print axioms Research.ContractionBoundary.layer_budget_is_optimal
#print axioms Research.ContractionBoundary.cover_iff_disjoint_cover
#print axioms Research.ContractionBoundary.crossing_cap_floor
#print axioms Research.ContractionBoundary.unrestricted_cover_cap_iff

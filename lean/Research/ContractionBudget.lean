import Research.ContractionCover
import Mathlib.Tactic.Linarith

/-!
# Constructive cover refinement and aggregate dimension budgets

Author: Dom the Developer

Assigning each label to its first covering piece gives an executable disjoint
refinement. This preserves coverage and cannot increase a monotone piece cost.
Empty refined pieces are permitted, so the construction uses at most m pieces.

The aggregate theorem proves `2^t ≤ sum r_i` whenever the covering pieces satisfy
`dimensionProduct t S_i ≤ 448^t * r_i^2`. The r_i are explicit integer budgets.
No interpretation of these budgets as machine instructions is assumed or proved.
-/

namespace Research.ContractionBudget

open Finset Research.ContractionCover

/-- Assign a label to its first covering index by finite, decidable filtering. -/
def disjointSupport {α : Type*} [DecidableEq α] {m : ℕ}
    (support : Fin m → Finset α) (i : Fin m) : Finset α :=
  (support i).filter fun a => ∀ j : Fin m, j < i → a ∉ support j

theorem mem_disjointSupport {α : Type*} [DecidableEq α] {m : ℕ}
    (support : Fin m → Finset α) (i : Fin m) (a : α) :
    a ∈ disjointSupport support i ↔
      a ∈ support i ∧ ∀ j : Fin m, j < i → a ∉ support j := by
  simp [disjointSupport]

theorem disjointSupport_subset {α : Type*} [DecidableEq α] {m : ℕ}
    (support : Fin m → Finset α) (i : Fin m) :
    disjointSupport support i ⊆ support i :=
  Finset.filter_subset _ _

theorem disjointSupport_pairwise {α : Type*} [DecidableEq α] {m : ℕ}
    (support : Fin m → Finset α) :
    Pairwise fun i j => Disjoint (disjointSupport support i) (disjointSupport support j) := by
  intro i j different
  apply Finset.disjoint_left.mpr
  intro a hi hj
  have left := (mem_disjointSupport support i a).mp hi
  have right := (mem_disjointSupport support j a).mp hj
  rcases lt_or_gt_of_ne different with before | after
  · exact right.2 i before left.1
  · exact left.2 j after right.1

/-- Every covered label has a first owner. -/
theorem disjointSupport_covers {α : Type*} [DecidableEq α] {m : ℕ}
    (support : Fin m → Finset α) (a : α)
    (covered : ∃ i, a ∈ support i) :
    ∃ i, a ∈ disjointSupport support i := by
  let candidates : Finset (Fin m) := Finset.univ.filter fun i => a ∈ support i
  have nonempty : candidates.Nonempty := by
    obtain ⟨i, hi⟩ := covered
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let first := candidates.min' nonempty
  have first_mem : first ∈ candidates := Finset.min'_mem _ _
  refine ⟨first, (mem_disjointSupport support first a).mpr ⟨?_, ?_⟩⟩
  · exact (Finset.mem_filter.mp first_mem).2
  · intro j before hj
    have j_mem : j ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have minimal : first ≤ j := Finset.min'_le _ _ j_mem
    exact (not_lt_of_ge minimal) before

theorem disjointSupport_union {α : Type*} [DecidableEq α] {m : ℕ}
    (support : Fin m → Finset α) :
    Finset.univ.biUnion (disjointSupport support) = Finset.univ.biUnion support := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, hi, member⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨i, hi, disjointSupport_subset support i member⟩
  · intro ha
    obtain ⟨i, _, member⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j, owner⟩ := disjointSupport_covers support a ⟨i, member⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, owner⟩

theorem disjointSupport_cost_le {α : Type*} [DecidableEq α] {m : ℕ}
    (support : Fin m → Finset α) (cost : Finset α → ℕ)
    (monotone : Monotone cost) (i : Fin m) :
    cost (disjointSupport support i) ≤ cost (support i) :=
  monotone (disjointSupport_subset support i)

/-- Disjoint refinements preserve any monotone uniform cap. Some pieces can be
empty, so this is a statement about at most m nonempty pieces. -/
theorem cover_cap_refinement {α : Type*} [DecidableEq α] {m : ℕ}
    (support : Fin m → Finset α) (cost : Finset α → ℕ)
    (monotone : Monotone cost) (R : ℕ) (cap : ∀ i, cost (support i) ≤ R) :
    ∃ refined : Fin m → Finset α,
      (∀ i, refined i ⊆ support i) ∧
      (Pairwise fun i j => Disjoint (refined i) (refined j)) ∧
      Finset.univ.biUnion refined = Finset.univ.biUnion support ∧
      ∀ i, cost (refined i) ≤ R := by
  exact ⟨disjointSupport support, disjointSupport_subset support,
    disjointSupport_pairwise support, disjointSupport_union support,
    fun i => (disjointSupport_cost_le support cost monotone i).trans (cap i)⟩

/-- Cardinality budgets add even when the covering supports overlap. -/
theorem covered_card_le_sum_budgets {α ι : Type*} [DecidableEq α]
    (labels : Finset α) (pieces : Finset ι) (support : ι → Finset α)
    (budget : ι → ℕ) (cover : labels ⊆ pieces.biUnion support)
    (local_budget : ∀ i ∈ pieces, (support i).card ≤ budget i) :
    labels.card ≤ ∑ i ∈ pieces, budget i := by
  calc
    labels.card ≤ (pieces.biUnion support).card := Finset.card_le_card cover
    _ ≤ ∑ i ∈ pieces, (support i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ pieces, budget i := Finset.sum_le_sum local_budget

/-- A dimension-product cap supplies a cardinality budget without real division. -/
theorem card_le_budget_of_product_cap (t : ℕ) (support : Finset (Finset (Fin t)))
    (r : ℕ) (cap : dimensionProduct t support ≤ 448 ^ t * r ^ 2) :
    support.card ≤ r := by
  have scaled := (support_dimension_bound t support).trans cap
  have square : support.card ^ 2 ≤ r ^ 2 :=
    Nat.le_of_mul_le_mul_left scaled (Nat.pow_pos (by decide))
  nlinarith

/-- Every full crossing cover pays total normalized integer budget at least 2^t,
including arbitrary overlaps and nonuniform piece budgets. -/
theorem crossing_budget_bound {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t))) (budget : ι → ℕ)
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct t (support i) ≤ 448 ^ t * (budget i) ^ 2) :
    2 ^ t ≤ ∑ i ∈ pieces, budget i := by
  have full_cover : (Finset.univ : Finset (Finset (Fin t))) ⊆
      pieces.biUnion support := by
    intro Q _
    exact Finset.mem_biUnion.mpr (cover Q)
  have bound := covered_card_le_sum_budgets Finset.univ pieces support budget full_cover
    (fun i hi => card_le_budget_of_product_cap t (support i) (budget i) (cap i hi))
  simpa only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using bound

end Research.ContractionBudget

#print axioms Research.ContractionBudget.mem_disjointSupport
#print axioms Research.ContractionBudget.disjointSupport_subset
#print axioms Research.ContractionBudget.disjointSupport_pairwise
#print axioms Research.ContractionBudget.disjointSupport_covers
#print axioms Research.ContractionBudget.disjointSupport_union
#print axioms Research.ContractionBudget.disjointSupport_cost_le
#print axioms Research.ContractionBudget.cover_cap_refinement
#print axioms Research.ContractionBudget.covered_card_le_sum_budgets
#print axioms Research.ContractionBudget.card_le_budget_of_product_cap
#print axioms Research.ContractionBudget.crossing_budget_bound

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Finite-cover rank tradeoff for the ternary crossing span

Author: Dom the Developer

This closes the finite-cover step stated in
`problems/rsa/artifacts/factoring-exponents/contraction/original-notes.md`.
The earlier `TernaryTradeoff.rankProduct` proves the bound for one support;
the new result combines all supports, allowing arbitrary overlap.

The main integer inequality is `1792^t ≤ m^2 * R`: if `m` supports cover all
subsets of `Fin t`, and every piece has the stated dimension product at most
`R`, then this bound holds. The proof includes empty-family edge cases.

`dimensionProduct` is an explicit numerical formula. Identifying it with the
rank product of a matrix requires the separate diagonal-support theorem.
This file proves no runtime lower bound for arbitrary factoring algorithms.
-/

namespace Research.ContractionCover

open Finset

/-- A finite cover contains a support at least as large as its average. -/
theorem exists_large_support {α ι : Type*} [DecidableEq α]
    (labels : Finset α) (pieces : Finset ι) (support : ι → Finset α)
    (nonempty : labels.Nonempty)
    (cover : labels ⊆ pieces.biUnion support) :
    ∃ i ∈ pieces, labels.card ≤ pieces.card * (support i).card := by
  have pieces_nonempty : pieces.Nonempty := by
    obtain ⟨a, ha⟩ := nonempty
    obtain ⟨i, hi, _⟩ := Finset.mem_biUnion.mp (cover ha)
    exact ⟨i, hi⟩
  obtain ⟨i, hi, maximal⟩ :=
    pieces.exists_max_image (fun j => (support j).card) pieces_nonempty
  exact ⟨i, hi, (Finset.card_le_card cover).trans
    (Finset.card_biUnion_le_card_mul pieces support (support i).card maximal)⟩

/-- The per-support quadratic lower bound forces a large piece in any cover. -/
theorem exists_large_piece_product {α ι : Type*} [DecidableEq α]
    (labels : Finset α) (pieces : Finset ι) (support : ι → Finset α)
    (D : ℕ) (product : ι → ℕ)
    (nonempty : labels.Nonempty)
    (cover : labels ⊆ pieces.biUnion support)
    (local_bound : ∀ i ∈ pieces, D * (support i).card ^ 2 ≤ product i) :
    ∃ i ∈ pieces, D * labels.card ^ 2 ≤ pieces.card ^ 2 * product i := by
  obtain ⟨i, hi, large⟩ := exists_large_support labels pieces support nonempty cover
  refine ⟨i, hi, ?_⟩
  calc
    D * labels.card ^ 2 ≤ D * (pieces.card * (support i).card) ^ 2 :=
      Nat.mul_le_mul_left D (Nat.pow_le_pow_left large 2)
    _ = pieces.card ^ 2 * (D * (support i).card ^ 2) := by ring
    _ ≤ pieces.card ^ 2 * product i :=
      Nat.mul_le_mul_left _ (local_bound i hi)

/-- Uniform bounds on all pieces constrain the size of the covered labels.
No disjointness or positive-cardinality assumption is needed. -/
theorem cover_product_bound {α ι : Type*} [DecidableEq α]
    (labels : Finset α) (pieces : Finset ι) (support : ι → Finset α)
    (D R : ℕ)
    (cover : labels ⊆ pieces.biUnion support)
    (local_bound : ∀ i ∈ pieces, D * (support i).card ^ 2 ≤ R) :
    D * labels.card ^ 2 ≤ pieces.card ^ 2 * R := by
  by_cases nonempty : labels.Nonempty
  · obtain ⟨i, hi, large⟩ := exists_large_piece_product labels pieces support D
      (fun _ => R) nonempty cover local_bound
    exact large
  · have empty : labels = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    simp [empty]

/-- Explicit dimension in the first cut of a grade. -/
def rowDim (t w : ℕ) : ℕ := 8 ^ t * 7 ^ w

/-- Explicit dimension in the second cut of a grade. -/
def colDim (t w : ℕ) : ℕ := 8 ^ t * 7 ^ (t - w)

/-- Every subset label contributes the same product in the two cuts. -/
theorem grade_product {t w : ℕ} (hw : w ≤ t) :
    rowDim t w * colDim t w = 448 ^ t := by
  have split : w + (t - w) = t := Nat.add_sub_of_le hw
  calc
    rowDim t w * colDim t w = (8 * 8) ^ t * (7 ^ w * 7 ^ (t - w)) := by
      unfold rowDim colDim
      rw [mul_pow]
      ring
    _ = 64 ^ t * 7 ^ t := by rw [← pow_add, split]
    _ = 448 ^ t := by rw [← mul_pow]; norm_num

/-- A numerical rank-product formula for one support in the crossing span. -/
def dimensionProduct (t : ℕ) (support : Finset (Finset (Fin t))) : ℕ :=
  (∑ Q ∈ support, rowDim t Q.card) * ∑ Q ∈ support, colDim t Q.card

/-- The earlier one-support Cauchy--Schwarz argument, specialized to actual
subsets of `Fin t`; the admissible weight bound is automatic. -/
theorem support_dimension_bound (t : ℕ) (support : Finset (Finset (Fin t))) :
    448 ^ t * support.card ^ 2 ≤ dimensionProduct t support := by
  let D := 448 ^ t
  have positive : 0 < D := Nat.pow_pos (by decide)
  have point : ∀ Q ∈ support,
      D ^ 2 ≤ (D * rowDim t Q.card) * colDim t Q.card := by
    intro Q _
    rw [mul_assoc, grade_product (card_finset_fin_le Q), pow_two]
  have cauchy := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun _ => D)
    (f := fun Q => D * rowDim t Q.card) (g := fun Q => colDim t Q.card)
    support (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) point
  rw [Finset.sum_const, Nat.nsmul_eq_mul, ← Finset.mul_sum] at cauchy
  apply Nat.le_of_mul_le_mul_left _ positive
  calc
    D * (448 ^ t * support.card ^ 2) = (support.card * D) ^ 2 := by dsimp [D]; ring
    _ ≤ (D * (∑ Q ∈ support, rowDim t Q.card)) *
        ∑ Q ∈ support, colDim t Q.card := cauchy
    _ = D * dimensionProduct t support := by unfold dimensionProduct; ring

/-- The precise integer exponential normalization, valid also at zero blocks. -/
theorem support_universe_product (t : ℕ) :
    448 ^ t * (2 ^ t) ^ 2 = 1792 ^ t := by
  calc
    448 ^ t * (2 ^ t) ^ 2 = 448 ^ t * 4 ^ t := by
      rw [← pow_mul, Nat.mul_comm t 2, pow_mul]
      norm_num
    _ = 1792 ^ t := by rw [← mul_pow]; norm_num

/-- For every covering family, at least one piece has the claimed large
dimension product. Supports may overlap without restriction. -/
theorem exists_large_crossing_piece {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t)))
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i) :
    ∃ i ∈ pieces, 1792 ^ t ≤ pieces.card ^ 2 * dimensionProduct t (support i) := by
  have full_cover : (Finset.univ : Finset (Finset (Fin t))) ⊆
      pieces.biUnion support := by
    intro Q _
    exact Finset.mem_biUnion.mpr (cover Q)
  have nonempty : (Finset.univ : Finset (Finset (Fin t))).Nonempty :=
    ⟨∅, Finset.mem_univ _⟩
  obtain ⟨i, hi, large⟩ := exists_large_piece_product Finset.univ pieces support
    (448 ^ t) (fun j => dimensionProduct t (support j)) nonempty full_cover
    (fun j _ => support_dimension_bound t (support j))
  refine ⟨i, hi, ?_⟩
  simpa only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    support_universe_product] using large

/-- A uniform rank-product cap must satisfy the finite-cover tradeoff.
This is the division-free form `m² R ≥ 1792^t`. -/
theorem crossing_cover_tradeoff {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t))) (R : ℕ)
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct t (support i) ≤ R) :
    1792 ^ t ≤ pieces.card ^ 2 * R := by
  obtain ⟨i, hi, large⟩ := exists_large_crossing_piece t pieces support cover
  exact large.trans (Nat.mul_le_mul_left _ (cap i hi))

/-- Empty families cannot satisfy the cover premise, even for `t = 0`. -/
theorem crossing_cover_nonempty {ι : Type*} (t : ℕ) (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin t)))
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i) :
    pieces.Nonempty := by
  obtain ⟨i, hi, _⟩ := cover ∅
  exact ⟨i, hi⟩

end Research.ContractionCover

#print axioms Research.ContractionCover.exists_large_support
#print axioms Research.ContractionCover.exists_large_piece_product
#print axioms Research.ContractionCover.cover_product_bound
#print axioms Research.ContractionCover.grade_product
#print axioms Research.ContractionCover.support_dimension_bound
#print axioms Research.ContractionCover.support_universe_product
#print axioms Research.ContractionCover.exists_large_crossing_piece
#print axioms Research.ContractionCover.crossing_cover_tradeoff
#print axioms Research.ContractionCover.crossing_cover_nonempty

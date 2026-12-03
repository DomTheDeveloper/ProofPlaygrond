import Research.ContractionMixed
import Research.ContractionCapFrontier

/-!
# Exact two-piece frontier at three coordinates

Author: Dom the Developer

Eight labels covered by two supports force a support of at least four labels.
No cardinality layer at three coordinates contains four labels, so the sharp
mixed-support inequality gives the optimal cap. The low-grade and high-grade
halves attain it. Supports may overlap and empty slots are allowed.

This is a numerical dimension-product result, with no factoring-time claim.
-/

namespace Research.ContractionThree

open Finset Research.ContractionCover Research.ContractionConstruction
  Research.ContractionCapFrontier Research.ContractionMixed

def twoPieceCap : Nat := 2825912320

theorem twoPieceCap_identity : 7 * twoPieceCap = 220 * 448 ^ 3 := by
  norm_num [twoPieceCap]

/-- Every single grade at three coordinates has at most three labels. -/
theorem homogeneous_card_le_three (support : Finset (Finset (Fin 3)))
    (uniform : ∀ A ∈ support, ∀ B ∈ support, A.card = B.card) :
    support.card ≤ 3 := by
  by_cases nonempty : support.Nonempty
  · obtain ⟨A, hA⟩ := nonempty
    have subset : support ⊆ layer 3 A.card := by
      intro B hB
      exact (mem_layer 3 A.card B).mpr (uniform B hB A hA)
    have gradeBound : A.card < 4 := by
      have := card_finset_fin_le A
      omega
    have finiteBound : ∀ w : Fin 4, Nat.choose 3 w.val ≤ 3 := by decide
    have layerBound : (layer 3 A.card).card ≤ 3 := by
      rw [layer_card]
      exact finiteBound ⟨A.card, gradeBound⟩
    exact (Finset.card_le_card subset).trans layerBound
  · have empty : support = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    simp [empty]

theorem card_four_implies_mixed (support : Finset (Finset (Fin 3)))
    (many : 4 ≤ support.card) : Mixed support := by
  by_contra noMixed
  have uniform := (not_mixed_iff_uniform support).mp noMixed
  have upper := homogeneous_card_le_three support uniform
  omega

/-- The all-size mixed-support bound supplies the required four-label cap. -/
theorem four_labels_cap_lower (support : Finset (Finset (Fin 3)))
    (many : 4 ≤ support.card) : twoPieceCap ≤ dimensionProduct 3 support := by
  have lower := mixed_support_dimension_bound 3 support (card_four_implies_mixed support many)
  have square : 16 ≤ support.card ^ 2 := Nat.pow_le_pow_left many 2
  have predecessor : 3 ≤ support.card - 1 := by omega
  have coefficient : 220 ≤ 7 * support.card ^ 2 + 36 * (support.card - 1) := by omega
  have scaled := (Nat.mul_le_mul_left (448 ^ 3) coefficient).trans lower
  rw [Nat.mul_comm (448 ^ 3) 220, ← twoPieceCap_identity] at scaled
  omega

/-- The lower bound permits arbitrary overlap between the two supports. -/
theorem two_piece_lower (R : Nat) (feasible : HasCappedCover 3 R 2) : twoPieceCap ≤ R := by
  obtain ⟨support, cover, cap⟩ := feasible
  have fullCover : (Finset.univ : Finset (Finset (Fin 3))) ⊆ Finset.univ.biUnion support := by
    intro Q _
    obtain ⟨i, member⟩ := cover Q
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, member⟩
  obtain ⟨i, _, large⟩ := exists_large_support Finset.univ Finset.univ support
    ⟨∅, Finset.mem_univ _⟩ fullCover
  have fullSize : (Finset.univ : Finset (Finset (Fin 3))).card = 8 := by decide
  have piecesSize : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
  rw [fullSize, piecesSize] at large
  exact (four_labels_cap_lower (support i) (by omega)).trans (cap i)

/-- The empty label and the three singleton labels. -/
def lowSupport : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {2}}

/-- The three two-element labels and the full label. -/
def highSupport : Finset (Finset (Fin 3)) := Finset.univ \ lowSupport

theorem lowSupport_cost : dimensionProduct 3 lowSupport = twoPieceCap := by decide
theorem highSupport_cost : dimensionProduct 3 highSupport = twoPieceCap := by decide
theorem low_high_union : lowSupport ∪ highSupport = Finset.univ := by decide

def twoPieceConstruction (i : Fin 2) : Finset (Finset (Fin 3)) :=
  if i = 0 then lowSupport else highSupport

theorem twoPieceConstruction_cap (i : Fin 2) :
    dimensionProduct 3 (twoPieceConstruction i) ≤ twoPieceCap := by
  unfold twoPieceConstruction
  split
  · exact lowSupport_cost.le
  · exact highSupport_cost.le

theorem twoPieceConstruction_covers (Q : Finset (Fin 3)) :
    ∃ i : Fin 2, Q ∈ twoPieceConstruction i := by
  by_cases member : Q ∈ lowSupport
  · exact ⟨0, by simpa [twoPieceConstruction] using member⟩
  · refine ⟨1, ?_⟩
    simp [twoPieceConstruction, highSupport, member]

/-- Complete feasibility classification for two allowed support pieces. -/
theorem exact_two_piece_frontier (R : Nat) :
    HasCappedCover 3 R 2 ↔ twoPieceCap ≤ R := by
  constructor
  · exact two_piece_lower R
  · intro enough
    exact ⟨twoPieceConstruction, twoPieceConstruction_covers,
      fun i => (twoPieceConstruction_cap i).trans enough⟩

end Research.ContractionThree

#print axioms Research.ContractionThree.twoPieceCap_identity
#print axioms Research.ContractionThree.homogeneous_card_le_three
#print axioms Research.ContractionThree.card_four_implies_mixed
#print axioms Research.ContractionThree.four_labels_cap_lower
#print axioms Research.ContractionThree.two_piece_lower
#print axioms Research.ContractionThree.lowSupport_cost
#print axioms Research.ContractionThree.highSupport_cost
#print axioms Research.ContractionThree.low_high_union
#print axioms Research.ContractionThree.twoPieceConstruction_cap
#print axioms Research.ContractionThree.twoPieceConstruction_covers
#print axioms Research.ContractionThree.exact_two_piece_frontier

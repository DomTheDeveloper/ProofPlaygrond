import Research.ContractionMixedBound

/-!
# The exact two-piece cap for the three-coordinate crossing support

Author: Dom the Developer

For arbitrary finite indexed covers of all eight labels by at most two
supports, the uniform numerical dimension-product cap is at least
`220 * (448^3 / 7) = 2825912320`. An explicit Boolean-indexed cover attains
this cap: the empty label together with all singleton labels, and the
remaining labels. Overlap is allowed in the lower-bound theorem.

This is a theorem about the explicit finite support-dimension model. It
asserts no factoring runtime bound and runs no cryptographic recovery code.
-/

namespace Research.ContractionTwoPiece

open Finset Research.ContractionCover Research.ContractionConstruction
  Research.ContractionMixedBound

/-- No single cardinality layer at t=3 contains more than three labels. -/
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

/-- Four distinct labels at t=3 necessarily include two different grades. -/
theorem card_four_implies_mixed (support : Finset (Finset (Fin 3)))
    (many : 4 ≤ support.card) :
    ∃ A ∈ support, ∃ B ∈ support, A.card ≠ B.card := by
  by_contra noMixed
  have uniform : ∀ A ∈ support, ∀ B ∈ support, A.card = B.card := by
    intro A hA B hB
    by_contra different
    exact noMixed ⟨A, hA, B, hB, different⟩
  have upper := homogeneous_card_le_three support uniform
  omega

/-- The sharp mixed-support bound supplies the necessary four-label cost. -/
theorem four_label_cost_lower (support : Finset (Finset (Fin 3)))
    (many : 4 ≤ support.card) :
    220 * 448 ^ 3 ≤ 7 * dimensionProduct 3 support := by
  obtain ⟨A, hA, B, hB, mixed⟩ := card_four_implies_mixed support many
  have lower := mixed_dimension_bound 3 support A B hA hB mixed
  have square : 16 ≤ support.card ^ 2 := by
    simpa using Nat.pow_le_pow_left many 2
  have predecessor : 3 ≤ support.card - 1 := by omega
  have coefficient : 220 ≤ 7 * support.card ^ 2 + 36 * (support.card - 1) := by omega
  calc
    220 * 448 ^ 3 = 448 ^ 3 * 220 := by ring
    _ ≤ 448 ^ 3 * (7 * support.card ^ 2 + 36 * (support.card - 1)) :=
      Nat.mul_le_mul_left _ coefficient
    _ ≤ 7 * dimensionProduct 3 support := lower

/-- Every arbitrary indexed full cover by at most two pieces pays this cap.
The supports may overlap, and no disjointness premise is required. -/
theorem two_piece_scaled_lower_bound {ι : Type*} (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin 3))) (R : ℕ)
    (few : pieces.card ≤ 2)
    (cover : ∀ Q : Finset (Fin 3), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct 3 (support i) ≤ R) :
    220 * 448 ^ 3 ≤ 7 * R := by
  have fullCover : (Finset.univ : Finset (Finset (Fin 3))) ⊆ pieces.biUnion support := by
    intro Q _
    exact Finset.mem_biUnion.mpr (cover Q)
  obtain ⟨i, hi, large⟩ := exists_large_support Finset.univ pieces support
    ⟨∅, Finset.mem_univ _⟩ fullCover
  have eight : (Finset.univ : Finset (Finset (Fin 3))).card = 8 := by decide
  rw [eight] at large
  have doubled : 8 ≤ 2 * (support i).card :=
    large.trans (Nat.mul_le_mul_right _ few)
  have many : 4 ≤ (support i).card := by omega
  exact (four_label_cost_lower (support i) many).trans (Nat.mul_le_mul_left 7 (cap i hi))

/-- The optimal uniform cap, expressed in the same scale as the general bound. -/
def optimalCap : ℕ := 220 * (448 ^ 3 / 7)

theorem optimalCap_scaled : 7 * optimalCap = 220 * 448 ^ 3 := by decide

theorem optimalCap_value : optimalCap = 2825912320 := by decide

/-- Integer form of the lower bound for arbitrary indexed covers. -/
theorem two_piece_cap_lower_bound {ι : Type*} (pieces : Finset ι)
    (support : ι → Finset (Finset (Fin 3))) (R : ℕ)
    (few : pieces.card ≤ 2)
    (cover : ∀ Q : Finset (Fin 3), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct 3 (support i) ≤ R) :
    optimalCap ≤ R := by
  apply Nat.le_of_mul_le_mul_left (c := 7) _ (by decide : 0 < 7)
  rw [optimalCap_scaled]
  exact two_piece_scaled_lower_bound pieces support R few cover cap

/-- The empty label and all three singleton labels. -/
def lowSupport : Finset (Finset (Fin 3)) := attainingSupport 3

/-- The four remaining labels, of grades two and three. -/
def highSupport : Finset (Finset (Fin 3)) := Finset.univ \ lowSupport

/-- Closed finite arithmetic, checked by ordinary kernel reduction. -/
theorem lowSupport_cost : dimensionProduct 3 lowSupport = optimalCap := by decide

/-- Closed finite arithmetic, checked by ordinary kernel reduction. -/
theorem highSupport_cost : dimensionProduct 3 highSupport = optimalCap := by decide

/-- An explicit cover indexed by two Boolean values. -/
def twoSupport : Bool → Finset (Finset (Fin 3))
  | false => lowSupport
  | true => highSupport

theorem twoSupport_cover :
    ∀ Q : Finset (Fin 3), ∃ i : Bool, Q ∈ twoSupport i := by
  intro Q
  by_cases member : Q ∈ lowSupport
  · exact ⟨false, member⟩
  · refine ⟨true, ?_⟩
    simp [twoSupport, highSupport, member]

theorem twoSupport_cost (i : Bool) : dimensionProduct 3 (twoSupport i) = optimalCap := by
  cases i
  · exact lowSupport_cost
  · exact highSupport_cost

/-- Feasibility permits arbitrary indexing types, arbitrary overlap, and
at most two listed slots. -/
def TwoPieceFeasible (R : ℕ) : Prop :=
  ∃ (ι : Type) (pieces : Finset ι) (support : ι → Finset (Finset (Fin 3))),
    pieces.card ≤ 2 ∧
    (∀ Q : Finset (Fin 3), ∃ i ∈ pieces, Q ∈ support i) ∧
    (∀ i ∈ pieces, dimensionProduct 3 (support i) ≤ R)

/-- Exact cap frontier for all covers in the stated finite support model. -/
theorem two_piece_feasible_iff (R : ℕ) : TwoPieceFeasible R ↔ optimalCap ≤ R := by
  constructor
  · rintro ⟨ι, pieces, support, few, cover, cap⟩
    exact two_piece_cap_lower_bound pieces support R few cover cap
  · intro enough
    refine ⟨Bool, Finset.univ, twoSupport, by decide, ?_, ?_⟩
    · intro Q
      obtain ⟨i, hi⟩ := twoSupport_cover Q
      exact ⟨i, Finset.mem_univ _, hi⟩
    · intro i _
      exact (twoSupport_cost i).le.trans enough

end Research.ContractionTwoPiece

#print axioms Research.ContractionTwoPiece.homogeneous_card_le_three
#print axioms Research.ContractionTwoPiece.card_four_implies_mixed
#print axioms Research.ContractionTwoPiece.four_label_cost_lower
#print axioms Research.ContractionTwoPiece.two_piece_scaled_lower_bound
#print axioms Research.ContractionTwoPiece.optimalCap_scaled
#print axioms Research.ContractionTwoPiece.optimalCap_value
#print axioms Research.ContractionTwoPiece.two_piece_cap_lower_bound
#print axioms Research.ContractionTwoPiece.lowSupport_cost
#print axioms Research.ContractionTwoPiece.highSupport_cost
#print axioms Research.ContractionTwoPiece.twoSupport_cover
#print axioms Research.ContractionTwoPiece.twoSupport_cost
#print axioms Research.ContractionTwoPiece.two_piece_feasible_iff

import Research.ContractionConstruction
import Research.ContractionSlack

/-!
# A sharp threshold below which a support cannot mix grades

Author: Dom the Developer

Every support containing labels of different cardinalities satisfies
`64 * 448^t ≤ 7 * dimensionProduct t support`. Consequently a strict product
cap below `(64/7) * 448^t` forces a single grade, including the empty support.

The proof charges the exact surplus of a mixed pair, then uses monotonicity
under inclusion. The constant is attained by the two labels at `t = 1`.
These are statements about the explicit numerical dimension formula. They
assert neither a matrix-rank identification nor a factoring runtime bound.
-/

namespace Research.ContractionThreshold

open Finset Research.ContractionCover Research.ContractionConstruction
  Research.ContractionSlack

private theorem seven_square_minimum (z : ℕ) (hz : 7 ≤ z) :
    36 * z ≤ 7 * (z - 1) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hz
  have subtract : 7 + k - 1 = 6 + k := by omega
  rw [subtract]
  calc
    36 * (7 + k) ≤ 36 * (7 + k) + k * (7 * k + 48) := by omega
    _ = 7 * (6 + k) ^ 2 := by ring

/-- Every pair of distinct admissible grades incurs at least the adjacent-grade
surplus. Multiplication by seven keeps the statement entirely in naturals. -/
theorem gradeSlack_mixed_lower {t a b : ℕ} (hat : a ≤ t) (hbt : b ≤ t)
    (mixed : a ≠ b) :
    36 * 448 ^ t ≤ 7 * gradeSlack t a b := by
  have gapPositive : 1 ≤ max a b - min a b := by omega
  have gapBound : max a b - min a b ≤ t := by omega
  have power : 7 ≤ 7 ^ (max a b - min a b) := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by decide : 0 < 7) gapPositive)
  have penalty := seven_square_minimum _ power
  have base : 448 ^ t =
      (64 ^ t * 7 ^ (t - (max a b - min a b))) * 7 ^ (max a b - min a b) := by
    calc
      448 ^ t = 64 ^ t * 7 ^ t := by rw [← mul_pow]; norm_num
      _ = (64 ^ t * 7 ^ (t - (max a b - min a b))) *
          7 ^ (max a b - min a b) := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel gapBound]
  calc
    36 * 448 ^ t = (64 ^ t * 7 ^ (t - (max a b - min a b))) *
        (36 * 7 ^ (max a b - min a b)) := by rw [base]; ring
    _ ≤ (64 ^ t * 7 ^ (t - (max a b - min a b))) *
        (7 * (7 ^ (max a b - min a b) - 1) ^ 2) :=
      Nat.mul_le_mul_left _ penalty
    _ = 7 * gradeSlack t a b := by unfold gradeSlack; ring

/-- The product of a two-label support is its two diagonal terms plus the
exact crossed-pair surplus. -/
theorem mixed_pair_dimension_product (t : ℕ) (A B : Finset (Fin t))
    (mixed : A.card ≠ B.card) :
    dimensionProduct t {A, B} = 4 * 448 ^ t + gradeSlack t A.card B.card := by
  have different : A ≠ B := fun equal => mixed (congrArg Finset.card equal)
  calc
    dimensionProduct t {A, B} =
        (rowDim t A.card + rowDim t B.card) *
          (colDim t A.card + colDim t B.card) := by
      simp [dimensionProduct, different]
    _ = rowDim t A.card * colDim t A.card + rowDim t B.card * colDim t B.card +
        (rowDim t A.card * colDim t B.card + rowDim t B.card * colDim t A.card) := by
      ring
    _ = 4 * 448 ^ t + gradeSlack t A.card B.card := by
      rw [grade_product (card_finset_fin_le A), grade_product (card_finset_fin_le B),
        cross_pair_slack (card_finset_fin_le A) (card_finset_fin_le B)]
      ring

/-- A mixed pair alone already meets the sharp numerical threshold. -/
theorem mixed_pair_threshold (t : ℕ) (A B : Finset (Fin t))
    (mixed : A.card ≠ B.card) :
    64 * 448 ^ t ≤ 7 * dimensionProduct t {A, B} := by
  have penalty := gradeSlack_mixed_lower (card_finset_fin_le A) (card_finset_fin_le B) mixed
  rw [mixed_pair_dimension_product t A B mixed]
  omega

/-- Any support containing two different grades meets the pair threshold. -/
theorem mixed_support_threshold (t : ℕ) (support : Finset (Finset (Fin t)))
    (A B : Finset (Fin t)) (hA : A ∈ support) (hB : B ∈ support)
    (mixed : A.card ≠ B.card) :
    64 * 448 ^ t ≤ 7 * dimensionProduct t support := by
  have subset : ({A, B} : Finset (Finset (Fin t))) ⊆ support := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hA, hB⟩
  exact (mixed_pair_threshold t A B mixed).trans
    (Nat.mul_le_mul_left 7 (dimensionProduct_mono t subset))

/-- Below the strict threshold every pair of labels has the same cardinality.
The empty support is included without a separate nonemptiness hypothesis. -/
theorem low_cap_uniform_grade (t : ℕ) (support : Finset (Finset (Fin t)))
    (cap : 7 * dimensionProduct t support < 64 * 448 ^ t) :
    ∀ A ∈ support, ∀ B ∈ support, A.card = B.card := by
  intro A hA B hB
  by_contra mixed
  have lower := mixed_support_threshold t support A B hA hB mixed
  omega

/-- A support below the threshold attains its local quadratic bound exactly. -/
theorem low_cap_exact_dimension (t : ℕ) (support : Finset (Finset (Fin t)))
    (cap : 7 * dimensionProduct t support < 64 * 448 ^ t) :
    dimensionProduct t support = 448 ^ t * support.card ^ 2 :=
  (support_dimension_eq_iff_uniform_grade t support).mpr
    (low_cap_uniform_grade t support cap)

/-- The universal threshold cannot be increased: these two different grades
attain equality at the one-coordinate instance. -/
theorem mixed_threshold_sharp :
    (∅ : Finset (Fin 1)).card ≠ ({0} : Finset (Fin 1)).card ∧
      7 * dimensionProduct 1 ({∅, {0}} : Finset (Finset (Fin 1))) = 64 * 448 ^ 1 := by
  norm_num [dimensionProduct, rowDim, colDim]

end Research.ContractionThreshold

#print axioms Research.ContractionThreshold.gradeSlack_mixed_lower
#print axioms Research.ContractionThreshold.mixed_pair_dimension_product
#print axioms Research.ContractionThreshold.mixed_pair_threshold
#print axioms Research.ContractionThreshold.mixed_support_threshold
#print axioms Research.ContractionThreshold.low_cap_uniform_grade
#print axioms Research.ContractionThreshold.low_cap_exact_dimension
#print axioms Research.ContractionThreshold.mixed_threshold_sharp

import Research.ContractionCover

/-!
# Exact grade-mixing surplus in the contraction dimension bound

Author: Dom the Developer

The quadratic lower bound from `ContractionCover` has an exact, nonnegative
surplus. For ordered grades `a ≤ b ≤ t`, the crossed pair contributes
`2 * 448^t + 64^t * 7^(t-(b-a)) * (7^(b-a)-1)^2`.

Summing this identity gives a division-free formula for twice the support
dimension product. Equality in the quadratic lower bound holds exactly when
all labels in the support have the same cardinality. Empty supports are
included, and every support containing two different grades is strictly
above the bound.

These theorems concern the explicit numerical `dimensionProduct`. Any
identification with matrix rank requires its own diagonal-support proof.
No statement here is a running-time lower bound for arbitrary factoring.
-/

namespace Research.ContractionSlack

open Finset Research.ContractionCover

private theorem cross_product_formula (t a b : ℕ) :
    rowDim t a * colDim t b = 64 ^ t * 7 ^ (a + (t - b)) := by
  calc
    rowDim t a * colDim t b = (8 * 8) ^ t * (7 ^ a * 7 ^ (t - b)) := by
      unfold rowDim colDim
      rw [mul_pow]
      ring
    _ = 64 ^ t * 7 ^ (a + (t - b)) := by norm_num [pow_add]

private theorem square_surplus (K z : ℕ) (hz : 0 < z) :
    K + K * z ^ 2 = 2 * (K * z) + K * (z - 1) ^ 2 := by
  cases z with
  | zero => omega
  | succ z =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Exact surplus for an ordered pair of admissible grades. -/
theorem ordered_cross_pair_slack {t a b : ℕ} (hab : a ≤ b) (hbt : b ≤ t) :
    rowDim t a * colDim t b + rowDim t b * colDim t a =
      2 * 448 ^ t + 64 ^ t * 7 ^ (t - (b - a)) * (7 ^ (b - a) - 1) ^ 2 := by
  have hd : b - a ≤ t := by omega
  have low : a + (t - b) = t - (b - a) := by omega
  have high : b + (t - a) = (t - (b - a)) + (b - a) * 2 := by omega
  have base : 448 ^ t = (64 ^ t * 7 ^ (t - (b - a))) * 7 ^ (b - a) := by
    calc
      448 ^ t = 64 ^ t * 7 ^ t := by rw [← mul_pow]; norm_num
      _ = (64 ^ t * 7 ^ (t - (b - a))) * 7 ^ (b - a) := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
  calc
    rowDim t a * colDim t b + rowDim t b * colDim t a =
        (64 ^ t * 7 ^ (t - (b - a))) +
          (64 ^ t * 7 ^ (t - (b - a))) * (7 ^ (b - a)) ^ 2 := by
      rw [cross_product_formula, low, cross_product_formula, high, pow_add, pow_mul]
      ring
    _ = 2 * ((64 ^ t * 7 ^ (t - (b - a))) * 7 ^ (b - a)) +
        (64 ^ t * 7 ^ (t - (b - a))) * (7 ^ (b - a) - 1) ^ 2 :=
      square_surplus _ _ (Nat.pow_pos (by decide))
    _ = 2 * 448 ^ t + 64 ^ t * 7 ^ (t - (b - a)) * (7 ^ (b - a) - 1) ^ 2 := by
      rw [← base]

/-- A symmetric natural-number surplus; its grade gap is `max a b - min a b`. -/
def gradeSlack (t a b : ℕ) : ℕ :=
  64 ^ t * 7 ^ (t - (max a b - min a b)) *
    (7 ^ (max a b - min a b) - 1) ^ 2

/-- The surplus does not depend on the order of the two grades. -/
theorem gradeSlack_symm (t a b : ℕ) : gradeSlack t a b = gradeSlack t b a := by
  unfold gradeSlack
  rw [max_comm a b, min_comm a b]

/-- Any two different grades have strictly positive surplus. -/
theorem gradeSlack_pos_of_ne (t a b : ℕ) (hne : a ≠ b) :
    0 < gradeSlack t a b := by
  have gap : 0 < max a b - min a b := by omega
  have power : (7 : ℕ) ^ 0 < 7 ^ (max a b - min a b) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 7)).mpr gap
  have difference : 0 < 7 ^ (max a b - min a b) - 1 := by
    norm_num only [Nat.pow_zero] at power
    omega
  unfold gradeSlack
  exact Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (Nat.pow_pos difference)

/-- Zero surplus characterizes equal grades, without additional bounds. -/
theorem gradeSlack_eq_zero_iff (t a b : ℕ) : gradeSlack t a b = 0 ↔ a = b := by
  constructor
  · intro hzero
    by_contra hne
    have positive := gradeSlack_pos_of_ne t a b hne
    omega
  · intro hab
    subst b
    simp [gradeSlack]

/-- Exact crossed-pair identity without choosing an ordering of the grades. -/
theorem cross_pair_slack {t a b : ℕ} (hat : a ≤ t) (hbt : b ≤ t) :
    rowDim t a * colDim t b + rowDim t b * colDim t a =
      2 * 448 ^ t + gradeSlack t a b := by
  rcases le_total a b with hab | hba
  · simpa only [gradeSlack, max_eq_right hab, min_eq_left hab] using
      ordered_cross_pair_slack hab hbt
  · rw [add_comm (rowDim t a * colDim t b) (rowDim t b * colDim t a)]
    simpa only [gradeSlack, max_eq_left hba, min_eq_right hba] using
      ordered_cross_pair_slack hba hat

/-- Mixing two strictly ordered admissible grades makes the pair bound strict. -/
theorem ordered_cross_pair_strict {t a b : ℕ} (hab : a < b) (hbt : b ≤ t) :
    2 * 448 ^ t < rowDim t a * colDim t b + rowDim t b * colDim t a := by
  have identity := cross_pair_slack (hab.le.trans hbt) hbt
  have positive := gradeSlack_pos_of_ne t a b (Nat.ne_of_lt hab)
  omega

/-- Exact finite-support surplus. Doubling avoids any division in `ℕ`. -/
theorem support_slack_identity (t : ℕ) (support : Finset (Finset (Fin t))) :
    2 * dimensionProduct t support =
      2 * 448 ^ t * support.card ^ 2 +
        ∑ A ∈ support, ∑ B ∈ support, gradeSlack t A.card B.card := by
  have product :
      (∑ A ∈ support, ∑ B ∈ support, rowDim t A.card * colDim t B.card) =
        dimensionProduct t support := by
    unfold dimensionProduct
    exact (Finset.sum_mul_sum _ _ _ _).symm
  have swapped :
      (∑ A ∈ support, ∑ B ∈ support, rowDim t B.card * colDim t A.card) =
        dimensionProduct t support := by
    rw [Finset.sum_comm]
    exact product
  calc
    2 * dimensionProduct t support =
        dimensionProduct t support + dimensionProduct t support := by omega
    _ = ∑ A ∈ support, ∑ B ∈ support,
        (rowDim t A.card * colDim t B.card + rowDim t B.card * colDim t A.card) := by
      simp only [Finset.sum_add_distrib]
      rw [product, swapped]
    _ = ∑ A ∈ support, ∑ B ∈ support,
        (2 * 448 ^ t + gradeSlack t A.card B.card) := by
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro B _
      exact cross_pair_slack (card_finset_fin_le A) (card_finset_fin_le B)
    _ = 2 * 448 ^ t * support.card ^ 2 +
        ∑ A ∈ support, ∑ B ∈ support, gradeSlack t A.card B.card := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul]
      ring

/-- The support bound is an equality exactly for supports of a single grade.
The right side is vacuously true for the empty support. -/
theorem support_dimension_eq_iff_uniform_grade
    (t : ℕ) (support : Finset (Finset (Fin t))) :
    dimensionProduct t support = 448 ^ t * support.card ^ 2 ↔
      ∀ A ∈ support, ∀ B ∈ support, A.card = B.card := by
  have identity := support_slack_identity t support
  constructor
  · intro heq
    have zero : (∑ A ∈ support, ∑ B ∈ support, gradeSlack t A.card B.card) = 0 := by
      rw [heq] at identity
      simp only [mul_assoc] at identity
      omega
    simpa only [Finset.sum_eq_zero_iff, gradeSlack_eq_zero_iff] using zero
  · intro uniform
    have zero : (∑ A ∈ support, ∑ B ∈ support, gradeSlack t A.card B.card) = 0 := by
      simpa only [Finset.sum_eq_zero_iff, gradeSlack_eq_zero_iff] using uniform
    rw [zero, add_zero] at identity
    simp only [mul_assoc] at identity
    omega

/-- Every support with two different grades strictly exceeds the quadratic bound. -/
theorem support_dimension_strict_of_mixed (t : ℕ)
    (support : Finset (Finset (Fin t))) (A B : Finset (Fin t))
    (hA : A ∈ support) (hB : B ∈ support) (mixed : A.card ≠ B.card) :
    448 ^ t * support.card ^ 2 < dimensionProduct t support := by
  have lower := support_dimension_bound t support
  have different : dimensionProduct t support ≠ 448 ^ t * support.card ^ 2 := by
    intro heq
    exact mixed ((support_dimension_eq_iff_uniform_grade t support).mp heq A hA B hB)
  omega

end Research.ContractionSlack

#print axioms Research.ContractionSlack.ordered_cross_pair_slack
#print axioms Research.ContractionSlack.gradeSlack_symm
#print axioms Research.ContractionSlack.gradeSlack_pos_of_ne
#print axioms Research.ContractionSlack.gradeSlack_eq_zero_iff
#print axioms Research.ContractionSlack.cross_pair_slack
#print axioms Research.ContractionSlack.ordered_cross_pair_strict
#print axioms Research.ContractionSlack.support_slack_identity
#print axioms Research.ContractionSlack.support_dimension_eq_iff_uniform_grade
#print axioms Research.ContractionSlack.support_dimension_strict_of_mixed

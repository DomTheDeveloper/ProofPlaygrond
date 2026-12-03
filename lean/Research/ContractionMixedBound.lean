import Research.ContractionSlack
import Research.ContractionThreshold

/-!
# A sharp cardinality-dependent cost for mixing grades

Author: Dom the Developer

Every mixed support of cardinality k satisfies
`448^t * (7*k^2 + 36*(k-1)) ≤ 7*dimensionProduct t support`.
The proof counts ordered cross-grade pairs for an arbitrary finite coloring,
then charges their certified minimum surplus. The family consisting of the
empty label and all singleton labels attains the bound for every positive t.

All statements concern the explicit numerical dimension formula. They do not
assert a matrix-rank identification or a running-time bound for factoring.
-/

namespace Research.ContractionMixedBound

open Finset Research.ContractionCover Research.ContractionConstruction
  Research.ContractionSlack Research.ContractionThreshold

/-- Count ordered pairs whose grades differ, excluding equal-grade pairs. -/
def orderedCrossCount {α : Type*} (support : Finset α) (grade : α → ℕ) : ℕ :=
  ∑ A ∈ support, (support.filter fun B => grade A ≠ grade B).card

private theorem positive_product_bound (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a + b - 1 ≤ a * b := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
  have bound : (1 + x) + (1 + y) ≤ (1 + x) * (1 + y) + 1 := by
    calc
      (1 + x) + (1 + y) ≤ (1 + x) + (1 + y) + x * y := by omega
      _ = (1 + x) * (1 + y) + 1 := by ring
  omega

/-- A finite coloring with at least two grades has at least `2*(k-1)`
ordered cross-grade pairs. No restriction on the number of grades is needed. -/
theorem ordered_cross_count_lower {α : Type*} (support : Finset α) (grade : α → ℕ)
    (A B : α) (hA : A ∈ support) (hB : B ∈ support) (mixed : grade A ≠ grade B) :
    2 * (support.card - 1) ≤ orderedCrossCount support grade := by
  let U := support.filter fun C => grade C = grade A
  let V := support.filter fun C => ¬ grade C = grade A
  let count := fun C => (support.filter fun E => grade C ≠ grade E).card
  have hAU : A ∈ U := Finset.mem_filter.mpr ⟨hA, rfl⟩
  have hBV : B ∈ V := Finset.mem_filter.mpr ⟨hB, Ne.symm mixed⟩
  have positiveU : 0 < U.card := Finset.card_pos.mpr ⟨A, hAU⟩
  have positiveV : 0 < V.card := Finset.card_pos.mpr ⟨B, hBV⟩
  have total : U.card + V.card = support.card :=
    Finset.card_filter_add_card_filter_not (fun C => grade C = grade A)
  have rowU : ∀ C ∈ U, V.card ≤ count C := by
    intro C hC
    apply Finset.card_le_card
    intro E hE
    have same := (Finset.mem_filter.mp hC).2
    obtain ⟨member, different⟩ := Finset.mem_filter.mp hE
    exact Finset.mem_filter.mpr ⟨member, fun equal => different (equal.symm.trans same)⟩
  have rowV : ∀ C ∈ V, U.card ≤ count C := by
    intro C hC
    apply Finset.card_le_card
    intro E hE
    have different := (Finset.mem_filter.mp hC).2
    obtain ⟨member, same⟩ := Finset.mem_filter.mp hE
    exact Finset.mem_filter.mpr ⟨member, fun equal => different (equal.trans same)⟩
  have sumU : U.card * V.card ≤ ∑ C ∈ U, count C := by
    calc
      U.card * V.card = ∑ _C ∈ U, V.card := by simp
      _ ≤ ∑ C ∈ U, count C := Finset.sum_le_sum rowU
  have sumV : V.card * U.card ≤ ∑ C ∈ V, count C := by
    calc
      V.card * U.card = ∑ _C ∈ V, U.card := by simp
      _ ≤ ∑ C ∈ V, count C := Finset.sum_le_sum rowV
  have product : support.card - 1 ≤ U.card * V.card := by
    rw [← total]
    exact positive_product_bound U.card V.card positiveU positiveV
  calc
    2 * (support.card - 1) ≤ 2 * (U.card * V.card) := Nat.mul_le_mul_left 2 product
    _ = U.card * V.card + V.card * U.card := by ring
    _ ≤ (∑ C ∈ U, count C) + ∑ C ∈ V, count C := Nat.add_le_add sumU sumV
    _ = ∑ C ∈ support, count C :=
      Finset.sum_filter_add_sum_filter_not support (fun C => grade C = grade A) count
    _ = orderedCrossCount support grade := rfl

/-- Every ordered cross-grade pair contributes the certified minimum penalty
to seven times the full ordered surplus sum. -/
theorem slack_sum_cross_count_lower (t : ℕ) (support : Finset (Finset (Fin t))) :
    36 * 448 ^ t * orderedCrossCount support Finset.card ≤
      7 * ∑ A ∈ support, ∑ B ∈ support, gradeSlack t A.card B.card := by
  have row (A : Finset (Fin t)) :
      36 * 448 ^ t * (support.filter fun B => A.card ≠ B.card).card ≤
        7 * ∑ B ∈ support, gradeSlack t A.card B.card := by
    calc
      36 * 448 ^ t * (support.filter fun B => A.card ≠ B.card).card =
          ∑ _B ∈ support.filter (fun B => A.card ≠ B.card), 36 * 448 ^ t := by
        simp [Nat.mul_comm]
      _ ≤ ∑ B ∈ support.filter (fun B => A.card ≠ B.card),
          7 * gradeSlack t A.card B.card := by
        apply Finset.sum_le_sum
        intro B hB
        exact gradeSlack_mixed_lower (card_finset_fin_le A) (card_finset_fin_le B)
          (Finset.mem_filter.mp hB).2
      _ ≤ ∑ B ∈ support, 7 * gradeSlack t A.card B.card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 7 * ∑ B ∈ support, gradeSlack t A.card B.card := (Finset.mul_sum _ _ _).symm
  calc
    36 * 448 ^ t * orderedCrossCount support Finset.card =
        ∑ A ∈ support, 36 * 448 ^ t * (support.filter fun B => A.card ≠ B.card).card := by
      unfold orderedCrossCount
      rw [Finset.mul_sum]
    _ ≤ ∑ A ∈ support, 7 * ∑ B ∈ support, gradeSlack t A.card B.card :=
      Finset.sum_le_sum (fun A _ => row A)
    _ = 7 * ∑ A ∈ support, ∑ B ∈ support, gradeSlack t A.card B.card :=
      (Finset.mul_sum _ _ _).symm

/-- The full ordered surplus grows at least linearly with the support size. -/
theorem mixed_slack_lower (t : ℕ) (support : Finset (Finset (Fin t)))
    (A B : Finset (Fin t)) (hA : A ∈ support) (hB : B ∈ support)
    (mixed : A.card ≠ B.card) :
    72 * 448 ^ t * (support.card - 1) ≤
      7 * ∑ C ∈ support, ∑ E ∈ support, gradeSlack t C.card E.card := by
  calc
    72 * 448 ^ t * (support.card - 1) = 36 * 448 ^ t * (2 * (support.card - 1)) := by ring
    _ ≤ 36 * 448 ^ t * orderedCrossCount support Finset.card :=
      Nat.mul_le_mul_left _ (ordered_cross_count_lower support Finset.card A B hA hB mixed)
    _ ≤ 7 * ∑ C ∈ support, ∑ E ∈ support, gradeSlack t C.card E.card :=
      slack_sum_cross_count_lower t support

/-- The all-size mixed-support bound, stated without division or real numbers. -/
theorem mixed_dimension_bound (t : ℕ) (support : Finset (Finset (Fin t)))
    (A B : Finset (Fin t)) (hA : A ∈ support) (hB : B ∈ support)
    (mixed : A.card ≠ B.card) :
    448 ^ t * (7 * support.card ^ 2 + 36 * (support.card - 1)) ≤
      7 * dimensionProduct t support := by
  have penalty := mixed_slack_lower t support A B hA hB mixed
  have identity := support_slack_identity t support
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide : 0 < 2)
  calc
    2 * (448 ^ t * (7 * support.card ^ 2 + 36 * (support.card - 1))) =
        7 * (2 * 448 ^ t * support.card ^ 2) + 72 * 448 ^ t * (support.card - 1) := by ring
    _ ≤ 7 * (2 * 448 ^ t * support.card ^ 2) +
        7 * ∑ C ∈ support, ∑ E ∈ support, gradeSlack t C.card E.card :=
      Nat.add_le_add_left penalty _
    _ = 7 * (2 * 448 ^ t * support.card ^ 2 +
        ∑ C ∈ support, ∑ E ∈ support, gradeSlack t C.card E.card) := by ring
    _ = 7 * (2 * dimensionProduct t support) := by rw [← identity]
    _ = 2 * (7 * dimensionProduct t support) := by ring

/-- Existential form of the same bound for an arbitrary mixed support. -/
theorem mixed_dimension_bound_of_exists (t : ℕ) (support : Finset (Finset (Fin t)))
    (mixed : ∃ A ∈ support, ∃ B ∈ support, A.card ≠ B.card) :
    448 ^ t * (7 * support.card ^ 2 + 36 * (support.card - 1)) ≤
      7 * dimensionProduct t support := by
  obtain ⟨A, hA, B, hB, different⟩ := mixed
  exact mixed_dimension_bound t support A B hA hB different

/-- An executable family: the empty label together with every singleton label. -/
def attainingSupport (t : ℕ) : Finset (Finset (Fin t)) :=
  insert ∅ (layer t 1)

theorem attainingSupport_card (t : ℕ) : (attainingSupport t).card = t + 1 := by
  simp [attainingSupport]

/-- Every positive-coordinate member of the family contains two grades. -/
theorem attainingSupport_mixed (t : ℕ) (positive : 0 < t) :
    ∃ A ∈ attainingSupport t, ∃ B ∈ attainingSupport t, A.card ≠ B.card := by
  let i : Fin t := ⟨0, positive⟩
  refine ⟨∅, ?_, {i}, ?_, ?_⟩
  · simp [attainingSupport]
  · simp [attainingSupport]
  · simp

/-- Exact all-size cost of the attaining family; its cardinality is t+1. -/
theorem attainingSupport_dimension (t : ℕ) (positive : 0 < t) :
    7 * dimensionProduct t (attainingSupport t) =
      448 ^ t * (7 * (t + 1) ^ 2 + 36 * t) := by
  have empty_not : (∅ : Finset (Fin t)) ∉ layer t 1 := by simp
  have rows : (∑ Q ∈ layer t 1, rowDim t Q.card) = t * rowDim t 1 := by
    calc
      (∑ Q ∈ layer t 1, rowDim t Q.card) = ∑ _Q ∈ layer t 1, rowDim t 1 :=
        Finset.sum_congr rfl (fun Q hQ => by rw [(mem_layer t 1 Q).mp hQ])
      _ = t * rowDim t 1 := by simp
  have cols : (∑ Q ∈ layer t 1, colDim t Q.card) = t * colDim t 1 := by
    calc
      (∑ Q ∈ layer t 1, colDim t Q.card) = ∑ _Q ∈ layer t 1, colDim t 1 :=
        Finset.sum_congr rfl (fun Q hQ => by rw [(mem_layer t 1 Q).mp hQ])
      _ = t * colDim t 1 := by simp
  have product : dimensionProduct t (attainingSupport t) =
      (rowDim t 0 + t * rowDim t 1) * (colDim t 0 + t * colDim t 1) := by
    unfold dimensionProduct attainingSupport
    rw [Finset.sum_insert empty_not, Finset.sum_insert empty_not, rows, cols]
    simp only [Finset.card_empty]
  have power : (7 : ℕ) ^ t = 7 ^ (t - 1) * 7 := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ t by omega)]
  have base : (448 : ℕ) ^ t = (8 ^ t * 8 ^ t) * 7 ^ t := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  rw [product]
  unfold rowDim colDim
  simp only [Nat.sub_zero, pow_zero, pow_one, Nat.mul_one, base, power]
  ring

/-- The strengthened lower bound is attained for every t>0 by an explicit
mixed support. Thus its size-dependent constants cannot be universally raised. -/
theorem attainingSupport_bound_eq (t : ℕ) (positive : 0 < t) :
    7 * dimensionProduct t (attainingSupport t) =
      448 ^ t * (7 * (attainingSupport t).card ^ 2 +
        36 * ((attainingSupport t).card - 1)) := by
  simpa only [attainingSupport_card, Nat.add_sub_cancel] using
    attainingSupport_dimension t positive

end Research.ContractionMixedBound

#print axioms Research.ContractionMixedBound.ordered_cross_count_lower
#print axioms Research.ContractionMixedBound.slack_sum_cross_count_lower
#print axioms Research.ContractionMixedBound.mixed_slack_lower
#print axioms Research.ContractionMixedBound.mixed_dimension_bound
#print axioms Research.ContractionMixedBound.mixed_dimension_bound_of_exists
#print axioms Research.ContractionMixedBound.attainingSupport_card
#print axioms Research.ContractionMixedBound.attainingSupport_mixed
#print axioms Research.ContractionMixedBound.attainingSupport_dimension
#print axioms Research.ContractionMixedBound.attainingSupport_bound_eq

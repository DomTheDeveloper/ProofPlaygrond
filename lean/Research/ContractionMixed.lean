import Research.ContractionSlack
import Research.ContractionThreshold

/-!
# Sharp mixed-support dimension bound and equality

Author: Dom the Developer

A mixed support of cardinality k has product at least
448^t * (7*k^2 + 36*(k-1)) / 7. Equality means precisely two
adjacent grades, with one grade represented by a single label.

This source re-establishes the results after loss of the original source.
All claims concern the numerical support-dimension model; matrix and runtime
interpretations require their own additional hypotheses.
-/

namespace Research.ContractionMixed

open Finset Research.ContractionCover Research.ContractionConstruction
  Research.ContractionSlack Research.ContractionThreshold

/-- A support is mixed when it contains labels of different cardinalities. -/
def Mixed {t : ℕ} (support : Finset (Finset (Fin t))) : Prop :=
  ∃ A ∈ support, ∃ B ∈ support, A.card ≠ B.card

/-- Failure to mix grades is exactly homogeneity, including empty supports. -/
theorem not_mixed_iff_uniform {t : ℕ} (support : Finset (Finset (Fin t))) :
    ¬ Mixed support ↔ ∀ A ∈ support, ∀ B ∈ support, A.card = B.card := by
  simp only [Mixed, not_exists, not_and, not_not]

/-- Two adjacent grades, with one grade represented by a single label. -/
def AdjacentSingleton {t : ℕ} (support : Finset (Finset (Fin t))) : Prop :=
  ∃ pivot ∈ support, ∃ other ∈ support.erase pivot,
    max pivot.card other.card - min pivot.card other.card = 1 ∧
      ∀ Q ∈ support.erase pivot, Q.card = other.card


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

/-- Sharp division-free bound for an arbitrary mixed support. -/
theorem mixed_support_dimension_bound (t : ℕ) (support : Finset (Finset (Fin t)))
    (mixed : Mixed support) :
    448 ^ t * (7 * support.card ^ 2 + 36 * (support.card - 1)) ≤
      7 * dimensionProduct t support :=
  mixed_dimension_bound_of_exists t support mixed

/-- The amount exceeding the homogeneous quadratic cost. -/
theorem mixed_support_surplus_bound (t : ℕ) (support : Finset (Finset (Fin t)))
    (mixed : Mixed support) :
    36 * 448 ^ t * (support.card - 1) ≤
      7 * (dimensionProduct t support - 448 ^ t * support.card ^ 2) := by
  have lower := mixed_support_dimension_bound t support mixed
  have floor := support_dimension_bound t support
  have split : dimensionProduct t support =
      (dimensionProduct t support - 448 ^ t * support.card ^ 2) +
        448 ^ t * support.card ^ 2 := by omega
  rw [split] at lower
  nlinarith


/-- The pair penalty is minimal exactly for adjacent grades. -/
theorem gradeSlack_minimum_iff {t a b : ℕ} (ha : a ≤ t) (hb : b ≤ t)
    (different : a ≠ b) :
    7 * gradeSlack t a b = 36 * 448 ^ t ↔ max a b - min a b = 1 := by
  let d := max a b - min a b
  let K := 64 ^ t * 7 ^ (t - d)
  have dpos : 1 ≤ d := by dsimp [d]; omega
  have dt : d ≤ t := by dsimp [d]; omega
  have Kpos : 0 < K := Nat.mul_pos (by positivity) (by positivity)
  have base : 448 ^ t = K * 7 ^ d := by
    dsimp [K]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel dt, ← mul_pow]
    norm_num
  have slack : gradeSlack t a b = K * (7 ^ d - 1) ^ 2 := rfl
  constructor
  · intro equal
    rw [slack, base] at equal
    have poly : 7 * (7 ^ d - 1) ^ 2 = 36 * 7 ^ d := by nlinarith
    have power : 7 ≤ 7 ^ d := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 7) dpos
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le power
    have subtraction : 7 ^ d - 1 = 6 + z := by omega
    rw [subtraction, hz] at poly
    have zzero : z = 0 := by nlinarith
    have exactPower : 7 ^ d = 7 := by omega
    by_contra no
    have large : 2 ≤ d := by dsimp [d] at *; omega
    have lower := Nat.pow_le_pow_right (by decide : 0 < 7) large
    norm_num [exactPower] at lower
  · intro adjacent
    change d = 1 at adjacent
    rw [slack, base, adjacent]
    norm_num
    ring

/-- A tight cross-grade count forces one grade class to be a singleton. -/
theorem singleton_grade_of_tight_cross_count (t : ℕ)
    (support : Finset (Finset (Fin t))) (mixed : Mixed support)
    (tight : orderedCrossCount support Finset.card = 2 * (support.card - 1)) :
    ∃ pivot ∈ support, ∃ other ∈ support.erase pivot,
      pivot.card ≠ other.card ∧ ∀ Q ∈ support.erase pivot, Q.card = other.card := by
  have smallRow : ∃ A ∈ support, (support.filter fun B => A.card ≠ B.card).card ≤ 1 := by
    by_contra none
    push Not at none
    have lower : 2 * support.card ≤ orderedCrossCount support Finset.card := by
      calc
        2 * support.card = ∑ _A ∈ support, 2 := by simp [Nat.mul_comm]
        _ ≤ orderedCrossCount support Finset.card := by
          apply Finset.sum_le_sum
          intro A hA
          have := none A hA
          omega
    obtain ⟨A, hA, B, hB, different⟩ := mixed
    have positive : 0 < support.card := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  obtain ⟨other, ho, small⟩ := smallRow
  obtain ⟨A, hA, B, hB, different⟩ := mixed
  have neighbor : ∃ pivot ∈ support, other.card ≠ pivot.card := by
    by_cases same : other.card = A.card
    · exact ⟨B, hB, fun equal => different (same.symm.trans equal)⟩
    · exact ⟨A, hA, same⟩
  obtain ⟨pivot, hp, different⟩ := neighbor
  have distinct : other ≠ pivot := fun equal => different (congrArg Finset.card equal)
  have pivotFilter : pivot ∈ support.filter (fun Q => other.card ≠ Q.card) :=
    Finset.mem_filter.mpr ⟨hp, different⟩
  refine ⟨pivot, hp, other, Finset.mem_erase.mpr ⟨distinct, ho⟩, Ne.symm different, ?_⟩
  intro Q hQ
  by_contra unequal
  have qFilter : Q ∈ support.filter (fun Q => other.card ≠ Q.card) :=
    Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hQ, Ne.symm unequal⟩
  have same := Finset.card_le_one.mp small Q qFilter pivot pivotFilter
  exact (Finset.mem_erase.mp hQ).1 same

private def pairPenalty (t : ℕ) (A B : Finset (Fin t)) : ℕ :=
  if A.card ≠ B.card then 36 * 448 ^ t else 0

private theorem pairPenalty_le (t : ℕ) (A B : Finset (Fin t)) :
    pairPenalty t A B ≤ 7 * gradeSlack t A.card B.card := by
  unfold pairPenalty
  split_ifs with different
  · exact gradeSlack_mixed_lower (card_finset_fin_le A) (card_finset_fin_le B) different
  · exact Nat.zero_le _

private theorem pairPenalty_sum (t : ℕ) (support : Finset (Finset (Fin t))) :
    (∑ A ∈ support, ∑ B ∈ support, pairPenalty t A B) =
      36 * 448 ^ t * orderedCrossCount support Finset.card := by
  unfold orderedCrossCount
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  unfold pairPenalty
  rw [← Finset.sum_filter]
  simp [Nat.mul_comm]

private theorem minimal_pairs_of_exact_slack (t : ℕ)
    (support : Finset (Finset (Fin t)))
    (tight : 7 * (∑ A ∈ support, ∑ B ∈ support, gradeSlack t A.card B.card) =
      36 * 448 ^ t * orderedCrossCount support Finset.card) :
    ∀ A ∈ support, ∀ B ∈ support, A.card ≠ B.card →
      max A.card B.card - min A.card B.card = 1 := by
  have sumExact : (∑ A ∈ support, ∑ B ∈ support, pairPenalty t A B) =
      ∑ A ∈ support, ∑ B ∈ support, 7 * gradeSlack t A.card B.card := by
    rw [pairPenalty_sum, ← tight]
    simp only [← Finset.mul_sum]
  have rows : ∀ A ∈ support, (∑ B ∈ support, pairPenalty t A B) ≤
      ∑ B ∈ support, 7 * gradeSlack t A.card B.card :=
    fun A _ => Finset.sum_le_sum (fun B _ => pairPenalty_le t A B)
  intro A hA B hB different
  have rowExact := (Finset.sum_eq_sum_iff_of_le rows).mp sumExact A hA
  have exactPair := (Finset.sum_eq_sum_iff_of_le
    (fun B (_ : B ∈ support) => pairPenalty_le t A B)).mp rowExact B hB
  have exactSlack : 7 * gradeSlack t A.card B.card = 36 * 448 ^ t := by
    simpa [pairPenalty, different] using exactPair.symm
  exact (gradeSlack_minimum_iff (card_finset_fin_le A) (card_finset_fin_le B)
    different).mp exactSlack

/-- An adjacent singleton grade attains the sharp mixed-support bound. -/
theorem adjacentSingleton_dimension (t : ℕ) (support : Finset (Finset (Fin t)))
    (shape : AdjacentSingleton support) :
    7 * dimensionProduct t support =
      448 ^ t * (7 * support.card ^ 2 + 36 * (support.card - 1)) := by
  obtain ⟨pivot, hp, other, ho, adjacent, uniform⟩ := shape
  let rest := support.erase pivot
  have notMember : pivot ∉ rest := by simp [rest]
  have rows : (∑ Q ∈ rest, rowDim t Q.card) = rest.card * rowDim t other.card := by
    calc
      (∑ Q ∈ rest, rowDim t Q.card) = ∑ _Q ∈ rest, rowDim t other.card :=
        Finset.sum_congr rfl (fun Q hQ => by rw [uniform Q hQ])
      _ = rest.card * rowDim t other.card := by simp
  have cols : (∑ Q ∈ rest, colDim t Q.card) = rest.card * colDim t other.card := by
    calc
      (∑ Q ∈ rest, colDim t Q.card) = ∑ _Q ∈ rest, colDim t other.card :=
        Finset.sum_congr rfl (fun Q hQ => by rw [uniform Q hQ])
      _ = rest.card * colDim t other.card := by simp
  have product : dimensionProduct t support =
      (rowDim t pivot.card + rest.card * rowDim t other.card) *
        (colDim t pivot.card + rest.card * colDim t other.card) := by
    calc
      dimensionProduct t support = dimensionProduct t (insert pivot rest) := by
        rw [show insert pivot rest = support from Finset.insert_erase hp]
      _ = _ := by
        unfold dimensionProduct
        rw [Finset.sum_insert notMember, Finset.sum_insert notMember, rows, cols]
  have diagonalP := grade_product (card_finset_fin_le pivot)
  have diagonalO := grade_product (card_finset_fin_le other)
  have pair := cross_pair_slack (card_finset_fin_le pivot) (card_finset_fin_le other)
  have formula : dimensionProduct t support =
      448 ^ t * (rest.card + 1) ^ 2 + rest.card * gradeSlack t pivot.card other.card := by
    rw [product]
    calc
      _ = rowDim t pivot.card * colDim t pivot.card +
          rest.card * (rowDim t pivot.card * colDim t other.card +
            rowDim t other.card * colDim t pivot.card) +
          rest.card ^ 2 * (rowDim t other.card * colDim t other.card) := by ring
      _ = _ := by rw [diagonalP, diagonalO, pair]; ring
  have different : pivot.card ≠ other.card := by omega
  have minimum := (gradeSlack_minimum_iff (card_finset_fin_le pivot)
    (card_finset_fin_le other) different).mpr adjacent
  have cardinality : rest.card + 1 = support.card := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem hp]
    have positive : 0 < support.card := Finset.card_pos.mpr ⟨pivot, hp⟩
    omega
  have predecessor : support.card - 1 = rest.card := by omega
  rw [formula, predecessor, ← cardinality]
  calc
    _ = 7 * (448 ^ t * (rest.card + 1) ^ 2) +
        rest.card * (7 * gradeSlack t pivot.card other.card) := by ring
    _ = _ := by rw [minimum]; ring

/-- Complete equality classification for the sharp all-size mixed bound. -/
theorem mixed_support_dimension_equality_iff (t : ℕ)
    (support : Finset (Finset (Fin t))) (mixed : Mixed support) :
    7 * dimensionProduct t support =
      448 ^ t * (7 * support.card ^ 2 + 36 * (support.card - 1)) ↔
        AdjacentSingleton support := by
  constructor
  · intro exactDimension
    have identity := support_slack_identity t support
    have slackTight : 7 * (∑ A ∈ support, ∑ B ∈ support,
        gradeSlack t A.card B.card) = 72 * 448 ^ t * (support.card - 1) := by
      nlinarith
    obtain ⟨A, hA, B, hB, different⟩ := mixed
    have lower := ordered_cross_count_lower support Finset.card A B hA hB different
    have upper : orderedCrossCount support Finset.card ≤ 2 * (support.card - 1) := by
      apply Nat.le_of_mul_le_mul_left (c := 36 * 448 ^ t) _ (by positivity)
      calc
        36 * 448 ^ t * orderedCrossCount support Finset.card ≤
            7 * (∑ C ∈ support, ∑ E ∈ support, gradeSlack t C.card E.card) :=
          slack_sum_cross_count_lower t support
        _ = (36 * 448 ^ t) * (2 * (support.card - 1)) := by rw [slackTight]; ring
    have countTight := le_antisymm upper lower
    have pairTight : 7 * (∑ C ∈ support, ∑ E ∈ support, gradeSlack t C.card E.card) =
        36 * 448 ^ t * orderedCrossCount support Finset.card := by
      rw [countTight, slackTight]
      ring
    have pairs := minimal_pairs_of_exact_slack t support pairTight
    obtain ⟨pivot, hp, other, ho, different, uniform⟩ :=
      singleton_grade_of_tight_cross_count t support ⟨A, hA, B, hB, different⟩ countTight
    exact ⟨pivot, hp, other, ho, pairs pivot hp other (Finset.mem_of_mem_erase ho) different,
      uniform⟩
  · exact adjacentSingleton_dimension t support

end Research.ContractionMixed

#print axioms Research.ContractionMixed.mixed_support_dimension_bound
#print axioms Research.ContractionMixed.mixed_support_surplus_bound
#print axioms Research.ContractionMixed.mixed_support_dimension_equality_iff

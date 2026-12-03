import Research.ContractionThree

/-!
# Completing the three-coordinate cover frontier

Author: Dom the Developer

The three-piece optimum is 135 * 448^3 / 7. Its lower bound uses the
general mixed-support penalty and the two extreme labels; the upper bound
is an explicit three-piece partition. Together with the two-piece optimum,
one-piece full support, and the low-cap layer constructions, this gives the
complete frontier for every cap and number of pieces at t = 3. Empty pieces,
overlapping supports, and mixed grades are allowed throughout.

These are numerical dimension-product optima, with no machine-time or general
factoring implication.
-/

namespace Research.ContractionThreeFull

open Finset Research.ContractionCover Research.ContractionConstruction
  Research.ContractionBudget Research.ContractionCapFrontier
  Research.ContractionMixed Research.ContractionThree

def threePieceCap : Nat := 1734082560

theorem threePieceCap_identity : 7 * threePieceCap = 135 * 448 ^ 3 := by
  norm_num [threePieceCap]

theorem three_mixed_labels_cap_lower (support : Finset (Finset (Fin 3)))
    (mixed : Mixed support) (large : 3 ≤ support.card) :
    threePieceCap ≤ dimensionProduct 3 support := by
  have lower := mixed_support_dimension_bound 3 support mixed
  have square : 9 ≤ support.card ^ 2 := Nat.pow_le_pow_left large 2
  have pred : 2 ≤ support.card - 1 := by omega
  have coefficient : 135 ≤ 7 * support.card ^ 2 + 36 * (support.card - 1) := by omega
  have scaled := (Nat.mul_le_mul_left (448 ^ 3) coefficient).trans lower
  rw [Nat.mul_comm (448 ^ 3) 135, ← threePieceCap_identity] at scaled
  omega

theorem subcritical_support_card_le_three (R : Nat) (support : Finset (Finset (Fin 3)))
    (below : R < threePieceCap) (cap : dimensionProduct 3 support ≤ R) : support.card ≤ 3 := by
  by_contra tooMany
  have lower := four_labels_cap_lower support (by omega)
  have capOrder : threePieceCap ≤ twoPieceCap := by norm_num [threePieceCap, twoPieceCap]
  omega

/-- A support containing either cardinality extreme loses one unit of capacity
below the three-piece optimum. -/
theorem subcritical_extreme_card_le_two (R : Nat) (support : Finset (Finset (Fin 3)))
    (below : R < threePieceCap) (cap : dimensionProduct 3 support ≤ R)
    (extreme : (∅ : Finset (Fin 3)) ∈ support ∨ Finset.univ ∈ support) :
    support.card ≤ 2 := by
  by_contra tooMany
  have large : 3 ≤ support.card := by omega
  by_cases mixed : Mixed support
  · have lower := three_mixed_labels_cap_lower support mixed large
    omega
  · have uniform := (not_mixed_iff_uniform support).mp mixed
    have bound := uniform_support_binomial_bound 3 support uniform
    rcases extreme with empty | full
    · have grade := supportGrade_eq_of_uniform support uniform empty
      simp only [Finset.card_empty] at grade
      rw [grade] at bound
      norm_num at bound
      omega
    · have grade := supportGrade_eq_of_uniform support uniform full
      simp only [Finset.card_univ, Fintype.card_fin] at grade
      rw [grade] at bound
      norm_num at bound
      omega

theorem extreme_pair_cap_lower :
    threePieceCap ≤ dimensionProduct 3 ({∅, Finset.univ} : Finset (Finset (Fin 3))) := by
  decide

theorem three_piece_lower (R : Nat) (feasible : HasCappedCover 3 R 3) : threePieceCap ≤ R := by
  by_contra notEnough
  have below : R < threePieceCap := by omega
  obtain ⟨support, cover, cap⟩ := feasible
  have allSmall : ∀ i, (support i).card ≤ 3 :=
    fun i => subcritical_support_card_le_three R (support i) below (cap i)
  obtain ⟨i, empty⟩ := cover ∅
  obtain ⟨j, full⟩ := cover Finset.univ
  have leftSmall := subcritical_extreme_card_le_two R (support i) below (cap i) (Or.inl empty)
  have rightSmall := subcritical_extreme_card_le_two R (support j) below (cap j) (Or.inr full)
  by_cases same : i = j
  · subst j
    have subset : ({∅, Finset.univ} : Finset (Finset (Fin 3))) ⊆ support i := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨empty, full⟩
    have lower := extreme_pair_cap_lower.trans (dimensionProduct_mono 3 subset)
    have upper := cap i
    omega
  · have jMember : j ∈ (Finset.univ : Finset (Fin 3)).erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm same, Finset.mem_univ j⟩
    have remainingCard : (((Finset.univ : Finset (Fin 3)).erase i).erase j).card = 1 := by
      rw [Finset.card_erase_of_mem jMember, Finset.card_erase_of_mem (Finset.mem_univ i)]
      simp
    have remainingBound :
        (∑ k ∈ ((Finset.univ : Finset (Fin 3)).erase i).erase j, (support k).card) ≤ 3 := by
      have sumBound := Finset.sum_le_sum (s := ((Finset.univ : Finset (Fin 3)).erase i).erase j)
        (fun k _ => allSmall k)
      simpa only [Finset.sum_const, remainingCard, Nat.nsmul_eq_mul, Nat.one_mul] using sumBound
    have eraseI := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 3)))
      (f := fun k => (support k).card) (Finset.mem_univ i)
    have eraseJ := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 3)).erase i)
      (f := fun k => (support k).card) jMember
    have covered : (Finset.univ : Finset (Finset (Fin 3))) ⊆ Finset.univ.biUnion support := by
      intro Q _
      obtain ⟨k, hk⟩ := cover Q
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hk⟩
    have volume := covered_card_le_sum_budgets Finset.univ Finset.univ support
      (fun k => (support k).card) covered (fun _ _ => le_rfl)
    have eight : 8 ≤ ∑ k : Fin 3, (support k).card := by simpa using volume
    omega

def firstTriple : Finset (Finset (Fin 3)) := {∅, {0}, {1}}
def middlePair : Finset (Finset (Fin 3)) := {{2}, {0, 1}}
def lastTriple : Finset (Finset (Fin 3)) := {{0, 2}, {1, 2}, Finset.univ}

theorem firstTriple_cost : dimensionProduct 3 firstTriple = threePieceCap := by decide
theorem middlePair_cost : dimensionProduct 3 middlePair ≤ threePieceCap := by decide
theorem lastTriple_cost : dimensionProduct 3 lastTriple = threePieceCap := by decide

theorem explicit_partition_union : firstTriple ∪ middlePair ∪ lastTriple = Finset.univ := by decide

def threePieceConstruction (i : Fin 3) : Finset (Finset (Fin 3)) :=
  if i = 0 then firstTriple else if i = 1 then middlePair else lastTriple

theorem threePieceConstruction_cap (i : Fin 3) :
    dimensionProduct 3 (threePieceConstruction i) ≤ threePieceCap := by
  unfold threePieceConstruction
  split
  · exact firstTriple_cost.le
  · split
    · exact middlePair_cost
    · exact lastTriple_cost.le

theorem threePieceConstruction_covers (Q : Finset (Fin 3)) :
    ∃ i : Fin 3, Q ∈ threePieceConstruction i := by
  have member : Q ∈ firstTriple ∪ middlePair ∪ lastTriple := by
    rw [explicit_partition_union]
    exact Finset.mem_univ Q
  rcases Finset.mem_union.mp member with left | last
  · rcases Finset.mem_union.mp left with first | middle
    · exact ⟨0, by simpa [threePieceConstruction] using first⟩
    · exact ⟨1, by simpa [threePieceConstruction] using middle⟩
  · exact ⟨2, by simpa [threePieceConstruction] using last⟩

theorem exact_three_piece_frontier (R : Nat) :
    HasCappedCover 3 R 3 ↔ threePieceCap ≤ R := by
  constructor
  · exact three_piece_lower R
  · intro enough
    exact ⟨threePieceConstruction, threePieceConstruction_covers,
      fun i => (threePieceConstruction_cap i).trans enough⟩

/-- The unrestricted one-piece support has both dimension sums equal to 64^3. -/
def onePieceCap : Nat := 68719476736

theorem onePieceCap_identity : onePieceCap = 4096 ^ 3 := by norm_num [onePieceCap]

theorem all_labels_cost :
    dimensionProduct 3 (Finset.univ : Finset (Finset (Fin 3))) = onePieceCap := by decide

theorem no_zero_piece_cover (t R : Nat) : ¬ HasCappedCover t R 0 := by
  rintro ⟨support, cover, _⟩
  obtain ⟨i, _⟩ := cover ∅
  exact Fin.elim0 i

theorem cappedCover_mono {t R S m : Nat} (feasible : HasCappedCover t R m)
    (cap : R ≤ S) : HasCappedCover t S m := by
  obtain ⟨support, cover, localCap⟩ := feasible
  exact ⟨support, cover, fun i => (localCap i).trans cap⟩

theorem exact_one_piece_frontier (R : Nat) :
    HasCappedCover 3 R 1 ↔ onePieceCap ≤ R := by
  constructor
  · rintro ⟨support, cover, cap⟩
    have full : support 0 = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro Q
      obtain ⟨i, member⟩ := cover Q
      have same : i = 0 := Subsingleton.elim _ _
      simpa only [same] using member
    have bound := cap 0
    rw [full, all_labels_cost] at bound
    exact bound
  · intro enough
    exact ⟨fun _ => Finset.univ, fun Q => ⟨0, Finset.mem_univ Q⟩,
      fun _ => all_labels_cost.le.trans enough⟩

theorem three_coordinate_layer_counts :
    minimumPieces 3 1 = 8 ∧ minimumPieces 3 2 = 6 ∧ minimumPieces 3 3 = 4 := by decide

/-- Four or five pieces require the grade-three square cap, even when supports
are allowed to overlap and to mix cardinalities. -/
theorem exact_four_or_five_piece_frontier (R m : Nat) (lower : 4 ≤ m) (upper : m ≤ 5) :
    HasCappedCover 3 R m ↔ 9 * 448 ^ 3 ≤ R := by
  constructor
  · rintro ⟨support, cover, cap⟩
    by_contra tooLow
    have below : R < 9 * 448 ^ 3 := by omega
    have rounded : HasCappedCover 3 (448 ^ 3 * 2 ^ 2) m :=
      ⟨support, cover, fun i => support_cap_round_down 3 2 R (support i) (cap i)
        (by omega) (by omega)⟩
    have six := (exact_low_cap_frontier 3 2 m (by decide) (by decide)).mp rounded
    rw [three_coordinate_layer_counts.2.1] at six
    omega
  · intro enough
    have count : minimumPieces 3 3 ≤ m := by
      rw [three_coordinate_layer_counts.2.2]
      exact lower
    have base := (exact_low_cap_frontier 3 3 m (by decide) (by decide)).mpr count
    exact cappedCover_mono (R := 9 * 448 ^ 3) base enough

theorem exact_six_or_seven_piece_frontier (R m : Nat) (lower : 6 ≤ m) (upper : m ≤ 7) :
    HasCappedCover 3 R m ↔ 4 * 448 ^ 3 ≤ R := by
  constructor
  · rintro ⟨support, cover, cap⟩
    by_contra tooLow
    have below : R < 4 * 448 ^ 3 := by omega
    have rounded : HasCappedCover 3 (448 ^ 3 * 1 ^ 2) m :=
      ⟨support, cover, fun i => support_cap_round_down 3 1 R (support i) (cap i)
        (by omega) (by omega)⟩
    have eight := (exact_low_cap_frontier 3 1 m (by decide) (by decide)).mp rounded
    rw [three_coordinate_layer_counts.1] at eight
    omega
  · intro enough
    have count : minimumPieces 3 2 ≤ m := by
      rw [three_coordinate_layer_counts.2.1]
      exact lower
    have base := (exact_low_cap_frontier 3 2 m (by decide) (by decide)).mpr count
    exact cappedCover_mono (R := 4 * 448 ^ 3) base enough

theorem exact_eight_or_more_piece_frontier (R m : Nat) (lower : 8 ≤ m) :
    HasCappedCover 3 R m ↔ 448 ^ 3 ≤ R := by
  constructor
  · intro feasible
    by_contra tooLow
    exact no_cover_below_singleton 3 R m (by omega) feasible
  · intro enough
    have base := (cap_one_frontier 3 m).mpr lower
    exact cappedCover_mono base enough

/-- Exact minimum cap as a function of the number of allowed pieces. The zero
entry is only a total-function convention; a zero-piece cover is impossible. -/
def optimalCap (m : Nat) : Nat :=
  if m = 0 then 0 else
  if m = 1 then onePieceCap else
  if m = 2 then twoPieceCap else
  if m = 3 then threePieceCap else
  if m ≤ 5 then 9 * 448 ^ 3 else
  if m ≤ 7 then 4 * 448 ^ 3 else 448 ^ 3

/-- Complete three-coordinate feasibility classification for arbitrary caps
and any number of pieces, with no assumption of disjoint or uniform supports. -/
theorem exact_three_coordinate_frontier (R m : Nat) :
    HasCappedCover 3 R m ↔ 0 < m ∧ optimalCap m ≤ R := by
  by_cases zero : m = 0
  · subst m
    simpa using no_zero_piece_cover 3 R
  have positive : 0 < m := by omega
  by_cases one : m = 1
  · subst m
    simpa [optimalCap] using exact_one_piece_frontier R
  by_cases two : m = 2
  · subst m
    simpa [optimalCap] using exact_two_piece_frontier R
  by_cases three : m = 3
  · subst m
    simpa [optimalCap] using exact_three_piece_frontier R
  by_cases five : m ≤ 5
  · simpa [optimalCap, zero, one, two, three, five, positive] using
      exact_four_or_five_piece_frontier R m (by omega) five
  by_cases seven : m ≤ 7
  · simpa [optimalCap, zero, one, two, three, five, seven, positive] using
      exact_six_or_seven_piece_frontier R m (by omega) seven
  · simpa [optimalCap, zero, one, two, three, five, seven, positive] using
      exact_eight_or_more_piece_frontier R m (by omega)

end Research.ContractionThreeFull

#print axioms Research.ContractionThreeFull.threePieceCap_identity
#print axioms Research.ContractionThreeFull.three_mixed_labels_cap_lower
#print axioms Research.ContractionThreeFull.subcritical_support_card_le_three
#print axioms Research.ContractionThreeFull.subcritical_extreme_card_le_two
#print axioms Research.ContractionThreeFull.extreme_pair_cap_lower
#print axioms Research.ContractionThreeFull.three_piece_lower
#print axioms Research.ContractionThreeFull.firstTriple_cost
#print axioms Research.ContractionThreeFull.middlePair_cost
#print axioms Research.ContractionThreeFull.lastTriple_cost
#print axioms Research.ContractionThreeFull.explicit_partition_union
#print axioms Research.ContractionThreeFull.threePieceConstruction_cap
#print axioms Research.ContractionThreeFull.threePieceConstruction_covers
#print axioms Research.ContractionThreeFull.exact_three_piece_frontier
#print axioms Research.ContractionThreeFull.onePieceCap_identity
#print axioms Research.ContractionThreeFull.all_labels_cost
#print axioms Research.ContractionThreeFull.no_zero_piece_cover
#print axioms Research.ContractionThreeFull.cappedCover_mono
#print axioms Research.ContractionThreeFull.exact_one_piece_frontier
#print axioms Research.ContractionThreeFull.three_coordinate_layer_counts
#print axioms Research.ContractionThreeFull.exact_four_or_five_piece_frontier
#print axioms Research.ContractionThreeFull.exact_six_or_seven_piece_frontier
#print axioms Research.ContractionThreeFull.exact_eight_or_more_piece_frontier
#print axioms Research.ContractionThreeFull.exact_three_coordinate_frontier

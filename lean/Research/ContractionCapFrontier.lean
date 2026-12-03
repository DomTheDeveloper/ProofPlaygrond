import Research.ContractionThreshold
import Research.ContractionBudget
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.List.SplitLengths
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.FinRange

/-!
# Exact covering frontiers below the first mixed-grade threshold

Author: Dom the Developer

For positive integer r at most three, the cap 448^t * r^2 forces every
support into a single cardinality layer with at most r labels. The exact
minimum number of covering pieces is the sum of the rounded-up layer sizes.
These are finite numerical support constructions, with no factoring-time claim.
-/

namespace Research.ContractionCapFrontier

open Finset Research.ContractionCover Research.ContractionConstruction
  Research.ContractionThreshold Research.ContractionBudget

/-- Exact count obtained by separately packing each cardinality layer. -/
def minimumPieces (t r : Nat) : Nat :=
  ∑ w ∈ Finset.range (t + 1), (Nat.choose t w) ⌈/⌉ r

/-- The exact construction still has exponentially many pieces at fixed
capacity; separating grades can only increase the global volume floor. -/
theorem minimumPieces_volume_floor (t r : Nat) (positive : 0 < r) :
    2 ^ t ≤ r * minimumPieces t r := by
  calc
    2 ^ t = ∑ w ∈ Finset.range (t + 1), Nat.choose t w := (Nat.sum_range_choose t).symm
    _ ≤ ∑ w ∈ Finset.range (t + 1), r * ((Nat.choose t w) ⌈/⌉ r) := by
      apply Finset.sum_le_sum
      intro w _
      simpa only [Nat.nsmul_eq_mul] using
        (le_smul_ceilDiv (a := r) (b := Nat.choose t w) positive)
    _ = r * minimumPieces t r := by rw [minimumPieces, Finset.mul_sum]

/-- Integer capacities one, two and three lie below the first mixed-grade cap. -/
theorem small_budget_uniform_grade (t r : Nat) (small : r ≤ 3)
    (support : Finset (Finset (Fin t)))
    (cap : dimensionProduct t support ≤ 448 ^ t * r ^ 2) :
    ∀ A ∈ support, ∀ B ∈ support, A.card = B.card := by
  have squared : r ^ 2 ≤ 9 := Nat.pow_le_pow_left small 2
  have bounded : dimensionProduct t support ≤ 448 ^ t * 9 :=
    cap.trans (Nat.mul_le_mul_left _ squared)
  have positive : 0 < 448 ^ t := Nat.pow_pos (by decide)
  apply low_cap_uniform_grade t support
  omega

/-- An executable grade assignment; the empty support receives grade zero. -/
def supportGrade {t : Nat} (support : Finset (Finset (Fin t))) : Nat :=
  support.sup Finset.card

theorem supportGrade_eq_of_uniform {t : Nat} (support : Finset (Finset (Fin t)))
    (uniform : ∀ A ∈ support, ∀ B ∈ support, A.card = B.card)
    {Q : Finset (Fin t)} (member : Q ∈ support) : supportGrade support = Q.card := by
  apply le_antisymm
  · exact Finset.sup_le fun A hA => (uniform A hA Q member).le
  · exact Finset.le_sup member

theorem supportGrade_le (t : Nat) (support : Finset (Finset (Fin t))) :
    supportGrade support ≤ t :=
  Finset.sup_le fun A _ => card_finset_fin_le A

/-- A support of one grade contains at most the corresponding binomial layer. -/
theorem uniform_support_binomial_bound (t : Nat) (support : Finset (Finset (Fin t)))
    (uniform : ∀ A ∈ support, ∀ B ∈ support, A.card = B.card) :
    support.card ≤ Nat.choose t (supportGrade support) := by
  have subset : support ⊆ layer t (supportGrade support) := by
    intro Q hQ
    exact (mem_layer t _ Q).mpr (supportGrade_eq_of_uniform support uniform hQ).symm
  simpa only [layer_card] using Finset.card_le_card subset

/-- Even overlapping supports must pay the rounded capacity in every layer. -/
theorem low_cap_cover_lower {ι : Type*} (t r : Nat) (positive : 0 < r) (small : r ≤ 3)
    (pieces : Finset ι) (support : ι → Finset (Finset (Fin t)))
    (cover : ∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i)
    (cap : ∀ i ∈ pieces, dimensionProduct t (support i) ≤ 448 ^ t * r ^ 2) :
    minimumPieces t r ≤ pieces.card := by
  classical
  let grade : ι → Nat := fun i => supportGrade (support i)
  have layerBound (w : Nat) :
      (Nat.choose t w) ⌈/⌉ r ≤ (pieces.filter (fun i => grade i = w)).card := by
    apply (ceilDiv_le_iff_le_mul positive).mpr
    have covered : layer t w ⊆ (pieces.filter (fun i => grade i = w)).biUnion support := by
      intro Q hQ
      obtain ⟨i, hi, member⟩ := cover Q
      have gradeEq := supportGrade_eq_of_uniform (support i)
        (small_budget_uniform_grade t r small (support i) (cap i hi)) member
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,
        gradeEq.trans ((mem_layer t w Q).mp hQ)⟩, member⟩
    have count := covered_card_le_sum_budgets (layer t w)
      (pieces.filter (fun i => grade i = w)) support (fun _ => r) covered
      (fun i hi => card_le_budget_of_product_cap t (support i) r
        (cap i (Finset.mem_filter.mp hi).1))
    simpa only [layer_card, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm] using count
  calc
    minimumPieces t r ≤
        ∑ w ∈ Finset.range (t + 1), (pieces.filter (fun i => grade i = w)).card :=
      Finset.sum_le_sum (fun w _ => layerBound w)
    _ = (pieces.filter (fun i => grade i ∈ Finset.range (t + 1))).card :=
      Finset.sum_card_fiberwise_eq_card_filter pieces (Finset.range (t + 1)) grade
    _ ≤ pieces.card := Finset.card_le_card (Finset.filter_subset _ _)

/-- An executable list of all labels in one cardinality layer. -/
def layerList (t w : Nat) : List (Finset (Fin t)) :=
  (List.sublistsLen w (List.finRange t)).map List.toFinset

theorem length_layerList (t w : Nat) : (layerList t w).length = Nat.choose t w := by
  simp [layerList, List.length_sublistsLen]

theorem mem_layerList_iff (t w : Nat) (Q : Finset (Fin t)) :
    Q ∈ layerList t w ↔ Q.card = w := by
  constructor
  · intro member
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp member
    have sublist := (List.mem_sublistsLen.mp hl).1
    have length := (List.mem_sublistsLen.mp hl).2
    rw [List.toFinset_card_of_nodup ((List.nodup_finRange t).sublist sublist)]
    exact length
  · intro cardinality
    let l := (List.finRange t).filter (fun a => decide (a ∈ Q))
    have asFinset : l.toFinset = Q := by
      ext a
      simp [l]
    have nodup : l.Nodup := (List.nodup_finRange t).filter _
    have length : l.length = w := by
      rw [← List.toFinset_card_of_nodup nodup, asFinset, cardinality]
    apply List.mem_map.mpr
    exact ⟨l, List.mem_sublistsLen.mpr ⟨List.filter_sublist, length⟩, asFinset⟩

/-- Split a list into exactly its rounded-up number of capacity-r blocks. -/
def blocks {α : Type*} (r : Nat) (labels : List α) : List (List α) :=
  (List.replicate (labels.length ⌈/⌉ r) r).splitLengths labels

theorem length_blocks {α : Type*} (r : Nat) (labels : List α) :
    (blocks r labels).length = labels.length ⌈/⌉ r := by simp [blocks]

theorem flatten_blocks {α : Type*} (r : Nat) (positive : 0 < r) (labels : List α) :
    (blocks r labels).flatten = labels := by
  apply List.flatten_splitLengths
  have bound := le_smul_ceilDiv (a := r) (b := labels.length) positive
  simpa only [List.sum_replicate, Nat.nsmul_eq_mul, Nat.mul_comm] using bound

theorem block_length_le {α : Type*} (r : Nat) (labels : List α)
    {block : List α} (member : block ∈ blocks r labels) : block.length ≤ r := by
  exact List.length_mem_splitLengths labels _ r
    (fun n hn => by have h := List.mem_replicate.mp hn; omega) block member

/-- Executable capacity-r blocks in a single layer. -/
def layerBlocks (t r w : Nat) : List (Finset (Finset (Fin t))) :=
  (blocks r (layerList t w)).map List.toFinset

theorem length_layerBlocks (t r w : Nat) :
    (layerBlocks t r w).length = (Nat.choose t w) ⌈/⌉ r := by
  simp only [layerBlocks, List.length_map, length_blocks, length_layerList]

theorem layerBlocks_cap (t r w : Nat) (positive : 0 < r)
    {support : Finset (Finset (Fin t))} (member : support ∈ layerBlocks t r w) :
    dimensionProduct t support ≤ 448 ^ t * r ^ 2 := by
  obtain ⟨block, hBlock, rfl⟩ := List.mem_map.mp member
  have cardinality : block.toFinset.card ≤ r :=
    (List.toFinset_card_le block).trans (block_length_le r (layerList t w) hBlock)
  have uniform : ∀ Q ∈ block.toFinset, Q.card = w := by
    intro Q hQ
    have inFlatten : Q ∈ (blocks r (layerList t w)).flatten :=
      List.mem_flatten.mpr ⟨block, hBlock, List.mem_toFinset.mp hQ⟩
    rw [flatten_blocks r positive] at inFlatten
    exact (mem_layerList_iff t w Q).mp inFlatten
  rw [constant_weight_product t w block.toFinset uniform]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cardinality 2)

theorem layerBlocks_cover (t r w : Nat) (positive : 0 < r)
    (Q : Finset (Fin t)) (weight : Q.card = w) :
    ∃ support ∈ layerBlocks t r w, Q ∈ support := by
  have inLayer := (mem_layerList_iff t w Q).mpr weight
  rw [← flatten_blocks r positive (layerList t w)] at inLayer
  obtain ⟨block, hBlock, hQ⟩ := List.mem_flatten.mp inLayer
  exact ⟨block.toFinset, List.mem_map.mpr ⟨block, hBlock, rfl⟩,
    List.mem_toFinset.mpr hQ⟩

/-- An explicit full cover produced by concatenating the packed layers. -/
def packedCover (t r : Nat) : List (Finset (Finset (Fin t))) :=
  (List.range (t + 1)).flatMap (layerBlocks t r)

private theorem length_flatMap_range {α : Type*} (f : Nat → List α) (n : Nat) :
    ((List.range n).flatMap f).length = ∑ i ∈ Finset.range n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.flatMap_append, ih, Finset.sum_range_succ]

theorem length_packedCover (t r : Nat) : (packedCover t r).length = minimumPieces t r := by
  unfold packedCover minimumPieces
  rw [length_flatMap_range]
  exact Finset.sum_congr rfl (fun w _ => length_layerBlocks t r w)

theorem packedCover_cap (t r : Nat) (positive : 0 < r)
    {support : Finset (Finset (Fin t))} (member : support ∈ packedCover t r) :
    dimensionProduct t support ≤ 448 ^ t * r ^ 2 := by
  obtain ⟨w, _, hSupport⟩ := List.mem_flatMap.mp member
  exact layerBlocks_cap t r w positive hSupport

theorem packedCover_covers (t r : Nat) (positive : 0 < r) (Q : Finset (Fin t)) :
    ∃ support ∈ packedCover t r, Q ∈ support := by
  obtain ⟨support, hSupport, member⟩ := layerBlocks_cover t r Q.card positive Q rfl
  exact ⟨support, List.mem_flatMap.mpr ⟨Q.card,
    List.mem_range.mpr (Nat.lt_succ_of_le (card_finset_fin_le Q)), hSupport⟩, member⟩

/-- The constructor has a statically certified exact number of piece indices. -/
def construction (t r : Nat) (i : Fin (minimumPieces t r)) : Finset (Finset (Fin t)) :=
  (packedCover t r)[i.val]'(by rw [length_packedCover]; exact i.isLt)

theorem construction_cap (t r : Nat) (positive : 0 < r) (i : Fin (minimumPieces t r)) :
    dimensionProduct t (construction t r i) ≤ 448 ^ t * r ^ 2 :=
  packedCover_cap t r positive (List.getElem_mem _)

theorem construction_covers (t r : Nat) (positive : 0 < r) (Q : Finset (Fin t)) :
    ∃ i : Fin (minimumPieces t r), Q ∈ construction t r i := by
  obtain ⟨support, hSupport, member⟩ := packedCover_covers t r positive Q
  obtain ⟨i, hi, same⟩ := List.mem_iff_getElem.mp hSupport
  have indexBound : i < minimumPieces t r := by simpa only [length_packedCover] using hi
  exact ⟨⟨i, indexBound⟩, by simpa only [construction, same] using member⟩

/-- Pad the explicit optimum by empty supports to any requested index count. -/
def paddedConstruction (t r m : Nat) (i : Fin m) : Finset (Finset (Fin t)) :=
  if h : i.val < minimumPieces t r then construction t r ⟨i.val, h⟩ else ∅

theorem paddedConstruction_cap (t r m : Nat) (positive : 0 < r) (i : Fin m) :
    dimensionProduct t (paddedConstruction t r m i) ≤ 448 ^ t * r ^ 2 := by
  unfold paddedConstruction
  split
  · exact construction_cap t r positive _
  · simp [dimensionProduct]

theorem paddedConstruction_covers (t r m : Nat) (positive : 0 < r)
    (enough : minimumPieces t r ≤ m) (Q : Finset (Fin t)) :
    ∃ i : Fin m, Q ∈ paddedConstruction t r m i := by
  obtain ⟨i, member⟩ := construction_covers t r positive Q
  refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt enough⟩, ?_⟩
  simpa only [paddedConstruction, dite_eq_left i.isLt] using member

/-- Feasibility in the numerical support model, allowing unused empty pieces. -/
def HasCappedCover (t R m : Nat) : Prop :=
  ∃ support : Fin m → Finset (Finset (Fin t)),
    (∀ Q : Finset (Fin t), ∃ i, Q ∈ support i) ∧
    ∀ i, dimensionProduct t (support i) ≤ R

/-- No number of pieces can cover even one label below the singleton cost. -/
theorem no_cover_below_singleton (t R m : Nat) (below : R < 448 ^ t) :
    ¬ HasCappedCover t R m := by
  rintro ⟨support, cover, cap⟩
  obtain ⟨i, member⟩ := cover ∅
  have subset : ({∅} : Finset (Finset (Fin t))) ⊆ support i :=
    Finset.singleton_subset_iff.mpr member
  have lower := dimensionProduct_mono t subset
  rw [ContractionConstruction.singleton_product] at lower
  exact (not_le_of_gt below) (lower.trans (cap i))

/-- For capacities one through three, the rounded layer sum is the exact
feasibility threshold for every t and every requested number of pieces. -/
theorem exact_low_cap_frontier (t r m : Nat) (positive : 0 < r) (small : r ≤ 3) :
    HasCappedCover t (448 ^ t * r ^ 2) m ↔ minimumPieces t r ≤ m := by
  constructor
  · rintro ⟨support, cover, cap⟩
    have lower := low_cap_cover_lower t r positive small Finset.univ support
      (fun Q => by obtain ⟨i, hi⟩ := cover Q; exact ⟨i, Finset.mem_univ i, hi⟩)
      (fun i _ => cap i)
    simpa using lower
  · intro enough
    exact ⟨paddedConstruction t r m, paddedConstruction_covers t r m positive enough,
      paddedConstruction_cap t r m positive⟩

/-- Capacity one recovers the exponential singleton count exactly. -/
theorem minimumPieces_one (t : Nat) : minimumPieces t 1 = 2 ^ t := by
  simpa [minimumPieces, Nat.ceilDiv_eq_add_pred_div] using Nat.sum_range_choose t

theorem cap_one_frontier (t m : Nat) :
    HasCappedCover t (448 ^ t) m ↔ 2 ^ t ≤ m := by
  simpa [minimumPieces_one] using exact_low_cap_frontier t 1 m (by decide) (by decide)

theorem cap_four_frontier (t m : Nat) :
    HasCappedCover t (4 * 448 ^ t) m ↔
      (∑ w ∈ Finset.range (t + 1), (Nat.choose t w) ⌈/⌉ 2) ≤ m := by
  simpa [minimumPieces, Nat.mul_comm] using exact_low_cap_frontier t 2 m (by decide) (by decide)

theorem cap_nine_frontier (t m : Nat) :
    HasCappedCover t (9 * 448 ^ t) m ↔
      (∑ w ∈ Finset.range (t + 1), (Nat.choose t w) ⌈/⌉ 3) ≤ m := by
  simpa [minimumPieces, Nat.mul_comm] using exact_low_cap_frontier t 3 m (by decide) (by decide)

/-- Between consecutive cardinality squares, a cap below the mixed-grade
threshold admits exactly the supports admitted at the lower square. -/
theorem support_cap_round_down (t r R : Nat) (support : Finset (Finset (Fin t)))
    (cap : dimensionProduct t support ≤ R)
    (nextSquare : R < 448 ^ t * (r + 1) ^ 2)
    (belowMixed : 7 * R < 64 * 448 ^ t) :
    dimensionProduct t support ≤ 448 ^ t * r ^ 2 := by
  have exactDimension := low_cap_exact_dimension t support
    ((Nat.mul_le_mul_left 7 cap).trans_lt belowMixed)
  have scaled : 448 ^ t * support.card ^ 2 < 448 ^ t * (r + 1) ^ 2 := by
    rw [← exactDimension]
    exact cap.trans_lt nextSquare
  have square : support.card ^ 2 < (r + 1) ^ 2 := Nat.lt_of_mul_lt_mul_left scaled
  have cardinality : support.card ≤ r := by
    by_contra tooLarge
    have next : r + 1 ≤ support.card := by omega
    have opposite := Nat.pow_le_pow_left next 2
    omega
  rw [exactDimension]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cardinality 2)

/-- The exact optimum is constant on each interval below the first mixed-grade
threshold and between consecutive normalized cardinality-square caps. -/
theorem exact_low_cap_plateau (t r R m : Nat) (positive : 0 < r) (small : r ≤ 3)
    (lowerSquare : 448 ^ t * r ^ 2 ≤ R)
    (nextSquare : R < 448 ^ t * (r + 1) ^ 2)
    (belowMixed : 7 * R < 64 * 448 ^ t) :
    HasCappedCover t R m ↔ minimumPieces t r ≤ m := by
  constructor
  · rintro ⟨support, cover, cap⟩
    apply (exact_low_cap_frontier t r m positive small).mp
    exact ⟨support, cover, fun i => support_cap_round_down t r R (support i)
      (cap i) nextSquare belowMixed⟩
  · intro enough
    obtain ⟨support, cover, cap⟩ :=
      (exact_low_cap_frontier t r m positive small).mpr enough
    exact ⟨support, cover, fun i => (cap i).trans lowerSquare⟩

end Research.ContractionCapFrontier

#print axioms Research.ContractionCapFrontier.small_budget_uniform_grade
#print axioms Research.ContractionCapFrontier.minimumPieces_volume_floor
#print axioms Research.ContractionCapFrontier.supportGrade_eq_of_uniform
#print axioms Research.ContractionCapFrontier.supportGrade_le
#print axioms Research.ContractionCapFrontier.uniform_support_binomial_bound
#print axioms Research.ContractionCapFrontier.low_cap_cover_lower
#print axioms Research.ContractionCapFrontier.length_layerList
#print axioms Research.ContractionCapFrontier.mem_layerList_iff
#print axioms Research.ContractionCapFrontier.length_blocks
#print axioms Research.ContractionCapFrontier.flatten_blocks
#print axioms Research.ContractionCapFrontier.block_length_le
#print axioms Research.ContractionCapFrontier.length_layerBlocks
#print axioms Research.ContractionCapFrontier.layerBlocks_cap
#print axioms Research.ContractionCapFrontier.layerBlocks_cover
#print axioms Research.ContractionCapFrontier.length_packedCover
#print axioms Research.ContractionCapFrontier.packedCover_cap
#print axioms Research.ContractionCapFrontier.packedCover_covers
#print axioms Research.ContractionCapFrontier.construction_cap
#print axioms Research.ContractionCapFrontier.construction_covers
#print axioms Research.ContractionCapFrontier.paddedConstruction_cap
#print axioms Research.ContractionCapFrontier.paddedConstruction_covers
#print axioms Research.ContractionCapFrontier.no_cover_below_singleton
#print axioms Research.ContractionCapFrontier.exact_low_cap_frontier
#print axioms Research.ContractionCapFrontier.minimumPieces_one
#print axioms Research.ContractionCapFrontier.cap_one_frontier
#print axioms Research.ContractionCapFrontier.cap_four_frontier
#print axioms Research.ContractionCapFrontier.cap_nine_frontier
#print axioms Research.ContractionCapFrontier.support_cap_round_down
#print axioms Research.ContractionCapFrontier.exact_low_cap_plateau

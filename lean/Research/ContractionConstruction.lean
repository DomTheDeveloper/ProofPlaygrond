import Research.ContractionCover
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Explicit support constructions and sharpness of the crossing-cover bound

Author: Dom the Developer

`layer t w` is the executable finite set of subsets of `Fin t` of cardinality
`w`. The `t + 1` layers cover all subset labels and their numerical dimension
products are exactly `448^t * (choose t w)^2`. Their cardinalities sum to `2^t`.

The singleton construction has exactly `2^t` pieces, each of product `448^t`.
It attains `m^2 * R = 1792^t`, so the universal lower bound from
`ContractionCover` is sharp in this numerical model. This construction has an
exponential number of pieces; the equality is not a fast factoring algorithm
or a runtime improvement. Matrix-rank interpretation and evaluator costs remain
separate obligations.
-/

namespace Research.ContractionConstruction

open Finset Research.ContractionCover

/-- Enumerate all cardinality-`w` subsets of `Fin t`. -/
def layer (t w : ℕ) : Finset (Finset (Fin t)) :=
  Finset.powersetCard w Finset.univ

@[simp] theorem mem_layer (t w : ℕ) (Q : Finset (Fin t)) :
    Q ∈ layer t w ↔ Q.card = w := by
  simp [layer]

/-- The exact size includes the empty out-of-range layers automatically. -/
@[simp] theorem layer_card (t w : ℕ) : (layer t w).card = Nat.choose t w := by
  simp [layer]

/-- The weights `0, ..., t` give an explicit covering family. -/
theorem layers_cover (t : ℕ) :
    ∀ Q : Finset (Fin t), ∃ w ∈ Finset.range (t + 1), Q ∈ layer t w := by
  intro Q
  refine ⟨Q.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (card_finset_fin_le Q)), ?_⟩
  exact (mem_layer t Q.card Q).mpr rfl

theorem layers_count (t : ℕ) : (Finset.range (t + 1)).card = t + 1 := by simp

/-- The polynomial number of layers still contains exactly `2^t` labels. -/
theorem layers_card_sum (t : ℕ) :
    (∑ w ∈ Finset.range (t + 1), (layer t w).card) = 2 ^ t := by
  simpa only [layer_card] using Nat.sum_range_choose t

/-- Constant-weight supports attain the one-support quadratic lower bound.
The statement also includes an empty support and an arbitrary requested weight. -/
theorem constant_weight_product (t w : ℕ) (support : Finset (Finset (Fin t)))
    (sameWeight : ∀ Q ∈ support, Q.card = w) :
    dimensionProduct t support = 448 ^ t * support.card ^ 2 := by
  by_cases empty : support = ∅
  · simp [empty, dimensionProduct]
  · obtain ⟨Q, hQ⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have weightBound : w ≤ t := by
      rw [← sameWeight Q hQ]
      exact card_finset_fin_le Q
    have rowSum : (∑ Q ∈ support, rowDim t Q.card) = support.card * rowDim t w := by
      calc
        (∑ Q ∈ support, rowDim t Q.card) = ∑ Q ∈ support, rowDim t w :=
          Finset.sum_congr rfl (fun Q hQ => by rw [sameWeight Q hQ])
        _ = support.card * rowDim t w := by simp
    have colSum : (∑ Q ∈ support, colDim t Q.card) = support.card * colDim t w := by
      calc
        (∑ Q ∈ support, colDim t Q.card) = ∑ Q ∈ support, colDim t w :=
          Finset.sum_congr rfl (fun Q hQ => by rw [sameWeight Q hQ])
        _ = support.card * colDim t w := by simp
    unfold dimensionProduct
    rw [rowSum, colSum]
    calc
      (support.card * rowDim t w) * (support.card * colDim t w) =
          support.card ^ 2 * (rowDim t w * colDim t w) := by ring
      _ = 448 ^ t * support.card ^ 2 := by rw [grade_product weightBound]; ring

theorem layer_product (t w : ℕ) :
    dimensionProduct t (layer t w) = 448 ^ t * (layer t w).card ^ 2 :=
  constant_weight_product t w (layer t w) (fun Q hQ => (mem_layer t w Q).mp hQ)

/-- The usual cardinality layers have exactly the stated binomial products. -/
theorem layer_product_choose (t w : ℕ) :
    dimensionProduct t (layer t w) = 448 ^ t * (Nat.choose t w) ^ 2 := by
  rw [layer_product, layer_card]

theorem singleton_product (t : ℕ) (Q : Finset (Fin t)) :
    dimensionProduct t {Q} = 448 ^ t := by
  simpa [dimensionProduct] using grade_product (card_finset_fin_le Q)

/-- The labels themselves index a singleton covering family. -/
theorem singleton_cover (t : ℕ) :
    ∀ Q : Finset (Fin t),
      ∃ i ∈ (Finset.univ : Finset (Finset (Fin t))), Q ∈ ({i} : Finset (Finset (Fin t))) := by
  intro Q
  exact ⟨Q, Finset.mem_univ Q, Finset.mem_singleton_self Q⟩

theorem singleton_count (t : ℕ) :
    (Finset.univ : Finset (Finset (Fin t))).card = 2 ^ t := by simp

/-- The squared-piece-count/cap bound is attained exactly. -/
theorem singleton_cover_sharp (t : ℕ) :
    (Finset.univ : Finset (Finset (Fin t))).card ^ 2 * 448 ^ t = 1792 ^ t := by
  rw [singleton_count]
  simpa only [Nat.mul_comm] using support_universe_product t

/-- An explicit witness to coverage, the uniform product cap, and equality. -/
theorem singleton_construction (t : ℕ) :
    (∀ Q : Finset (Fin t),
      ∃ i ∈ (Finset.univ : Finset (Finset (Fin t))), Q ∈ ({i} : Finset (Finset (Fin t)))) ∧
    (∀ i ∈ (Finset.univ : Finset (Finset (Fin t))),
      dimensionProduct t ({i} : Finset (Finset (Fin t))) = 448 ^ t) ∧
    (Finset.univ : Finset (Finset (Fin t))).card ^ 2 * 448 ^ t = 1792 ^ t :=
  ⟨singleton_cover t, (fun i _ => singleton_product t i), singleton_cover_sharp t⟩

/-- No larger universal lower bound can hold for all support families in
the numerical model: the singleton family already attains this one. -/
theorem universal_bound_le (t B : ℕ)
    (bound : ∀ (ι : Type) (pieces : Finset ι)
      (support : ι → Finset (Finset (Fin t))) (R : ℕ),
      (∀ Q : Finset (Fin t), ∃ i ∈ pieces, Q ∈ support i) →
      (∀ i ∈ pieces, dimensionProduct t (support i) ≤ R) →
      B ≤ pieces.card ^ 2 * R) :
    B ≤ 1792 ^ t := by
  have result := bound (Finset (Fin t)) Finset.univ (fun Q => {Q}) (448 ^ t)
    (singleton_cover t) (fun Q _ => (singleton_product t Q).le)
  simpa only [singleton_cover_sharp] using result

/-- Removing labels cannot increase either nonnegative dimension sum or their
product. This is a support-formula statement, not a rank monotonicity theorem. -/
theorem dimensionProduct_mono (t : ℕ) {S T : Finset (Finset (Fin t))}
    (subset : S ⊆ T) : dimensionProduct t S ≤ dimensionProduct t T := by
  unfold dimensionProduct
  exact Nat.mul_le_mul (Finset.sum_le_sum_of_subset subset)
    (Finset.sum_le_sum_of_subset subset)

end Research.ContractionConstruction

#print axioms Research.ContractionConstruction.mem_layer
#print axioms Research.ContractionConstruction.layer_card
#print axioms Research.ContractionConstruction.layers_cover
#print axioms Research.ContractionConstruction.layers_count
#print axioms Research.ContractionConstruction.layers_card_sum
#print axioms Research.ContractionConstruction.constant_weight_product
#print axioms Research.ContractionConstruction.layer_product
#print axioms Research.ContractionConstruction.layer_product_choose
#print axioms Research.ContractionConstruction.singleton_product
#print axioms Research.ContractionConstruction.singleton_cover
#print axioms Research.ContractionConstruction.singleton_count
#print axioms Research.ContractionConstruction.singleton_cover_sharp
#print axioms Research.ContractionConstruction.singleton_construction
#print axioms Research.ContractionConstruction.universal_bound_le
#print axioms Research.ContractionConstruction.dimensionProduct_mono

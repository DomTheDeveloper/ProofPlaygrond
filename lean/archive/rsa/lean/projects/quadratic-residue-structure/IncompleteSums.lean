module

public import PrimeField
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Exact acceptance counts on incomplete coordinate sets

The complete finite-field count does not determine the count on a supplied
interval. The exact missing quantity is an incomplete quadratic-character
sum, together with its zero-discriminant correction. These are identities,
not an algorithm for evaluating the sums more cheaply.
-/

@[expose] public section

namespace QuadraticResidueStructure

noncomputable section

open scoped BigOperators
open Classical

/-- The number of accepted supplied coordinates, retaining index multiplicity. -/
def indexedAcceptedCount {ι F : Type*} [Field F] [Fintype F]
    (coordinates : ι → F) (indices : Finset ι) (K : F) : Nat := by
  classical
  exact (indices.filter (fun i => Accepts K (coordinates i))).card

/-- The number of supplied coordinates with zero discriminant. -/
def indexedZeroCount {ι F : Type*} [Field F]
    (coordinates : ι → F) (indices : Finset ι) (K : F) : Nat := by
  classical
  exact (indices.filter (fun i => (coordinates i) ^ 2 - 4 * K = 0)).card

/-- The incomplete character sum on a supplied finite index set. -/
def incompleteQuadraticSum {ι F : Type*} [Field F] [Fintype F]
    (coordinates : ι → F) (indices : Finset ι) (K : F) : Int :=
  ∑ i ∈ indices, quadraticChar F ((coordinates i) ^ 2 - 4 * K)

/-- Zero is a square and therefore requires its own correction term. -/
theorem square_indicator_balance {F : Type*} [Field F] [Fintype F] (a : F) :
    (2 : Int) * (if IsSquare a then 1 else 0) =
      1 + quadraticChar F a + (if a = 0 then 1 else 0) := by
  classical
  by_cases zero : a = 0
  · subst a
    simp
  · by_cases square : IsSquare a
    · rw [(quadraticChar_one_iff_isSquare zero).mpr square]
      simp [square, zero]
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr square]
      simp [square, zero]

/-- Exact incomplete count. No hypothesis about characteristic or `K` is
needed for this indicator identity. Coordinates may repeat. -/
theorem indexed_acceptance_balance {ι F : Type*} [Field F] [Fintype F]
    (coordinates : ι → F) (indices : Finset ι) (K : F) :
    (2 : Int) * indexedAcceptedCount coordinates indices K =
      (indices.card : Int) + incompleteQuadraticSum coordinates indices K +
        indexedZeroCount coordinates indices K := by
  classical
  have accepted : (indexedAcceptedCount coordinates indices K : Int) =
      ∑ i ∈ indices, (if IsSquare ((coordinates i) ^ 2 - 4 * K) then 1 else 0 : Int) := by
    rw [indexedAcceptedCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases square : IsSquare ((coordinates i) ^ 2 - 4 * K) <;> simp [Accepts, square]
  have zeros : (indexedZeroCount coordinates indices K : Int) =
      ∑ i ∈ indices, (if (coordinates i) ^ 2 - 4 * K = 0 then 1 else 0 : Int) := by
    rw [indexedZeroCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    rfl
  rw [accepted, Finset.mul_sum]
  simp_rw [square_indicator_balance]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← zeros]
  rfl

/-- An exact count and its character sum determine one another when the
interval size and zero correction are supplied. -/
theorem incomplete_sum_from_count {ι F : Type*} [Field F] [Fintype F]
    (coordinates : ι → F) (indices : Finset ι) (K : F) :
    incompleteQuadraticSum coordinates indices K =
      2 * (indexedAcceptedCount coordinates indices K : Int) - indices.card -
        indexedZeroCount coordinates indices K := by
  have balance := indexed_acceptance_balance coordinates indices K
  omega

/-- Conversely, the exact division by two reconstructs the count. This is
an algebraic identity and supplies no evaluator for the character sum. -/
theorem incomplete_count_from_sum {ι F : Type*} [Field F] [Fintype F]
    (coordinates : ι → F) (indices : Finset ι) (K : F) :
    (indexedAcceptedCount coordinates indices K : Int) =
      ((indices.card : Int) + incompleteQuadraticSum coordinates indices K +
        indexedZeroCount coordinates indices K) / 2 := by
  have balance := indexed_acceptance_balance coordinates indices K
  omega

/-- The ordered natural interval keeps its length even when its residue
coordinates repeat. Neither endpoint needs to lie in a single period. -/
theorem interval_acceptance_balance (p : Nat) [Fact p.Prime]
    (K : ZMod p) (a b : Nat) :
    (2 : Int) * indexedAcceptedCount (fun i : Nat => (i : ZMod p))
        (Finset.Ico a b) K =
      ((b - a : Nat) : Int) +
        incompleteQuadraticSum (fun i : Nat => (i : ZMod p)) (Finset.Ico a b) K +
        indexedZeroCount (fun i : Nat => (i : ZMod p)) (Finset.Ico a b) K := by
  simpa only [Nat.card_Ico] using
    indexed_acceptance_balance (fun i : Nat => (i : ZMod p)) (Finset.Ico a b) K

/-- The character sum over the whole field collapses to `-1` for nonzero
parameters in odd characteristic. This simplification is not an incomplete
interval formula. -/
theorem complete_quadratic_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (oddCharacteristic : ringChar F ≠ 2) (K : F) (nonzero : K ≠ 0) :
    incompleteQuadraticSum (fun x : F => x) Finset.univ K = -1 := by
  have balance := indexed_acceptance_balance (fun x : F => x) Finset.univ K
  have fullCount := two_mul_card_accepted_eq_quadraticChar oddCharacteristic K nonzero
  have zeroCount := card_zeroDiscriminant_eq oddCharacteristic K
  have accepted : indexedAcceptedCount (fun x : F => x) Finset.univ K =
      (acceptedResidues K).card := rfl
  have zeros : indexedZeroCount (fun x : F => x) Finset.univ K =
      (zeroDiscriminantResidues K).card := by
    simp only [indexedZeroCount, zeroDiscriminantResidues, sub_eq_zero]
  rw [accepted, zeros, Finset.card_univ] at balance
  omega

/-- Two parameters of the actual quadratic family have the same complete
prime-cycle total but different proper-prefix counts. -/
theorem same_prime_total_different_prefix :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    indexedAcceptedCount (fun i : Nat => (i : ZMod 7)) (Finset.range 7) 1 = 4 ∧
    indexedAcceptedCount (fun i : Nat => (i : ZMod 7)) (Finset.range 7) 2 = 4 ∧
    indexedAcceptedCount (fun i : Nat => (i : ZMod 7)) (Finset.range 3) 1 = 2 ∧
    indexedAcceptedCount (fun i : Nat => (i : ZMod 7)) (Finset.range 3) 2 = 1 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have first : ∀ x : ZMod 7, Accepts 1 x ↔ x ∈ ({1, 2, 5, 6} : Finset (ZMod 7)) := by
    simp only [Accepts, isSquare_iff_exists_sq]
    decide
  have second : ∀ x : ZMod 7, Accepts 2 x ↔ x ∈ ({1, 3, 4, 6} : Finset (ZMod 7)) := by
    simp only [Accepts, isSquare_iff_exists_sq]
    decide
  simp only [indexedAcceptedCount, first, second]
  decide

/-- Even with the prime and prefix length fixed, the full-cycle cardinality
alone cannot determine the prefix count throughout this quadratic family. -/
theorem no_prefix_count_from_total :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ¬ ∃ evaluate : Nat → Nat, ∀ K : ZMod 7,
      indexedAcceptedCount (fun i : Nat => (i : ZMod 7)) (Finset.range 3) K =
        evaluate (indexedAcceptedCount (fun i : Nat => (i : ZMod 7))
          (Finset.range 7) K) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rintro ⟨evaluate, correct⟩
  have first := correct 1
  have second := correct 2
  rcases same_prime_total_different_prefix with ⟨fullOne, fullTwo, prefixOne, prefixTwo⟩
  rw [fullOne, prefixOne] at first
  rw [fullTwo, prefixTwo] at second
  omega

end

end QuadraticResidueStructure

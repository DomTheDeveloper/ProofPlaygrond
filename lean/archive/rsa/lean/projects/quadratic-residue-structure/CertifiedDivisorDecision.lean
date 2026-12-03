module

public import DivisorBoundary
public import CharacterApproximation

/-!
# Divisor decisions from certified paired floor-sum estimates

The neighboring integer floor sums differ by the actual number of divisors
in the supplied finite set. Two rational estimates may each contain an
arbitrarily large common bias: that bias cancels, and strict half-unit
accuracy of the residual difference separates zero divisors from a positive
number of divisors.

This module uses the generic paired-error lemmas in `CharacterApproximation`.
Its hypotheses are expansions of the actual floor sums, not approximations
to modular-square survivor counts. The estimates, common-bias model, and
strict error certificate are supplied; no evaluator, certificate generator,
witness search, or computation-cost bound is constructed.
-/

@[expose] public section

namespace QuadraticResidueStructure

/-- Common-bias cancellation gives the signed approximation error for the
actual finite divisor count, with no individual error-size assumption. -/
theorem finiteDivisorCount_paired_error (N : Nat) (indices : Finset Nat)
    (positive : 0 < N) (U V bias ePlus eMinus : Rat)
    (plusModel : U = (finiteFloorSum N indices : Rat) + bias + ePlus)
    (minusModel : V = (finiteFloorSum (N - 1) indices : Rat) + bias + eMinus) :
    (U - V) - (finiteDivisorCount N indices : Rat) = ePlus - eMinus := by
  have cancellation := paired_difference_error
    (finiteFloorSum N indices) (finiteFloorSum (N - 1) indices)
    U V bias ePlus eMinus plusModel minusModel
  rw [finiteFloorSum_neighbor_difference N indices positive] at cancellation
  simpa only [Int.cast_natCast] using cancellation

/-- Strict half-unit accuracy of the residual difference certifies exact
divisor absence in the supplied set. The absolute value accommodates estimates
on either side of zero. -/
theorem finite_divisor_empty_iff_paired (N : Nat) (indices : Finset Nat)
    (positive : 0 < N) (U V bias ePlus eMinus : Rat)
    (plusModel : U = (finiteFloorSum N indices : Rat) + bias + ePlus)
    (minusModel : V = (finiteFloorSum (N - 1) indices : Rat) + bias + eMinus)
    (differenceAccurate : |ePlus - eMinus| < 1 / 2) :
    (∀ d ∈ indices, ¬ d ∣ N) ↔ |U - V| < 1 / 2 := by
  rw [← finiteFloorSum_difference_eq_zero_iff N indices positive, sub_eq_zero]
  exact paired_difference_zero_iff
    (finiteFloorSum N indices) (finiteFloorSum (N - 1) indices)
    U V bias ePlus eMinus plusModel minusModel differenceAccurate

/-- The complementary strict decision certifies an actual divisor in the
supplied set. Properness follows only if the chosen set excludes trivial
divisors; a modular survivor is not the predicate counted here. -/
theorem finite_divisor_nonempty_iff_paired (N : Nat) (indices : Finset Nat)
    (positive : 0 < N) (U V bias ePlus eMinus : Rat)
    (plusModel : U = (finiteFloorSum N indices : Rat) + bias + ePlus)
    (minusModel : V = (finiteFloorSum (N - 1) indices : Rat) + bias + eMinus)
    (differenceAccurate : |ePlus - eMinus| < 1 / 2) :
    (∃ d ∈ indices, d ∣ N) ↔ 1 / 2 < |U - V| := by
  rw [← finiteFloorSum_difference_pos_iff N indices positive]
  have nonnegative : 0 ≤ finiteFloorSum N indices - finiteFloorSum (N - 1) indices := by
    rw [finiteFloorSum_neighbor_difference N indices positive]
    exact Int.natCast_nonneg _
  have positiveIff :
      0 < finiteFloorSum N indices - finiteFloorSum (N - 1) indices ↔
        finiteFloorSum N indices ≠ finiteFloorSum (N - 1) indices := by
    omega
  exact positiveIff.trans (paired_difference_nonzero_iff
    (finiteFloorSum N indices) (finiteFloorSum (N - 1) indices)
    U V bias ePlus eMinus plusModel minusModel differenceAccurate)

/-- For a product of distinct primes and a cutoff satisfying `t*t ≤ p*q`,
the certified comparison is exactly the predicate that the smaller prime lies in `[2,t]`.
This is a conditional decision equivalence, not an estimate-producing method. -/
theorem semiprime_threshold_iff_paired (p q t : Nat)
    (primeP : Nat.Prime p) (primeQ : Nat.Prime q) (ordered : p < q)
    (cutoff : t * t ≤ p * q) (U V bias ePlus eMinus : Rat)
    (plusModel : U = (finiteFloorSum (p * q) (Finset.Icc 2 t) : Rat) + bias + ePlus)
    (minusModel : V = (finiteFloorSum (p * q - 1) (Finset.Icc 2 t) : Rat) + bias + eMinus)
    (differenceAccurate : |ePlus - eMinus| < 1 / 2) :
    p ≤ t ↔ 1 / 2 < |U - V| := by
  have threshold : p ≤ t ↔
      finiteFloorSum (p * q) (Finset.Icc 2 t) ≠
        finiteFloorSum (p * q - 1) (Finset.Icc 2 t) := by
    rw [← sub_ne_zero, semiprime_floorSum_boundary p q t primeP primeQ ordered cutoff]
    by_cases within : p ≤ t <;> simp [within]
  exact threshold.trans (paired_difference_nonzero_iff
    (finiteFloorSum (p * q) (Finset.Icc 2 t))
    (finiteFloorSum (p * q - 1) (Finset.Icc 2 t))
    U V bias ePlus eMinus plusModel minusModel differenceAccurate)

end QuadraticResidueStructure

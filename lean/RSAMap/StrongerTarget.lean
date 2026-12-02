import RSAMap.RateGoals

/-!
# Optional stronger target: every positive discrete L[1/3] reference

Author: Dom the Developer

This module leaves `Goals.RootConjecture` unchanged. Its optional stronger goal
uses one fixed machine and one fixed runtime envelope for all positive rational
leading-cube references. The reference-dependent thresholds may differ.

The predicate is stated entirely in discrete arithmetic. It does not claim an
independently formalized equivalence to real L-notation, establish a smaller
fixed L-exponent, identify the moving state of the art, or exhibit an algorithm.
-/

namespace RSAMap.StrongerTarget

open MachineModel Rates Goals

/-- The same T satisfies every positive rational leading-cube target. -/
def ZeroLeadingL13Rate (T : Nat → Nat) : Prop :=
  ∀ numerator denominator : Nat, 0 < numerator → 0 < denominator →
    LeadingRateBelow numerator denominator T

/-- OPEN: one fixed machine and bound satisfy the universally stronger rate. -/
def StrongerConjecture : Prop :=
  ∃ M : Machine, ∃ T : Nat → Nat,
    FactorsWithin M T ∧ ZeroLeadingL13Rate T

/-- Fixed multiples of a polynomial envelope's discrete leading cube vanish. -/
theorem polynomial_weighted_cube_bound {T : Nat → Nat}
    (h : PolynomialTime T) (weight : Nat) :
    ∃ d₀, ∀ d, d₀ ≤ d →
      weight * bitLength (T d) ^ 3 ≤ d * bitLength d ^ 2 := by
  obtain ⟨C, k, _, d₀, hT⟩ := h
  let K := bitLength C + 2 * k + 1
  refine ⟨max d₀ (2 ^ (2 * (weight * K ^ 3) + 4)), ?_⟩
  intro d hd
  have hd₀ : d₀ ≤ d := Nat.le_trans (Nat.le_max_left _ _) hd
  have hlarge : 2 ^ (2 * (weight * K ^ 3) + 4) ≤ d :=
    Nat.le_trans (Nat.le_max_right _ _) hd
  have hdpos : 1 ≤ d := Nat.le_trans Nat.one_le_two_pow hlarge
  have hbits : bitLength (T d) ≤ K * bitLength d :=
    Nat.le_trans (bitLength_mono (hT d hd₀))
      (polynomial_envelope_bitLength C k d hdpos)
  calc
    weight * bitLength (T d) ^ 3 ≤ weight * (K * bitLength d) ^ 3 :=
      Nat.mul_le_mul_left weight (Nat.pow_le_pow_left hbits 3)
    _ = (weight * K ^ 3 * bitLength d) * bitLength d ^ 2 := by
      rw [Nat.mul_pow]
      simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ d * bitLength d ^ 2 :=
      Nat.mul_le_mul_right _ (scaled_bitLength_le (weight * K ^ 3) d hlarge)

theorem polynomial_implies_zeroLeadingL13Rate {T : Nat → Nat}
    (h : PolynomialTime T) : ZeroLeadingL13Rate T := by
  intro numerator denominator hnum hden
  obtain ⟨d₀, hbound⟩ := polynomial_weighted_cube_bound h (denominator + 1)
  refine ⟨hden, 1, denominator + 1, by omega, ?_, d₀, ?_⟩
  · have href : denominator + 1 ≤ numerator * (denominator + 1) :=
      Nat.le_mul_of_pos_left (denominator + 1) hnum
    omega
  · intro d hd
    simpa only [Nat.one_mul] using hbound d hd

theorem zeroLeading_implies_conventional {T : Nat → Nat}
    (h : ZeroLeadingL13Rate T) : FasterThanConventionalGNFS T :=
  h 64 9 (by decide) (by decide)

theorem stronger_implies_root : StrongerConjecture → RootConjecture := by
  rintro ⟨M, T, correct, rate⟩
  exact ⟨M, T, correct, zeroLeading_implies_conventional rate⟩

theorem polynomial_implies_stronger : PolynomialConjecture → StrongerConjecture := by
  rintro ⟨M, T, correct, rate⟩
  exact ⟨M, T, correct, polynomial_implies_zeroLeadingL13Rate rate⟩

theorem linear_implies_stronger : LinearConjecture → StrongerConjecture :=
  fun h => polynomial_implies_stronger (Goals.linear_implies_polynomial h)

theorem logNumeric_implies_stronger : LogNumericConjecture → StrongerConjecture :=
  fun h => linear_implies_stronger (Goals.logNumeric_iff_linear.mp h)

end RSAMap.StrongerTarget

#print axioms RSAMap.StrongerTarget.polynomial_weighted_cube_bound
#print axioms RSAMap.StrongerTarget.polynomial_implies_zeroLeadingL13Rate
#print axioms RSAMap.StrongerTarget.zeroLeading_implies_conventional
#print axioms RSAMap.StrongerTarget.stronger_implies_root
#print axioms RSAMap.StrongerTarget.polynomial_implies_stronger
#print axioms RSAMap.StrongerTarget.linear_implies_stronger
#print axioms RSAMap.StrongerTarget.logNumeric_implies_stronger

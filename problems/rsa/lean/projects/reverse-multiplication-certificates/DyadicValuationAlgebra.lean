import DyadicValuationPeriod

/-!
# Arithmetic of truncated two-adic valuations

By Dom the Developer.

The valuation is computed from the canonical natural representative, with
zero assigned the width. Multiplication adds valuations up to that width.
Equality of all lower-precision vanishing tests determines this arithmetic
valuation exactly.
-/

namespace KnownNReversibility.Dyadic

/-- Two modular values have the same arithmetic valuation when their complete
families of lower-precision vanishing tests agree. -/
theorem truncatedTwoAdicValuation_eq_of_lowerProjection_iff {k : ℕ}
    (a b : DyadicRing k)
    (h : ∀ (j : ℕ) (hjk : j ≤ k),
      lowerProjection hjk a = 0 ↔ lowerProjection hjk b = 0) :
    truncatedTwoAdicValuation a = truncatedTwoAdicValuation b := by
  apply Nat.le_antisymm
  · have ha := truncatedTwoAdicValuation_le a
    apply (le_truncatedTwoAdicValuation_iff_lowerProjection ha b).mpr
    apply (h _ ha).mp
    exact (le_truncatedTwoAdicValuation_iff_lowerProjection ha a).mp le_rfl
  · have hb := truncatedTwoAdicValuation_le b
    apply (le_truncatedTwoAdicValuation_iff_lowerProjection hb a).mpr
    apply (h _ hb).mpr
    exact (le_truncatedTwoAdicValuation_iff_lowerProjection hb b).mp le_rfl

/-- The exact product law includes zero products and the trivial ring. -/
theorem truncatedTwoAdicValuation_mul {k : ℕ} (a b : DyadicRing k) :
    truncatedTwoAdicValuation (a * b) =
      min k (truncatedTwoAdicValuation a + truncatedTwoAdicValuation b) := by
  by_cases ha : a.val = 0
  · have haz : a = 0 := (ZMod.val_eq_zero a).mp ha
    subst a
    have hz : truncatedTwoAdicValuation (0 : DyadicRing k) = k := by
      simp [truncatedTwoAdicValuation]
    rw [zero_mul, hz]
    exact (min_eq_left (Nat.le_add_right k _)).symm
  by_cases hb : b.val = 0
  · have hbz : b = 0 := (ZMod.val_eq_zero b).mp hb
    subst b
    have hz : truncatedTwoAdicValuation (0 : DyadicRing k) = k := by
      simp [truncatedTwoAdicValuation]
    rw [mul_zero, hz]
    exact (min_eq_left (Nat.le_add_left k _)).symm
  have hav : truncatedTwoAdicValuation a = min k (padicValNat 2 a.val) := by
    simp [truncatedTwoAdicValuation, ha]
  have hbv : truncatedTwoAdicValuation b = min k (padicValNat 2 b.val) := by
    simp [truncatedTwoAdicValuation, hb]
  have hlevels (j : ℕ) (hjk : j ≤ k) :
      j ≤ truncatedTwoAdicValuation (a * b) ↔
        j ≤ truncatedTwoAdicValuation a + truncatedTwoAdicValuation b := by
    rw [le_truncatedTwoAdicValuation_iff_dvd hjk, ZMod.val_mul,
      Nat.dvd_mod_iff (pow_dvd_pow 2 hjk),
      padicValNat_dvd_iff_le (mul_ne_zero ha hb), padicValNat.mul ha hb, hav, hbv]
    omega
  apply Nat.le_antisymm
  · have hab := truncatedTwoAdicValuation_le (a * b)
    exact le_min hab ((hlevels _ hab).mp le_rfl)
  · exact (hlevels _ (min_le_left _ _)).mpr (min_le_right _ _)

/-- Casting a natural number preserves its two-adic valuation up to the
modulus width; zero receives the full width. -/
theorem truncatedTwoAdicValuation_natCast (k n : ℕ) :
    truncatedTwoAdicValuation (n : DyadicRing k) =
      if n = 0 then k else min k (padicValNat 2 n) := by
  by_cases hn : n = 0
  · subst n
    simp [truncatedTwoAdicValuation]
  rw [ite_eq_right hn]
  have hlevels (j : ℕ) (hjk : j ≤ k) :
      j ≤ truncatedTwoAdicValuation (n : DyadicRing k) ↔ j ≤ padicValNat 2 n := by
    rw [le_truncatedTwoAdicValuation_iff_dvd hjk, ZMod.val_natCast,
      Nat.dvd_mod_iff (pow_dvd_pow 2 hjk), padicValNat_dvd_iff_le hn]
  apply Nat.le_antisymm
  · have hv := truncatedTwoAdicValuation_le (n : DyadicRing k)
    exact le_min hv ((hlevels _ hv).mp le_rfl)
  · exact (hlevels _ (min_le_left _ _)).mpr (min_le_right _ _)

end KnownNReversibility.Dyadic

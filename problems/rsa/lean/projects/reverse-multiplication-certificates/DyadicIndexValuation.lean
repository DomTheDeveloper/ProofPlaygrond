import DyadicIndexDistance
import DyadicValuationAlgebra

/-!
# Exact orbit-index and state-distance valuation law

By Dom the Developer.

For the actual modular walk, the truncated two-adic valuation of the
difference between any two iterates is the sum of the index-difference
valuation and the starting signature valuation, capped at the ring width.
The ring-valued index difference covers either order, equal indices, zero
signature, and the trivial ring. A separate natural-difference corollary
spells out the ordinary `padicValNat` formula for unequal indices.
-/

namespace KnownNReversibility.Dyadic

/-- The arithmetic signature valuation is constant along every orbit. -/
theorem signatureValuation_iterate (k N : ℕ) (hN : Odd N)
    (x : DyadicState k) (n : ℕ) :
    signatureValuation k N ((step (ofOdd k N hN))^[n] x) =
      signatureValuation k N x := by
  apply truncatedTwoAdicValuation_eq_of_lowerProjection_iff
  intro j hjk
  simpa only [coe_ofOdd] using
    iterate_signature_lower_eq_zero_iff hjk (ofOdd k N hN) x n

/-- Exact time-to-state valuation law, with no ordering or nonzero hypotheses
on the indices. -/
theorem iterate_difference_valuation (k N : ℕ) (hN : Odd N)
    (x : DyadicState k) (m n : ℕ) :
    truncatedTwoAdicValuation
        (((step (ofOdd k N hN))^[m] x : DyadicRing k) -
          ((step (ofOdd k N hN))^[n] x : DyadicRing k)) =
      min k (truncatedTwoAdicValuation ((m : DyadicRing k) - (n : DyadicRing k)) +
        signatureValuation k N x) := by
  calc
    _ = truncatedTwoAdicValuation
        (((m : DyadicRing k) - (n : DyadicRing k)) *
          orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)) := by
      apply truncatedTwoAdicValuation_eq_of_lowerProjection_iff
      intro j hjk
      simpa only [map_sub, map_mul, map_natCast, sub_eq_zero] using
        iterate_lower_eq_iff_index_difference hjk N hN x m n
    _ = _ := truncatedTwoAdicValuation_mul _ _

/-- For strictly ordered indices the time factor is the ordinary two-adic
valuation of the positive natural difference. -/
theorem iterate_difference_valuation_of_lt (k N : ℕ) (hN : Odd N)
    (x : DyadicState k) {m n : ℕ} (hmn : m < n) :
    truncatedTwoAdicValuation
        (((step (ofOdd k N hN))^[n] x : DyadicRing k) -
          ((step (ofOdd k N hN))^[m] x : DyadicRing k)) =
      min k (padicValNat 2 (n - m) + signatureValuation k N x) := by
  rw [iterate_difference_valuation k N hN x n m,
    ← Nat.cast_sub hmn.le, truncatedTwoAdicValuation_natCast,
    ite_eq_right (Nat.sub_ne_zero_of_lt hmn)]
  omega

end KnownNReversibility.Dyadic

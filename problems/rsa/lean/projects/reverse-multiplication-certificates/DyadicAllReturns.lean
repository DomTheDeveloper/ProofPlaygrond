import DyadicValuationPeriod

/-!
# All return times of the translated dyadic partner

By Dom the Developer.

The arithmetic valuation formula gives the complete return set. The scalar
signature criterion holds at every natural time, including zero.
-/

namespace KnownNReversibility.Dyadic

/-- All return times are multiples of the period calculated from the signature. -/
theorem iterate_return_iff_dvd_valuation_period
    (k N : ℕ) (hN : Odd N) (x : DyadicState k) (n : ℕ) :
    (step (ofOdd k N hN))^[n] x = x ↔
      2 ^ (k - signatureValuation k N x) ∣ n := by
  change Function.IsPeriodicPt (step (ofOdd k N hN)) n x ↔ _
  rw [Function.isPeriodicPt_iff_minimalPeriod_dvd,
    minimalPeriod_eq_two_pow_sub_valuation k N hN x]

/-- At any natural time, returning is equivalent to scalar annihilation of the
signature; the time need not be a power of two. -/
theorem iterate_return_iff_scalar_zero
    (k N : ℕ) (hN : Odd N) (x : DyadicState k) (n : ℕ) :
    (step (ofOdd k N hN))^[n] x = x ↔
      (n : DyadicRing k) *
        orbitPolynomial (N : DyadicRing k) (x : DyadicRing k) = 0 := by
  exact (iterate_return_iff_dvd_valuation_period k N hN x n).trans
    (scalar_annihilation_iff_dvd k n
      (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k))).symm

end KnownNReversibility.Dyadic

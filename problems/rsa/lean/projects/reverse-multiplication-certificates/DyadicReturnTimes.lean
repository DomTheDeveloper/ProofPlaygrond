import DyadicReturnCriterion
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Exact periods and all return times from scalar annihilation

By Dom the Developer.

If `2^r` is the first power of two that annihilates the orbit signature,
then the translated partner map has least period `2^r` at that state.
Consequently, its return times are exactly the multiples of `2^r`.
The hypotheses are ring equalities and inequalities; no period or orbit
classification is assumed. The case `r = 0` includes fixed points.
-/

namespace KnownNReversibility.Dyadic

/-- The first power of two annihilating the orbit signature determines
the least period. For a positive exponent, it suffices to rule out the
immediately preceding power of two. -/
theorem minimalPeriod_eq_two_pow_of_signature
    (k N r : ℕ) (hN : Odd N) (x : DyadicState k)
    (hzero : (2 : DyadicRing k) ^ r *
      orbitPolynomial (N : DyadicRing k) (x : DyadicRing k) = 0)
    (hprev : 0 < r → (2 : DyadicRing k) ^ (r - 1) *
      orbitPolynomial (N : DyadicRing k) (x : DyadicRing k) ≠ 0) :
    Function.minimalPeriod (step (ofOdd k N hN)) x = 2 ^ r := by
  have hperiod : Function.IsPeriodicPt (step (ofOdd k N hN)) (2 ^ r) x :=
    (iterate_dyadic_return_iff k N r hN x).mpr hzero
  have hnotperiod (hr : 0 < r) :
      ¬ Function.IsPeriodicPt (step (ofOdd k N hN)) (2 ^ (r - 1)) x := by
    intro hreturn
    exact hprev hr ((iterate_dyadic_return_iff k N (r - 1) hN x).mp hreturn)
  cases r with
  | zero =>
      rw [pow_zero]
      apply Function.minimalPeriod_eq_one_iff_isFixedPt.mpr
      simpa only [Function.IsPeriodicPt, pow_zero, Function.iterate_one] using hperiod
  | succ r =>
      exact Function.minimalPeriod_eq_prime_pow (p := 2) (k := r)
        (by simpa using hnotperiod (Nat.succ_pos r)) hperiod

/-- Under the scalar annihilation hypotheses, every natural-number return
time is exactly a multiple of the least period. This includes time zero. -/
theorem iterate_return_iff_dvd_two_pow
    (k N r : ℕ) (hN : Odd N) (x : DyadicState k)
    (hzero : (2 : DyadicRing k) ^ r *
      orbitPolynomial (N : DyadicRing k) (x : DyadicRing k) = 0)
    (hprev : 0 < r → (2 : DyadicRing k) ^ (r - 1) *
      orbitPolynomial (N : DyadicRing k) (x : DyadicRing k) ≠ 0)
    (n : ℕ) :
    (step (ofOdd k N hN))^[n] x = x ↔ 2 ^ r ∣ n := by
  change Function.IsPeriodicPt (step (ofOdd k N hN)) n x ↔ 2 ^ r ∣ n
  rw [Function.isPeriodicPt_iff_minimalPeriod_dvd,
    minimalPeriod_eq_two_pow_of_signature k N r hN x hzero hprev]

end KnownNReversibility.Dyadic

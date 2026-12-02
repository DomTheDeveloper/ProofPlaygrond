import DyadicMatrixBridge

/-!
# Exact return criterion at dyadic times

By Dom the Developer.

The matrix displacement theorem has a unit denominator. The existing odd
part of its coefficient is also a unit, so both can be cancelled. This
identifies returns at times `2^j` without assuming a period or an orbit
classification. A least-period theorem and the classification of all return
times are separate obligations.
-/

namespace KnownNReversibility.Dyadic

/-- A dyadic iterate returns exactly when the corresponding power of two
annihilates the orbit signature in the modular ring. -/
theorem iterate_dyadic_return_iff
    (k N j : ℕ) (hN : Odd N) (x : DyadicState k) :
    (step (ofOdd k N hN))^[2 ^ j] x = x ↔
      (2 : DyadicRing k) ^ j *
        orbitPolynomial (N : DyadicRing k) (x : DyadicRing k) = 0 := by
  obtain ⟨w, hw, hb⟩ := (dyadicCoefficients_odd_part (N + 1) j hN.add_one).2
  have hwUnit : IsUnit (w : DyadicRing k) := by
    simpa only [coe_ofOdd] using (ofOdd k w hw).isUnit
  have hreturn := iterate_dyadic_divisibility_iff k N j hN x (0 : DyadicRing k)
  simp only [zero_dvd_iff, sub_eq_zero, Units.val_inj] at hreturn
  rw [hreturn, hb]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hreorder :
      ((2 : DyadicRing k) ^ j * (w : DyadicRing k)) *
          orbitPolynomial (N : DyadicRing k) (x : DyadicRing k) =
        ((2 : DyadicRing k) ^ j *
          orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)) * (w : DyadicRing k) := by
    ring
  rw [hreorder]
  exact hwUnit.mul_left_eq_zero

end KnownNReversibility.Dyadic

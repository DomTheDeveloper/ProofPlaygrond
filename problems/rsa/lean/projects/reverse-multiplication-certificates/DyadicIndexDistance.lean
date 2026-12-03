import DyadicOrbitReduction
import DyadicAllReturns

/-!
# Orbit-index differences and state congruence

By Dom the Developer.

At every precision `j ≤ k`, two states on the same orbit agree exactly when
the signed ring difference of their indices annihilates the reduced initial
signature. The two indices may occur in either order, and the statements
include time zero, equal indices, fixed points, and the trivial modulus.
-/

namespace KnownNReversibility.Dyadic

/-- A lower-precision return is characterized by annihilation of the reduced signature. -/
theorem iterate_lower_return_iff_scalar_zero {j k : ℕ} (hjk : j ≤ k)
    (N : ℕ) (hN : Odd N) (x : DyadicState k) (n : ℕ) :
    lowerProjection hjk ((step (ofOdd k N hN))^[n] x : DyadicRing k) =
      lowerProjection hjk (x : DyadicRing k) ↔
    (n : DyadicRing j) *
      lowerProjection hjk (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)) = 0 := by
  rw [← lowerState_eq_iff, lowerState_iterate, lowerState_ofOdd,
    iterate_return_iff_scalar_zero j N hN (lowerState hjk x) n]
  simp only [lowerProjection_orbitPolynomial, map_natCast, coe_lowerState]

/-- A common time shift preserves and reflects lower-precision equality on an orbit. -/
theorem iterate_add_lower_eq_iff_return {j k : ℕ} (hjk : j ≤ k)
    (N x : DyadicState k) (m n : ℕ) :
    lowerProjection hjk ((step N)^[m + n] x : DyadicRing k) =
      lowerProjection hjk ((step N)^[m] x : DyadicRing k) ↔
    lowerProjection hjk ((step N)^[n] x : DyadicRing k) =
      lowerProjection hjk (x : DyadicRing k) := by
  rw [Function.iterate_add_apply]
  exact iterate_lower_eq_iff hjk N ((step N)^[n] x) x m

/-- Lower-bit agreement between times `m` and `m+n` is controlled by `n` and
the initial signature. -/
theorem iterate_add_lower_eq_iff_scalar_zero {j k : ℕ} (hjk : j ≤ k)
    (N : ℕ) (hN : Odd N) (x : DyadicState k) (m n : ℕ) :
    lowerProjection hjk ((step (ofOdd k N hN))^[m + n] x : DyadicRing k) =
      lowerProjection hjk ((step (ofOdd k N hN))^[m] x : DyadicRing k) ↔
    (n : DyadicRing j) *
      lowerProjection hjk (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)) = 0 := by
  rw [iterate_add_lower_eq_iff_return]
  exact iterate_lower_return_iff_scalar_zero hjk N hN x n

/-- Ordered indices may equivalently be compared by their natural-number difference. -/
theorem iterate_lower_eq_iff_nat_sub {j k : ℕ} (hjk : j ≤ k)
    (N : ℕ) (hN : Odd N) (x : DyadicState k) (m n : ℕ) (hnm : n ≤ m) :
    lowerProjection hjk ((step (ofOdd k N hN))^[m] x : DyadicRing k) =
      lowerProjection hjk ((step (ofOdd k N hN))^[n] x : DyadicRing k) ↔
    ((m - n : ℕ) : DyadicRing j) *
      lowerProjection hjk (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)) = 0 := by
  have hm : n + (m - n) = m := Nat.add_sub_of_le hnm
  calc
    _ ↔ lowerProjection hjk ((step (ofOdd k N hN))^[n + (m - n)] x : DyadicRing k) =
        lowerProjection hjk ((step (ofOdd k N hN))^[n] x : DyadicRing k) := by rw [hm]
    _ ↔ _ := iterate_add_lower_eq_iff_scalar_zero hjk N hN x n (m - n)

/-- Exact index-to-state congruence law at every lower dyadic precision. -/
theorem iterate_lower_eq_iff_index_difference {j k : ℕ} (hjk : j ≤ k)
    (N : ℕ) (hN : Odd N) (x : DyadicState k) (m n : ℕ) :
    lowerProjection hjk ((step (ofOdd k N hN))^[m] x : DyadicRing k) =
      lowerProjection hjk ((step (ofOdd k N hN))^[n] x : DyadicRing k) ↔
    ((m : DyadicRing j) - (n : DyadicRing j)) *
      lowerProjection hjk (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)) = 0 := by
  rcases le_total n m with hnm | hmn
  · rw [iterate_lower_eq_iff_nat_sub hjk N hN x m n hnm, Nat.cast_sub hnm]
  · calc
      _ ↔ lowerProjection hjk ((step (ofOdd k N hN))^[n] x : DyadicRing k) =
          lowerProjection hjk ((step (ofOdd k N hN))^[m] x : DyadicRing k) := eq_comm
      _ ↔ ((n - m : ℕ) : DyadicRing j) *
          lowerProjection hjk (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)) = 0 :=
        iterate_lower_eq_iff_nat_sub hjk N hN x n m hmn
      _ ↔ _ := by
        rw [Nat.cast_sub hmn]
        have hneg : ((n : DyadicRing j) - (m : DyadicRing j)) *
            lowerProjection hjk (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)) =
          -(((m : DyadicRing j) - (n : DyadicRing j)) *
            lowerProjection hjk (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k))) := by
          ring
        rw [hneg, neg_eq_zero]

/-- At full precision, the same scalar condition is exact equality of orbit states. -/
theorem iterate_eq_iff_index_difference {k : ℕ}
    (N : ℕ) (hN : Odd N) (x : DyadicState k) (m n : ℕ) :
    (step (ofOdd k N hN))^[m] x = (step (ofOdd k N hN))^[n] x ↔
    ((m : DyadicRing k) - (n : DyadicRing k)) *
      orbitPolynomial (N : DyadicRing k) (x : DyadicRing k) = 0 := by
  simpa only [lowerProjection_refl, RingHom.id_apply, Units.val_inj] using
    iterate_lower_eq_iff_index_difference (le_refl k) N hN x m n

/-- The state difference and index-times-signature product vanish at exactly the same precisions. -/
theorem iterate_difference_lower_eq_zero_iff {j k : ℕ} (hjk : j ≤ k)
    (N : ℕ) (hN : Odd N) (x : DyadicState k) (m n : ℕ) :
    lowerProjection hjk
      (((step (ofOdd k N hN))^[m] x : DyadicRing k) -
        ((step (ofOdd k N hN))^[n] x : DyadicRing k)) = 0 ↔
    lowerProjection hjk
      (((m : DyadicRing k) - (n : DyadicRing k)) *
        orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)) = 0 := by
  rw [map_sub, sub_eq_zero, iterate_lower_eq_iff_index_difference,
    map_mul, map_sub, map_natCast, map_natCast]

end KnownNReversibility.Dyadic

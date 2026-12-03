import DyadicValuationPeriod
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Fintype.EquivFin

/-!
# Full unit orbits for parameters congruent to one modulo four

By Dom the Developer.

The signature of every unit state reduces to `N + 1` modulo four.
This determines the exact period when `N ≡ 1 [MOD 4]` and makes the
orbit of every state exhaust the finite unit group.
-/

namespace KnownNReversibility.Dyadic

/-- A unit modulo a positive power of two has an odd natural representative. -/
theorem state_val_odd {k : ℕ} (hk : 0 < k) (x : DyadicState k) :
    Odd (x : DyadicRing k).val := by
  apply Nat.coprime_two_right.mp
  exact (Nat.coprime_pow_right_iff hk _ _).mp (ZMod.val_coe_unit_coprime x)

/-- Lower-precision reduction agrees with casting the canonical representative. -/
theorem lowerProjection_eq_natCast_val {j k : ℕ} (hjk : j ≤ k)
    (z : DyadicRing k) :
    lowerProjection hjk z = (z.val : DyadicRing j) := by
  simpa only [map_natCast] using
    congrArg (lowerProjection hjk) (ZMod.natCast_zmod_val z).symm

/-- The square of the centered unit vanishes modulo four. -/
theorem centered_square_lower_two {k : ℕ} (hk : 2 ≤ k) (x : DyadicState k) :
    lowerProjection hk (((x : DyadicRing k) - 1) ^ 2) = 0 := by
  obtain ⟨a, ha⟩ := state_val_odd (by omega) x
  rw [map_pow, map_sub, map_one, lowerProjection_eq_natCast_val, ha]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    add_sub_cancel_right]
  calc
    (2 * (a : DyadicRing 2)) ^ 2 = (4 : DyadicRing 2) * (a : DyadicRing 2) ^ 2 := by
      ring
    _ = 0 := by
      rw [show (4 : DyadicRing 2) = 0 from rfl]
      simp

/-- Every unit state's signature is `N + 1` modulo four. -/
theorem signature_lower_two {k : ℕ} (hk : 2 ≤ k) (N : ℕ) (x : DyadicState k) :
    lowerProjection hk (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)) =
      (N : DyadicRing 2) + 1 := by
  unfold orbitPolynomial
  rw [map_sub, map_add, map_natCast, map_one, centered_square_lower_two hk x, sub_zero]

/-- The natural representative of the signature satisfies the same congruence. -/
theorem signature_val_mod_four {k : ℕ} (hk : 2 ≤ k) (N : ℕ) (x : DyadicState k) :
    (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)).val % 4 = (N + 1) % 4 := by
  have h := congrArg (fun z : DyadicRing 2 => z.val) (signature_lower_two hk N x)
  have hcast : (N : DyadicRing 2) + 1 = ((N + 1 : ℕ) : DyadicRing 2) := by
    simp only [Nat.cast_add, Nat.cast_one]
  rw [lowerProjection_eq_natCast_val, hcast] at h
  simpa only [DyadicRing, ZMod.val_natCast, show (2 ^ 2 : ℕ) = 4 by decide] using h

/-- This cardinality formula also includes the singleton groups at widths zero and one. -/
theorem card_dyadicState (k : ℕ) : Fintype.card (DyadicState k) = 2 ^ (k - 1) := by
  rw [ZMod.card_units_eq_totient]
  cases k with
  | zero => simp
  | succ k => simpa using Nat.totient_prime_pow_succ Nat.prime_two k

/-- The congruence hypothesis itself supplies the required odd parameter. -/
theorem odd_of_mod_four_one (N : ℕ) (hN : N % 4 = 1) : Odd N := by
  rw [Nat.odd_iff]
  omega

/-- The unit state space is a singleton at precision zero or one. -/
theorem step_eq_self_of_width_le_one (k N : ℕ) (hN : Odd N)
    (hk : k ≤ 1) (x : DyadicState k) : step (ofOdd k N hN) x = x := by
  have hc : Fintype.card (DyadicState k) ≤ 1 := by
    rw [card_dyadicState, Nat.sub_eq_zero_of_le hk]
    simp
  letI : Subsingleton (DyadicState k) := Fintype.card_le_one_iff_subsingleton.mp hc
  exact Subsingleton.elim _ _

/-- For `N ≡ 1 [MOD 4]`, every signature has exact valuation one once two bits exist. -/
theorem signatureValuation_eq_one_of_mod_four_one {k : ℕ} (hk : 2 ≤ k)
    (N : ℕ) (hN : N % 4 = 1) (x : DyadicState k) :
    signatureValuation k N x = 1 := by
  let z : DyadicRing k := orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)
  have hm : z.val % 4 = 2 := by
    dsimp only [z]
    rw [signature_val_mod_four hk N x, Nat.add_mod, hN]
    rfl
  have htwo : 2 ∣ z.val := Nat.dvd_of_mod_eq_zero (by omega)
  have hfour : ¬ 4 ∣ z.val := by
    intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    omega
  change truncatedTwoAdicValuation z = 1
  apply truncatedTwoAdicValuation_eq_of_exact_dvd (by omega : 1 < k) z
  · simpa only [pow_one] using htwo
  · simpa only [show (2 ^ (1 + 1) : ℕ) = 4 by decide] using hfour

/-- Every state has the full unit-group period. Natural subtraction includes
the singleton cases `k = 0` and `k = 1`, whose period is one. -/
theorem minimalPeriod_eq_full_of_mod_four_one (k N : ℕ) (hN : N % 4 = 1)
    (x : DyadicState k) :
    Function.minimalPeriod (step (ofOdd k N (odd_of_mod_four_one N hN))) x =
      2 ^ (k - 1) := by
  by_cases hk : k ≤ 1
  · rw [Nat.sub_eq_zero_of_le hk, pow_zero]
    apply Function.minimalPeriod_eq_one_iff_isFixedPt.mpr
    exact step_eq_self_of_width_le_one k N (odd_of_mod_four_one N hN) hk x
  · rw [minimalPeriod_eq_two_pow_sub_valuation,
      signatureValuation_eq_one_of_mod_four_one (by omega) N hN x]

/-- For this parameter class, all return times are exactly the multiples of
the full unit-group cardinality, including return time zero. -/
theorem iterate_return_iff_dvd_full (k N : ℕ) (hN : N % 4 = 1)
    (x : DyadicState k) (n : ℕ) :
    (step (ofOdd k N (odd_of_mod_four_one N hN)))^[n] x = x ↔
      2 ^ (k - 1) ∣ n := by
  change Function.IsPeriodicPt (step (ofOdd k N (odd_of_mod_four_one N hN))) n x ↔ _
  rw [Function.isPeriodicPt_iff_minimalPeriod_dvd,
    minimalPeriod_eq_full_of_mod_four_one k N hN x]

/-- Iterating through one full period enumerates each unit exactly once. -/
theorem iterate_index_bijective_of_mod_four_one (k N : ℕ) (hN : N % 4 = 1)
    (x : DyadicState k) :
    Function.Bijective (fun n : Fin (2 ^ (k - 1)) =>
      (step (ofOdd k N (odd_of_mod_four_one N hN)))^[n.val] x) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b hab
    apply Fin.ext
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := step (ofOdd k N (odd_of_mod_four_one N hN))) (x := x)
      (by rw [minimalPeriod_eq_full_of_mod_four_one k N hN x]; exact a.isLt)
      (by rw [minimalPeriod_eq_full_of_mod_four_one k N hN x]; exact b.isLt)).mp hab
  · simp only [Fintype.card_fin, card_dyadicState]

/-- Every unit state lies in the same orbit, with a time strictly below the
exact period. The statement also covers the singleton state spaces. -/
theorem exists_iterate_lt_full_period (k N : ℕ) (hN : N % 4 = 1)
    (x y : DyadicState k) :
    ∃ n < 2 ^ (k - 1),
      (step (ofOdd k N (odd_of_mod_four_one N hN)))^[n] x = y := by
  obtain ⟨n, hn⟩ := (iterate_index_bijective_of_mod_four_one k N hN x).2 y
  exact ⟨n.val, n.isLt, hn⟩

end KnownNReversibility.Dyadic

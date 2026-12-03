import DyadicFullCycle
import DyadicValuationPeriod

/-!
# Sharp boundaries for a full dyadic orbit

By Dom the Developer.

Every orbit has at most `2^(k-1)` states. When `k ≥ 2` and `N ≡ 3 (mod 4)`,
the signature is divisible by four and every minimal period divides `2^(k-2)`.
Thus this parameter class cannot attain the full state-space period.
These are statements about the specified modular walk.
-/

namespace KnownNReversibility.Dyadic

/-- The complete odd-residue state space bounds every minimal period, including the
singleton spaces at widths zero and one. -/
theorem minimalPeriod_le_state_count {k : ℕ} (N x : DyadicState k) :
    Function.minimalPeriod (step N) x ≤ 2 ^ (k - 1) := by
  simpa only [card_dyadicState] using
    (Function.minimalPeriod_le_card (f := step N) (x := x))

/-- The complementary odd parameter class has signature valuation at least
two at every precision where four is retained. -/
theorem signatureValuation_ge_two_of_mod_four (k N : ℕ) (hk : 2 ≤ k)
    (hN4 : N % 4 = 3) (x : DyadicState k) :
    2 ≤ signatureValuation k N x := by
  apply (le_truncatedTwoAdicValuation_iff_dvd hk
    (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k))).mpr
  change 4 ∣ (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)).val
  apply Nat.dvd_of_mod_eq_zero
  rw [signature_val_mod_four hk N x]
  omega

/-- Every minimal period in the `N ≡ 3 (mod 4)` class divides half the state count. -/
theorem minimalPeriod_dvd_two_pow_sub_two (k N : ℕ) (hk : 2 ≤ k)
    (hN : Odd N) (hN4 : N % 4 = 3) (x : DyadicState k) :
    Function.minimalPeriod (step (ofOdd k N hN)) x ∣ 2 ^ (k - 2) := by
  rw [minimalPeriod_eq_two_pow_sub_valuation]
  have hs := signatureValuation_ge_two_of_mod_four k N hk hN4 x
  exact pow_dvd_pow 2 (by omega)

/-- The divisibility bound implies a numerical bound on the first return. -/
theorem minimalPeriod_le_two_pow_sub_two (k N : ℕ) (hk : 2 ≤ k)
    (hN : Odd N) (hN4 : N % 4 = 3) (x : DyadicState k) :
    Function.minimalPeriod (step (ofOdd k N hN)) x ≤ 2 ^ (k - 2) := by
  exact Nat.le_of_dvd (pow_pos (by decide : 0 < 2) _)
    (minimalPeriod_dvd_two_pow_sub_two k N hk hN hN4 x)

/-- This class has strictly shorter orbits than the full unit state space. -/
theorem minimalPeriod_lt_state_count_of_mod_four (k N : ℕ) (hk : 2 ≤ k)
    (hN : Odd N) (hN4 : N % 4 = 3) (x : DyadicState k) :
    Function.minimalPeriod (step (ofOdd k N hN)) x <
      Fintype.card (DyadicState k) := by
  rw [card_dyadicState]
  exact lt_of_le_of_lt (minimalPeriod_le_two_pow_sub_two k N hk hN hN4 x)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))

/-- At widths at least two, a full state-space period occurs exactly for
parameters congruent to one modulo four. This holds for every starting unit. -/
theorem minimalPeriod_eq_full_iff_mod_four_one (k N : ℕ) (hk : 2 ≤ k)
    (hN : Odd N) (x : DyadicState k) :
    Function.minimalPeriod (step (ofOdd k N hN)) x = 2 ^ (k - 1) ↔
      N % 4 = 1 := by
  constructor
  · intro hfull
    by_contra hnot
    have hodd := Nat.odd_iff.mp hN
    have hthree : N % 4 = 3 := by omega
    have hlt := minimalPeriod_lt_state_count_of_mod_four k N hk hN hthree x
    rw [card_dyadicState, hfull] at hlt
    exact (Nat.lt_irrefl _) hlt
  · intro hmod
    exact minimalPeriod_eq_full_of_mod_four_one k N hmod x

end KnownNReversibility.Dyadic

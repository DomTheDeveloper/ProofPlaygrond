import DyadicReturnTimes
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Arithmetic two-adic valuation and the exact orbit period

By Dom the Developer.

The valuation uses `padicValNat 2` on the canonical natural representative.
Zero has valuation `k`. The scalar annihilation conditions needed for the
period theorem are proved from this arithmetic definition.
-/

namespace KnownNReversibility.Dyadic

/-- The two-adic valuation of a residue, with zero assigned the full precision. -/
def truncatedTwoAdicValuation {k : ℕ} (z : DyadicRing k) : ℕ :=
  if z.val = 0 then k else min k (padicValNat 2 z.val)

/-- The arithmetic valuation of the orbit-signature polynomial. -/
abbrev signatureValuation (k N : ℕ) (x : DyadicState k) : ℕ :=
  truncatedTwoAdicValuation
    (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k))

@[simp]
theorem truncatedTwoAdicValuation_zero (k : ℕ) :
    truncatedTwoAdicValuation (0 : DyadicRing k) = k := by
  simp [truncatedTwoAdicValuation]

theorem truncatedTwoAdicValuation_le {k : ℕ} (z : DyadicRing k) :
    truncatedTwoAdicValuation z ≤ k := by
  unfold truncatedTwoAdicValuation
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- A nonzero canonical representative already has valuation below `k`. -/
theorem truncatedTwoAdicValuation_eq_padicValNat {k : ℕ} {z : DyadicRing k}
    (hz : z ≠ 0) : truncatedTwoAdicValuation z = padicValNat 2 z.val := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero _ (by decide)⟩
  have hv : z.val ≠ 0 := fun h => hz ((ZMod.val_eq_zero z).mp h)
  have hlt : padicValNat 2 z.val < k := by
    by_contra h
    have hd : 2 ^ k ∣ z.val :=
      (Nat.pow_dvd_iff_le_padicValNat (by decide) hv).mpr (by omega)
    exact (ZMod.val_lt z).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hd)
  rw [truncatedTwoAdicValuation, ite_eq_right hv, min_eq_right hlt.le]

/-- Every valuation threshold up to `k` is ordinary integer divisibility. -/
theorem le_truncatedTwoAdicValuation_iff_dvd {j k : ℕ} (hjk : j ≤ k)
    (z : DyadicRing k) :
    j ≤ truncatedTwoAdicValuation z ↔ 2 ^ j ∣ z.val := by
  by_cases hz : z.val = 0
  · simp [truncatedTwoAdicValuation, hz, hjk]
  rw [truncatedTwoAdicValuation, ite_eq_right hz, le_min_iff]
  simp only [hjk, true_and]
  exact (Nat.pow_dvd_iff_le_padicValNat (by decide) hz).symm

/-- The same arithmetic valuation threshold is vanishing at lower precision. -/
theorem le_truncatedTwoAdicValuation_iff_lowerProjection {j k : ℕ} (hjk : j ≤ k)
    (z : DyadicRing k) :
    j ≤ truncatedTwoAdicValuation z ↔ lowerProjection hjk z = 0 := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero _ (by decide)⟩
  have hc : lowerProjection hjk z = (z.val : DyadicRing j) := by
    calc
      lowerProjection hjk z = lowerProjection hjk (z.val : DyadicRing k) :=
        congrArg (lowerProjection hjk) (ZMod.natCast_zmod_val z).symm
      _ = _ := map_natCast _ _
  rw [le_truncatedTwoAdicValuation_iff_dvd hjk z, hc, ZMod.natCast_eq_zero_iff]

/-- Exact power-of-two divisibility identifies the truncated valuation. -/
theorem truncatedTwoAdicValuation_eq_of_exact_dvd {j k : ℕ} (hjk : j < k)
    (z : DyadicRing k) (hdiv : 2 ^ j ∣ z.val)
    (hnext : ¬ 2 ^ (j + 1) ∣ z.val) :
    truncatedTwoAdicValuation z = j := by
  have hlo := (le_truncatedTwoAdicValuation_iff_dvd hjk.le z).mpr hdiv
  have hhi : ¬ j + 1 ≤ truncatedTwoAdicValuation z := by
    intro h
    exact hnext ((le_truncatedTwoAdicValuation_iff_dvd (by omega : j + 1 ≤ k) z).mp h)
  omega

/-- The scalar annihilator consists exactly of multiples of the complementary
power of two. Scalar zero and the trivial modulus are included. -/
theorem scalar_annihilation_iff_dvd (k n : ℕ) (z : DyadicRing k) :
    (n : DyadicRing k) * z = 0 ↔
      2 ^ (k - truncatedTwoAdicValuation z) ∣ n := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero _ (by decide)⟩
  by_cases hz : z.val = 0
  · have hz0 : z = 0 := (ZMod.val_eq_zero z).mp hz
    subst z
    simp
  by_cases hn : n = 0
  · subst n
    simp
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcast : ((n * z.val : ℕ) : DyadicRing k) = (n : DyadicRing k) * z := by
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.natCast_eq_zero_iff,
    Nat.pow_dvd_iff_le_padicValNat (by decide) (Nat.mul_ne_zero hn hz),
    padicValNat.mul hn hz,
    Nat.pow_dvd_iff_le_padicValNat (by decide) hn,
    truncatedTwoAdicValuation, ite_eq_right hz]
  omega

/-- The least period is determined unconditionally by the signature valuation.
Fixed points and the modulus-one case have period one. -/
theorem minimalPeriod_eq_two_pow_sub_valuation
    (k N : ℕ) (hN : Odd N) (x : DyadicState k) :
    Function.minimalPeriod (step (ofOdd k N hN)) x =
      2 ^ (k - signatureValuation k N x) := by
  apply minimalPeriod_eq_two_pow_of_signature k N
    (k - signatureValuation k N x) hN x
  · have h := (scalar_annihilation_iff_dvd k
        (2 ^ (k - signatureValuation k N x))
        (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k))).mpr (dvd_refl _)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  · intro hr hprev
    have hd : 2 ^ (k - signatureValuation k N x) ∣
        2 ^ (k - signatureValuation k N x - 1) :=
      (scalar_annihilation_iff_dvd k
        (2 ^ (k - signatureValuation k N x - 1))
        (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k))).mp
        (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hprev)
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hd
    omega

end KnownNReversibility.Dyadic

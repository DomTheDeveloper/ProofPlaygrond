import PrimeGraph.Projection
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

/-!
# A sharp family for every integer projection
Public byline: Dom the Developer.

The supplied local rectangle has m = s², R = s+1, H = 0, a = b = m,
where s is a power of two. The minimum of the aligned enclosing-interval
count over every nonzero integer direction is exactly s+1.
This is a theorem about this local objective, not a lower bound for factoring.
-/

namespace PrimeGraph.ScaleBounds
open PrimeGraph.Projection

def weightNorm (alpha beta : ℤ) : ℤ := |alpha| + |beta|
def coefficientLo (alpha beta : ℤ) : ℤ := min 0 alpha + min 0 beta
def coefficientHi (alpha beta : ℤ) : ℤ := max 0 alpha + max 0 beta

theorem coefficient_width (alpha beta : ℤ) :
    coefficientHi alpha beta - coefficientLo alpha beta = weightNorm alpha beta := by
  have ha := max_sub_min_eq_abs (0 : ℤ) alpha
  have hb := max_sub_min_eq_abs (0 : ℤ) beta
  simp only [sub_zero] at ha hb
  unfold coefficientHi coefficientLo weightNorm
  omega

theorem one_le_weightNorm (alpha beta : ℤ) (hn : alpha ≠ 0 ∨ beta ≠ 0) :
    1 ≤ weightNorm alpha beta := by
  rcases hn with ha | hb
  · have h := Int.one_le_abs ha
    have h' := abs_nonneg beta
    unfold weightNorm
    omega
  · have h := Int.one_le_abs hb
    have h' := abs_nonneg alpha
    unfold weightNorm
    omega

/-- Divisors of a dyadic square are either at most its square root or multiples
    of that square root. No parity hypothesis on the projection is needed. -/
theorem dyadic_divisor_split (k d : ℕ) (hd : d ∣ (2 ^ k) ^ 2) :
    d ≤ 2 ^ k ∨ ∃ t : ℕ, d = 2 ^ k * t := by
  rw [← pow_mul] at hd
  obtain ⟨j, hj, hdj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  by_cases hjk : j ≤ k
  · left
    rw [hdj]
    exact (Nat.pow_le_pow_iff_right (by decide)).mpr hjk
  · right
    refine ⟨2 ^ (j - k), ?_⟩
    rw [hdj, ← pow_add]
    congr 1
    omega

/-- Arithmetic core valid for every nonzero integer direction. -/
theorem divisor_norm_lower (s alpha beta g : ℤ)
    (hs : 0 < s) (hg : 0 < g) (hgmax : g ≤ s * s)
    (hn : alpha ≠ 0 ∨ beta ≠ 0)
    (hdir : g ∣ alpha * (s + 1) - beta)
    (hsplit : g ≤ s ∨ ∃ t : ℤ, g = s * t) :
    g ≤ s * weightNorm alpha beta := by
  rcases hsplit with hsmall | ⟨t, hgt⟩
  · have hnorm := one_le_weightNorm alpha beta hn
    nlinarith
  · have ht : 0 < t := by nlinarith
    obtain ⟨z, hz⟩ := hdir
    have hrel : beta - alpha = s * (alpha - t * z) := by
      rw [hgt] at hz
      nlinarith [hz]
    by_cases hzero : alpha - t * z = 0
    · have ha : alpha = t * z := by linarith
      have hb : beta = alpha := by rw [hzero] at hrel; linarith
      have hz0 : z ≠ 0 := by
        intro hz0
        have ha0 : alpha = 0 := by simpa [hz0] using ha
        rcases hn with hn | hn
        · exact hn ha0
        · exact hn (hb.trans ha0)
      have haz : t ≤ |alpha| := by
        rw [ha, abs_mul, abs_of_pos ht]
        nlinarith [Int.one_le_abs hz0]
      have hnorm : t ≤ weightNorm alpha beta := by
        unfold weightNorm
        linarith [abs_nonneg beta]
      rw [hgt]
      exact mul_le_mul_of_nonneg_left hnorm hs.le
    · have habs : s ≤ |beta - alpha| := by
        rw [hrel, abs_mul, abs_of_pos hs]
        nlinarith [Int.one_le_abs hzero]
      have htri : |beta - alpha| ≤ weightNorm alpha beta := by
        have h := abs_sub_le beta 0 alpha
        simpa [weightNorm, add_comm] using h
      have hnorm : s ≤ weightNorm alpha beta := le_trans habs htri
      nlinarith

theorem aligned_multiple_endpoints (D lo hi : ℤ) (hD : 0 < D) :
    alignedCount D 0 (D * lo) (D * hi) = hi - lo + 1 := by
  have hlo : (D * lo - 1) / D = lo - 1 := by
    apply (Int.ediv_eq_iff_of_pos hD).mpr
    constructor <;> nlinarith
  simp only [alignedCount, sub_zero, hlo,
    Int.mul_ediv_cancel_left hi (ne_of_gt hD)]
  ring

theorem rectangle_count_when_divides (m D alpha beta : ℤ) (hD : 0 < D)
    (hdiv : D ∣ m) :
    alignedCount D 0 (m * coefficientLo alpha beta) (m * coefficientHi alpha beta) =
      (m / D) * weightNorm alpha beta + 1 := by
  obtain ⟨t, rfl⟩ := hdiv
  rw [mul_assoc, mul_assoc,
    aligned_multiple_endpoints D (t * coefficientLo alpha beta)
      (t * coefficientHi alpha beta) hD,
    Int.mul_ediv_cancel_left t (ne_of_gt hD)]
  rw [← mul_sub, coefficient_width]

def familyGcd (s alpha beta : ℤ) : ℤ :=
  Int.gcd (s * s) (alpha * (s + 1) - beta)

def familyCount (s alpha beta : ℤ) : ℤ :=
  alignedCount (familyGcd s alpha beta) 0
    (s * s * coefficientLo alpha beta) (s * s * coefficientHi alpha beta)

theorem familyGcd_positive (s alpha beta : ℤ) (hs : 0 < s) :
    0 < familyGcd s alpha beta := by
  unfold familyGcd
  exact_mod_cast Int.gcd_pos_of_ne_zero_left
    (alpha * (s + 1) - beta) (mul_ne_zero (ne_of_gt hs) (ne_of_gt hs))

theorem familyGcd_dvd_square (s alpha beta : ℤ) : familyGcd s alpha beta ∣ s * s :=
  Int.gcd_dvd_left _ _

theorem familyGcd_norm_bound (k : ℕ) (alpha beta : ℤ)
    (hn : alpha ≠ 0 ∨ beta ≠ 0) :
    familyGcd (2 ^ k) alpha beta ≤ (2 ^ k : ℤ) * weightNorm alpha beta := by
  let s : ℤ := 2 ^ k
  let d : ℕ := Int.gcd (s * s) (alpha * (s + 1) - beta)
  have hs : 0 < s := pow_pos (by decide) _
  have hdpos : 0 < (d : ℤ) := familyGcd_positive s alpha beta hs
  have hdInt : (d : ℤ) ∣ s * s := Int.gcd_dvd_left _ _
  have hd : d ∣ (2 ^ k) ^ 2 := by
    have hcast : (d : ℤ) ∣ (((2 ^ k) ^ 2 : ℕ) : ℤ) := by
      simpa [s, pow_two] using hdInt
    exact Int.natCast_dvd_natCast.mp hcast
  have hmax : (d : ℤ) ≤ s * s := Int.le_of_dvd (mul_pos hs hs) hdInt
  have hsplit : (d : ℤ) ≤ s ∨ ∃ t : ℤ, (d : ℤ) = s * t := by
    rcases dyadic_divisor_split k d hd with h | ⟨t, ht⟩
    · left
      change (d : ℤ) ≤ (2 ^ k : ℤ)
      exact_mod_cast h
    · right
      refine ⟨t, ?_⟩
      change (d : ℤ) = (2 ^ k : ℤ) * (t : ℤ)
      exact_mod_cast ht
  exact divisor_norm_lower s alpha beta d hs hdpos hmax hn
    (Int.gcd_dvd_right _ _) hsplit

theorem familyCount_lower (k : ℕ) (alpha beta : ℤ)
    (hn : alpha ≠ 0 ∨ beta ≠ 0) :
    (2 ^ k : ℤ) + 1 ≤ familyCount (2 ^ k) alpha beta := by
  let s : ℤ := 2 ^ k
  let D := familyGcd s alpha beta
  have hs : 0 < s := pow_pos (by decide) _
  have hD : 0 < D := familyGcd_positive s alpha beta hs
  have hd : D ∣ s * s := familyGcd_dvd_square s alpha beta
  have hnorm : D ≤ s * weightNorm alpha beta := familyGcd_norm_bound k alpha beta hn
  obtain ⟨t, ht⟩ := hd
  have hquot : s * s / D = t := by rw [ht]; exact Int.mul_ediv_cancel_left t (ne_of_gt hD)
  have hbound : s ≤ t * weightNorm alpha beta := by
    apply Int.le_of_mul_le_mul_left (a := D) (h := hD)
    calc
      D * s = s * D := by ring
      _ ≤ s * (s * weightNorm alpha beta) := mul_le_mul_of_nonneg_left hnorm hs.le
      _ = D * (t * weightNorm alpha beta) := by rw [← mul_assoc, ht]; ring
  change s + 1 ≤ alignedCount D 0 (s * s * coefficientLo alpha beta)
    (s * s * coefficientHi alpha beta)
  rw [rectangle_count_when_divides (s * s) D alpha beta hD ⟨t, ht⟩, hquot]
  linarith

theorem family_attainer_gcd (s : ℤ) : familyGcd s (s - 1) (-1) = s * s := by
  unfold familyGcd
  have he : (s - 1) * (s + 1) - -1 = s * s := by ring
  rw [he, Int.gcd_self, Int.natCast_natAbs, abs_of_nonneg (mul_self_nonneg s)]

theorem family_attainer_count (s : ℤ) (hs : 1 ≤ s) :
    familyCount s (s - 1) (-1) = s + 1 := by
  have hs0 : 0 < s := by omega
  have hlo : coefficientLo (s - 1) (-1) = -1 := by
    unfold coefficientLo
    omega
  have hhi : coefficientHi (s - 1) (-1) = s - 1 := by
    unfold coefficientHi
    omega
  unfold familyCount
  rw [family_attainer_gcd, hlo, hhi,
    aligned_multiple_endpoints (s * s) (-1) (s - 1) (mul_pos hs0 hs0)]
  ring

/-- Exact minimum over all nonzero integer linear directions, axes included. -/
theorem sharp_family_minimum (k : ℕ) :
    IsLeast {C : ℤ | ∃ alpha beta : ℤ,
      (alpha ≠ 0 ∨ beta ≠ 0) ∧ familyCount (2 ^ k) alpha beta = C}
      ((2 ^ k : ℤ) + 1) := by
  constructor
  · refine ⟨2 ^ k - 1, -1, Or.inr (by decide), ?_⟩
    exact family_attainer_count _ (by have h : (0 : ℤ) < 2 ^ k := pow_pos (by decide) _; omega)
  · rintro C ⟨alpha, beta, hn, rfl⟩
    exact familyCount_lower k alpha beta hn

end PrimeGraph.ScaleBounds

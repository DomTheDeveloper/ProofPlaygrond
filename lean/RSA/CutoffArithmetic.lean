import Std

/-!
Integer consequences of the positive class-number moment.
The trace identity and the analytic truncation estimate are proved or cited
in paper.tex. This file checks the rounding and divisor-side algebra.
-/
namespace HurwitzCutoff

/-- The divisor-side local mean for a pair of distinct primes, after
    clearing the factors in the denominators. -/
def cutoffMain (p q bound : Nat) : Nat :=
  (if p ≤ bound then p + 1 else p) * (if q ≤ bound then q + 1 else q)

theorem belowBoth (p q bound : Nat) (h : q < p) (hb : bound < q) :
    cutoffMain p q bound = p * q := by
  have hp : ¬ p ≤ bound := by omega
  have hq : ¬ q ≤ bound := by omega
  simp [cutoffMain, hp, hq]

theorem betweenPrimes (p q bound : Nat) (hq : q ≤ bound) (hp : bound < p) :
    cutoffMain p q bound = p * q + p := by
  have h : ¬ p ≤ bound := by omega
  simp [cutoffMain, h, hq, Nat.mul_add]

theorem aboveBoth (p q bound : Nat) (h : q < p) (hp : p ≤ bound) :
    cutoffMain p q bound = p * q + 1 + p + q := by
  have hq : q ≤ bound := by omega
  simp [cutoffMain, hp, hq, Nat.add_mul, Nat.mul_add]
  omega

/-- The two roots are recovered from the sum and product. -/
theorem sumDiscriminant (p q : Int) :
    (p + q)^2 - 4 * (p * q) = (p - q)^2 := by grind

/-- Count of pairs with product zero modulo a product of distinct primes,
    after the Chinese remainder theorem supplies the two local counts. -/
theorem tailFromLocalCounts (p q : Int) :
    4 * (p * q) + 3 - (2 * p - 1) * (2 * q - 1) = 2 * (1 + p + q) := by
  grind

private theorem integerSpacing (d a b : Int) (hd : 0 < d) (h : a < b) :
    d * a + d ≤ d * b := by
  have gap : a + 1 ≤ b := by omega
  have scaled := Int.mul_le_mul_of_nonneg_left gap (by omega : 0 ≤ d)
  simpa [Int.mul_add] using scaled

/-- At most one integer is strictly within one half of a rational w/d. -/
theorem uniqueRoundedInteger (w d a b : Int) (hd : 0 < d)
    (ha : -d < 2 * (w - d * a) ∧ 2 * (w - d * a) < d)
    (hb : -d < 2 * (w - d * b) ∧ 2 * (w - d * b) < d) : a = b := by
  rcases Int.lt_trichotomy a b with h | h | h
  · have spaced := integerSpacing d a b hd h
    omega
  · exact h
  · have spaced := integerSpacing d b a hd h
    omega

/-- For the explicit padding, the final analytic error bound 80/N^63
    is strictly below one half for all allowed N. -/
theorem finalErrorBelowHalf (n : Nat) (hn : 2 ≤ n) : 2 * 80 < n^63 := by
  have lower : 2^63 ≤ n^63 := Nat.pow_le_pow_left hn 63
  exact Nat.lt_of_lt_of_le (by decide : 2 * 80 < 2^63) lower

end HurwitzCutoff

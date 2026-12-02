import Std

/-!
# Higher-order weighted algebra

Exact second-order polynomial cancellation, with no analytic or algorithmic
complexity conclusion.  The weighted family is motivated by Hales and Hiary,
*A generalization of Lehman's method* (2024), equation (7):
https://doi.org/10.1007/s11139-024-00959-7 .
-/

namespace CertifiedSieve.HigherOrder

/-- The exact integral quotient in the first-order expansion of a positive
power.  Index `n` corresponds to exponent `n + 1`. -/
def powerRemainder (base step : Int) : Nat → Int
  | 0 => 0
  | n + 1 => (base + step) * powerRemainder base step n +
      ((n + 1 : Nat) : Int) * base ^ n

/-- Exact first-order expansion, with a remainder divisible by `step²`. -/
theorem power_taylor_identity (base step : Int) (n : Nat) :
    (base + step) ^ (n + 1) =
      base ^ (n + 1) + ((n + 1 : Nat) : Int) * base ^ n * step +
      step * step * powerRemainder base step n := by
  induction n with
  | zero => simp [powerRemainder, Int.pow_succ, Int.pow_zero]
  | succ n ih =>
    rw [Int.pow_succ, ih]
    simp only [powerRemainder, Int.natCast_succ, Int.pow_succ,
      Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    ac_rfl


/-- Powers respect multiplication over the integers. -/
theorem power_mul (x y : Int) (n : Nat) :
    (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Int.pow_succ, ih]
    ac_rfl

/-- The first-order remainder has an explicit integral quotient. -/
theorem power_taylor_divisible (base step : Int) (n : Nat) :
    step * step ∣ (base + step) ^ (n + 1) -
      (base ^ (n + 1) + ((n + 1 : Nat) : Int) * base ^ n * step) := by
  refine ⟨powerRemainder base step n, ?_⟩
  have h := power_taylor_identity base step n
  omega

/-- Exact weighted cancellation for every nonnegative integer parameter `r`.
The integral remainder is constructive, including `r = 0` and `x = y`. -/
theorem weighted_power_identity (x y : Int) (r : Nat) :
    (x + (r : Int) * y) ^ (r + 1) =
      (((r + 1 : Nat) : Int) ^ (r + 1)) * x * y ^ r +
      (x - y) * (x - y) *
        powerRemainder (((r + 1 : Nat) : Int) * y) (x - y) r := by
  have center : ((r + 1 : Nat) : Int) * y + (x - y) =
      x + (r : Int) * y := by
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega
  have lead :
      (((r + 1 : Nat) : Int) * y) ^ (r + 1) =
        ((r + 1 : Nat) : Int) *
          (((r + 1 : Nat) : Int) * y) ^ r * y := by
    rw [Int.pow_succ]
    ac_rfl
  have coeff :
      ((r + 1 : Nat) : Int) *
        (((r + 1 : Nat) : Int) * y) ^ r * x =
      (((r + 1 : Nat) : Int) ^ (r + 1)) * x * y ^ r := by
    rw [power_mul, Int.pow_succ]
    ac_rfl
  have h := power_taylor_identity (((r + 1 : Nat) : Int) * y) (x - y) r
  rw [center, lead, Int.mul_sub] at h
  rw [← coeff]
  omega

/-- The whole Hales–Hiary weighted family has a second-order zero at the
integer diagonal.  This is an algebraic theorem, with no positivity, locality,
or efficient search hypothesis. -/
theorem weighted_power_divisible (x y : Int) (r : Nat) :
    (x - y) ^ 2 ∣
      (x + (r : Int) * y) ^ (r + 1) -
        (((r + 1 : Nat) : Int) ^ (r + 1)) * x * y ^ r := by
  refine ⟨powerRemainder (((r + 1 : Nat) : Int) * y) (x - y) r, ?_⟩
  have h := weighted_power_identity x y r
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at h ⊢
  omega

/-- The cubic instance has an explicit linear quotient. -/
theorem weighted_cubic_identity (x y : Int) :
    (x + 2 * y) ^ 3 - 27 * x * y ^ 2 =
      (x - y) ^ 2 * (x + 8 * y) := by
  have rem : powerRemainder (3 * y) (x - y) 2 = x + 8 * y := by
    simp [powerRemainder, Int.pow_succ, Int.pow_zero, Int.add_mul,
      Int.mul_add, Int.mul_sub]
    omega
  have h := weighted_power_identity x y 2
  change (x + 2 * y) ^ 3 = 27 * x * y ^ 2 +
    (x - y) * (x - y) * powerRemainder (3 * y) (x - y) 2 at h
  rw [rem] at h
  have hs : (x - y) ^ 2 = (x - y) * (x - y) := by
    simp [Int.pow_succ, Int.pow_zero]
  rw [hs]
  omega

/-- The quartic instance has an explicit quadratic quotient. -/
theorem weighted_quartic_identity (x y : Int) :
    (x + 3 * y) ^ 4 - 256 * x * y ^ 3 =
      (x - y) ^ 2 * (x ^ 2 + 14 * x * y + 81 * y ^ 2) := by
  have rem2 : powerRemainder (4 * y) (x - y) 2 = x + 11 * y := by
    simp [powerRemainder, Int.pow_succ, Int.pow_zero, Int.add_mul,
      Int.mul_add, Int.mul_sub]
    omega
  have center : 4 * y + (x - y) = x + 3 * y := by omega
  have expansion (a b c : Int) :
      (x + a * y) * (x + b * y) + c * (y * y) =
        x * x + (a + b) * x * y + (a * b + c) * (y * y) := by
    simp only [Int.add_mul, Int.mul_add]
    ac_rfl
  have square : (4 * y) ^ 2 = 16 * (y * y) := by
    rw [power_mul]
    change 16 * y ^ 2 = 16 * (y * y)
    simp [Int.pow_succ, Int.pow_zero]
  have rem : powerRemainder (4 * y) (x - y) 3 =
      x ^ 2 + 14 * x * y + 81 * y ^ 2 := by
    change (4 * y + (x - y)) * powerRemainder (4 * y) (x - y) 2 +
      3 * (4 * y) ^ 2 = _
    rw [rem2, center, square]
    have hc : (3 : Int) * (16 * (y * y)) = 48 * (y * y) := by
      rw [← Int.mul_assoc]
      rfl
    rw [hc, expansion]
    simp [Int.pow_succ, Int.pow_zero]
  have h := weighted_power_identity x y 3
  change (x + 3 * y) ^ 4 = 256 * x * y ^ 3 +
    (x - y) * (x - y) * powerRemainder (4 * y) (x - y) 3 at h
  rw [rem] at h
  have hs : (x - y) ^ 2 = (x - y) * (x - y) := by
    simp [Int.pow_succ, Int.pow_zero]
  rw [hs]
  omega

end CertifiedSieve.HigherOrder

#print axioms CertifiedSieve.HigherOrder.power_taylor_identity
#print axioms CertifiedSieve.HigherOrder.power_mul
#print axioms CertifiedSieve.HigherOrder.power_taylor_divisible
#print axioms CertifiedSieve.HigherOrder.weighted_power_identity
#print axioms CertifiedSieve.HigherOrder.weighted_power_divisible

#print axioms CertifiedSieve.HigherOrder.weighted_cubic_identity
#print axioms CertifiedSieve.HigherOrder.weighted_quartic_identity

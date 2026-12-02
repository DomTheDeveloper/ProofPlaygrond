import GeneralBalance

/-! Dom the Developer. Height cannot decrease at a power of a Mersenne
prime when twice the exponent is at most one more than the prime. -/
namespace UnitaryMersennePowers
open UnitaryPrimeHeight UnitaryHeightObstruction

theorem elementary_gap (q n : ℕ) :
    (q+1)^(n+1) ≤ q^(n+1) + (n+1)*(q+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := Nat.mul_le_mul_left q ih
    have h₂ := Nat.mul_le_mul_left ((n+1)*(q+1)^n) (Nat.le_succ q)
    simp only [pow_succ] at *
    nlinarith

theorem power_ratio_bound {q e : ℕ} (he : 2*e ≤ q+1) :
    (q+1)^e ≤ 2*q^e := by
  cases e with
  | zero => simp
  | succ n =>
    have h₁ := elementary_gap q n
    have h₂ := Nat.mul_le_mul_right ((q+1)^n) he
    rw [pow_succ] at h₁ ⊢
    nlinarith

private theorem weight_pow {q : ℕ} (hq : 0 < q) (e : ℕ) : weight (q^e) = e*weight q := by
  induction e with
  | zero => simp [weight]
  | succ e ih =>
    rw [pow_succ, weight_mul (pow_pos hq e) hq, ih]
    ring

/-- A power within this range has no negative height change.
The bound uses exact integer arithmetic and allows arbitrary e. -/
theorem nondecreasing {q t e : ℕ} (hq : q.Prime) (ho : q≠2)
    (ht : q+1=2^t) (he : 2*e ≤ q+1) : weight (q^e) ≤ weight (q^e+1) := by
  have hqweight := weight_prime_succ hq ho
  rw [ht, show weight (2^t)=t from defantHeight.powTwo t] at hqweight
  rw [weight_pow hq.pos e, hqweight]
  by_contra! hn
  have h₁ := Nat.pow_le_pow_right (n:=2) (by decide)
    (show weight (q^e+1)+1 ≤ t*e by simpa [Nat.mul_comm] using hn)
  rw [pow_succ, pow_mul, ← ht] at h₁
  have h₂ := le_two_pow_weight (q^e+1)
  have h₃ := power_ratio_bound he
  omega

end UnitaryMersennePowers

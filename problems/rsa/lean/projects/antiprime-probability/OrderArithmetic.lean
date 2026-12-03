import AntiprimeProbability

/-! Counting the surviving points after the public and residual exponents. -/
namespace Antiprime.OrderArithmetic

theorem gcd_after_stage {m E g : ℕ} (hg : 0 < g) (h : m.gcd E = g) (K : ℕ) :
    m.gcd (E*K) = g*((m/g).gcd K) := by
  have cop : (m/g).Coprime (E/g) := by
    rw [← h] at hg ⊢
    exact Nat.coprime_div_gcd_div_gcd hg
  have hm := Nat.mul_div_cancel' (h ▸ Nat.gcd_dvd_left m E : g ∣ m)
  have hE := Nat.mul_div_cancel' (h ▸ Nat.gcd_dvd_right m E : g ∣ E)
  calc
    m.gcd (E*K) = (g*(m/g)).gcd (g*((E/g)*K)) := by rw [← Nat.mul_assoc,hm,hE]
    _ = g*((m/g).gcd K) := by rw [Nat.gcd_mul_left,cop.symm.gcd_mul_left_cancel_right]

end Antiprime.OrderArithmetic

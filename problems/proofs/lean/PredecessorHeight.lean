import Mathlib.Tactic

/-! Quantitative bounded-rank predecessor estimate for the iteration of
Kevin L. Schwartz and Christian N. K. Anderson. Formalization by Dom the Developer. -/
namespace PredecessorHeight

/-- An even multiple of an integer differs from an odd multiple of an odd
integer by at least one. This avoids reducing the rational approximant. -/
theorem integer_gap (u M A d : ℤ) (hM : Odd M) (hA : Odd A) :
    1 ≤ |2*u*d-M*A| := by
  have ho := hM.mul hA
  obtain ⟨k,hk⟩ := ho
  rw [hk]
  have h : 2*u*d = 2*(u*d) := by ring
  rw [h]
  rcases le_total 0 (2*(u*d)-(2*k+1)) with hpos | hneg
  · rw [abs_of_nonneg hpos]; omega
  · rw [abs_of_nonpos hneg]; omega

/-- The rational separation and local approximation bounds control the
next unseen prime or prime power. -/
theorem next_height (K M R G E err D H N : ℝ)
    (hD : 0 < D) (hH : 0 < H) (hHN : H ≤ N) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (gap : 1/D ≤ |K-M*G|) (defect : |K-M*R| ≤ E/N)
    (approximation : |R-G| ≤ err/H) : H ≤ (E+M*err)*D := by
  have hN : 0 < N := lt_of_lt_of_le hH hHN
  have bound : E/N ≤ E/H := (div_le_div_iff₀ hN hH).2 (mul_le_mul_of_nonneg_left hHN hE)
  have htri := abs_add_le (K-M*R) (M*(R-G))
  have eq : K-M*R + M*(R-G) = K-M*G := by ring
  rw [eq, abs_mul, abs_of_nonneg hM] at htri
  have hrat : 1/D ≤ (E+M*err)/H := calc
    1/D ≤ |K-M*G| := gap
    _ ≤ |K-M*R| + M*|R-G| := htri
    _ ≤ E/H + M*(err/H) := add_le_add (defect.trans bound)
      (mul_le_mul_of_nonneg_left approximation hM)
    _ = (E+M*err)/H := by ring
  simpa using (div_le_div_iff₀ hD hH).1 hrat

/-- The product of successive heights is bounded after each event. -/
theorem event_bound (C : ℕ) (D : ℕ → ℕ) (h₀ : D 0 = 1)
    (h : ∀ j, D (j+1) ≤ C * D j ^ 2) (k : ℕ) :
    D k ≤ C ^ (2^k-1) := by
  induction k with
  | zero => simp [h₀]
  | succ k ih =>
    have hpow : 0 < 2^k := by positivity
    have he : 2^(k+1)-1 = (2^k-1)*2+1 := by rw [pow_succ]; omega
    calc
      D (k+1) ≤ C * (C^(2^k-1))^2 :=
        (h k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih _))
      _ = C^(2^(k+1)-1) := by rw [he, pow_succ C ((2^k-1)*2), pow_mul]; ac_rfl

#print axioms integer_gap
#print axioms next_height
#print axioms event_bound
end PredecessorHeight

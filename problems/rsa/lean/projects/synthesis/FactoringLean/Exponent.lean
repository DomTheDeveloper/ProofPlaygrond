import FactoringLean.Rates

namespace FactoringLean

/-- The exponent of a base-two running time must grow at most logarithmically in input length. -/
theorem exponential_polynomial_iff (e : ℕ → ℕ) :
    PolyBound (fun n => 2^(e n)) ↔
      ∃ B d : ℕ, ∀ n, e n ≤ B + d*Nat.log 2 (n+1) := by
  constructor
  · rintro ⟨A,d,h⟩
    refine ⟨A+d,d,fun n => ?_⟩
    have hn := (Nat.lt_pow_succ_log_self (by decide : 1<2) (n+1)).le
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    calc 2^(e n) ≤ A*(n+1)^d := h n
         _ ≤ 2^A*(2^(Nat.log 2 (n+1)+1))^d :=
           Nat.mul_le_mul A.lt_two_pow_self.le (Nat.pow_le_pow_left hn _)
         _ = _ := by rw [←pow_mul,←pow_add]; congr 1; ring
  · rintro ⟨B,d,h⟩
    refine ⟨2^B,d,fun n => ?_⟩
    have hn := Nat.pow_log_le_self 2 (show n+1≠0 by omega)
    calc 2^(e n) ≤ 2^(B+d*Nat.log 2 (n+1)) :=
          Nat.pow_le_pow_right (by decide) (h n)
         _ = 2^B*(2^(Nat.log 2 (n+1)))^d := by rw [pow_add,←pow_mul,Nat.mul_comm d]
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn d)

end FactoringLean

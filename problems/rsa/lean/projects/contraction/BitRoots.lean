module

public import Init

public section

namespace Factoring.Three.Roots

private theorem exp_ge_succ (q : Nat) : q+1 ≤ 2^q := by
  induction q with
  | zero => decide
  | succ q ih => rw [Nat.pow_succ]; omega

/-- Uniformly in the root denominator, a polynomial in bit length has
a polynomial prefactor. The dyadic exponent is rounded down. -/
theorem powerBound (b k d : Nat) (hk : 0 < k) (hd : 0 < d) :
    b^d ≤ (k*d)^d * 2^(b/k) := by
  let m := b/k
  let q := m/d
  have hm : m+1 ≤ d*(q+1) := Nat.lt_mul_div_succ m hd
  have hb : b ≤ (k*d)*2^q := by
    calc b ≤ k*(m+1) := Nat.le_of_lt (Nat.lt_mul_div_succ b hk)
      _ ≤ k*(d*(q+1)) := Nat.mul_le_mul_left _ hm
      _ ≤ k*(d*2^q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (exp_ge_succ q))
      _ = _ := (Nat.mul_assoc ..).symm
  calc b^d ≤ ((k*d)*2^q)^d := Nat.pow_le_pow_left hb d
    _ = (k*d)^d * 2^(q*d) := by rw [Nat.mul_pow,Nat.pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self m d))

/-- A single runtime has polynomial bit complexity iff the constants in all
its reciprocal-exponent bounds can grow polynomially in the root denominator. -/
theorem polynomial_iff_root_prefactor (T : Nat → Nat) (d : Nat) (hd : 0 < d) :
    (∃ A : Nat, ∀ b, 0 < b → T b ≤ A*b^d) ↔
      (∃ B : Nat, ∀ b k, 0 < b → 0 < k → T b ≤ B*k^d*2^(b/k)) := by
  constructor
  · rintro ⟨A,hA⟩
    refine ⟨A*d^d, ?_⟩
    intro b k hb hk
    calc T b ≤ A*b^d := hA b hb
      _ ≤ A*((k*d)^d*2^(b/k)) := Nat.mul_le_mul_left _ (powerBound b k d hk hd)
      _ = _ := by simp [Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm]
  · rintro ⟨B,hB⟩
    refine ⟨2*B, ?_⟩
    intro b hb
    have hh := hB b b hb hb
    rw [Nat.div_self hb] at hh
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh

#print axioms powerBound
#print axioms polynomial_iff_root_prefactor

end Factoring.Three.Roots

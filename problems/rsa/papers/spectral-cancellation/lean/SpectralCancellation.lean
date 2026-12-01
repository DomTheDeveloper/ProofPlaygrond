import Mathlib

namespace SpectralCancellation

def quadProductEquiv (R : Type*) [CommRing R] (c h : R) (hc : (2 : R) * c = 1) :
    {z : R × R // z.1 ^ 2 - z.2 ^ 2 = h} ≃
      {z : R × R // z.1 * z.2 = h} where
  toFun z := ⟨(z.1.1 - z.1.2, z.1.1 + z.1.2), by
    change (z.1.1 - z.1.2) * (z.1.1 + z.1.2) = h
    calc
      _ = z.1.1 ^ 2 - z.1.2 ^ 2 := by ring
      _ = h := z.property⟩
  invFun z := ⟨(c * (z.1.2 + z.1.1), c * (z.1.2 - z.1.1)), by
    change (c * (z.1.2 + z.1.1)) ^ 2 - (c * (z.1.2 - z.1.1)) ^ 2 = h
    calc
      _ = ((2 : R) * c) ^ 2 * (z.1.1 * z.1.2) := by ring
      _ = h := by rw [hc, z.property]; simp⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change c * ((z.1.1 + z.1.2) + (z.1.1 - z.1.2)) = z.1.1
      calc
        _ = ((2 : R) * c) * z.1.1 := by ring
        _ = _ := by rw [hc, one_mul]
    · change c * ((z.1.1 + z.1.2) - (z.1.1 - z.1.2)) = z.1.2
      calc
        _ = ((2 : R) * c) * z.1.2 := by ring
        _ = _ := by rw [hc, one_mul]
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change c * (z.1.2 + z.1.1) - c * (z.1.2 - z.1.1) = z.1.1
      calc
        _ = ((2 : R) * c) * z.1.1 := by ring
        _ = _ := by rw [hc, one_mul]
    · change c * (z.1.2 + z.1.1) + c * (z.1.2 - z.1.1) = z.1.2
      calc
        _ = ((2 : R) * c) * z.1.2 := by ring
        _ = _ := by rw [hc, one_mul]

def productOneEquiv (R : Type*) [CommRing R] :
    {z : R × R // z.1 * z.2 = 1} ≃ Rˣ where
  toFun z := ⟨z.1.1, z.1.2, z.property, by rw [mul_comm]; exact z.property⟩
  invFun u := ⟨((u : R), ((u⁻¹ : Rˣ) : R)), u.val_inv⟩
  left_inv z := by cases z; rfl
  right_inv u := by cases u; rfl

theorem shifted_count (n : ℕ) [NeZero n] (h : Nat.Coprime 2 n) :
    Fintype.card {z : ZMod n × ZMod n // z.1 ^ 2 - z.2 ^ 2 = 1} =
      n.totient := by
  let c : ZMod n := (2 : ZMod n)⁻¹
  have hc : (2 : ZMod n) * c = 1 := ZMod.coe_mul_inv_eq_one 2 h
  calc
    _ = Fintype.card ((ZMod n)ˣ) :=
      Fintype.card_congr ((quadProductEquiv (ZMod n) c 1 hc).trans (productOneEquiv (ZMod n)))
    _ = _ := ZMod.card_units_eq_totient n

theorem semiprime_decoder (p q : ℕ) [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (hc : p.Coprime q) (h2 : Nat.Coprime 2 (p*q)) :
    (Fintype.card {z : ZMod (p*q) × ZMod (p*q) // z.1 ^ 2 - z.2 ^ 2 = 1} : ℤ)
      + (p : ℤ) + (q : ℤ) = (p : ℤ) * (q : ℤ) + 1 := by
  rw [shifted_count (p*q) h2, Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_prime hq]
  rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_sub hq.one_lt.le]
  push_cast
  ring

theorem mixed_conic_decoder (p q ep eq : ℤ)
    (h : (ep = 1 ∧ eq = -1) ∨ (ep = -1 ∧ eq = 1)) :
    ((p-ep)*(q-eq) - (p*q-1))^2 + 4*(p*q) = (p+q)^2 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring

theorem collision_decoder (p q : ℤ) :
    (2*p-1)*(2*q-1) + 2*(p+q) = 4*(p*q)+1 := by ring

theorem dedekind_decoder (p q D : ℚ)
    (h : 12*(p*q)*D = p^2+q^2+1-3*(p*q)) :
    12*(p*q)*D+5*(p*q)-1 = (p+q)^2 := by rw [h]; ring

theorem norm_mul (a x y u v : ℤ) :
    (x*u+a*y*v)^2-a*(x*v+y*u)^2 =
      (x^2-a*y^2)*(u^2-a*v^2) := by ring

theorem carry_remainder (D r E : ℤ) (hD : 0 < D)
    (hr : 0 ≤ r ∧ r < D) (he : 0 ≤ E ∧ E < D) :
    (r+E)/D = if D ≤ r+E then 1 else 0 := by
  by_cases h : D ≤ r+E
  · rw [if_pos h]
    have lo : 1 ≤ (r+E)/D :=
      (Int.le_ediv_iff_mul_le hD).2 (by simpa using h)
    have hi : (r+E)/D < 2 :=
      (Int.ediv_lt_iff_lt_mul hD).2 (by omega)
    omega
  · rw [if_neg h]
    have lo : 0 ≤ (r+E)/D :=
      (Int.le_ediv_iff_mul_le hD).2 (by omega)
    have hi : (r+E)/D < 1 :=
      (Int.ediv_lt_iff_lt_mul hD).2 (by omega)
    omega

theorem discriminant_reflection (A B E j D k : ℤ)
    (h : 2*B - A*(E+1) = D*k) :
    (B-A*(E+1-j))+(B-A*j)=D*k := by linear_combination h

#print axioms shifted_count
#print axioms semiprime_decoder
#print axioms mixed_conic_decoder
#print axioms collision_decoder
#print axioms dedekind_decoder
#print axioms norm_mul
#print axioms carry_remainder
#print axioms discriminant_reflection

end SpectralCancellation

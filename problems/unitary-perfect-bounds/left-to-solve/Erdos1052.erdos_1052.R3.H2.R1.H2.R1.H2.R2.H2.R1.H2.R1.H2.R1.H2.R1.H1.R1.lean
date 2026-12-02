import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Credit: @DomTheDeveloper (Dom the Developer).
For twelve prime factors, split the exponent question from uniqueness with
the four primes supplied by Wall's even component. The period calculation
below proves that a single prime, 37, forces all four simultaneously.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = 12 →
    37 ∣ 2 ^ (n.factorization 2) + 1

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = 12 →
    5 * 13 * 37 * 109 ∣ 2 ^ (n.factorization 2) + 1 →
    n = 146361946186458562560000

private theorem periodMod (m e : ℕ) (h : 2 ^ 36 ≡ 1 [MOD m]) :
    2 ^ e ≡ 2 ^ (e % 36) [MOD m] := by
  conv_lhs => rw [← Nat.div_add_mod e 36]
  rw [pow_add, pow_mul]
  have h' := h.pow (e / 36)
  simpa using h'.mul_right (2 ^ (e % 36))

theorem residue_of_seed {e : ℕ} (h : 37 ∣ 2 ^ e + 1) : e % 36 = 18 := by
  have h' := (periodMod 37 e (by decide)).add_right 1
  change (2^e+1)%37 = (2^(e%36)+1)%37 at h'
  have hd : 37 ∣ 2 ^ (e % 36) + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h ⊢
    exact h'.symm.trans h
  have table : ∀ j : Fin 36, 37 ∣ 2 ^ (j : ℕ) + 1 → (j : ℕ) = 18 := by decide +kernel
  exact table ⟨e % 36, Nat.mod_lt _ (by decide)⟩ hd

theorem full_seed_of_residue {e : ℕ} (he : e % 36 = 18) :
    5 * 13 * 37 * 109 ∣ 2 ^ e + 1 := by
  have h := (periodMod (5*13*37*109) e (by decide)).add_right 1
  rw [he] at h
  rw [Nat.dvd_iff_mod_eq_zero]
  change (2^e+1)%(5*13*37*109) = (2^18+1)%(5*13*37*109) at h
  exact Eq.trans h (by decide)

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro force classify n hn hc
  exact classify n hn hc (full_seed_of_residue (residue_of_seed (force n hn hc)))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

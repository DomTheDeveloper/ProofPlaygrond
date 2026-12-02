import Budget.Fixed
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic

open Finset
namespace Budget

private theorem floor_le_fac {p L : ℕ} (pr : p.Prime) : L/p ≤ L.factorial.factorization p := by
  have le : p*(L/p)≤L := Nat.mul_div_le .. 
  have fd := Nat.factorial_dvd_factorial le
  have vv := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr fd p
  rw [Nat.factorization_factorial_mul pr] at vv
  omega

/-- An all-integer multiplicative budget. Taking the (L*T)-th root gives the
    effective-modulus bound L^8 for positive L,T. Each prime occurs once. -/
theorem product_budget (S : Finset ℕ) (L T : ℕ) (d h : ℕ → ℕ)
    (pr : ∀ p∈S,p.Prime) (upto : ∀ p∈S,p≤L) (common : ∀ p∈S,d p∣T)
    (rate : ∀ p∈S,p*h p≤4*d p) :
    (∏ p∈S, p^(h p*(T/d p)))^L ≤ (L^(8*T))^L := by
  have exponent (p : ℕ) (hp : p∈S) :
      h p*(T/d p)*L ≤ (L.factorial.factorization p)*(8*T) := by
    have pp := pr p hp
    have pe := upto p hp
    have pos : 0<p := pp.pos
    have qpos : 1≤L/p := (Nat.le_div_iff_mul_le pos).mpr (by simpa using pe)
    have remainder := Nat.mod_lt L pos
    have decomposition := Nat.div_add_mod L p
    have mult : p≤p*(L/p) := by simpa using Nat.mul_le_mul_left p qpos
    have half : L≤2*(L/p)*p := by nlinarith
    have step : p*(h p*(T/d p))≤4*T := by
      calc _ = (p*h p)*(T/d p) := by ring
           _ ≤ (4*d p)*(T/d p) := Nat.mul_le_mul_right _ (rate p hp)
           _ = 4*T := by rw [Nat.mul_assoc,Nat.mul_div_cancel' (common p hp)]
    calc _ ≤ (h p*(T/d p))*(2*(L/p)*p) := Nat.mul_le_mul_left _ half
         _ = (p*(h p*(T/d p)))*(2*(L/p)) := by ring
         _ ≤ (4*T)*(2*(L.factorial.factorization p)) :=
           Nat.mul_le_mul step (Nat.mul_le_mul_left _ (floor_le_fac pp))
         _ = _ := by ring
  have subs : S ⊆ L.factorial.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨pr p hp,Nat.dvd_factorial (pr p hp).pos (upto p hp),L.factorial_ne_zero⟩
  have prodle : (∏ p∈S,p^(L.factorial.factorization p))≤L.factorial := by
    calc _ ≤ ∏ p∈L.factorial.primeFactors,p^(L.factorial.factorization p) := by
           apply Finset.prod_le_prod_of_subset_of_one_le subs
           intro p hp _
           exact Nat.one_le_pow _ _ (Nat.mem_primeFactors.mp hp).1.pos
         _ = L.factorial := (Nat.prod_primeFactors_pow_factorization L.factorial_ne_zero).symm
  calc (∏ p∈S,p^(h p*(T/d p)))^L = ∏ p∈S,(p^(h p*(T/d p)))^L := by rw [Finset.prod_pow]
       _ ≤ ∏ p∈S,(p^(L.factorial.factorization p))^(8*T) := by
         apply Finset.prod_le_prod'
         intro p hp
         rw [← pow_mul,← pow_mul]
         exact Nat.pow_le_pow_right (pr p hp).pos (exponent p hp)
       _ = (∏ p∈S,p^(L.factorial.factorization p))^(8*T) := Finset.prod_pow ..
       _ ≤ L.factorial^(8*T) := Nat.pow_le_pow_left prodle _
       _ ≤ (L^L)^(8*T) := Nat.pow_le_pow_left (Nat.factorial_le_pow L) _
       _ = (L^(8*T))^L := by rw [← pow_mul,← pow_mul,Nat.mul_comm L]

end Budget

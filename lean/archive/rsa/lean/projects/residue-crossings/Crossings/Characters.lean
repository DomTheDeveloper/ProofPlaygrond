module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.NormNum

/-!
# Multiplicative characters and the information in their signs

These are specializations of classical Jacobi-symbol theorems in mathlib.
They assert identities, not a lower bound or factoring equivalence.
For an odd positive denominator, `jacobiSym` is the ordinary Jacobi symbol.
-/

@[expose] public section

namespace Crossings

/-- The residue crossing holds for every natural modulus, not only primes.
Lean's convention also makes the equality true at modulus zero. -/
theorem residue_crossing (p q m : ℕ) :
    (p * q) % m = ((p % m) * (q % m)) % m :=
  Nat.mul_mod p q m

/-- Denominator multiplicativity needs no primality hypothesis. -/
theorem jacobi_crossing (a : ℤ) {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) :
    jacobiSym a (p * q) = jacobiSym a p * jacobiSym a q :=
  jacobiSym.mul_right' a hp hq

/-- The supplementary law for minus one, in an explicitly residue-only form. -/
theorem jacobi_neg_one_mod_four {N : ℕ} (hN : Odd N) :
    jacobiSym (-1) N = if N % 4 = 1 then 1 else -1 := by
  rw [jacobiSym.at_neg_one hN, ZMod.χ₄_nat_eq_if_mod_four]
  simp only [Nat.odd_iff.mp hN, Nat.one_ne_zero, ite_false]

/-- The usual exponent version of the minus-one supplementary law. -/
theorem jacobi_neg_one_power {N : ℕ} (hN : Odd N) :
    jacobiSym (-1) N = (-1 : ℤ) ^ ((N - 1) / 2) := by
  rw [jacobiSym.at_neg_one hN, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hN)]
  congr 1
  have hodd := Nat.odd_iff.mp hN
  omega

/-- The supplementary law for two reads only the residue modulo eight. -/
theorem jacobi_two_mod_eight {N : ℕ} (hN : Odd N) :
    jacobiSym 2 N = if N % 8 = 1 ∨ N % 8 = 7 then 1 else -1 := by
  rw [jacobiSym.at_two hN, ZMod.χ₈_nat_eq_if_mod_eight]
  simp only [Nat.odd_iff.mp hN, Nat.one_ne_zero, ite_false]

/-- The familiar exponent version of the supplementary law for two. -/
theorem jacobi_two_power {N : ℕ} (hN : Odd N) :
    jacobiSym 2 N = (-1 : ℤ) ^ ((N ^ 2 - 1) / 8) := by
  rw [jacobi_two_mod_eight hN, neg_one_pow_eq_pow_mod_two]
  have ho := Nat.odd_iff.mp hN
  have hcases : N % 8 = 1 ∨ N % 8 = 3 ∨ N % 8 = 5 ∨ N % 8 = 7 := by omega
  rcases hcases with h | h | h | h
  · have h16 : N % 16 = 1 ∨ N % 16 = 9 := by omega
    have hs : N ^ 2 % 16 = 1 := by
      rcases h16 with h16 | h16 <;> rw [Nat.pow_mod, h16]
    have he : ((N ^ 2 - 1) / 8) % 2 = 0 := by omega
    simp [h, he]
  · have h16 : N % 16 = 3 ∨ N % 16 = 11 := by omega
    have hs : N ^ 2 % 16 = 9 := by
      rcases h16 with h16 | h16 <;> rw [Nat.pow_mod, h16]
    have he : ((N ^ 2 - 1) / 8) % 2 = 1 := by omega
    simp [h, he]
  · have h16 : N % 16 = 5 ∨ N % 16 = 13 := by omega
    have hs : N ^ 2 % 16 = 9 := by
      rcases h16 with h16 | h16 <;> rw [Nat.pow_mod, h16]
    have he : ((N ^ 2 - 1) / 8) % 2 = 1 := by omega
    simp [h, he]
  · have h16 : N % 16 = 7 ∨ N % 16 = 15 := by omega
    have hs : N ^ 2 % 16 = 1 := by
      rcases h16 with h16 | h16 <;> rw [Nat.pow_mod, h16]
    have he : ((N ^ 2 - 1) / 8) % 2 = 0 := by omega
    simp [h, he]

/-- A product sign of minus one reveals that the individual signs differ. -/
theorem sign_product_neg_one_iff {u v : ℤ}
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    u * v = -1 ↔ (u = 1 ∧ v = -1) ∨ (u = -1 ∧ v = 1) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num

/-- Thus a cheap Jacobi observation already supplies an unordered statement
about the individual factor signs. It need not identify which factor has which sign. -/
theorem jacobi_negative_separates_signs (a : ℤ) {p q : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hap : a.gcd p = 1) (haq : a.gcd q = 1) :
    jacobiSym a (p * q) = -1 ↔
      (jacobiSym a p = 1 ∧ jacobiSym a q = -1) ∨
      (jacobiSym a p = -1 ∧ jacobiSym a q = 1) := by
  rw [jacobi_crossing a hp hq]
  exact sign_product_neg_one_iff
    (jacobiSym.eq_one_or_neg_one hap) (jacobiSym.eq_one_or_neg_one haq)

/-- A product sign of plus one cannot separate the two equal-sign cases. -/
theorem sign_product_one_iff {u v : ℤ}
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    u * v = 1 ↔ (u = 1 ∧ v = 1) ∨ (u = -1 ∧ v = -1) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num

end Crossings

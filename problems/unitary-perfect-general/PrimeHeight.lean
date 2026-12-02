import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! The completely additive height of White and Defant.
Dom the Developer. -/

namespace UnitaryPrimeHeight

/-- One factor of 2 is removed from the successor before recursing on prime factors. -/
def atom (p : ℕ) : ℕ :=
  if h : p ≤ 2 then 1 else
    1 + ((((p + 1) / 2).primeFactorsList.attach).map fun q => atom q.1).sum
termination_by p
decreasing_by
  have hl := Nat.le_of_mem_primeFactorsList q.2
  omega

/-- Complete additive extension of the prime heights. -/
def weight (n : ℕ) : ℕ := (n.primeFactorsList.map atom).sum

theorem weight_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    weight (m*n) = weight m + weight n := by
  simpa [weight] using ((Nat.perm_primeFactorsList_mul hm.ne' hn.ne').map atom).sum_eq

theorem weight_prime {p : ℕ} (hp : p.Prime) : weight p = atom p := by
  simp [weight, Nat.primeFactorsList_prime hp]

theorem weight_two : weight 2 = 1 := by
  rw [weight_prime Nat.prime_two, atom]
  simp

private theorem atom_rec {p : ℕ} (hp : 2 < p) :
    atom p = 1 + weight ((p+1)/2) := by
  rw [atom, dite_eq_right (by omega : ¬ p ≤ 2)]
  simp [weight]

theorem weight_prime_succ {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    weight p = weight (p+1) := by
  have h₂ := hp.two_le
  have ho := hp.odd_of_ne_two hodd
  have hd : 2 * ((p+1)/2) = p+1 := by rcases ho with ⟨k, hk⟩; omega
  calc
    weight p = 1 + weight ((p+1)/2) := (weight_prime hp).trans (atom_rec (by omega))
    _ = weight (2*((p+1)/2)) := by rw [weight_mul (by decide) (by omega), weight_two]
    _ = weight (p+1) := congrArg weight hd

private theorem list_bound (xs : List ℕ) (H : ∀ p ∈ xs, p ≤ 2^(atom p)) :
    xs.prod ≤ 2^(xs.map atom).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (H _ (by simp)) (ih (fun q h => H _ (by simp [h])))

theorem le_two_pow_weight (n : ℕ) : n ≤ 2 ^ weight n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · exact Nat.zero_le _
    by_cases hp : n.Prime
    · by_cases h₂ : n=2
      · subst n; rw [weight_two]; decide
      have hbig := hp.two_le
      have ho := hp.odd_of_ne_two h₂
      have hd : 2*((n+1)/2) = n+1 := by rcases ho with ⟨k,hk⟩; omega
      have hhalf := ih ((n+1)/2) (by omega)
      rw [weight_prime hp, atom_rec (by omega), pow_add, pow_one]
      omega
    · have hb := list_bound n.primeFactorsList (by
        intro p h
        have hprime := Nat.prime_of_mem_primeFactorsList h
        have hle := Nat.le_of_mem_primeFactorsList h
        have hne : p ≠ n := fun he => hp (he ▸ hprime)
        rw [← weight_prime hprime]
        exact ih p (by omega))
      simpa [Nat.prod_primeFactorsList hn.ne', weight] using hb

end UnitaryPrimeHeight

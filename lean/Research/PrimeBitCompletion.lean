import Mathlib.Data.Nat.Prime.Basic

/-!
# Unique completion with one missing bit in each factor and product

By Dom the Developer.

Changing a single binary digit changes a natural number by a power of two.
The positions of the missing digits in the two factors and the product may
be chosen independently. The results below allow *every* power-of-two difference,
including ones caused by more than one changed digit.
-/

namespace Research.PrimeBitCompletion

/-- The larger number exceeds the smaller by exactly `2 ^ k`. -/
def PowerGap (k a b : Nat) : Prop := a = b + 2 ^ k ∨ b = a + 2 ^ k

theorem prime_cannot_divide_pow_two {p : Nat} (hp : p.Prime) (h : 2 < p) (k : Nat) :
    ¬ p ∣ 2 ^ k := by
  intro hd
  have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hd)
  omega

theorem common_prime_excludes_gap {p a b : Nat} (hp : p.Prime) (h : 2 < p)
    (ha : p ∣ a) (hb : p ∣ b) (j : Nat) : ¬ PowerGap j a b := by
  intro hg
  apply prime_cannot_divide_pow_two hp h j
  rcases hg with hg | hg
  · exact (Nat.dvd_add_iff_right hb).mpr (hg ▸ ha)
  · exact (Nat.dvd_add_iff_right ha).mpr (hg ▸ hb)

theorem power_gap_changes_mod_three {a b k : Nat} (h : PowerGap k a b) :
    a % 3 ≠ b % 3 := by
  have hpow : 2 ^ k % 3 ≠ 0 := fun hzero =>
    prime_cannot_divide_pow_two Nat.prime_three (by decide) k (Nat.dvd_of_mod_eq_zero hzero)
  rcases h with h | h <;> omega

theorem prime_mod_three_nonzero {p : Nat} (hp : p.Prime) (h : 3 < p) : p % 3 ≠ 0 := by
  intro hz
  have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz)
  omega

/-- As two primes above three change by a power of two, their residues exchange 1 and 2. -/
theorem prime_gap_residues {p r k : Nat} (hp : p.Prime) (hr : r.Prime)
    (hp3 : 3 < p) (hr3 : 3 < r) (hgap : PowerGap k p r) :
    (p % 3 = 1 ∧ r % 3 = 2) ∨ (p % 3 = 2 ∧ r % 3 = 1) := by
  have := prime_mod_three_nonzero hp hp3
  have := prime_mod_three_nonzero hr hr3
  have := power_gap_changes_mod_three hgap
  omega

theorem two_prime_gaps_preserve_product_mod_three {p q r s k l : Nat}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 < p) (hq3 : 3 < q) (hr3 : 3 < r) (hs3 : 3 < s)
    (hpr : PowerGap k p r) (hqs : PowerGap l q s) :
    (p * q) % 3 = (r * s) % 3 := by
  rw [Nat.mul_mod p q, Nat.mul_mod r s]
  rcases prime_gap_residues hp hr hp3 hr3 hpr with ⟨a,b⟩ | ⟨a,b⟩ <;>
    rcases prime_gap_residues hq hs hq3 hs3 hqs with ⟨c,d⟩ | ⟨c,d⟩ <;>
    rw [a, b, c, d]

/-- Changing at most one digit in each prime cannot change their product by a power of two. -/
theorem factor_completions_exclude_product_gap {p q r s k l j : Nat}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 < p) (hq3 : 3 < q) (hr3 : 3 < r) (hs3 : 3 < s)
    (hpr : p = r ∨ PowerGap k p r) (hqs : q = s ∨ PowerGap l q s) :
    ¬ PowerGap j (p * q) (r * s) := by
  rcases hpr with rfl | hpr
  · exact common_prime_excludes_gap hp (by omega) (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..) j
  rcases hqs with rfl | hqs
  · exact common_prime_excludes_gap hq (by omega) (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..) j
  intro hg
  exact power_gap_changes_mod_three hg
    (two_prime_gaps_preserve_product_mod_three hp hq hr hs hp3 hq3 hr3 hs3 hpr hqs)

/-- Two admissible completions with equal visible digits have the same ordered prime factors. -/
theorem unique_completion {p q r s k l j : Nat}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hq3 : 3 < q) (hs3 : 3 < s) (hqp : q < p) (hsr : s < r)
    (hpr : p = r ∨ PowerGap k p r) (hqs : q = s ∨ PowerGap l q s)
    (hN : p * q = r * s ∨ PowerGap j (p * q) (r * s)) :
    p = r ∧ q = s := by
  have heq := hN.resolve_right
    (factor_completions_exclude_product_gap hp hq hr hs (by omega) hq3 (by omega) hs3 hpr hqs)
  have hd : p ∣ r * s := heq ▸ Nat.dvd_mul_right p q
  rcases hp.dvd_mul.mp hd with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
    exact ⟨rfl, Nat.mul_left_cancel (by omega) heq⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hs).mp h
    rw [Nat.mul_comm r p] at heq
    have := Nat.mul_left_cancel (by omega : 0 < p) heq
    omega

/-- The pair of binary blocks on either side of position `k`. -/
def visible (k n : Nat) : Nat × Nat := (n % 2 ^ k, (n / 2 ^ k) / 2)

/-- Equal visible digits imply equality or a separation of exactly one place value. -/
theorem visible_eq_cases {a b k : Nat} (h : visible k a = visible k b) :
    a = b ∨ PowerGap k a b := by
  have hlo : a % 2 ^ k = b % 2 ^ k := congrArg Prod.fst h
  have hhi : (a / 2 ^ k) / 2 = (b / 2 ^ k) / 2 := congrArg Prod.snd h
  have ha := Nat.mod_add_div a (2 ^ k)
  have hb := Nat.mod_add_div b (2 ^ k)
  have hcases : a / 2 ^ k = b / 2 ^ k ∨
      a / 2 ^ k = b / 2 ^ k + 1 ∨ b / 2 ^ k = a / 2 ^ k + 1 := by omega
  rcases hcases with he | he | he
  · rw [he, hlo] at ha
    exact Or.inl (ha.symm.trans hb)
  · rw [he, Nat.mul_succ, hlo] at ha
    exact Or.inr (Or.inl (by omega))
  · rw [he, Nat.mul_succ, ← hlo] at hb
    exact Or.inr (Or.inr (by omega))

/-- Bit-level form. The missing positions in the factors and product may all differ. -/
theorem unique_from_visible_digits {p q r s k l j : Nat}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hq3 : 3 < q) (hs3 : 3 < s) (hqp : q < p) (hsr : s < r)
    (hpr : visible k p = visible k r) (hqs : visible l q = visible l s)
    (hN : visible j (p * q) = visible j (r * s)) :
    p = r ∧ q = s :=
  unique_completion hp hq hr hs hq3 hs3 hqp hsr
    (visible_eq_cases hpr) (visible_eq_cases hqs) (visible_eq_cases hN)

#print axioms visible_eq_cases
#print axioms unique_from_visible_digits
#print axioms prime_cannot_divide_pow_two
#print axioms common_prime_excludes_gap
#print axioms power_gap_changes_mod_three
#print axioms prime_mod_three_nonzero
#print axioms prime_gap_residues
#print axioms two_prime_gaps_preserve_product_mod_three
#print axioms factor_completions_exclude_product_gap
#print axioms unique_completion

end Research.PrimeBitCompletion

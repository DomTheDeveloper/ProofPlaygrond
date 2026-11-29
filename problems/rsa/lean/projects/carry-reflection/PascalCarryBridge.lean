module

public import Mathlib.Data.Nat.Choose.Factorization

public section

/-!
# Carries, reflected Pascal rows, and binary exponent words

A carry at modulus `m` occurs when one addend has a larger suffix than the sum.
The natural-number results apply to every radix at least two. Kummer's theorem
identifies the same count with a Pascal valuation when the radix is prime.
The word-level symmetry is binary.
-/

namespace PascalCarryBridge

open Finset
open scoped BigOperators

/-- The carry out of the suffix modulo `m` for a sum `t` and one addend `x`. -/
def flag (m t x : ℕ) : ℕ := if t % m < x % m then 1 else 0

/-- The total across the `L` suffixes of positive lengths up to and including `L`. -/
def count (b L t x : ℕ) : ℕ := ∑ j ∈ Ico 1 (L+1), flag (b^j) t x

/-- Positions at which the two reflected comparisons can differ. -/
def active (b L t : ℕ) : ℕ :=
  ∑ j ∈ Ico 1 (L+1), if (t+1) % (b^j) = 0 then 0 else 1

private theorem mirror_mod {m M x : ℕ} (hm : 0 < m) (hd : m ∣ M) (hx : x < M) :
    (M-1-x) % m = m-1-(x % m) := by
  have hxr := Nat.mod_lt x hm
  have he : x + 1 ≡ x % m + 1 [MOD m] :=
    (show x ≡ x % m [MOD m] from (Nat.mod_mod x m).symm).add_right 1
  have h : M-1-x + (x+1) ≡ m-1-x%m + (x%m+1) [MOD m] := by
    rw [show M-1-x + (x+1) = M by omega, show m-1-x%m + (x%m+1) = m by omega]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m)).symm
  have hh := he.add_right_cancel h
  change (M-1-x) % m = (m-1-x%m) % m at hh
  simpa only [Nat.mod_eq_of_lt (show m-1-x%m < m by omega)] using hh

private theorem next_residue {m : ℕ} (hm : 0 < m) (t : ℕ) :
    (t+1) % m = if t % m + 1 = m then 0 else t % m + 1 := by
  have h := Nat.mod_lt t hm
  have he : t+1 ≡ t%m+1 [MOD m] :=
    (show t ≡ t % m [MOD m] from (Nat.mod_mod t m).symm).add_right 1
  change (t+1) % m = (t%m+1) % m at he
  rw [he]
  split_ifs with htop
  · rw [htop, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem reflected_digits {m r s : ℕ} (hr : r < m) (hs : s < m) :
    (if r < s then 1 else 0) +
      (if m-1-(if r+1 = m then 0 else r+1) < m-1-s then 1 else 0) =
        if (if r+1 = m then 0 else r+1) = 0 then 0 else 1 := by
  by_cases h : r+1 = m
  · rw [if_pos h, if_neg (by omega : ¬ r < s),
      if_neg (by omega : ¬ m-1-0 < m-1-s)]
    decide
  · rw [if_neg h, if_neg (by omega : ¬ r+1 = 0)]
    by_cases hlt : r < s
    · rw [if_pos hlt, if_neg (by omega : ¬ m-1-(r+1) < m-1-s)]
    · rw [if_neg hlt, if_pos (by omega : m-1-(r+1) < m-1-s)]

/-- Pointwise reflection at any divisor of the word modulus.
At a trailing maximal digit both flags vanish. Otherwise exactly one is set. -/
theorem flag_reflection {m M t x : ℕ} (hm : 0 < m) (hd : m ∣ M)
    (ht : t+1 < M) (hx : x < M) :
    flag m t x + flag m (M-2-t) (M-1-x) = if (t+1) % m = 0 then 0 else 1 := by
  have hrow : (M-2-t) % m = m-1-((t+1)%m) := by
    rw [show M-2-t = M-1-(t+1) by omega]
    exact mirror_mod hm hd ht
  unfold flag
  rw [hrow, mirror_mod hm hd hx, next_residue hm t]
  exact reflected_digits (Nat.mod_lt t hm) (Nat.mod_lt x hm)

/-- Reflection pairs all L carry flags, including the carry out of the full word. -/
theorem count_reflection {b L t x : ℕ} (hb : 0 < b) (ht : t+1 < b^L) (hx : x < b^L) :
    count b L t x + count b L (b^L-2-t) (b^L-1-x) = active b L t := by
  unfold count active
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  exact flag_reflection (pow_pos hb j) (pow_dvd_pow b (by have := mem_Ico.mp hj; omega)) ht hx

/-- The residue comparison equals the carry predicate used by mathlib's Kummer theorem. -/
theorem threshold_iff {m k n : ℕ} (hm : 0 < m) (hk : k ≤ n) :
    (m ≤ k % m + (n-k) % m) ↔ n % m < k % m := by
  have hk' := Nat.mod_lt k hm
  have hl' := Nat.mod_lt (n-k) hm
  have hsum : n % m = (k%m + (n-k)%m) % m := by
    calc n % m = (k+(n-k)) % m := by rw [show k+(n-k) = n by omega]
         _ = _ := Nat.add_mod ..
  by_cases h : m ≤ k%m + (n-k)%m
  · rw [hsum, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show k%m + (n-k)%m - m < m by omega)]
    omega
  · rw [hsum, Nat.mod_eq_of_lt (by omega : k%m + (n-k)%m < m)]
    omega

/-- A row of Pascal's triangle is the no-wrap sector of the experiment. -/
theorem pascal_valuation {p L n k : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (hsize : Nat.log p n < L+1) :
    (n.choose k).factorization p = count p L n k := by
  rw [Nat.factorization_choose hp hk hsize, card_filter]
  unfold count
  apply sum_congr rfl
  intro j _
  simp only [flag, threshold_iff (pow_pos hp.pos j) hk]

/-- Complementary Pascal valuation in the wrap sector, in any prime radix. -/
theorem wrapped_pascal {p L t x : ℕ} (hp : p.Prime) (htx : t < x) (hx : x < p^L) :
    count p L t x + ((p^L-2-t).choose (p^L-1-x)).factorization p = active p L t := by
  have ht : t+1 < p^L := by omega
  have hk : p^L-1-x ≤ p^L-2-t := by omega
  have hlog : Nat.log p (p^L-2-t) < L+1 := by
    have hpow : p^L ≤ p^(L+1) := Nat.pow_le_pow_right hp.pos (by omega)
    by_cases hz : p^L-2-t = 0
    · simp [hz]
    · exact Nat.log_lt_of_lt_pow hz (by omega)
  rw [pascal_valuation hp hk hlog]
  exact count_reflection hp.pos ht hx

/-- The unreflected wrap sector is an ordinary Pascal entry one word modulus higher. -/
theorem wrapped_sum_row {p L t x : ℕ} (hp : p.Prime) (htx : t < x) (hx : x < p^L) :
    ((t+p^L).choose x).factorization p = count p L t x := by
  have hpow : p^L * 2 ≤ p^(L+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ hp.two_le
  have hlog : Nat.log p (t+p^L) < L+1 :=
    Nat.log_lt_of_lt_pow (by omega) (by omega)
  rw [pascal_valuation hp (by omega : x ≤ t+p^L) hlog]
  unfold count
  apply sum_congr rfl
  intro j hj
  have hdiv : p^j ∣ p^L := pow_dvd_pow p (by have := mem_Ico.mp hj; omega)
  simp only [flag, Nat.add_mod t (p^L) (p^j), Nat.mod_eq_zero_of_dvd hdiv,
    Nat.add_zero, Nat.mod_mod]

/-- An observed folded distance determines a cyclic shift up to its sign. -/
theorem folded_distance_iff {M d e : ℕ} (hd : d ≤ M) (he : e ≤ M) :
    min d (M-d) = min e (M-e) ↔ d = e ∨ d + e = M := by
  simp only [min_def]
  split_ifs <;> omega


/-- Inputs whose top-half indicator changes after cyclic translation by `d`. -/
def topCross (H d : ℕ) : Finset ℕ :=
  (range (2*H)).filter fun x =>
    (x < H ∧ H ≤ (x+d) % (2*H)) ∨ (H ≤ x ∧ (x+d) % (2*H) < H)

private theorem wrap_residue {H d x : ℕ} (hx : x < 2*H) (hd : d ≤ 2*H) :
    (x+d) % (2*H) = if x+d < 2*H then x+d else x+d-2*H := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega : 2*H ≤ x+d)]
    exact Nat.mod_eq_of_lt (by omega)

/-- The triangular wave is an exact count around an even cyclic interval. -/
theorem topCross_card {H d : ℕ} (hd : d ≤ 2*H) :
    (topCross H d).card = 2 * min d (2*H-d) := by
  by_cases hs : d ≤ H
  · have he : topCross H d = Ico (H-d) H ∪ Ico (2*H-d) (2*H) := by
      ext x
      simp only [topCross, mem_filter, mem_range, mem_union, mem_Ico]
      by_cases hx : x < 2*H
      · rw [wrap_residue hx hd]
        split_ifs <;> omega
      · omega
    have hdis : Disjoint (Ico (H-d) H) (Ico (2*H-d) (2*H)) := by
      apply disjoint_left.mpr
      intro x h1 h2
      have := mem_Ico.mp h1
      have := mem_Ico.mp h2
      omega
    rw [he, card_union_of_disjoint hdis, Nat.card_Ico, Nat.card_Ico, min_eq_left (by omega)]
    omega
  · have he : topCross H d = Ico 0 (2*H-d) ∪ Ico H (3*H-d) := by
      ext x
      simp only [topCross, mem_filter, mem_range, mem_union, mem_Ico]
      by_cases hx : x < 2*H
      · rw [wrap_residue hx hd]
        split_ifs <;> omega
      · omega
    have hdis : Disjoint (Ico 0 (2*H-d)) (Ico H (3*H-d)) := by
      apply disjoint_left.mpr
      intro x h1 h2
      have := mem_Ico.mp h1
      have := mem_Ico.mp h2
      omega
    rw [he, card_union_of_disjoint hdis, Nat.card_Ico, Nat.card_Ico, min_eq_right (by omega)]
    omega

/-- Equality of the top-bit crossing counts identifies the shift up to reflection. -/
theorem topCross_identifies {H d e : ℕ} (hd : d ≤ 2*H) (he : e ≤ 2*H) :
    (topCross H d).card = (topCross H e).card ↔ d = e ∨ d+e = 2*H := by
  rw [topCross_card hd, topCross_card he, ← folded_distance_iff hd he]
  omega

end PascalCarryBridge

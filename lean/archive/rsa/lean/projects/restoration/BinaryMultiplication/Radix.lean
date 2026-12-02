module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BinaryMultiplication
open Finset

/-- Little-endian evaluation of the first `n` digits. -/
def pack (B n : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ range n, a i * B ^ i

def digit (B v k : ℕ) : ℕ := v / B ^ k % B

theorem pack_cons (B n : ℕ) (a : ℕ → ℕ) :
    pack B (n+1) a = a 0 + B * pack B n (fun i => a (i+1)) := by
  unfold pack
  rw [sum_range_succ', mul_sum, add_comm]
  simp only [pow_zero, mul_one, pow_succ]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem pack_lt {B n : ℕ} (_hB : 0 < B) (a : ℕ → ℕ) (ha : ∀ i < n, a i < B) :
    pack B n a < B ^ n := by
  induction n generalizing a with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_cons, pow_succ']
    have h := ih (fun i => a (i+1)) (fun i hi => ha _ (by omega))
    have h₁ := Nat.mul_le_mul_left B (Nat.succ_le_of_lt h)
    have h₂ := ha 0 (by omega)
    rw [Nat.mul_succ] at h₁
    omega

theorem digit_succ (B v k : ℕ) : digit B v (k+1) = digit B (v/B) k := by
  simp [digit, Nat.div_div_eq_div_mul, pow_succ']

theorem digit_pack {B n : ℕ} (hB : 0 < B) (a : ℕ → ℕ) (ha : ∀ i < n, a i < B)
    {k : ℕ} (hk : k < n) : digit B (pack B n a) k = a k := by
  induction n generalizing a k with
  | zero => omega
  | succ n ih =>
    rw [pack_cons]
    have hzero := ha 0 (by omega)
    cases k with
    | zero => simp [digit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzero]
    | succ k =>
      rw [digit_succ, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hzero, zero_add]
      exact ih (fun i => a (i+1)) (fun i hi => ha _ (by omega)) (by omega)

theorem pack_digits {B n v : ℕ} (_hB : 0 < B) (hv : v < B^n) :
    pack B n (digit B v) = v := by
  induction n generalizing v with
  | zero => simp [pack]; symm; simpa using hv
  | succ n ih =>
    rw [pack_cons]
    simp_rw [digit_succ]
    rw [ih (v := v / B) (Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hv))]
    simpa [digit] using Nat.mod_add_div v B

/-- The coefficient of degree `k` in the ordinary convolution. -/
def column (r s : ℕ) (a b : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range r, ∑ j ∈ range s, if i+j=k then a i * b j else 0

theorem pack_mul (B r s : ℕ) (a b : ℕ → ℕ) :
    pack B r a * pack B s b = pack B (r+s) (column r s a b) := by
  unfold pack column
  simp_rw [sum_mul, mul_sum]
  rw [← sum_comm_cycle]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have hm : i+j ∈ range (r+s) := mem_range.mpr (by
    have := mem_range.mp hi; have := mem_range.mp hj; omega)
  rw [sum_eq_single_of_mem (i+j) hm (by intro k _ h; simp [Ne.symm h])]
  simp [pow_add]
  ring

theorem one_diagonal (s i k : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range s, if i+j=k then f j else 0) =
    if i ≤ k ∧ k-i < s then f (k-i) else 0 := by
  split
  next h =>
    rw [sum_eq_single_of_mem (k-i) (mem_range.mpr h.2) (by
      intro j _ hj
      simp [show i+j ≠ k by omega])]
    simp [show i+(k-i)=k by omega]
  next h =>
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    simp [show i+j ≠ k by omega]

theorem column_le {r s : ℕ} {a b : ℕ → ℕ} (ha : ∀ i < r, a i ≤ 1)
    (hb : ∀ i < s, b i ≤ 1) (k : ℕ) : column r s a b k ≤ r := by
  unfold column
  calc
    _ ≤ ∑ _i ∈ range r, 1 := by
      apply sum_le_sum
      intro i hi
      rw [one_diagonal]
      split
      next h => simpa using Nat.mul_le_mul (ha _ (mem_range.mp hi)) (hb _ h.2)
      next => omega
    _ = r := by simp

theorem product_digit {B r s : ℕ} (hB : r < B) (a b : ℕ → ℕ)
    (ha : ∀ i < r, a i ≤ 1) (hb : ∀ j < s, b j ≤ 1) {k : ℕ} (hk : k < r+s) :
    digit B (pack B r a * pack B s b) k = column r s a b k := by
  rw [pack_mul]
  exact digit_pack (by omega) _ (fun i _ => lt_of_le_of_lt (column_le ha hb i) hB) hk

end BinaryMultiplication

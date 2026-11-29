module

public import DoubleDigits.RadixAddition
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace DoubleDigits.Addition

structure Column (n : ℕ) where
  x : Fin n
  y : Fin n
  z : Fin n

def word {n : ℕ} (get : Column n → Fin n) : List (Column n) → ℤ
  | [] => 0
  | d::ds => ((get d).val : ℤ) + (n : ℤ) * word get ds

def carries {n : ℕ} (c : Bool) : List (Column n) → Prop
  | [] => c=false
  | d::ds => ∃ b : Bool,
    (d.x.val : ℤ) + d.y.val + c.toNat = d.z.val + (n : ℤ) * b.toNat ∧ carries b ds

theorem full_addition {n : ℕ} (hn : 2 ≤ n) (w : List (Column n)) (c : Bool) :
    carries c w ↔ word Column.x w + word Column.y w + c.toNat = word Column.z w := by
  induction w generalizing c with
  | nil => cases c <;> simp [carries,word]
  | cons d ds ih =>
    simp only [carries,word]
    let gap := word Column.z ds - word Column.x ds - word Column.y ds
    have char (b : Bool) : carries b ds ↔ gap = b.toNat := by
      rw [ih]; unfold gap; omega
    constructor
    · rintro ⟨b,hd,hrest⟩
      have h := (char b).mp hrest
      unfold gap at h
      linear_combination hd - (n : ℤ) * h
    · intro h
      have bal : (n : ℤ)*gap = (d.x.val : ℤ)+d.y.val+c.toNat-d.z.val := by
        unfold gap; linear_combination -h
      have xlt : (d.x.val : ℤ) < n := by exact_mod_cast d.x.isLt
      have ylt : (d.y.val : ℤ) < n := by exact_mod_cast d.y.isLt
      have zlt : (d.z.val : ℤ) < n := by exact_mod_cast d.z.isLt
      have cbit : (c.toNat : ℤ) ≤ 1 := by cases c <;> decide
      have pos : (0 : ℤ) ≤ n := by positivity
      have lower : 0 ≤ gap := by
        by_contra! neg
        have bound := mul_le_mul_of_nonneg_left (show gap ≤ -1 by omega) pos
        simp only [mul_neg,mul_one] at bound
        omega
      have upper : gap ≤ 1 := by
        by_contra! large
        have bound := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ gap by omega) pos
        omega
      rcases (show gap=0 ∨ gap=1 by omega) with zero|one
      · refine ⟨false,?_,(char false).mpr zero⟩
        simp [zero] at bal
        simpa using (show (d.x.val : ℤ)+d.y.val+c.toNat = d.z.val by omega)
      · refine ⟨true,?_,(char true).mpr one⟩
        simp [one] at bal
        simpa using (show (d.x.val : ℤ)+d.y.val+c.toNat = d.z.val+n by omega)

end DoubleDigits.Addition

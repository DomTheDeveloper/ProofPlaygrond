import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Exact component identities for chains of odd integers.
Dom the Developer. -/

namespace UnitaryChain

/-- The j-th entry of the chain based at p. -/
def entry (p j : ℕ) : ℕ := 2^j * (p-1) + 1

theorem entry_zero {p : ℕ} (hp : 1 ≤ p) : entry p 0 = p := by
  simp [entry]
  omega

theorem entry_succ (p j : ℕ) : entry p (j+1) + 1 = 2 * entry p j := by
  simp only [entry, pow_succ]
  ring

/-- All intermediate factors cancel without division. -/
theorem telescoping (p m : ℕ) :
    entry p m * (∏ j ∈ Finset.range m, (entry p (j+1)+1)) =
      2^m * entry p 0 * (∏ j ∈ Finset.range m, entry p (j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.prod_range_succ]
    rw [entry_succ p m, pow_succ]
    calc
      entry p (m+1) * ((∏ j ∈ Finset.range m, (entry p (j+1)+1)) * (2*entry p m)) =
          2 * entry p (m+1) * (entry p m * (∏ j ∈ Finset.range m, (entry p (j+1)+1))) := by ring
      _ = _ := by rw [ih]; ring

theorem terminal_square {p b : ℕ} (hp : 1 ≤ p) (h : 2^b = p+1) :
    entry p b = p^2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [entry, h]
  simp only [Nat.add_sub_cancel_left]
  ring

/-- When p+1 is a power of two, the entire chain has the same divisor
ratio as the single original component p. Its final component is p squared. -/
theorem replacement {p b : ℕ} (hp : 1 ≤ p) (h : 2^b = p+1) :
    p * (∏ j ∈ Finset.range b, (entry p (j+1)+1)) =
      (p+1) * (∏ j ∈ Finset.range b, entry p (j+1)) := by
  have ht := telescoping p b
  rw [terminal_square hp h, entry_zero hp, h] at ht
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega)
  calc
    p * (p * (∏ j ∈ Finset.range b, (entry p (j+1)+1))) =
        p^2 * (∏ j ∈ Finset.range b, (entry p (j+1)+1)) := by ring
    _ = _ := by rw [ht]; ring

end UnitaryChain

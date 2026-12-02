module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace SawtoothRegulator

/-- An integer divisible by a positive modulus and smaller in magnitude is zero. -/
theorem zero_of_short_multiple {K z : ℤ} (hK : 0 < K) (h : K ∣ z)
    (lo : -K < z) (hi : z < K) : z = 0 := by
  obtain ⟨k, rfl⟩ := h
  rcases lt_trichotomy k 0 with neg | rfl | pos
  · have hk : k ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left hk hK.le
    linarith
  · simp
  · have hk : 1 ≤ k := by omega
    have := mul_le_mul_of_nonneg_left hk hK.le
    linarith

/-- A number in the balanced factor bracket labels the larger factor's row. -/
def leftHalf (lo hi p : ℕ) : Prop := lo ≤ p ∧ p ≤ (lo + hi) / 2

def properFactor (N p : ℕ) : Prop := 1 < p ∧ p < N ∧ p ∣ N

theorem factor_of_pair {N p q : ℕ} (hp : 1 < p) (hq : 1 < q) (h : N = p*q) :
    properFactor N p := by
  subst N
  exact ⟨hp, by nlinarith, dvd_mul_right p q⟩

end SawtoothRegulator

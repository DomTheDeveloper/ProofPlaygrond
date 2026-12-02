import Mathlib

/-! Residual-ratio bounds for the twelve prime factor case of Erdős 1052.
Dom the Developer. -/

namespace UnitaryComponents

/-- Clearing denominators shows how the inverse gap decreases as x increases. -/
theorem inverseGap_antitone {b k x y : ℕ} (h : x ≤ y)
    (hx : b ≤ k*x) (hy : b ≤ k*y) :
    b*(y+1)*(k*x-b) ≤ b*(x+1)*(k*y-b) := by
  have h₁ := Nat.sub_add_cancel hx
  have h₂ := Nat.sub_add_cancel hy
  simp only [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith [Nat.mul_le_mul_left (k+b) h,
    congrArg (fun z => (y+1)*z) h₁,
    congrArg (fun z => (x+1)*z) h₂]

/-- Rounding an inverse gap before multiplication requires slack of up to h-1. -/
theorem floor_mul_lt {b k t h : ℕ} (hk : 0 < k) (hh : 0 < h)
    (bound : b / k ≤ t) : h*b / k < h*(t+1) := by
  apply (Nat.div_lt_iff_lt_mul hk).mpr
  have h₁ : b < (t+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
  simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left h₁ hh

/-- The denominator in the exact expression after deleting a component is positive. -/
theorem next_gap_positive {b k x : ℕ} (hk : 0 < k) (h : b / k < x) :
    0 < k*x-b := by
  have h' := (Nat.div_lt_iff_lt_mul hk).mp h
  rw [Nat.mul_comm] at h'
  omega

/-- A uniform bound on the inverse gap after an arbitrary next component.
The statement is cross-multiplied, so no division of rationals is needed. -/
theorem propagate_inverse {b k x D t : ℕ} (hk : 0 < k) (hb : b ≤ D)
    (ht : b / k ≤ t) (hx : b / k < x) :
    b*(x+1) ≤ D*(t+2)*(k*x-b) := by
  let z := b / k + 1
  have hz : b / k < z := by simp [z]
  have hzx : z ≤ x := by dsimp [z]; omega
  have hp := next_gap_positive hk hz
  have hq := next_gap_positive hk hx
  have ha := inverseGap_antitone (b := b) (k := k) hzx
    (by omega : b ≤ k*z) (by omega : b ≤ k*x)
  have hsmall : b*(z+1) ≤ D*(t+2) := Nat.mul_le_mul hb (by dsimp [z]; omega)
  calc
    b*(x+1) ≤ b*(x+1)*(k*z-b) := by
      simpa using Nat.mul_le_mul_left (b*(x+1)) (show 1 ≤ k*z-b by omega)
    _ ≤ b*(z+1)*(k*x-b) := ha
    _ ≤ D*(t+2)*(k*x-b) := Nat.mul_le_mul_right _ hsmall

/-- The exhibited components verify the unitary divisor balance exactly. -/
theorem wall_balance :
    let xs : List ℕ := [2^18, 3, 7, 11, 13, 19, 37, 79, 109, 157, 313, 625]
    xs.length = 12 ∧ xs.prod = 146361946186458562560000 ∧
      (xs.map (· + 1)).prod = 2 * xs.prod := by decide +kernel

end UnitaryComponents

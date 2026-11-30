module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LatticeSupport

/-- A rational phase formed by conjugating the denominator is unitary. -/
theorem phase_norm_one {K : Type*} [Field K] [StarRing K] (w : K) (hw : w ≠ 0) :
    (w / star w) * star (w / star w) = 1 := by
  have hs : star w ≠ 0 := by simpa
  rw [star_div₀, star_star]
  field_simp

theorem phase_preserves_normProduct {K : Type*} [Field K] [StarRing K]
    (u z : K) (hu : u * star u = 1) :
    (u*z) * star (u*z) = z * star z := by
  rw [star_mul]
  calc
    _ = (u * star u) * (z * star z) := by ring
    _ = _ := by rw [hu,one_mul]

/-- Multiplication by 1+i doubles squared length at every embedding. -/
theorem quarter_turn_normProduct {K : Type*} [Field K] [StarRing K]
    (i : K) (hc : star i = -i) (hi : i*i = -1) :
    (1+i)*star (1+i) = 2 := by
  rw [star_add,star_one,hc]
  linear_combination -hi

end LatticeSupport

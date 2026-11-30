module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Exact minima of principal Gaussian ideals, in integer coordinates. -/
@[expose] public section

namespace LatticeSupport.Gaussian

def normSq (a b : ℤ) : ℤ := a*a+b*b

theorem norm_mul (a b u v : ℤ) :
    normSq (a*u-b*v) (a*v+b*u) = normSq a b * normSq u v := by
  unfold normSq
  ring

theorem determinant (a b : ℤ) : a*a - (-b)*b = normSq a b := by
  unfold normSq
  ring

/-- The squared length of the generator is attained and bounds all nonzero
multiples in the two-dimensional coefficient lattice. -/
theorem least_squared_length (a b : ℤ) (generator : a ≠ 0 ∨ b ≠ 0) :
    IsLeast {n : ℤ | ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ n = normSq (a*u-b*v) (a*v+b*u)}
      (normSq a b) := by
  have positive (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) : 0 < normSq x y := by
    unfold normSq
    rcases h with hx | hy
    · nlinarith [mul_self_pos.mpr hx, sq_nonneg y]
    · nlinarith [mul_self_pos.mpr hy, sq_nonneg x]
  constructor
  · exact ⟨1,0,Or.inl (by decide),by simp⟩
  · rintro n ⟨u,v,h,rfl⟩
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ normSq u v from positive u v h)
      (positive a b generator).le

end LatticeSupport.Gaussian

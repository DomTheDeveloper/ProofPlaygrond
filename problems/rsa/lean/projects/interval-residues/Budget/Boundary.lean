import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Budget

/-- All interior factors cancel in the projective comparison of two shifted intervals. -/
theorem shifted_boundary (a k h : ℕ) :
    (a+h+1).ascFactorial k * (a+1).ascFactorial h =
    (a+1).ascFactorial k * (a+k+1).ascFactorial h := by
  have eq₁ := Nat.ascFactorial_mul_ascFactorial (a+1) h k
  have eq₂ := Nat.ascFactorial_mul_ascFactorial (a+1) k h
  simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.mul_comm] using
    eq₁.trans ((by rw [Nat.add_comm h k] : (a+1).ascFactorial (h+k)=(a+1).ascFactorial (k+h)).trans eq₂.symm)

/-- A length-h product beginning at x+1. -/
def segment (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | h+1 => segment x h*(x+(h:ℤ)+1)

theorem segment_head (x : ℤ) (h : ℕ) : segment x (h+1) = (x+1)*segment (x+1) h := by
  induction h with
  | zero => simp [segment]
  | succ h ih =>
    change segment x (h+1) * _ = (x+1)*(segment (x+1) h * _)
    rw [ih]
    push_cast
    ring

theorem segment_congr {m a b : ℤ} (he : a≡b [ZMOD m]) (h : ℕ) :
    segment a h≡segment b h [ZMOD m] := by
  induction h with
  | zero => rfl
  | succ h ih => exact ih.mul ((he.add_right (h:ℤ)).add_right 1)

theorem reflection (a : ℤ) (h : ℕ) :
    segment (-a-(h:ℤ)-1) h = (-1)^h*segment a h := by
  induction h with
  | zero => simp [segment]
  | succ h ih =>
    rw [segment_head]
    push_cast
    rw [show -a-((h:ℤ)+1)-1+1 = -(a+h+1) by ring,
        show -(a+(h:ℤ)+1) = -a-h-1 by ring,ih,segment,pow_succ]
    ring

theorem reflection_divisor (a b : ℤ) (h : ℕ) :
    (a+b+(h:ℤ)+1) ∣ segment b h-(-1)^h*segment a h := by
  rw [← reflection]
  apply Int.modEq_iff_dvd.mp
  apply segment_congr
  apply Int.modEq_iff_dvd.mpr
  rw [show b-(-a-(h:ℤ)-1)=a+b+h+1 by ring]

end Budget

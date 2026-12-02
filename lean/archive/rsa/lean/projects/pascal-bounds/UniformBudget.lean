module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public section

namespace PascalInformation.Uniform

/-- For b at least eight, log₂(2b) ≤ b/2. -/
theorem logAllowance (b : ℕ) (hb : 8 ≤ b) : 4*b^2 ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ (2 : ℕ) b]
    have hb3 : 3 ≤ b := by omega
    have h := Nat.mul_le_mul_left b hb3
    nlinarith

/-- Four times the finite determinant inequality with d=2b, m=b, log₂X≤b/4−2,
    log₂q≥(b−2)/2, log₂N≤b and log₂d≤b/2. -/
theorem uniformSlack (b : ℤ) (hb : 8 ≤ b) :
    let d := 2*b
    4*d*b + 4*d*(d-1) + 8*b*(b+1)*b + 2*d*(d-1)*(b-8) < 8*d*b*(b-2) := by
  dsimp
  have h : 0 < b*(b-6) := mul_pos (by omega) (by omega)
  nlinarith

/-- b/2 - ceil(b/4) ≤ floor(b/4) + 1/2. -/
theorem quarterRounding (b : ℕ) : b ≤ 2*((b+3)/4) + 2*(b/4) + 1 := by omega

#print axioms logAllowance
#print axioms uniformSlack
#print axioms quarterRounding
end PascalInformation.Uniform

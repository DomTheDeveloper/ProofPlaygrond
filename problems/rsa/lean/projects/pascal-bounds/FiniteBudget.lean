module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public section
namespace PascalInformation

theorem finiteLatticeSlack :
    4*(2048-1)*1531+3*(4*2048-2+4*11)+3956 = 3*(2048-2)*2047 ∧
    5^3 < (2:ℕ)^7 := by decide

theorem geometrySlack : 2*181^2 < (256:ℕ)^2 ∧
    1920*2^500*(2*(5*2^508)) = (75:ℕ)*2^1016 := by
  set_option exponentiation.threshold 4096 in decide

/-- Covers the complete integer interval with blocks of odd size by a direct rank map. -/
theorem centeredBlock {j X cap : ℕ} (hj : j < cap*(2*X+1)) :
    j/(2*X+1) < cap ∧ j%(2*X+1) ≤ 2*X := by
  constructor
  · exact (Nat.div_lt_iff_lt_mul (by omega)).2 hj
  · have := Nat.mod_lt j (show 0 < 2*X+1 by omega)
    omega

#print axioms PascalInformation.finiteLatticeSlack
#print axioms PascalInformation.geometrySlack
#print axioms PascalInformation.centeredBlock
end PascalInformation

import Reverse.PrincipalDegree
/-! Boolean sign coordinates, by Dom the Developer. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace ReverseRoutes.DegreeBridge
open ReverseRoutes.Degree

def cubeNot : (m : Nat) → Cube m → Cube m
  | 0, _ => ()
  | m+1, (v,t) => (cubeNot m v, !t)

def shear (m : Nat) (w : Cube (m+1)) : Cube (m+1) :=
  (if w.2 then cubeNot m w.1 else w.1, w.2)

theorem cubeNot_involutive (m : Nat) (v : Cube m) : cubeNot m (cubeNot m v)=v := by
  induction m with
  | zero => cases v; rfl
  | succ m ih =>
    rcases v with ⟨v,t⟩
    simp only [cubeNot,ih,Bool.not_not] <;> rfl

theorem shear_involutive (m : Nat) (v : Cube (m+1)) : shear m (shear m v)=v := by
  rcases v with ⟨v,t⟩
  cases t <;> simp [shear,cubeNot_involutive] <;> rfl

end ReverseRoutes.DegreeBridge

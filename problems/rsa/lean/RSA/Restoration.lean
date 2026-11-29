import Std
namespace RSA.Restoration

def digit4 (n i : Nat) := n / 4 ^ i % 4
def u (x y : Bool) := 1 + 4*x.toNat + 16*y.toNat

theorem target_blocks (x y : Bool) :
    (digit4 (1297 * u x y) 3, digit4 (1297 * u x y) 6) =
      (x.toNat, x.toNat + y.toNat) := by cases x <;> cases y <;> decide
theorem unique_cover (x y : Bool) :
    (digit4 (1297 * u x y) 3, digit4 (1297 * u x y) 6) = (1,1) ↔
      x = true ∧ y = false := by cases x <;> cases y <;> decide
end RSA.Restoration

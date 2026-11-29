import Std

/-! Horner evaluation at the modulus. This is the algebraic step of the counting
argument for polynomial probes selected from a coarse description of an input. -/
namespace ProbeCollapse

def evalNat (n : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => a + n * evalNat n as

theorem gcd_constant (n : Nat) (coeffs : List Nat) :
    Nat.gcd n (evalNat n coeffs) = Nat.gcd n (coeffs.headD 0) := by
  cases coeffs with
  | nil => rfl
  | cons a as =>
    exact Nat.gcd_add_mul_left_right n a (evalNat n as)

def evalInt (n : Int) : List Int → Int
  | [] => 0
  | a :: as => a + n * evalInt n as

theorem mod_constant (n : Int) (coeffs : List Int) :
    evalInt n coeffs % n = coeffs.headD 0 % n := by
  cases coeffs with
  | nil => rfl
  | cons a as =>
    simp [evalInt, Int.add_emod]

#print axioms gcd_constant
#print axioms mod_constant
end ProbeCollapse

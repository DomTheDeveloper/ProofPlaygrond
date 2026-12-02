import Std
namespace RSA.Carries
theorem column_unique (s b c : Nat) (eqn : s = b+2*c) (bound : b<2) :
    b=s%2 ∧ c=s/2 := by omega
theorem adjacent_heights (a b : Nat) (h : a=b) : a%2=b%2 := congrArg (·%2) h
theorem relation_symmetry (x y : Bool) : (x == y) = (y == x) := by
  cases x <;> cases y <;> decide
end RSA.Carries

import Std
namespace RSA.Pascal
theorem linear_coefficient (p r c : Nat) (count : c + r = p) (positive : 0 < c) :
    (2*c-1)+(2*r+1) = 2*p := by omega
theorem forced_parity (p r c : Nat) (count : c + r = p) (odd : p%2=1) :
    c%2 = 1 ↔ r%2 = 0 := by omega
theorem example_667 : 23*29=667 ∧ 29-(23-1)/2=18 ∧ 23^2+(2*18-1)*23=2*667 := by decide
end RSA.Pascal

import Std

/-! A product-only example. A possible even factor sum for 221 lies in [30,76].
At each prime modulus, enumerate every first coordinate x and test x(s-x)=221. -/
namespace Antiprime.SumSieveExample

def survives (m s : Nat) : Bool :=
  (List.range m).any fun x => x * ((s % m + m - x) % m) % m == 221 % m

def sums (moduli : List Nat) : List Nat :=
  ((List.range 24).map fun i => 30 + 2*i).filter fun s =>
    moduli.all fun m => survives m s

theorem sum_from_product :
    sums [3,5,7] = [30,60,72] ∧ sums [3,5,7,11] = [30] ∧
    30^2 - 4*221 = 4^2 ∧ ((30-4)/2) * ((30+4)/2) = 221 := by
  decide

end Antiprime.SumSieveExample

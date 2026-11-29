import Std

namespace DivisorSums

/-- All positive divisors of a natural number, in increasing order. -/
def positiveDivisors (n : Nat) : List Nat :=
  (List.range (n + 1)).filter fun d => d != 0 && n % d == 0

/-- The first proper-divisor moment from OEIS A245211. -/
def properMoment (n : Nat) : Nat :=
  (((positiveDivisors n).filter fun d => d < n).map fun d =>
    d * (positiveDivisors d).length).sum

theorem moment_at_twenty_one : properMoment 21 = 21 := by decide

end DivisorSums

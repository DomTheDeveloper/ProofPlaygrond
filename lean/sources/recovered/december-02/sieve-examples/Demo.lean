import Sieve

/-! A bounded circle-equation demonstration. -/
namespace GeneralizedSieveDemo
open CertifiedSieve CertifiedSieve.Polynomial

def circle : Equation Bool := Families.circle

def assignment (point : Nat × Nat) (coordinate : Bool) : Nat :=
  Families.assignment point.1 point.2 coordinate

def candidates : List (Nat × Nat) :=
  (List.range 13).flatMap (fun x => (List.range 13).map (fun y => (x, y)))

def tests (moduli : List Nat) : List ((Nat × Nat) → Bool) :=
  (compile moduli [circle]).map (fun test point => test (assignment point))

def stages : List Nat :=
  [candidates.length, (run (tests [5]) candidates).length,
   (run (tests [5, 7]) candidates).length,
   (run (tests [5, 7, 11]) candidates).length]

def survivors : List (Nat × Nat) := run (tests [5, 7, 11]) candidates

#eval IO.println (reprStr stages)
#eval IO.println (reprStr survivors)
#eval IO.println (reprStr (Cost.pipeline (tests [5, 7, 11]) candidates).2)
#eval IO.println (reprStr (PolynomialCost.work circle.left +
  PolynomialCost.work circle.right + 1))

end GeneralizedSieveDemo

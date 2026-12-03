import Research.CompressionSearch

open Research.CompressionIntegerBoundary Research.CompressionSearch

/- Runtime checks of the parameter constructor, not factoring benchmarks. -/
def checkSearchCertificate (u v N : Nat) (s : RationalSchedule) : Bool :=
  decide (Budget u v N s.family s.baby s.budget) &&
  decide (s.family ^ u ≤ s.budget ^ v) &&
  decide (s.budget ^ v < (s.family + 1) ^ u) &&
  decide (s.queries ≤ N.log2 + 1) &&
  (N == 0 || decide (0 < s.budget ∧ 0 < s.family ∧ 0 < s.baby)) &&
  (N == 0 || decide (capacity u v (s.budget - 1) < N))

/-- A linear scan independently checks the binary search on bounded inputs. -/
def bruteBudget (u v N : Nat) : Option Nat :=
  (List.range (N + 1)).find? fun t => decide (N ≤ capacity u v t)

def main : IO Unit := do
  let cases := (List.range 4).flatMap fun ui =>
    (List.range 4).flatMap fun vi =>
      (List.range 257).map fun N => (ui + 1, vi + 1, N)
  let bad := cases.filter fun item =>
    let u := item.1
    let v := item.2.1
    let N := item.2.2
    let s := construct u v N
    !(checkSearchCertificate u v N s && bruteBudget u v N == some s.budget)
  unless bad.isEmpty do
    throw (IO.userError s!"FAILED bounded cases: {bad}")
  let rounding := construct 2 3 33
  unless rounding.budget == 3 && rounding.family == 5 && rounding.baby == 3 do
    throw (IO.userError s!"FAILED known rounding case: {reprStr rounding}")
  let large := 10 ^ 18 + 7
  let largeSchedule := construct 3 2 large
  unless checkSearchCertificate 3 2 large largeSchedule do
    throw (IO.userError "FAILED large parameter certificate")
  IO.println s!"TESTS_PASSED cases={cases.length} u=1..4 v=1..4 N=0..256"
  IO.println s!"ROUNDING33 {reprStr rounding}"
  IO.println s!"LARGE_INPUT {large} SCHEDULE {reprStr largeSchedule}"


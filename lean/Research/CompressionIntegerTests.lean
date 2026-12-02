import Research.CompressionInteger

/-! Executable integer schedule checks. By Dom the Developer. -/

open Research.CompressionInteger

def checkSchedule (N : Nat) : Bool :=
  let s := construct N
  decide (Feasible N s.family s.baby s.budget) &&
    (N == 0 || decide ((s.budget - 1) ^ 6 < N)) &&
    (N == 0 || decide (0 < s.budget ∧ 0 < s.family ∧ 0 < s.baby))

def main : IO Unit := do
  let inputs := List.range 4097
  let bad := inputs.filter fun N => !(checkSchedule N)
  unless bad.isEmpty do
    throw (IO.userError s!"FAILED ordinary inputs: {bad}")
  let ts := List.range 101
  let badBoundaries := ts.filter fun t =>
    !(ceilSixthRoot (t ^ 6) == t && ceilSixthRoot (t ^ 6 + 1) == t + 1)
  unless badBoundaries.isEmpty do
    throw (IO.userError s!"FAILED sixth-power boundaries: {badBoundaries}")
  let large := 10 ^ 120 + 1
  unless checkSchedule large do
    throw (IO.userError "FAILED large integer smoke check")
  IO.println s!"TESTS_PASSED ordinary={inputs.length} boundary_pairs={ts.length} large=1"
  IO.println s!"LARGE_CONSTRUCTION {reprStr (construct large)}"


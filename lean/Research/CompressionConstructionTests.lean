import Research.CompressionConstruction

/-! Executable rounded-sum schedule checks. By Dom the Developer. -/

open Research.CompressionConstruction

def checkRoundedSchedule (N : Nat) : Bool :=
  let s := constructSum N
  let k := s.scale
  decide (N ≤ 144 * k ^ 6) &&
    (N == 0 || decide (144 * (k - 1) ^ 6 < N)) &&
    decide (N ≤ (2 * k) ^ 4 * s.family) &&
    decide (s.family ≤ (3 * k) ^ 2) &&
    decide (s.baby ≤ 2 * k) &&
    decide (N ≤ (2 * k) ^ 2 * s.baby ^ 2 * s.family) &&
    decide (2 * k + 3 * k + 2 * k + 2 * k = s.sumBudget) &&
    (N == 0 || decide (0 < k ∧ 0 < s.family ∧ 0 < s.baby ∧ 0 < s.sumBudget))

def main : IO Unit := do
  let inputs := List.range 4097
  let bad := inputs.filter fun N => !(checkRoundedSchedule N)
  unless bad.isEmpty do
    throw (IO.userError s!"FAILED ordinary inputs: {bad}")
  let ts := List.range 101
  let badBoundaries := ts.filter fun k =>
    !(roundedScale (144 * k ^ 6) == k && roundedScale (144 * k ^ 6 + 1) == k + 1)
  unless badBoundaries.isEmpty do
    throw (IO.userError s!"FAILED family boundaries: {badBoundaries}")
  let large := 10 ^ 120 + 1
  unless checkRoundedSchedule large do
    throw (IO.userError "FAILED large integer smoke check")
  IO.println s!"TESTS_PASSED ordinary={inputs.length} boundary_pairs={ts.length} large=1"
  IO.println s!"LARGE_ROUNDED_CONSTRUCTION {reprStr (constructSum large)}"


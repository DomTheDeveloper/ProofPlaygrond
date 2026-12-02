import StepFactor
open StepFactor
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000
-- Kernel checks for proper-divisor predicates; cross-language executable checks below.
example : isHit 10403 101 0 = true := by decide
example : isHit 6887 82 11 = true := by decide
example : isHit 2047 45 22 = true := by decide
example : isHit 6952037 2636 483 = true := by decide
example : isHit 678807865297 823897 9294 = true := by decide
example : isHit 921972410479 960193 56310 = true := by decide
example : isHit 600851475143 775146 670705 = true := by decide
example : isHit 1000000016000000063 1000000007 0 = true := by decide
example : StepFactor.closedCount 8 3 = 160 := by decide
example : CubeRootFactor.floorRoot (101*101) = 101 := CubeRootFactor.floorRoot_square _
example : (split (101*101) 0).probes = 1 := by rw [prime_square_one 101 (by decide)]
def requireEqual {α : Type} [BEq α] [Repr α] (label : String) (got want : α) : IO Unit := do
  if got != want then throw (IO.userError s!"{label} returned {repr got}, expected {repr want}")
def checks : IO Unit := do
  requireEqual "rank 10403" (rankOf 8 0) 1
  requireEqual "rank 6887" (rankOf 8 11) 257
  requireEqual "rank 2047" (rankOf 7 22) 129
  requireEqual "rank 6952037" (rankOf 13 483) 4561
  requireEqual "rank 678807865297" (rankOf 21 9294) 248567
  requireEqual "rank 921972410479" (rankOf 21 56310) 218453
  requireEqual "rank 600851475143" (rankOf 21 670705) 452102
  requireEqual "rank 1000000016000000063" (rankOf 31 0) 1
  let run6887 := split 6887 3
  requireEqual "split 6887" (run6887.divisor,run6887.probes) (some 71,257)
  let run2047 := split 2047 3
  requireEqual "split 2047" (run2047.divisor,run2047.probes) (some 23,129)
  let run10403 := split 10403 0
  requireEqual "split 10403" (run10403.divisor,run10403.probes) (some 101,1)
  requireEqual "wheel 6887" (wheelSplit 6887 1) (some 71,1)
  requireEqual "wheel 2047" (wheelSplit 2047 10) (some 23,3)
  requireEqual "wheel 678807865297" (wheelSplit 678807865297 53) (some 814603,13)
  requireEqual "wheel 921972410479" (wheelSplit 921972410479 1754) (some 903883,439)
  requireEqual "paired bucket" (pairSplit 6887 2).isSome true
  for m in List.range 16 do
    for h in List.range 8 do
      requireEqual "closed and recursive layer counts" (closedCount m h) (layerNumber m h)
  IO.println "Eight exact ranks, three scans, four wheel splits, one batch, and 128 layer counts agree."
#eval checks

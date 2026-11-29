import FactorError.Curve
import FactorError.Grid
import FactorError.Geometry
import FactorError.Direction
import FactorError.Certificate
import FactorError.Profiles
import FactorError.Cases
import FactorError.Extensions
import FactorError.Records
import FactorError.FiniteChecks
import FactorError.SquareWindow
import FactorError.IntegerGrid

namespace FactorError
theorem original_case21_checks : Records.case21DirectRecord := by
  refine ⟨fun _ lo hi => FiniteChecks.no_small_divisor lo hi, ?_, IntegerGrid.case21_grid_miss⟩
  intro h lo hi v eq
  have miss := SquareWindow.first_million (h-SquareWindow.start) v (by
    change SquareWindow.start ≤ h at lo
    change h < SquareWindow.start+1000000 at hi
    omega)
  apply miss
  change SquareWindow.start ≤ h at lo
  rwa [Nat.add_sub_of_le lo]
end FactorError

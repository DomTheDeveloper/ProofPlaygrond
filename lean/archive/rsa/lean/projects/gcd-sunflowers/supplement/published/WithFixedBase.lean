import CapacityRanks
import OAI.Combinatorics.Sunflower.FixedBase

/-! Downstream entry point when the two developments share a Lean environment.
The upstream dependency is pinned at 3344da59991ed94f9ba711217b29c1d760badfa6. -/
open Filter
open scoped Topology

theorem interval_capacity_from_fixed_petals (r : ℕ) (hr : 3 ≤ r) :
    Tendsto (SunflowerCapacity.normal r false) atTop (𝓝 (SunflowerCapacity.sigma r)) ∧
    Tendsto (SunflowerCapacity.normal r true) atTop (𝓝 (SunflowerCapacity.sigma r)) :=
  SunflowerCapacity.limits_of_published_statement
    OAI.Combinatorics.Sunflower.erdosRadoSunflower.{0} hr

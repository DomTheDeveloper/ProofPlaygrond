import RankRecovery
import RectangleCost
import RankMenuArithmetic

/-! Kernel audit for the constructive ranked-interval search. -/
#print axioms Antiprime.RankCover.coverWith
#print axioms Antiprime.RankCover.sum_boundsWith
#print axioms Antiprime.RankCover.columnsWith_length_le
#print axioms Antiprime.RankRecovery.stageWith_iff_small_dvd
#print axioms Antiprime.RankRecovery.solveUpTo_of_multiple_certificate
#print axioms Antiprime.RankRecovery.lastExponent_le_iff
#print axioms Antiprime.RankRecovery.getPairsWith_complete
#print axioms Antiprime.RankRecovery.getPairs_complete
#print axioms Antiprime.RectangleCost.cover_cost
#print axioms Antiprime.RectangleCost.dyadic_rank_cost
#print axioms Antiprime.RectangleCost.separated_window_cost

example : Antiprime.RankRecovery.getPairs 4 = some (2, 2) :=
  Antiprime.RankRecovery.getPairs_complete (p := 2) (q := 2) (by decide) (by decide) (by decide)
example : Antiprime.RankRecovery.getPairs 15 = some (5, 3) :=
  Antiprime.RankRecovery.getPairs_complete (p := 5) (q := 3) (by decide) (by decide) (by decide)
example : Antiprime.RankRecovery.getPairs 25 = some (5, 5) :=
  Antiprime.RankRecovery.getPairs_complete (p := 5) (q := 5) (by decide) (by decide) (by decide)

namespace Antiprime.RankRecovery

/-- The fourth public rank meets its error certificate on the ratio-3/2 family. -/
theorem fourth_rank_error {p q e : ℕ} (lo : 3*q ≤ 2*p) (hi : 2*p ≤ 3*q+6*e) :
    RankCover.dist (center ratioPredictor (p*q) 4) q ≤ e := by
  obtain ⟨l,h⟩ := ratio_center_interval (a := 2) (b := 3) (p := p) (q := q) (e := e)
    (by decide) lo (by omega)
  change RankCover.dist ((2*(p*q)/3).sqrt) q ≤ e
  unfold RankCover.dist
  omega

#print axioms ratio_center_interval
#print axioms fourth_rank_error
#print axioms solveUpTo_of_score
#print axioms locateRank_spec
end Antiprime.RankRecovery

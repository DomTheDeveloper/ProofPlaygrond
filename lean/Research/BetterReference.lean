import RSAMap.RealLTargets
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Distinguishing conventional GNFS and MNFS coefficient targets

Author: Dom the Developer

The conventional leading cube 64/9 is larger than the MNFS reference cube
(92 + 26*sqrt(13))/27. Both targets below use the existing deterministic
machine and real-L trace contract. The reference constants originate in
heuristic complexity analyses; these definitions do not assume those analyses.

The coefficient 191/100 separates the two numerical thresholds. This is not
a factoring-machine witness, nor a separation of the machine-existence goals.
No theorem here constructs a machine or compares actual baseline executions.
-/

namespace Better.Reference

open RSAMap.MachineModel

/-- Cube of Coppersmith's conventional MNFS leading constant. -/
noncomputable def mnfsCube : ℝ := (92 + 26 * Real.sqrt 13) / 27

theorem mnfsCube_pos : 0 < mnfsCube := by
  have hs := Real.sqrt_nonneg (13 : ℝ)
  unfold mnfsCube
  linarith

/-- A rational coefficient strictly above the MNFS reference. -/
theorem mnfsCube_lt_191_cube : mnfsCube < ((191 : ℝ) / 100) ^ 3 := by
  have hs : Real.sqrt (13 : ℝ) < 11 / 3 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 11 / 3)).mpr (by norm_num)
  unfold mnfsCube
  nlinarith

theorem mnfsCube_lt_conventional : mnfsCube < (64 : ℝ) / 9 := by
  exact mnfsCube_lt_191_cube.trans (by norm_num)

/-- An open deterministic machine goal using the stricter MNFS coefficient. -/
def MNFSReferenceTarget : Prop :=
  ∃ M : Machine, ∃ c : ℝ,
    0 < c ∧ c ^ (3 : ℕ) < mnfsCube ∧ RealTargets.FactorsWithinRealL M (1 / 3) c

theorem mnfs_target_implies_conventional (h : MNFSReferenceTarget) :
    RealTargets.BetterThanConventionalL13 := by
  obtain ⟨M, c, hc, href, htime⟩ := h
  exact ⟨M, c, hc, href.trans mnfsCube_lt_conventional, htime⟩

theorem every_positive_implies_mnfs_target (h : RealTargets.EveryPositiveL13Constant) :
    MNFSReferenceTarget := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, 1, by norm_num, ?_, hM 1 (by norm_num)⟩
  have hs := Real.sqrt_nonneg (13 : ℝ)
  unfold mnfsCube
  norm_num
  linarith

/-- Only the coefficient conditions are separated, not existence of machines. -/
theorem coefficient_191_separates_references :
    0 < (191 : ℝ) / 100 ∧
    ((191 : ℝ) / 100) ^ 3 < (64 : ℝ) / 9 ∧
    ¬ (((191 : ℝ) / 100) ^ 3 < mnfsCube) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact not_lt.mpr mnfsCube_lt_191_cube.le

end Better.Reference

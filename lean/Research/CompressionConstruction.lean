import Research.CompressionInteger
import Research.CompressionIntegerBoundary
import Research.CompressionSumBoundary

/-!
# Executable rounded construction for the sharp sum family

Author: Dom the Developer

The exact family has capacity 144*k^6 and total charged cost 9*k. For every
natural input N, this file constructs the smallest scale k whose family
capacity covers N. The returned parameters are r = 9*k^2 and B = 2*k.
All four individual cost caps and their sum are certified with integer
inequalities. Minimality is within this sharp family; arbitrary integer
schedules are not asserted to share its optimum. These are model parameters,
not factors of N or an implementation of compressed evaluation.
-/

namespace Research.CompressionConstruction

open Research.CompressionInteger
open Research.CompressionSumBoundary

/-- The general rational-exponent predicate specializes to the original one. -/
theorem squareRoot_budget_iff (N r B t : ℕ) :
    Research.CompressionIntegerBoundary.Budget 1 2 N r B t ↔ Feasible N r B t := by
  simp only [Research.CompressionIntegerBoundary.Budget, Feasible, Nat.pow_one]

/-- Executable scale for the exact family, using integer ceiling division. -/
def roundedScale (N : ℕ) : ℕ := ceilSixthRoot ((N + 143) / 144)

@[simp] theorem roundedScale_zero : roundedScale 0 = 0 := by
  rfl

/-- No approximation is introduced by the two integer rounding operations. -/
theorem roundedScale_le_iff (N k : ℕ) :
    roundedScale N ≤ k ↔ N ≤ 144 * k ^ 6 := by
  unfold roundedScale
  rw [ceilSixthRoot_le_iff]
  omega

theorem roundedScale_covers (N : ℕ) : N ≤ 144 * roundedScale N ^ 6 :=
  (roundedScale_le_iff N _).mp le_rfl

theorem roundedScale_minimal {N k : ℕ} (h : N ≤ 144 * k ^ 6) :
    roundedScale N ≤ k := (roundedScale_le_iff N k).mpr h

theorem roundedScale_pos {N : ℕ} (hN : 0 < N) : 0 < roundedScale N := by
  have cover := roundedScale_covers N
  by_contra h
  have hz : roundedScale N = 0 := by omega
  simp [hz] at cover
  omega

/-- Every preceding family scale fails to cover a positive input. -/
theorem roundedScale_predecessor_fails {N : ℕ} (hN : 0 < N) :
    144 * (roundedScale N - 1) ^ 6 < N := by
  by_contra h
  have smaller := roundedScale_minimal (Nat.le_of_not_gt h)
  have positive := roundedScale_pos hN
  omega

@[simp] theorem roundedScale_on_family (k : ℕ) :
    roundedScale (144 * k ^ 6) = k := by
  apply le_antisymm (roundedScale_minimal le_rfl)
  have cover := roundedScale_covers (144 * k ^ 6)
  have hp : k ^ 6 ≤ roundedScale (144 * k ^ 6) ^ 6 := by omega
  exact (Nat.pow_left_strictMono (by decide : 6 ≠ 0)).le_iff_le.mp hp

/-- Schedule within the sharp family; the charged caps are (2*k,3*k,2*k,2*k). -/
structure SharpSchedule where
  scale : ℕ
  family : ℕ
  baby : ℕ
  sumBudget : ℕ
  deriving Repr, DecidableEq

def constructSum (N : ℕ) : SharpSchedule :=
  let k := roundedScale N
  ⟨k, 9 * k ^ 2, 2 * k, 9 * k⟩

/-- Trial, compression, baby and collision caps, together with their exact sum. -/
theorem constructSum_certificate (N : ℕ) :
    let s := constructSum N
    N ≤ (2 * s.scale) ^ 4 * s.family ∧
    s.family ≤ (3 * s.scale) ^ 2 ∧
    s.baby ≤ 2 * s.scale ∧
    N ≤ (2 * s.scale) ^ 2 * s.baby ^ 2 * s.family ∧
    2 * s.scale + 3 * s.scale + 2 * s.scale + 2 * s.scale = s.sumBudget := by
  have h := rounded_family_capacity (roundedScale_covers N)
  exact ⟨h.1, h.2.2.1.le, le_rfl, h.2.1, h.2.2.2⟩

theorem constructSum_minimal_scale {N k : ℕ} (h : N ≤ 144 * k ^ 6) :
    (constructSum N).scale ≤ k := roundedScale_minimal h

/-- Smallest total cap among the exact family schedules that cover N. -/
theorem constructSum_minimal_family_budget {N k : ℕ} (h : N ≤ 144 * k ^ 6) :
    (constructSum N).sumBudget ≤ 9 * k :=
  Nat.mul_le_mul_left 9 (roundedScale_minimal h)

/-- Exact characterization of total-budget feasibility within this family. -/
theorem family_sum_feasible_iff (N T : ℕ) :
    (∃ k, N ≤ 144 * k ^ 6 ∧ 9 * k ≤ T) ↔ (constructSum N).sumBudget ≤ T := by
  constructor
  · rintro ⟨k, hcapacity, hbudget⟩
    exact (constructSum_minimal_family_budget hcapacity).trans hbudget
  · intro h
    exact ⟨roundedScale N, roundedScale_covers N, h⟩

theorem constructSum_positive {N : ℕ} (hN : 0 < N) :
    0 < (constructSum N).scale ∧ 0 < (constructSum N).family ∧
    0 < (constructSum N).baby ∧ 0 < (constructSum N).sumBudget := by
  have hk := roundedScale_pos hN
  exact ⟨hk, Nat.mul_pos (by decide) (Nat.pow_pos hk),
    Nat.mul_pos (by decide) hk, Nat.mul_pos (by decide) hk⟩

@[simp] theorem constructSum_on_family (k : ℕ) :
    constructSum (144 * k ^ 6) = ⟨k, 9 * k ^ 2, 2 * k, 9 * k⟩ := by
  simp only [constructSum, roundedScale_on_family]

end Research.CompressionConstruction

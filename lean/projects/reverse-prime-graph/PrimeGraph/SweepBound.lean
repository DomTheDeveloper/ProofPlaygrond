import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring

/-!
# The scalar full-sweep lower-bound model

By Dom the Developer.

This module proves a lower bound for the displayed scalar cost function only.
Transferring it to an actual graph traversal requires the density theorem,
appropriate broad-box widths, and an accounting theorem that the implementation
visits the stipulated states and explicitly processes their aligned slices.
No lower bound for arbitrary factoring algorithms is asserted.
-/

namespace PrimeGraph.SweepBound

/-- Truncated floor, kept nonnegative even outside the positive input domain. -/
noncomputable def nonnegativeFloor (x : Real) : Int := max 0 (Int.floor x)

/-- State overhead plus per-state explicit slice processing in the scalar model. -/
noncomputable def sweepCost (c N m : Real) : Real :=
  m + m * (nonnegativeFloor (c * Real.sqrt N / (m * Real.sqrt m)) : Real)

theorem nonnegativeFloor_nonnegative (x : Real) :
    (0 : Real) ≤ (nonnegativeFloor x : Real) := by
  have h : (0 : Int) ≤ nonnegativeFloor x := le_max_left _ _
  have hc : ((0 : Int) : Real) ≤ (nonnegativeFloor x : Real) := Int.cast_le.mpr h
  simpa only [Int.cast_zero] using hc

theorem nonnegativeFloor_roundup (x : Real) :
    x < (nonnegativeFloor x : Real) + 1 := by
  have hfloor : x < (Int.floor x : Real) + 1 := Int.lt_floor_add_one x
  have hle : (Int.floor x : Real) ≤ (nonnegativeFloor x : Real) :=
    Int.cast_le.mpr (le_max_right _ _)
  exact lt_of_lt_of_le hfloor (by simpa only [add_comm] using add_le_add_right hle 1)

theorem sweepCost_ge_states (c N m : Real) (hm : 0 ≤ m) :
    m ≤ sweepCost c N m := by
  unfold sweepCost
  exact le_add_of_nonneg_right (mul_nonneg hm (nonnegativeFloor_nonnegative _))

theorem sweepCost_positive (c N m : Real) (hm : 0 < m) :
    0 < sweepCost c N m :=
  lt_of_lt_of_le hm (sweepCost_ge_states c N m hm.le)

/-- Clearing the positive denominator charges the entire unrounded slice scale. -/
theorem sweepCost_times_sqrt_gt (c N m : Real) (hm : 0 < m) :
    c * Real.sqrt N < sweepCost c N m * Real.sqrt m := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hr := nonnegativeFloor_roundup (c * Real.sqrt N / (m * Real.sqrt m))
  have h := (div_lt_iff₀ (mul_pos hm hs)).mp hr
  calc
    c * Real.sqrt N <
        ((nonnegativeFloor (c * Real.sqrt N / (m * Real.sqrt m)) : Real) + 1) *
          (m * Real.sqrt m) := h
    _ = sweepCost c N m * Real.sqrt m := by unfold sweepCost; ring

/-- The cubic lower bound is exact for this scalar cost function. -/
theorem sweepCost_cube_gt (c N m : Real) (hc : 0 < c) (hN : 0 < N) (hm : 0 < m) :
    c ^ 2 * N < sweepCost c N m ^ 3 := by
  have hbound := sweepCost_times_sqrt_gt c N m hm
  have hl : 0 ≤ c * Real.sqrt N := mul_nonneg hc.le (Real.sqrt_nonneg N)
  have hsquare : (c * Real.sqrt N) ^ 2 < (sweepCost c N m * Real.sqrt m) ^ 2 := by
    simpa only [pow_two] using mul_self_lt_mul_self hl hbound
  rw [mul_pow, mul_pow, Real.sq_sqrt hN.le, Real.sq_sqrt hm.le] at hsquare
  have hstates := sweepCost_ge_states c N m hm.le
  calc
    c ^ 2 * N < sweepCost c N m ^ 2 * m := hsquare
    _ ≤ sweepCost c N m ^ 2 * sweepCost c N m :=
      mul_le_mul_of_nonneg_left hstates (sq_nonneg _)
    _ = sweepCost c N m ^ 3 := by ring

theorem sweepCost_cube_lower_bound (c N m : Real)
    (hc : 0 < c) (hN : 0 < N) (hm : 0 < m) :
    c ^ 2 * N ≤ sweepCost c N m ^ 3 :=
  (sweepCost_cube_gt c N m hc hN hm).le

end PrimeGraph.SweepBound

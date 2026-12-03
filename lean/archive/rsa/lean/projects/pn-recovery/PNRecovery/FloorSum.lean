module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact integer-point counts for rational columns. By Dom the Developer. -/
namespace PNRecovery.FloorSum
open Finset

def columnPoints (L U : ℚ) : Finset ℤ := Icc ⌈L⌉ ⌊U⌋

theorem mem_columnPoints (L U : ℚ) (k : ℤ) :
    k ∈ columnPoints L U ↔ L ≤ (k : ℚ) ∧ (k : ℚ) ≤ U := by
  simp [columnPoints, Int.ceil_le, Int.le_floor]

/-- Signed-floor formula, also valid for an empty column. -/
theorem column_count (L U : ℚ) (hLU : L ≤ U) :
    ((columnPoints L U).card : ℤ) = ⌊U⌋ + ⌊-L⌋ + 1 := by
  have hc := Int.ceil_le_floor_add_one L
  have hf := Int.floor_mono hLU
  have h : ⌈L⌉ ≤ ⌊U⌋ + 1 := by omega
  rw [columnPoints, Int.card_Icc_of_le _ _ h, Int.floor_neg]
  ring

theorem column_unique (L U : ℚ) (hwidth : U - L < 1) (k j : ℤ)
    (hk : k ∈ columnPoints L U) (hj : j ∈ columnPoints L U) : k = j := by
  rw [mem_columnPoints] at hk hj
  have hkj : (k : ℚ) < (j : ℚ) + 1 := by linarith
  have hjk : (j : ℚ) < (k : ℚ) + 1 := by linarith
  have hkj' : k < j + 1 := by exact_mod_cast hkj
  have hjk' : j < k + 1 := by exact_mod_cast hjk
  omega

theorem column_count_le_one (L U : ℚ) (hwidth : U - L < 1) :
    (columnPoints L U).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  exact column_unique L U hwidth k j hk hj

def affineFloorSum (n : ℕ) (a b m : ℤ) : ℤ :=
  ∑ j ∈ range n, (a * (j : ℤ) + b) / m

theorem affine_floorSum_eq (n : ℕ) (a b m : ℤ) (hm : 0 ≤ m) :
    affineFloorSum n a b m =
      ∑ j ∈ range n, ⌊((a * (j : ℤ) + b : ℤ) : ℚ) / (m : ℚ)⌋ := by
  simp only [affineFloorSum, Int.floor_div_cast_of_nonneg hm, Int.floor_intCast]

/-- Two floor sums plus the column count give exact prefix cardinality. -/
theorem prefix_column_count (n : ℕ) (L U : ℕ → ℚ)
    (hLU : ∀ j < n, L j ≤ U j) :
    (∑ j ∈ range n, ((columnPoints (L j) (U j)).card : ℤ)) =
      (∑ j ∈ range n, ⌊U j⌋) + (∑ j ∈ range n, ⌊-L j⌋) + n := by
  calc
    _ = ∑ j ∈ range n, (⌊U j⌋ + ⌊-L j⌋ + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact column_count (L j) (U j) (hLU j (mem_range.mp hj))
    _ = _ := by simp [Finset.sum_add_distrib]

theorem affine_floorSum_split (n k : ℕ) (a b m : ℤ) :
    affineFloorSum (n + k) a b m =
      affineFloorSum n a b m + affineFloorSum k a (a * n + b) m := by
  unfold affineFloorSum
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  push_cast
  ring

end PNRecovery.FloorSum

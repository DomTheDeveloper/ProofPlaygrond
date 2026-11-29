module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public section
namespace PascalErasure

theorem fiberCost (m : ℕ) : m ≤ 1 + m.choose 2 := by
  cases m with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ t =>
      rw [Nat.choose_succ_succ]
      simp
      omega

theorem ambiguityCost {m : ℕ} (enough : 2≤m) : m ≤ 2*m.choose 2 := by
  have f := fiberCost m
  omega

/-- Hindsight selection of any finite list cannot cover more than one point per
    selected word plus that word's unordered collisions. -/
theorem selectedCost (counts : List ℕ) :
    counts.sum ≤ counts.length + (counts.map fun m => m.choose 2).sum := by
  induction counts with
  | nil => simp
  | cons x xs ih =>
    have f := fiberCost x
    simp only [List.sum_cons,List.length_cons,List.map_cons]
    omega

/-- Finite telescoping estimate for the odd reciprocal square sum. -/
theorem oddSquareTail (n : ℕ) :
    (∑ i ∈ Finset.range n, (1:ℚ) / (2*((i:ℚ)+1)+1)^2)
       ≤ 1/4 - 1/(4*((n:ℚ)+1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have a : (0:ℚ)<n+1 := by positivity
    have b : (0:ℚ)<n+2 := by positivity
    have c : (0:ℚ)<2*((n:ℚ)+1)+1 := by positivity
    have step : (1:ℚ)/(2*((n:ℚ)+1)+1)^2 ≤
        1/(4*((n:ℚ)+1))-1/(4*((n:ℚ)+2)) := by
      field_simp <;> nlinarith
    rw [show (n:ℚ)+1+1=n+2 by linarith]
    linarith

#print axioms fiberCost
#print axioms ambiguityCost
#print axioms selectedCost
#print axioms oddSquareTail
end PascalErasure

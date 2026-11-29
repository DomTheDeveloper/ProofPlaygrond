import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Numerical argument after applying the graph-theoretic Tutte–Berge formula. -/
namespace SunflowerGraphBudget
open Finset

def premium (d t : ℕ) : ℕ := if t % 2 = 1 ∧ (d+1)/2 ≤ t/2 then d/2 else 0

/-- Two degree-sum estimates suffice to pay for each odd component. -/
theorem component {d t e : ℕ} (degree : 2*e ≤ d*t) (simple : 2*e ≤ t*(t-1)) :
    e ≤ d*(t/2) + premium d t := by
  let s := t/2
  have ht : t = 2*s + t%2 := by dsimp [s]; omega
  by_cases even : t % 2 = 0
  · have eq : t = 2*s := by omega
    have h := degree
    rw [eq] at h
    have hh : e ≤ d*s := by nlinarith
    exact hh.trans (Nat.le_add_right _ _)
  · have odd : t % 2 = 1 := by omega
    have eq : t = 2*s+1 := by omega
    by_cases large : (d+1)/2 ≤ t/2
    · simp [premium, odd, large]
      change e ≤ d*s + d/2
      rw [eq] at degree
      have h : 2*e ≤ 2*(d*s)+d := by nlinarith
      omega
    · simp [premium, large]
      have small : 2*s+1 ≤ d := by dsimp [s]; omega
      have h : t-1 = 2*s := by omega
      rw [h,eq] at simple
      have hs := Nat.mul_le_mul_right s small
      change e ≤ d*s
      nlinarith

/-- The numerical edge bound for a matching certificate. The deleted
vertices occupy z units of the matching budget; the components occupy the rest. -/
theorem matching_budget {ι : Type*} (C : Finset ι) (size edges : ι → ℕ)
    (d z nu m : ℕ) (hd : 0 < d)
    (degree : ∀ i ∈ C, 2*edges i ≤ d*size i)
    (simple : ∀ i ∈ C, 2*edges i ≤ size i*(size i-1))
    (budget : z + ∑ i ∈ C, size i/2 = nu)
    (deleted : m ≤ d*z + ∑ i ∈ C, edges i) :
    m ≤ d*nu + (d/2)*(nu/((d+1)/2)) := by
  classical
  let B := C.filter (fun i => size i%2 = 1 ∧ (d+1)/2 ≤ size i/2)
  have count : B.card*((d+1)/2) ≤ nu := by
    calc
      _ = ∑ _i ∈ B, (d+1)/2 := by simp
      _ ≤ ∑ i ∈ B, size i/2 := sum_le_sum fun i hi => (mem_filter.mp hi).2.2
      _ ≤ ∑ i ∈ C, size i/2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
      _ ≤ nu := by omega
  have ratio := (Nat.le_div_iff_mul_le (show 0 < (d+1)/2 by omega)).mpr count
  have charge : (∑ i ∈ C, premium d (size i)) = B.card*(d/2) := by
    simp [premium,B, ← Finset.sum_filter]
  calc
    m ≤ d*z + ∑ i ∈ C, edges i := deleted
    _ ≤ d*z + ∑ i ∈ C, (d*(size i/2) + premium d (size i)) :=
      Nat.add_le_add_left (sum_le_sum fun i hi => component (degree i hi) (simple i hi)) _
    _ = d*nu + B.card*(d/2) := by
      rw [sum_add_distrib, ← Finset.mul_sum, charge, ← budget, Nat.mul_add]; omega
    _ ≤ _ := by rw [Nat.mul_comm B.card]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ratio) _

def threshold (r : ℕ) := 1 + (if r%2 = 1 then r*(r-1) else r*(2*r-3)/2)

theorem threshold_table : [3,4,5,6,7,8].map threshold = [7,11,21,28,43,53] := by decide

/-- Degree bound 2h. Two (2h+1)-cliques attain the resulting bound. -/
theorem even_degree (h : ℕ) (hh : 0 < h) :
    (2*h)^2 + (2*h/2)*(2*h/((2*h+1)/2)) = (2*h+1)*(2*h) := by
  have a : (2*h+1)/2 = h := by omega
  have b : 2*h/2 = h := by omega
  rw [a,b,Nat.mul_div_cancel _ hh]
  ring

/-- Degree bound 2h+1. One odd component and h stars attain this count. -/
theorem odd_degree (h : ℕ) :
    (2*h+1)^2 + ((2*h+1)/2)*((2*h+1)/((2*h+1+1)/2)) =
      (2*h+2)*(2*(2*h+2)-3)/2 := by
  have a : (2*h+1+1)/2 = h+1 := by omega
  have b : (2*h+1)/2 = h := by omega
  have lo : 1 ≤ (2*h+1)/(h+1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hi : (2*h+1)/(h+1) < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have red : 2*(2*h+2)-3 = 4*h+1 := by omega
  rw [a,b,show (2*h+1)/(h+1) = 1 by omega,red]
  have eq : (2*h+2)*(4*h+1) = ((2*h+1)^2+h)*2 := by ring
  rw [eq, Nat.mul_div_cancel _ (by decide)]
  simp

end SunflowerGraphBudget

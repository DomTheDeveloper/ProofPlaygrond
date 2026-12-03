import Research.CompressionIntegerBoundary
import Lean.Elab.Tactic.Omega

/-!
# Certified binary search for exact integer parameter budgets

By Dom the Developer.

This constructs parameters for the declared cost model. It does not factor N.
The query bound counts capacity predicates, not the bit cost of integer roots.
-/

namespace Research.CompressionSearch

open Research.CompressionIntegerBoundary

structure SearchResult where
  value : Nat
  queries : Nat
  deriving Repr, DecidableEq

/-- Binary search with its actual number of midpoint predicate evaluations. -/
def search (f : Nat → Nat) (N lo hi : Nat) : SearchResult :=
  if hi ≤ lo + 1 then ⟨hi, 0⟩
  else
    let mid := (lo + hi) / 2
    if N ≤ f mid then
      let s := search f N lo mid
      ⟨s.value, s.queries + 1⟩
    else
      let s := search f N mid hi
      ⟨s.value, s.queries + 1⟩
termination_by hi - lo
decreasing_by all_goals omega

theorem search_correct (f : Nat → Nat) (hf : Monotone f)
    (N lo hi : Nat) (hlo : f lo < N) (hhi : N ≤ f hi) :
    N ≤ f (search f N lo hi).value ∧
      ∀ t, N ≤ f t → (search f N lo hi).value ≤ t := by
  fun_induction search f N lo hi with
  | case1 lo hi hgap =>
    change N ≤ f hi ∧ ∀ t, N ≤ f t → hi ≤ t
    refine ⟨hhi, ?_⟩
    intro t ht
    by_contra small
    have htlo : t ≤ lo := by omega
    have hmono := hf htlo
    omega
  | case2 lo hi hgap mid hmid s ih => exact ih hlo hmid
  | case3 lo hi hgap mid hmid s ih => exact ih (Nat.lt_of_not_ge hmid) hhi

/-- Width at most 2^k needs at most k midpoint capacity queries. -/
theorem search_queries_le (f : Nat → Nat) (N lo hi k : Nat)
    (hwidth : hi - lo ≤ 2 ^ k) : (search f N lo hi).queries ≤ k := by
  induction k generalizing lo hi with
  | zero =>
    have hstop : hi ≤ lo + 1 := by
      simp only [Nat.pow_zero] at hwidth
      omega
    simp [search, hstop]
  | succ k ih =>
    rw [search]
    split
    · simp
    · rename_i hgap
      dsimp only
      have hl : (lo + hi) / 2 - lo ≤ 2 ^ k := by
        rw [Nat.pow_succ] at hwidth
        omega
      have hr : hi - (lo + hi) / 2 ≤ 2 ^ k := by
        rw [Nat.pow_succ] at hwidth
        omega
      split
      · exact Nat.add_le_add_right (ih _ _ hl) 1
      · exact Nat.add_le_add_right (ih _ _ hr) 1

@[simp] theorem capacity_zero (u v : Nat) : capacity u v 0 = 0 := by
  simp [capacity]

theorem capacity_monotone {u v : Nat} (hu : u ≠ 0) : Monotone (capacity u v) :=
  fun _ _ h => capacity_mono hu h

/-- The input itself is a finite upper budget, including the zero-input case. -/
theorem capacity_self {u : Nat} (hu : u ≠ 0) (v N : Nat) : N ≤ capacity u v N := by
  by_cases hN : N = 0
  · simp [hN]
  · have hfamily : 1 ≤ familyLimit u v N := familyLimit_pos hu (Nat.pos_of_ne_zero hN)
    calc
      N ≤ N ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) N
      _ = N ^ 4 * 1 := by simp
      _ ≤ N ^ 4 * familyLimit u v N := Nat.mul_le_mul_left _ hfamily

/-- Executable search with a proved finite bracket and an explicit zero case. -/
def budgetSearch (u v N : Nat) : SearchResult :=
  if N = 0 then ⟨0, 0⟩ else search (capacity u v) N 0 N

@[simp] theorem budgetSearch_zero (u v : Nat) : budgetSearch u v 0 = ⟨0, 0⟩ := by
  simp [budgetSearch]

theorem budgetSearch_correct {u : Nat} (hu : u ≠ 0) (v N : Nat) :
    N ≤ capacity u v (budgetSearch u v N).value ∧
      ∀ t, N ≤ capacity u v t → (budgetSearch u v N).value ≤ t := by
  by_cases hN : N = 0
  · simp [hN]
  · simp only [budgetSearch, ite_eq_right hN]
    exact search_correct (capacity u v) (capacity_monotone hu) N 0 N
      (by simpa only [capacity_zero] using Nat.pos_of_ne_zero hN)
      (capacity_self hu v N)

theorem budgetSearch_pos {u v N : Nat} (hu : u ≠ 0) (hN : 0 < N) :
    0 < (budgetSearch u v N).value := by
  have cover := (budgetSearch_correct hu v N).1
  by_contra h
  have hz : (budgetSearch u v N).value = 0 := by omega
  rw [hz, capacity_zero] at cover
  omega

/-- Counts midpoint capacity predicates only, excluding their arithmetic cost. -/
theorem budgetSearch_queries_le (u v N k : Nat) (hN : N ≤ 2 ^ k) :
    (budgetSearch u v N).queries ≤ k := by
  by_cases hz : N = 0
  · simp [hz]
  · simp only [budgetSearch, ite_eq_right hz]
    exact search_queries_le (capacity u v) N 0 N k (by simpa using hN)

/-- A complete exact integer parameter schedule, together with search queries. -/
structure RationalSchedule where
  budget : Nat
  family : Nat
  baby : Nat
  queries : Nat
  deriving Repr, DecidableEq

def construct (u v N : Nat) : RationalSchedule :=
  let found := budgetSearch u v N
  ⟨found.value, familyLimit u v found.value, found.value, found.queries⟩

theorem construct_feasible {u : Nat} (hu : u ≠ 0) (v N : Nat) :
    Budget u v N (construct u v N).family (construct u v N).baby
      (construct u v N).budget :=
  capacity_schedule_feasible hu (budgetSearch_correct hu v N).1

/-- Global minimum common budget among all integer family and baby parameters. -/
theorem construct_minimal {u v N r B t : Nat} (hu : u ≠ 0)
    (h : Budget u v N r B t) : (construct u v N).budget ≤ t :=
  (budgetSearch_correct hu v N).2 t (budget_le_capacity hu h)

theorem construct_feasible_iff {u : Nat} (hu : u ≠ 0) (v N t : Nat) :
    (∃ r B, Budget u v N r B t) ↔ (construct u v N).budget ≤ t := by
  constructor
  · rintro ⟨r, B, h⟩
    exact construct_minimal hu h
  · intro h
    apply (feasible_iff_capacity hu).mpr
    exact (budgetSearch_correct hu v N).1.trans (capacity_mono hu h)

theorem construct_positive {u v N : Nat} (hu : u ≠ 0) (hN : 0 < N) :
    0 < (construct u v N).budget ∧ 0 < (construct u v N).family ∧
      0 < (construct u v N).baby := by
  have ht := budgetSearch_pos (v := v) hu hN
  exact ⟨ht, familyLimit_pos hu ht, ht⟩

/-- The preceding budget fails even after maximizing its family parameter. -/
theorem construct_predecessor_fails {u v N : Nat} (hu : u ≠ 0) (hN : 0 < N) :
    capacity u v ((construct u v N).budget - 1) < N := by
  change capacity u v ((budgetSearch u v N).value - 1) < N
  by_contra h
  have smaller := (budgetSearch_correct hu v N).2 _ (Nat.le_of_not_gt h)
  have positive := budgetSearch_pos (v := v) hu hN
  omega

/-- The general search recovers the exact-power optimum without a search hint. -/
theorem construct_exact_power_budget {u : Nat} (hu : u ≠ 0) (v k : Nat) :
    (construct u v (k ^ (4 * u + v))).budget = k ^ u := by
  apply le_antisymm
  · exact construct_minimal hu (power_schedule_feasible k u v)
  · exact power_schedule_optimal (Nat.pos_of_ne_zero hu)
      (construct_feasible hu v (k ^ (4 * u + v)))

theorem construct_queries_le (u v N k : Nat) (hN : N ≤ 2 ^ k) :
    (construct u v N).queries ≤ k := budgetSearch_queries_le u v N k hN

end Research.CompressionSearch

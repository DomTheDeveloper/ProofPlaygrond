import ExhaustiveModel
import ModelLowerBound
import ModelUpperBound
import FiniteOptimality
import SmallLookupCoverage

set_option autoImplicit false

/-!
# Main statements: exhaustive coverage, all-width optimum, bounded lookup

Byline: Dom the Developer

The representation model and lookup-tree model have different costs.
No statement below claims fast uniform construction of factor-dependent labels
from N. The bounded lookup retains its precomputed factor table explicitly.
-/

namespace MainResults
open ExhaustiveModel ModelLowerBound ModelUpperBound GeneralOptimality

theorem every_construction_covered {n : Nat} (S : System n) :
    S ∈ allSystems n := all_systems_complete S

theorem hamming_eq_differing_length {n : Nat} (u v : Word n) :
    FiniteOptimality.hamming u v = (differing u v).length := by
  have he : (fun i : Fin n => u i != v i) =
      (fun i : Fin n => decide (u i ≠ v i)) := by
    funext i
    cases u i <;> cases v i <;> rfl
  simp only [FiniteOptimality.hamming, differing, List.countP_eq_length_filter, he]

theorem predicted_eq_optimal_cost {n : Nat} (u v : Word n) :
    FiniteOptimality.predictedCost u v =
      optimalCost (differing u v).length (common u v).length := by
  rw [FiniteOptimality.predictedCost, hamming_eq_differing_length,
    common_length_eq_width_sub_differing]
  rfl

/-- The finite-data pattern holds for every width, with a matching
construction and a bound over every arbitrary table system. -/
theorem optimal_pattern_all_widths {n : Nat} (u v : Word n) (hne : u ≠ v) :
    FiniteOptimality.OptimalCost u v (FiniteOptimality.predictedCost u v) := by
  rw [predicted_eq_optimal_cost]
  constructor
  · intro S hS
    exact universal_table_lower_bound S u v hS
  · exact exists_optimal_system u v hne

/-- Public output convention: larger factor first. -/
def factorsBelow256 (N : Nat) : Nat × Nat :=
  let pq := SmallLookup.eval SmallLookupExamples.tree8 N
  (pq.2, pq.1)

/-- N-only lookup covers every prime product below 256, including squares.
The offline factor constants remain part of the construction. -/
theorem factors_below_256_correct (p q : Nat)
    (hp : SmallLookupCoverage.IsPrime p) (hq : SmallLookupCoverage.IsPrime q)
    (horder : q ≤ p) (hbound : p * q < 256) :
    factorsBelow256 (p * q) = (p, q) := by
  have h := SmallLookupCoverage.eval_prime_product8 q p hq hp horder
    (by simpa [Nat.mul_comm] using hbound)
  simpa [factorsBelow256, Nat.mul_comm] using congrArg (fun pq : Nat × Nat => (pq.2, pq.1)) h

theorem example15_factors : factorsBelow256 15 = (5, 3) := by decide
theorem example249_factors : factorsBelow256 249 = (83, 3) := by decide

theorem actual_queries_bounded_3 (N : Nat) :
    SmallLookup.evalSteps SmallLookupExamples.tree3 N ≤ 1 := by
  have h := SmallLookup.eval_steps_le_depth SmallLookupExamples.tree3 N
  simpa [SmallLookupExamples.depth3] using h

theorem some_input_requires_1_queries_at_width_3 (t : SmallLookup.Tree)
    (hc : SmallLookup.Correct t SmallLookupExamples.samples3) :
    ∃ sample ∈ SmallLookupExamples.samples3, 1 ≤ SmallLookup.evalSteps t sample.1 := by
  obtain ⟨sample, hs, hcost⟩ := SmallLookup.online_query_lower_bound t
    SmallLookupExamples.samples3 hc SmallLookupExamples.distinctOutputs3
    0 (by decide)
  exact ⟨sample, hs, by omega⟩

theorem actual_queries_bounded_4 (N : Nat) :
    SmallLookup.evalSteps SmallLookupExamples.tree4 N ≤ 3 := by
  have h := SmallLookup.eval_steps_le_depth SmallLookupExamples.tree4 N
  simpa [SmallLookupExamples.depth4] using h

theorem some_input_requires_3_queries_at_width_4 (t : SmallLookup.Tree)
    (hc : SmallLookup.Correct t SmallLookupExamples.samples4) :
    ∃ sample ∈ SmallLookupExamples.samples4, 3 ≤ SmallLookup.evalSteps t sample.1 := by
  obtain ⟨sample, hs, hcost⟩ := SmallLookup.online_query_lower_bound t
    SmallLookupExamples.samples4 hc SmallLookupExamples.distinctOutputs4
    2 (by decide)
  exact ⟨sample, hs, by omega⟩

theorem actual_queries_bounded_5 (N : Nat) :
    SmallLookup.evalSteps SmallLookupExamples.tree5 N ≤ 4 := by
  have h := SmallLookup.eval_steps_le_depth SmallLookupExamples.tree5 N
  simpa [SmallLookupExamples.depth5] using h

theorem some_input_requires_4_queries_at_width_5 (t : SmallLookup.Tree)
    (hc : SmallLookup.Correct t SmallLookupExamples.samples5) :
    ∃ sample ∈ SmallLookupExamples.samples5, 4 ≤ SmallLookup.evalSteps t sample.1 := by
  obtain ⟨sample, hs, hcost⟩ := SmallLookup.online_query_lower_bound t
    SmallLookupExamples.samples5 hc SmallLookupExamples.distinctOutputs5
    3 (by decide)
  exact ⟨sample, hs, by omega⟩

theorem actual_queries_bounded_6 (N : Nat) :
    SmallLookup.evalSteps SmallLookupExamples.tree6 N ≤ 5 := by
  have h := SmallLookup.eval_steps_le_depth SmallLookupExamples.tree6 N
  simpa [SmallLookupExamples.depth6] using h

theorem some_input_requires_5_queries_at_width_6 (t : SmallLookup.Tree)
    (hc : SmallLookup.Correct t SmallLookupExamples.samples6) :
    ∃ sample ∈ SmallLookupExamples.samples6, 5 ≤ SmallLookup.evalSteps t sample.1 := by
  obtain ⟨sample, hs, hcost⟩ := SmallLookup.online_query_lower_bound t
    SmallLookupExamples.samples6 hc SmallLookupExamples.distinctOutputs6
    4 (by decide)
  exact ⟨sample, hs, by omega⟩

theorem actual_queries_bounded_7 (N : Nat) :
    SmallLookup.evalSteps SmallLookupExamples.tree7 N ≤ 6 := by
  have h := SmallLookup.eval_steps_le_depth SmallLookupExamples.tree7 N
  simpa [SmallLookupExamples.depth7] using h

theorem some_input_requires_6_queries_at_width_7 (t : SmallLookup.Tree)
    (hc : SmallLookup.Correct t SmallLookupExamples.samples7) :
    ∃ sample ∈ SmallLookupExamples.samples7, 6 ≤ SmallLookup.evalSteps t sample.1 := by
  obtain ⟨sample, hs, hcost⟩ := SmallLookup.online_query_lower_bound t
    SmallLookupExamples.samples7 hc SmallLookupExamples.distinctOutputs7
    5 (by decide)
  exact ⟨sample, hs, by omega⟩

theorem actual_queries_bounded_8 (N : Nat) :
    SmallLookup.evalSteps SmallLookupExamples.tree8 N ≤ 7 := by
  have h := SmallLookup.eval_steps_le_depth SmallLookupExamples.tree8 N
  simpa [SmallLookupExamples.depth8] using h

theorem some_input_requires_7_queries_at_width_8 (t : SmallLookup.Tree)
    (hc : SmallLookup.Correct t SmallLookupExamples.samples8) :
    ∃ sample ∈ SmallLookupExamples.samples8, 7 ≤ SmallLookup.evalSteps t sample.1 := by
  obtain ⟨sample, hs, hcost⟩ := SmallLookup.online_query_lower_bound t
    SmallLookupExamples.samples8 hc SmallLookupExamples.distinctOutputs8
    6 (by decide)
  exact ⟨sample, hs, by omega⟩

end MainResults

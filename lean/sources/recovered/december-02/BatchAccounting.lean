import UniformBudget

/-!
# Reusable preprocessing with heterogeneous query costs

All fields are declared natural-valued charges in one common unit. A single
build charge is appropriate only when one index really can serve every query
in the batch. This module does not prove that reuse premise for an application.
The average bound is expressed by multiplication, avoiding rounded Nat division.
-/

namespace BatchAccounting

structure QueryCost where
  setup : Nat
  selection : Nat
  online : Nat
  verification : Nat

def QueryCost.total (query : QueryCost) : Nat :=
  query.setup + query.selection + query.online + query.verification

def batchTotal (build : Nat) (queries : List QueryCost) : Nat :=
  build + (queries.map QueryCost.total).sum

/-- Every included query must satisfy the same full per-query cap. -/
theorem heterogeneous_batch_bound (build cap : Nat) (queries : List QueryCost)
    (uniform : ∀ query ∈ queries, query.total ≤ cap) :
    batchTotal build queries ≤ build + queries.length * cap := by
  have capped : ∀ cost ∈ queries.map QueryCost.total, cost ≤ cap := by
    intro cost member
    rcases List.mem_map.mp member with ⟨query, present, rfl⟩
    exact uniform query present
  have bound := UniformBudget.stage_sum_le_uniform_cap
    (queries.map QueryCost.total) cap capped
  simpa [batchTotal] using Nat.add_le_add_left bound build

/-- For a nonempty batch this is an exact rational-average budget, with the
build contribution retained. It remains a valid inequality for an empty batch. -/
theorem amortized_budget_with_build (build cap buildAllowance : Nat)
    (queries : List QueryCost)
    (uniform : ∀ query ∈ queries, query.total ≤ cap)
    (buildCovered : build ≤ queries.length * buildAllowance) :
    batchTotal build queries ≤ queries.length * (cap + buildAllowance) := by
  have bound := heterogeneous_batch_bound build cap queries uniform
  calc
    batchTotal build queries ≤ build + queries.length * cap := bound
    _ ≤ queries.length * buildAllowance + queries.length * cap :=
      Nat.add_le_add_right buildCovered _
    _ = queries.length * (cap + buildAllowance) := by
      rw [Nat.mul_add]
      exact Nat.add_comm _ _

/-- Splitting one reusable batch into prefixes does not pay its build twice. -/
theorem append_charges_build_once (build : Nat) (left right : List QueryCost) :
    batchTotal build (left ++ right) =
      batchTotal build left + (right.map QueryCost.total).sum := by
  have sumAppend : ∀ xs ys : List Nat, (xs ++ ys).sum = xs.sum + ys.sum := by
    intro xs ys
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_assoc]
  simp only [batchTotal, List.map_append, sumAppend, Nat.add_assoc]

/-- A valid amortized claim need not be a valid first-answer claim. -/
theorem average_budget_does_not_bound_first_answer :
    let query : QueryCost := ⟨1, 1, 7, 1⟩
    let queries := List.replicate 100 query
    batchTotal 1000 queries ≤ queries.length * 20 ∧
      20 < batchTotal 1000 [query] := by
  decide

end BatchAccounting

#print axioms BatchAccounting.heterogeneous_batch_bound
#print axioms BatchAccounting.amortized_budget_with_build
#print axioms BatchAccounting.append_charges_build_once
#print axioms BatchAccounting.average_budget_does_not_bound_first_answer

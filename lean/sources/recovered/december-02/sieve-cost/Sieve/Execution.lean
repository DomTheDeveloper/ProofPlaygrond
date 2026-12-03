import Sieve.Bridge

/-!
# Candidate traces, loop interchange, and preprocessing accounting

These executable semantics charge one unit per Boolean predicate invocation.
They do not model arithmetic bit cost, allocation, compiler optimization, or
elapsed time. The final arithmetic lemmas apply only to costs in common units.
-/

namespace CertifiedSieve.Execution

def traceCost {α : Type} : List (α → Bool) → α → Nat
  | [], _ => 0
  | p :: ps, x => 1 + if p x then traceCost ps x else 0

def candidate {α : Type} : List (α → Bool) → α → Bool × Nat
  | [], _ => (true, 0)
  | p :: ps, x =>
      if p x then
        let next := candidate ps x
        (next.1, 1 + next.2)
      else (false, 1)

def rowPipeline {α : Type} (tests : List (α → Bool)) : List α → List α × Nat
  | [] => ([], 0)
  | x :: xs =>
      let one := candidate tests x
      let rest := rowPipeline tests xs
      (if one.1 then x :: rest.1 else rest.1, one.2 + rest.2)

theorem candidate_spec {α : Type} (tests : List (α → Bool)) (x : α) :
    candidate tests x = (keepAll tests x, traceCost tests x) := by
  induction tests with
  | nil => rfl
  | cons p ps ih => cases hp : p x <;> simp [candidate, traceCost, keepAll, hp, ih]

theorem traceCost_le_length {α : Type} (tests : List (α → Bool)) (x : α) :
    traceCost tests x ≤ tests.length := by
  induction tests with
  | nil => simp [traceCost]
  | cons p ps ih => cases hp : p x <;> simp [traceCost, hp] <;> omega

theorem traceCost_append_of_accept {α : Type}
    (leading suffix : List (α → Bool)) (x : α) (passes : Accept leading x) :
    traceCost (leading ++ suffix) x = leading.length + traceCost suffix x := by
  induction leading with
  | nil => simp [traceCost]
  | cons p ps ih =>
    have hp := (accept_cons p ps x).mp passes
    simp [traceCost, hp.1, ih hp.2, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem traceCost_eq_length_of_accept {α : Type}
    (tests : List (α → Bool)) (x : α) (passes : Accept tests x) :
    traceCost tests x = tests.length := by
  simpa [traceCost] using traceCost_append_of_accept tests [] x passes

theorem traceCost_first_rejection {α : Type}
    (leading suffix : List (α → Bool)) (reject : α → Bool) (x : α)
    (passes : Accept leading x) (fails : reject x = false) :
    traceCost (leading ++ reject :: suffix) x = leading.length + 1 := by
  rw [traceCost_append_of_accept leading (reject :: suffix) x passes]
  simp [traceCost, fails]

theorem sum_one_add {α : Type} (f : α → Nat) (xs : List α) :
    (xs.map (fun x => 1 + f x)).sum = xs.length + (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem sum_if_filter {α : Type} (p : α → Bool) (f : α → Nat) (xs : List α) :
    (xs.map (fun x => if p x then f x else 0)).sum = ((xs.filter p).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases hp : p x <;> simp [hp, ih]

theorem pipeline_work_eq_trace_sum {α : Type}
    (tests : List (α → Bool)) (xs : List α) :
    (Cost.pipeline tests xs).2 = (xs.map (traceCost tests)).sum := by
  induction tests generalizing xs with
  | nil =>
    change 0 = (xs.map (fun _ => (0 : Nat))).sum
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa only [List.map_cons, List.sum_cons, Nat.zero_add] using ih
  | cons p ps ih =>
    rw [Cost.pipeline_cons]
    simp only [Prod.snd, ih, traceCost]
    rw [sum_one_add, sum_if_filter]

theorem rowPipeline_spec {α : Type} (tests : List (α → Bool)) (xs : List α) :
    rowPipeline tests xs = (run tests xs, (xs.map (traceCost tests)).sum) := by
  induction xs with
  | nil => simp [rowPipeline, run]
  | cons x xs ih =>
    cases hp : keepAll tests x <;> simp [rowPipeline, candidate_spec, run, ih, hp]

theorem rowPipeline_eq_columnPipeline {α : Type}
    (tests : List (α → Bool)) (xs : List α) :
    rowPipeline tests xs = Cost.pipeline tests xs := by
  rw [rowPipeline_spec]
  apply Prod.ext
  · exact (Bridge.pipeline_result_eq_run tests xs).symm
  · exact (pipeline_work_eq_trace_sum tests xs).symm

/-- Logical redundancy alone does not justify deleting an early pass cheaply. -/
theorem deleting_early_redundant_can_increase_work :
    Cost.pipeline
      [(fun x : Nat => x == 0), (fun _ => true), (fun _ => true), (fun x => x == 0)]
      [0, 1, 2] = ([0], 6) ∧
    Cost.pipeline
      [(fun _ : Nat => true), (fun _ => true), (fun x => x == 0)]
      [0, 1, 2] = ([0], 9) := by
  decide

def totalCost (setup uses perUse : Nat) : Nat := setup + uses * perUse

theorem amortized_break_even_iff (setup uses original optimized saved : Nat)
    (saving : original = optimized + saved) :
    totalCost setup uses optimized ≤ totalCost 0 uses original ↔ setup ≤ uses * saved := by
  simp only [totalCost, Nat.zero_add, saving, Nat.mul_add]
  omega

theorem amortized_strict_improvement_iff (setup uses original optimized saved : Nat)
    (saving : original = optimized + saved) :
    totalCost setup uses optimized < totalCost 0 uses original ↔ setup < uses * saved := by
  simp only [totalCost, Nat.zero_add, saving, Nat.mul_add]
  omega

theorem no_saving_cannot_repay_positive_setup (setup uses perUse : Nat)
    (positive : 0 < setup) :
    totalCost 0 uses perUse < totalCost setup uses perUse := by
  simp only [totalCost, Nat.zero_add]
  omega

end CertifiedSieve.Execution

#print axioms CertifiedSieve.Execution.candidate_spec
#print axioms CertifiedSieve.Execution.traceCost_le_length
#print axioms CertifiedSieve.Execution.traceCost_append_of_accept
#print axioms CertifiedSieve.Execution.traceCost_eq_length_of_accept
#print axioms CertifiedSieve.Execution.traceCost_first_rejection
#print axioms CertifiedSieve.Execution.sum_one_add
#print axioms CertifiedSieve.Execution.sum_if_filter
#print axioms CertifiedSieve.Execution.pipeline_work_eq_trace_sum
#print axioms CertifiedSieve.Execution.rowPipeline_spec
#print axioms CertifiedSieve.Execution.rowPipeline_eq_columnPipeline
#print axioms CertifiedSieve.Execution.deleting_early_redundant_can_increase_work
#print axioms CertifiedSieve.Execution.amortized_break_even_iff
#print axioms CertifiedSieve.Execution.amortized_strict_improvement_iff
#print axioms CertifiedSieve.Execution.no_saving_cannot_repay_positive_setup

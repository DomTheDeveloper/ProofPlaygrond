import CoverageContracts

/-!
# Generic sequential filtering with an explicit predicate-call ledger

Each filter stage charges one modeled predicate-call event per occurrence in
that stage's current input list. The final first-match checker is the counted
evaluator from `CoverageContracts`. Candidate occurrences, including duplicates,
are retained or dropped in their original order.

These charges are the specified event model, not measured time or bit cost.
Candidate generation, filter construction, predicate internals, allocation,
counter arithmetic and machine execution need separate cost refinements.
No coverage guarantee is obtained unless the supplied candidate list already
contains a valid record and the filters preserve its valid records.
-/

namespace PipelineContracts

def pipeline : List (α → Bool) → List α → List α
  | [], candidates => candidates
  | keep :: rest, candidates => pipeline rest (candidates.filter keep)

def countedPipeline : List (α → Bool) → List α → List α × Nat
  | [], candidates => (candidates, 0)
  | keep :: rest, candidates =>
      let next := countedPipeline rest (candidates.filter keep)
      (next.1, candidates.length + next.2)

def countedSearch (filters : List (α → Bool)) (good : α → Bool)
    (candidates : List α) : Option α × Nat :=
  let filtered := countedPipeline filters candidates
  let checked := CoverageContracts.counted good filtered.1
  (checked.1, filtered.2 + checked.2)

theorem countedPipeline_value (filters : List (α → Bool)) (candidates : List α) :
    (countedPipeline filters candidates).1 = pipeline filters candidates := by
  induction filters generalizing candidates with
  | nil => rfl
  | cons keep rest ih => simp [countedPipeline, pipeline, ih]

theorem pipeline_length_le (filters : List (α → Bool)) (candidates : List α) :
    (pipeline filters candidates).length ≤ candidates.length := by
  induction filters generalizing candidates with
  | nil => exact Nat.le_refl _
  | cons keep rest ih =>
      exact Nat.le_trans (ih (candidates.filter keep))
        (List.length_filter_le keep candidates)

theorem filter_calls_bound (filters : List (α → Bool)) (candidates : List α) :
    (countedPipeline filters candidates).2 ≤ candidates.length * filters.length := by
  induction filters generalizing candidates with
  | nil => simp [countedPipeline]
  | cons keep rest ih =>
      have multiplied := Nat.mul_le_mul_right rest.length
        (List.length_filter_le keep candidates)
      have tailBound := Nat.le_trans (ih (candidates.filter keep)) multiplied
      change candidates.length + (countedPipeline rest (candidates.filter keep)).2 ≤
        candidates.length * (rest.length + 1)
      rw [Nat.mul_add, Nat.mul_one]
      calc
        candidates.length + (countedPipeline rest (candidates.filter keep)).2 ≤
            candidates.length + candidates.length * rest.length :=
          Nat.add_le_add_left tailBound candidates.length
        _ = candidates.length * rest.length + candidates.length := Nat.add_comm _ _

theorem preserves_exact_valid_list (filters : List (α → Bool))
    (good : α → Bool) (candidates : List α)
    (preserves : ∀ keep ∈ filters, CoverageContracts.Preserves good keep candidates) :
    (pipeline filters candidates).filter good = candidates.filter good := by
  induction filters generalizing candidates with
  | nil => rfl
  | cons keep rest ih =>
      have head := preserves keep List.mem_cons_self
      have tail : ∀ f ∈ rest,
          CoverageContracts.Preserves good f (candidates.filter keep) := by
        intro f member x inFiltered valid
        exact preserves f (List.mem_cons_of_mem keep member) x
          (List.mem_filter.mp inFiltered).1 valid
      calc
        (pipeline (keep :: rest) candidates).filter good =
            (candidates.filter keep).filter good := ih (candidates.filter keep) tail
        _ = candidates.filter good :=
          CoverageContracts.filter_preserves_exact_valid_list good keep candidates head

theorem preserves_search (filters : List (α → Bool))
    (good : α → Bool) (candidates : List α)
    (preserves : ∀ keep ∈ filters, CoverageContracts.Preserves good keep candidates) :
    CoverageContracts.search good (pipeline filters candidates) =
      CoverageContracts.search good candidates := by
  induction filters generalizing candidates with
  | nil => rfl
  | cons keep rest ih =>
      have head := preserves keep List.mem_cons_self
      have tail : ∀ f ∈ rest,
          CoverageContracts.Preserves good f (candidates.filter keep) := by
        intro f member x inFiltered valid
        exact preserves f (List.mem_cons_of_mem keep member) x
          (List.mem_filter.mp inFiltered).1 valid
      calc
        CoverageContracts.search good (pipeline (keep :: rest) candidates) =
            CoverageContracts.search good (candidates.filter keep) :=
          ih (candidates.filter keep) tail
        _ = CoverageContracts.search good candidates :=
          CoverageContracts.filtered_search_eq good keep candidates head

theorem countedSearch_value (filters : List (α → Bool)) (good : α → Bool)
    (candidates : List α) :
    (countedSearch filters good candidates).1 =
      CoverageContracts.search good (pipeline filters candidates) := by
  simp only [countedSearch, CoverageContracts.counted_value, countedPipeline_value]

theorem total_calls_bound (filters : List (α → Bool)) (good : α → Bool)
    (candidates : List α) :
    (countedSearch filters good candidates).2 ≤
      candidates.length * (filters.length + 1) := by
  have filterBound := filter_calls_bound filters candidates
  have checkerBound := CoverageContracts.counted_calls_le good
    (countedPipeline filters candidates).1
  rw [countedPipeline_value] at checkerBound
  have checkerInitialBound := Nat.le_trans checkerBound
    (pipeline_length_le filters candidates)
  simpa only [countedSearch, countedPipeline_value, Nat.mul_add, Nat.mul_one] using
    Nat.add_le_add filterBound checkerInitialBound

/-- The total predicate-call model includes the filter stages and final checker.
Coverage and preservation remain explicit hypotheses. -/
theorem pipeline_contract (filters : List (α → Bool)) (good : α → Bool)
    (candidates : List α)
    (preserves : ∀ keep ∈ filters, CoverageContracts.Preserves good keep candidates)
    (coverage : CoverageContracts.Covers good candidates) :
    ∃ x ∈ candidates,
      (countedSearch filters good candidates).1 = some x ∧ good x = true ∧
      (countedSearch filters good candidates).2 ≤
        candidates.length * (filters.length + 1) := by
  rcases (CoverageContracts.search_complete_iff good candidates).mpr coverage with
    ⟨x, found⟩
  have sound := CoverageContracts.search_some_sound good candidates x found
  refine ⟨x, sound.1, ?_, sound.2, total_calls_bound filters good candidates⟩
  rw [countedSearch_value, preserves_search filters good candidates preserves]
  exact found

end PipelineContracts

#print axioms PipelineContracts.countedPipeline_value
#print axioms PipelineContracts.pipeline_length_le
#print axioms PipelineContracts.filter_calls_bound
#print axioms PipelineContracts.preserves_exact_valid_list
#print axioms PipelineContracts.preserves_search
#print axioms PipelineContracts.countedSearch_value
#print axioms PipelineContracts.total_calls_bound
#print axioms PipelineContracts.pipeline_contract

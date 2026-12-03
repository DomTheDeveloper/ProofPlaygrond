import RSA.GeneralizedSieve

/-!
# Predicate-application cost of a finite sieve

The executable `pass` increments its counter once at each invocation of the
supplied Boolean predicate. A `pipeline` passes only surviving candidates to the
next test. The proofs identify the retained lists with `GeneralizedSieve.run`
and bound the counter by the number of tests times the initial domain length.

This is an explicit unit-cost model for predicate applications. Each supplied
`keep` function is opaque: its internal computation, arithmetic bit complexity,
allocation, proof construction, and elapsed machine time are not counted.
In particular, a supplied predicate may itself contain several tests. The
results concern this finite evaluation procedure, not the cost of constructing
a complete candidate domain or a bound for any arithmetic search problem.
-/

namespace RSA.PredicateCost

open RSA.GeneralizedSieve

universe u

/-- An instrumented finite result and its number of predicate applications. -/
structure Result (α : Type u) where
  output : List α
  calls : Nat

variable {α : Type u} {Good : α → Prop}

/-- One Boolean invocation per input occurrence, with the charge at its call site. -/
def pass (f : CertifiedFilter Good) : List α → Result α
  | [] => ⟨[], 0⟩
  | x :: xs =>
    if f.keep x then
      let tail := pass f xs
      ⟨x :: tail.output, tail.calls + 1⟩
    else
      let tail := pass f xs
      ⟨tail.output, tail.calls + 1⟩

theorem pass_output (f : CertifiedFilter Good) (candidates : List α) :
    (pass f candidates).output = run f candidates := by
  induction candidates with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f.keep x <;> simp [pass, run, hx, ih]

theorem pass_calls (f : CertifiedFilter Good) (candidates : List α) :
    (pass f candidates).calls = candidates.length := by
  induction candidates with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f.keep x <;> simp [pass, hx, ih]

/-- Each successive pass receives the preceding pass's survivors. -/
def pipeline : List (CertifiedFilter Good) → List α → Result α
  | [], candidates => ⟨candidates, 0⟩
  | f :: fs, candidates =>
    let first := pass f candidates
    let rest := pipeline fs first.output
    ⟨rest.output, first.calls + rest.calls⟩

theorem pipeline_nil_output (candidates : List α) :
    (pipeline ([] : List (CertifiedFilter Good)) candidates).output = candidates := rfl

theorem pipeline_nil_calls (candidates : List α) :
    (pipeline ([] : List (CertifiedFilter Good)) candidates).calls = 0 := rfl

theorem pipeline_output_cons (f : CertifiedFilter Good)
    (filters : List (CertifiedFilter Good)) (candidates : List α) :
    (pipeline (f :: filters) candidates).output =
      (pipeline filters (run f candidates)).output := by
  simp only [pipeline, pass_output]

/-- Exact accounting: the initial pass plus the remaining passes on survivors. -/
theorem pipeline_calls_cons (f : CertifiedFilter Good)
    (filters : List (CertifiedFilter Good)) (candidates : List α) :
    (pipeline (f :: filters) candidates).calls =
      candidates.length + (pipeline filters (run f candidates)).calls := by
  simp only [pipeline, pass_output, pass_calls]

theorem pipeline_output (filters : List (CertifiedFilter Good))
    (candidates : List α) :
    (pipeline filters candidates).output = run (allFilters filters) candidates := by
  induction filters generalizing candidates with
  | nil => simp [pipeline, allFilters, run_acceptAll]
  | cons f fs ih =>
    rw [pipeline_output_cons, ih]
    exact run_and f (allFilters fs) candidates

/-- The instrumented procedure retains every genuine solution in its input. -/
theorem pipeline_preserves (filters : List (CertifiedFilter Good))
    (candidates : List α) (x : α) (hx : x ∈ candidates) (hg : Good x) :
    x ∈ (pipeline filters candidates).output := by
  rw [pipeline_output]
  exact run_preserves (allFilters filters) candidates x hx hg

theorem pipeline_complete (filters : List (CertifiedFilter Good))
    (candidates : List α) (complete : Complete Good candidates) :
    Complete Good (pipeline filters candidates).output := by
  rw [pipeline_output]
  exact run_complete (allFilters filters) candidates complete

/-- No pass has more survivors than the initial domain has occurrences. -/
theorem pipeline_calls_le (filters : List (CertifiedFilter Good))
    (candidates : List α) :
    (pipeline filters candidates).calls ≤ filters.length * candidates.length := by
  induction filters generalizing candidates with
  | nil => simp [pipeline]
  | cons f fs ih =>
    calc
      (pipeline (f :: fs) candidates).calls =
          candidates.length + (pipeline fs (run f candidates)).calls :=
        pipeline_calls_cons f fs candidates
      _ ≤ candidates.length + fs.length * (run f candidates).length :=
        Nat.add_le_add_left (ih (run f candidates)) candidates.length
      _ ≤ candidates.length + fs.length * candidates.length :=
        Nat.add_le_add_left
          (Nat.mul_le_mul_left fs.length (run_length_le f candidates)) candidates.length
      _ = (f :: fs).length * candidates.length := by
        simp [Nat.add_mul, Nat.add_comm]

/-- Permuting the supplied tests preserves the full output list. -/
theorem pipeline_output_perm (left right : List (CertifiedFilter Good))
    (permutation : left.Perm right) (candidates : List α) :
    (pipeline left candidates).output = (pipeline right candidates).output := by
  simp only [pipeline_output]
  exact run_allFilters_perm left right permutation candidates

/-- For two tests, only the first test's survivor count affects this unit cost. -/
theorem pipeline_two_calls (f g : CertifiedFilter Good) (candidates : List α) :
    (pipeline [f, g] candidates).calls =
      candidates.length + (run f candidates).length := by
  simp [pipeline_calls_cons, pipeline_nil_calls]

theorem pipeline_two_calls_le_iff (f g : CertifiedFilter Good)
    (candidates : List α) :
    (pipeline [f, g] candidates).calls ≤ (pipeline [g, f] candidates).calls ↔
      (run f candidates).length ≤ (run g candidates).length := by
  rw [pipeline_two_calls, pipeline_two_calls]
  exact Nat.add_le_add_iff_left

/-! A small, fully reduced finite example separates output invariance from cost. -/

def zeroOnly : CertifiedFilter (fun x : Nat => x = 0) where
  keep x := x == 0
  preserves x hx := by subst x; rfl

def atMostOne : CertifiedFilter (fun x : Nat => x = 0) where
  keep x := decide (x ≤ 1)
  preserves x hx := by subst x; rfl

/-- Two sound filters give the same survivor but make four versus five calls. -/
theorem order_changes_calls :
    (pipeline [zeroOnly, atMostOne] [0, 1, 2]).output = [0] ∧
    (pipeline [atMostOne, zeroOnly] [0, 1, 2]).output = [0] ∧
    (pipeline [zeroOnly, atMostOne] [0, 1, 2]).calls = 4 ∧
    (pipeline [atMostOne, zeroOnly] [0, 1, 2]).calls = 5 := by
  decide

end RSA.PredicateCost

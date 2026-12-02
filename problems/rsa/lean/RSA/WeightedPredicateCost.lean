import RSA.RedundantFilters

/-!
# Declared nonnegative work of finite predicate pipelines

Each weighted filter supplies a Boolean necessary condition and a natural
number charge for each candidate. The instrumented pass evaluates that test
and adds the supplied charge at the same call site, including for rejected
candidates. Pipelines charge each pass only for its input survivors.
Execution requires the supplied test and weight functions to be executable.

These weights are a declared model. Relating them to bit operations, elapsed
time, or another physical resource requires a separate justification. The
cost of computing weights, constructing candidates or certificates, comparing
keys, and preparing the deduplicated list is not implicitly included.

Removing a test already true on every prefix survivor saves exactly the sum
of its charges there. Stable first-occurrence deduplication cannot increase
the accumulated nonnegative work when a key determines the entire weighted
test. This is not a theorem that arbitrary test reordering reduces work.
-/

namespace RSA.WeightedPredicateCost

open RSA.GeneralizedSieve

universe u v w

/-- A solution-preserving test and its declared candidate-dependent charge. -/
structure WeightedFilter {α : Type u} (Good : α → Prop) where
  test : CertifiedFilter Good
  weight : α → Nat

/-- Exact output, predicate-call count, and accumulated declared work. -/
structure Result (α : Type u) where
  output : List α
  calls : Nat
  work : Nat

variable {α : Type u} {Good : α → Prop}

/-- Total charge for applying this test once to every listed occurrence. -/
def weightSum (f : WeightedFilter Good) (candidates : List α) : Nat :=
  (candidates.map f.weight).sum

/-- The work counter is incremented at every actual predicate invocation. -/
def pass (f : WeightedFilter Good) : List α → Result α
  | [] => ⟨[], 0, 0⟩
  | x :: xs =>
    if f.test.keep x then
      let tail := pass f xs
      ⟨x :: tail.output, tail.calls + 1, f.weight x + tail.work⟩
    else
      let tail := pass f xs
      ⟨tail.output, tail.calls + 1, f.weight x + tail.work⟩

theorem pass_output (f : WeightedFilter Good) (candidates : List α) :
    (pass f candidates).output = run f.test candidates := by
  induction candidates with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f.test.keep x <;> simp [pass, run, hx, ih]

theorem pass_calls (f : WeightedFilter Good) (candidates : List α) :
    (pass f candidates).calls = candidates.length := by
  induction candidates with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f.test.keep x <;> simp [pass, hx, ih]

theorem pass_work (f : WeightedFilter Good) (candidates : List α) :
    (pass f candidates).work = weightSum f candidates := by
  induction candidates with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f.test.keep x <;> simp [pass, weightSum, hx, ih]

/-- Only survivors of the current pass are sent to the next weighted test. -/
def pipeline : List (WeightedFilter Good) → List α → Result α
  | [], candidates => ⟨candidates, 0, 0⟩
  | f :: fs, candidates =>
    let first := pass f candidates
    let rest := pipeline fs first.output
    ⟨rest.output, first.calls + rest.calls, first.work + rest.work⟩

theorem pipeline_output_cons (f : WeightedFilter Good)
    (filters : List (WeightedFilter Good)) (candidates : List α) :
    (pipeline (f :: filters) candidates).output =
      (pipeline filters (run f.test candidates)).output := by
  simp only [pipeline, pass_output]

theorem pipeline_calls_cons (f : WeightedFilter Good)
    (filters : List (WeightedFilter Good)) (candidates : List α) :
    (pipeline (f :: filters) candidates).calls =
      candidates.length + (pipeline filters (run f.test candidates)).calls := by
  simp only [pipeline, pass_output, pass_calls]

theorem pipeline_work_cons (f : WeightedFilter Good)
    (filters : List (WeightedFilter Good)) (candidates : List α) :
    (pipeline (f :: filters) candidates).work =
      weightSum f candidates + (pipeline filters (run f.test candidates)).work := by
  simp only [pipeline, pass_output, pass_work]

/-- The weights do not change filtering semantics, order, or multiplicity. -/
theorem pipeline_output (filters : List (WeightedFilter Good)) (candidates : List α) :
    (pipeline filters candidates).output =
      run (allFilters (filters.map WeightedFilter.test)) candidates := by
  induction filters generalizing candidates with
  | nil => simp [pipeline, allFilters, run_acceptAll]
  | cons f fs ih =>
    rw [pipeline_output_cons, ih, List.map_cons]
    exact run_and f.test (allFilters (fs.map WeightedFilter.test)) candidates

/-- The call counter agrees exactly with the previous unit-cost evaluator. -/
theorem pipeline_calls_agree (filters : List (WeightedFilter Good))
    (candidates : List α) :
    (pipeline filters candidates).calls =
      (RSA.PredicateCost.pipeline (filters.map WeightedFilter.test) candidates).calls := by
  induction filters generalizing candidates with
  | nil => rfl
  | cons f fs ih =>
    rw [pipeline_calls_cons, List.map_cons, RSA.PredicateCost.pipeline_calls_cons, ih]

theorem pipeline_calls_le (filters : List (WeightedFilter Good)) (candidates : List α) :
    (pipeline filters candidates).calls ≤ filters.length * candidates.length := by
  rw [pipeline_calls_agree]
  simpa using RSA.PredicateCost.pipeline_calls_le
    (filters.map WeightedFilter.test) candidates

theorem pipeline_preserves (filters : List (WeightedFilter Good))
    (candidates : List α) (x : α) (listed : x ∈ candidates) (good : Good x) :
    x ∈ (pipeline filters candidates).output := by
  rw [pipeline_output]
  exact run_preserves _ candidates x listed good

theorem pipeline_append_output (pre suffix : List (WeightedFilter Good))
    (candidates : List α) :
    (pipeline (pre ++ suffix) candidates).output =
      (pipeline suffix (pipeline pre candidates).output).output := by
  induction pre generalizing candidates with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.cons_append, pipeline_output_cons]
    exact ih (run f.test candidates)

theorem pipeline_append_calls (pre suffix : List (WeightedFilter Good))
    (candidates : List α) :
    (pipeline (pre ++ suffix) candidates).calls =
      (pipeline pre candidates).calls +
        (pipeline suffix (pipeline pre candidates).output).calls := by
  induction pre generalizing candidates with
  | nil => simp [pipeline]
  | cons f fs ih =>
    simp only [List.cons_append, pipeline_calls_cons, pipeline_output_cons]
    rw [ih]
    omega

/-- Work is additive across a prefix and the suffix on its actual survivors. -/
theorem pipeline_append_work (pre suffix : List (WeightedFilter Good))
    (candidates : List α) :
    (pipeline (pre ++ suffix) candidates).work =
      (pipeline pre candidates).work +
        (pipeline suffix (pipeline pre candidates).output).work := by
  induction pre generalizing candidates with
  | nil => simp [pipeline]
  | cons f fs ih =>
    simp only [List.cons_append, pipeline_work_cons, pipeline_output_cons]
    rw [ih]
    omega

/-- Exact two-pass work includes different weights on different survivor lists. -/
theorem pipeline_two_work (f g : WeightedFilter Good) (candidates : List α) :
    (pipeline [f, g] candidates).work =
      weightSum f candidates + weightSum g (run f.test candidates) := by
  rw [pipeline_work_cons, pipeline_work_cons]
  simp [pipeline]

def RedundantAfter (pre : List (WeightedFilter Good))
    (extra : WeightedFilter Good) (candidates : List α) : Prop :=
  ∀ x, x ∈ (pipeline pre candidates).output → extra.test.keep x = true

theorem redundant_output (pre suffix : List (WeightedFilter Good))
    (extra : WeightedFilter Good) (candidates : List α)
    (redundant : RedundantAfter pre extra candidates) :
    (pipeline (pre ++ extra :: suffix) candidates).output =
      (pipeline (pre ++ suffix) candidates).output := by
  rw [pipeline_append_output, pipeline_append_output, pipeline_output_cons,
    RSA.RedundantFilters.run_eq_self_of_passes extra.test _ redundant]

/-- Exact declared saving, with no truncated subtraction or positivity premise. -/
theorem redundant_work (pre suffix : List (WeightedFilter Good))
    (extra : WeightedFilter Good) (candidates : List α)
    (redundant : RedundantAfter pre extra candidates) :
    (pipeline (pre ++ extra :: suffix) candidates).work =
      (pipeline (pre ++ suffix) candidates).work +
        weightSum extra (pipeline pre candidates).output := by
  rw [pipeline_append_work, pipeline_append_work, pipeline_work_cons,
    RSA.RedundantFilters.run_eq_self_of_passes extra.test _ redundant]
  omega

theorem redundant_work_le (pre suffix : List (WeightedFilter Good))
    (extra : WeightedFilter Good) (candidates : List α)
    (redundant : RedundantAfter pre extra candidates) :
    (pipeline (pre ++ suffix) candidates).work ≤
      (pipeline (pre ++ extra :: suffix) candidates).work := by
  rw [redundant_work pre suffix extra candidates redundant]
  omega

/-- Nonempty survivors alone do not ensure a strict saving: weights may be zero. -/
theorem redundant_work_lt_iff (pre suffix : List (WeightedFilter Good))
    (extra : WeightedFilter Good) (candidates : List α)
    (redundant : RedundantAfter pre extra candidates) :
    (pipeline (pre ++ suffix) candidates).work <
        (pipeline (pre ++ extra :: suffix) candidates).work ↔
      0 < weightSum extra (pipeline pre candidates).output := by
  rw [redundant_work pre suffix extra candidates redundant]
  exact Nat.lt_add_right_iff_pos

theorem redundant_of_earlier (pre : List (WeightedFilter Good))
    (earlier extra : WeightedFilter Good) (candidates : List α)
    (occurred : earlier ∈ pre)
    (implied : RSA.RedundantFilters.Implies earlier.test extra.test) :
    RedundantAfter pre extra candidates := by
  intro x hx
  rw [pipeline_output] at hx
  have accepts := ((mem_run_allFilters (pre.map WeightedFilter.test) candidates x).mp hx).2
  exact implied x (accepts earlier.test (List.mem_map.mpr ⟨earlier, occurred, rfl⟩))

theorem duplicate_redundant (pre : List (WeightedFilter Good))
    (extra : WeightedFilter Good) (candidates : List α) (occurred : extra ∈ pre) :
    RedundantAfter pre extra candidates :=
  redundant_of_earlier pre extra extra candidates occurred (fun _ hx => hx)

/-- Omitting tests that pass throughout the input domain preserves the output
and can only remove nonnegative charges. Later survivors remain in that domain. -/
theorem pipeline_filter_passed {Key : Type v}
    (family : Key → WeightedFilter Good) (retain : Key → Bool)
    (keys : List Key) (candidates : List α)
    (passes : ∀ k, k ∈ keys → retain k = false →
      ∀ x, x ∈ candidates → (family k).test.keep x = true) :
    (pipeline ((keys.filter retain).map family) candidates).output =
        (pipeline (keys.map family) candidates).output ∧
      (pipeline ((keys.filter retain).map family) candidates).work ≤
        (pipeline (keys.map family) candidates).work := by
  induction keys generalizing candidates with
  | nil => simp [pipeline]
  | cons k ks ih =>
    cases hk : retain k with
    | false =>
      have self : run (family k).test candidates = candidates :=
        RSA.RedundantFilters.run_eq_self_of_passes (family k).test candidates
          (passes k (by simp) hk)
      have tailPasses : ∀ j, j ∈ ks → retain j = false →
          ∀ x, x ∈ candidates → (family j).test.keep x = true := by
        intro j hj hr x hx
        exact passes j (by simp [hj]) hr x hx
      have remaining := ih candidates tailPasses
      simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        pipeline_output_cons, pipeline_work_cons, self]
      constructor
      · exact remaining.1
      · omega
    | true =>
      have tailPasses : ∀ j, j ∈ ks → retain j = false →
          ∀ x, x ∈ run (family k).test candidates → (family j).test.keep x = true := by
        intro j hj hr x hx
        exact passes j (by simp [hj]) hr x
          (run_never_adds (family k).test candidates x hx)
      have remaining := ih (run (family k).test candidates) tailPasses
      simp only [List.filter_cons, hk, ↓reduceIte, List.map_cons,
        pipeline_output_cons, pipeline_work_cons]
      exact ⟨remaining.1, Nat.add_le_add_left remaining.2 (weightSum (family k) candidates)⟩

/-- A key determines the whole weighted test, including its candidate weights. -/
theorem pipeline_eraseDups_output {Key : Type v} [BEq Key] [LawfulBEq Key]
    (family : Key → WeightedFilter Good) (keys : List Key) (candidates : List α) :
    (pipeline (keys.eraseDups.map family) candidates).output =
      (pipeline (keys.map family) candidates).output := by
  simp only [pipeline_output, List.map_map]
  apply run_allFilters_same_tests
  intro f
  simp only [List.mem_map, List.mem_eraseDups]

theorem pipeline_eraseDups_calls_le {Key : Type v} [BEq Key] [LawfulBEq Key]
    (family : Key → WeightedFilter Good) (keys : List Key) (candidates : List α) :
    (pipeline (keys.eraseDups.map family) candidates).calls ≤
      (pipeline (keys.map family) candidates).calls := by
  simp only [pipeline_calls_agree, List.map_map]
  exact RSA.RedundantFilters.pipeline_eraseDups_calls_le
    (fun k => (family k).test) keys candidates

/-- Stable first-occurrence sharing reduces the actual declared-work counter,
not merely an upper bound. Preparation and key comparisons remain outside it. -/
theorem pipeline_eraseDups_work_le {Key : Type v} [BEq Key] [LawfulBEq Key]
    (family : Key → WeightedFilter Good) (keys : List Key) (candidates : List α) :
    (pipeline (keys.eraseDups.map family) candidates).work ≤
      (pipeline (keys.map family) candidates).work := by
  match keys with
  | [] => simp [pipeline]
  | k :: ks =>
    rw [List.eraseDups_cons, List.map_cons, List.map_cons,
      pipeline_work_cons, pipeline_work_cons]
    have repeatsPass : ∀ j, j ∈ ks → (!(j == k)) = false →
        ∀ x, x ∈ run (family k).test candidates → (family j).test.keep x = true := by
      intro j _ hr x hx
      have same : j = k := by simpa using hr
      subst j
      exact ((mem_run (family k).test candidates x).mp hx).2
    have removed := (pipeline_filter_passed family (fun j => !(j == k)) ks
      (run (family k).test candidates) repeatsPass).2
    have shortened := pipeline_eraseDups_work_le family
      (ks.filter (fun j => !(j == k))) (run (family k).test candidates)
    exact Nat.add_le_add_left (Nat.le_trans shortened removed) (weightSum (family k) candidates)
termination_by keys.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Sharing a keyed family preserves exact output and does not increase either
counter. The same key selects both the predicate and its complete weight map. -/
theorem pipeline_shared_keys {Index : Type v} {Key : Type w}
    [BEq Key] [LawfulBEq Key] (key : Index → Key)
    (family : Key → WeightedFilter Good) (indices : List Index) (candidates : List α) :
    (pipeline ((indices.map key).eraseDups.map family) candidates).output =
        (pipeline (indices.map (fun i => family (key i))) candidates).output ∧
      (pipeline ((indices.map key).eraseDups.map family) candidates).calls ≤
        (pipeline (indices.map (fun i => family (key i))) candidates).calls ∧
      (pipeline ((indices.map key).eraseDups.map family) candidates).work ≤
        (pipeline (indices.map (fun i => family (key i))) candidates).work := by
  have output := pipeline_eraseDups_output family (indices.map key) candidates
  have calls := pipeline_eraseDups_calls_le family (indices.map key) candidates
  have work := pipeline_eraseDups_work_le family (indices.map key) candidates
  simpa [List.map_map, Function.comp_def] using And.intro output (And.intro calls work)

/-- A per-candidate bound must be justified separately; no bound is inferred
from the mere presence of a declared weight function. -/
theorem weightSum_le_bound (f : WeightedFilter Good) (candidates : List α)
    (bound : Nat) (bounded : ∀ x, x ∈ candidates → f.weight x ≤ bound) :
    weightSum f candidates ≤ bound * candidates.length := by
  induction candidates with
  | nil => simp [weightSum]
  | cons x xs ih =>
    have headBound := bounded x (by simp)
    have tailBound : ∀ y, y ∈ xs → f.weight y ≤ bound :=
      fun y hy => bounded y (by simp [hy])
    have tail := ih tailBound
    simp only [weightSum, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add,
      Nat.mul_one]
    unfold weightSum at tail
    omega

/-- Uniformly bounded charges bound accumulated work by the actual call count. -/
theorem pipeline_work_le_bound_mul_calls (filters : List (WeightedFilter Good))
    (candidates : List α) (bound : Nat)
    (bounded : ∀ f, f ∈ filters → ∀ x, x ∈ candidates → f.weight x ≤ bound) :
    (pipeline filters candidates).work ≤ bound * (pipeline filters candidates).calls := by
  induction filters generalizing candidates with
  | nil => simp [pipeline]
  | cons f fs ih =>
    have headBound : ∀ x, x ∈ candidates → f.weight x ≤ bound :=
      fun x hx => bounded f (by simp) x hx
    have tailBound : ∀ g, g ∈ fs → ∀ x, x ∈ run f.test candidates →
        g.weight x ≤ bound := by
      intro g hg x hx
      exact bounded g (by simp [hg]) x (run_never_adds f.test candidates x hx)
    rw [pipeline_work_cons, pipeline_calls_cons, Nat.mul_add]
    exact Nat.add_le_add (weightSum_le_bound f candidates bound headBound)
      (ih (run f.test candidates) tailBound)

/-- A coarse total bound combines the declared per-call bound with the finite
number of tests and input occurrences. It is not an unconditional bit bound. -/
theorem pipeline_work_le_uniform_bound (filters : List (WeightedFilter Good))
    (candidates : List α) (bound : Nat)
    (bounded : ∀ f, f ∈ filters → ∀ x, x ∈ candidates → f.weight x ≤ bound) :
    (pipeline filters candidates).work ≤ bound * (filters.length * candidates.length) :=
  Nat.le_trans (pipeline_work_le_bound_mul_calls filters candidates bound bounded)
    (Nat.mul_le_mul_left bound (pipeline_calls_le filters candidates))

end RSA.WeightedPredicateCost

import RSA.GeneralizedSieve
import RSA.PredicateCost

/-!
# Exact predicate-call savings from redundant finite tests

A filter is redundant after a prefix when every surviving occurrence already
passes it. Removing such a filter leaves the entire output list unchanged,
including after an arbitrary suffix, and saves exactly one predicate invocation
per prefix survivor. Global implication, repeated filters, and shared keys give
explicit sufficient conditions for this hypothesis.

Costs are the unit predicate-application counters of `PredicateCost.pipeline`.
Internal predicate work, key comparisons, preparation, and elapsed machine time
are not counted. Candidate-list duplicates keep their multiplicity. This module
contains only generic finite-list results, with no arithmetic search driver.
-/

namespace RSA.RedundantFilters

open RSA.GeneralizedSieve RSA.PredicateCost

universe u v w

variable {α : Type u} {Good : α → Prop}

/-- A globally valid implication between two Boolean acceptance conditions. -/
def Implies (strong weak : CertifiedFilter Good) : Prop :=
  ∀ x, strong.keep x = true → weak.keep x = true

/-- The proposed extra filter already passes on every prefix survivor. -/
def RedundantAfter (pre : List (CertifiedFilter Good))
    (extra : CertifiedFilter Good) (candidates : List α) : Prop :=
  ∀ x, x ∈ (pipeline pre candidates).output → extra.keep x = true

theorem pipeline_append_output (pre suffix : List (CertifiedFilter Good))
    (candidates : List α) :
    (pipeline (pre ++ suffix) candidates).output =
      (pipeline suffix (pipeline pre candidates).output).output := by
  induction pre generalizing candidates with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.cons_append, pipeline_output_cons]
    exact ih (run f candidates)

/-- The suffix is charged only for the list that actually survives the prefix. -/
theorem pipeline_append_calls (pre suffix : List (CertifiedFilter Good))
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

theorem run_eq_self_of_passes (f : CertifiedFilter Good) (candidates : List α)
    (passes : ∀ x, x ∈ candidates → f.keep x = true) :
    run f candidates = candidates :=
  List.filter_eq_self.mpr passes

theorem redundant_output (pre suffix : List (CertifiedFilter Good))
    (extra : CertifiedFilter Good) (candidates : List α)
    (redundant : RedundantAfter pre extra candidates) :
    (pipeline (pre ++ extra :: suffix) candidates).output =
      (pipeline (pre ++ suffix) candidates).output := by
  rw [pipeline_append_output, pipeline_append_output, pipeline_output_cons,
    run_eq_self_of_passes extra _ redundant]

/-- Exact saving, expressed additively so no truncated subtraction is involved. -/
theorem redundant_calls (pre suffix : List (CertifiedFilter Good))
    (extra : CertifiedFilter Good) (candidates : List α)
    (redundant : RedundantAfter pre extra candidates) :
    (pipeline (pre ++ extra :: suffix) candidates).calls =
      (pipeline (pre ++ suffix) candidates).calls +
        (pipeline pre candidates).output.length := by
  rw [pipeline_append_calls, pipeline_append_calls, pipeline_calls_cons,
    run_eq_self_of_passes extra _ redundant]
  omega

theorem redundant_calls_le (pre suffix : List (CertifiedFilter Good))
    (extra : CertifiedFilter Good) (candidates : List α)
    (redundant : RedundantAfter pre extra candidates) :
    (pipeline (pre ++ suffix) candidates).calls ≤
      (pipeline (pre ++ extra :: suffix) candidates).calls := by
  rw [redundant_calls pre suffix extra candidates redundant]
  omega

/-- The saving is strict precisely when the prefix has at least one survivor. -/
theorem redundant_calls_lt_iff (pre suffix : List (CertifiedFilter Good))
    (extra : CertifiedFilter Good) (candidates : List α)
    (redundant : RedundantAfter pre extra candidates) :
    (pipeline (pre ++ suffix) candidates).calls <
        (pipeline (pre ++ extra :: suffix) candidates).calls ↔
      0 < (pipeline pre candidates).output.length := by
  rw [redundant_calls pre suffix extra candidates redundant]
  exact Nat.lt_add_right_iff_pos

/-- The whole prefix conjunction may imply the proposed extra test. -/
theorem redundant_of_implication (pre : List (CertifiedFilter Good))
    (extra : CertifiedFilter Good) (candidates : List α)
    (implied : Implies (allFilters pre) extra) :
    RedundantAfter pre extra candidates := by
  intro x hx
  rw [pipeline_output] at hx
  exact implied x ((mem_run (allFilters pre) candidates x).mp hx).2

/-- A single earlier test may already imply the extra test. -/
theorem redundant_of_earlier (pre : List (CertifiedFilter Good))
    (earlier extra : CertifiedFilter Good) (candidates : List α)
    (occurred : earlier ∈ pre) (implied : Implies earlier extra) :
    RedundantAfter pre extra candidates := by
  intro x hx
  rw [pipeline_output] at hx
  have accepts := ((mem_run_allFilters pre candidates x).mp hx).2
  exact implied x (accepts earlier occurred)

theorem duplicate_redundant (pre : List (CertifiedFilter Good))
    (extra : CertifiedFilter Good) (candidates : List α) (occurred : extra ∈ pre) :
    RedundantAfter pre extra candidates :=
  redundant_of_earlier pre extra extra candidates occurred (fun _ hx => hx)

theorem duplicate_output (pre suffix : List (CertifiedFilter Good))
    (extra : CertifiedFilter Good) (candidates : List α) (occurred : extra ∈ pre) :
    (pipeline (pre ++ extra :: suffix) candidates).output =
      (pipeline (pre ++ suffix) candidates).output :=
  redundant_output pre suffix extra candidates
    (duplicate_redundant pre extra candidates occurred)

theorem duplicate_calls (pre suffix : List (CertifiedFilter Good))
    (extra : CertifiedFilter Good) (candidates : List α) (occurred : extra ∈ pre) :
    (pipeline (pre ++ extra :: suffix) candidates).calls =
      (pipeline (pre ++ suffix) candidates).calls +
        (pipeline pre candidates).output.length :=
  redundant_calls pre suffix extra candidates
    (duplicate_redundant pre extra candidates occurred)

/-- Equal keys justify elimination only when the key is proved to determine the test. -/
theorem same_key_elimination {Index : Type v} {Key : Type w}
    (key : Index → Key) (family : Index → CertifiedFilter Good)
    (key_determines_test : ∀ i j, key i = key j → ∀ x, (family i).keep x = (family j).keep x)
    (pre : List Index) (suffix : List (CertifiedFilter Good))
    (earlier extra : Index) (occurred : earlier ∈ pre) (same : key earlier = key extra)
    (candidates : List α) :
    (pipeline (pre.map family ++ family extra :: suffix) candidates).output =
        (pipeline (pre.map family ++ suffix) candidates).output ∧
      (pipeline (pre.map family ++ family extra :: suffix) candidates).calls =
        (pipeline (pre.map family ++ suffix) candidates).calls +
          (pipeline (pre.map family) candidates).output.length := by
  have occurredFilter : family earlier ∈ pre.map family :=
    List.mem_map.mpr ⟨earlier, occurred, rfl⟩
  have implied : Implies (family earlier) (family extra) := by
    intro x hx
    rw [← key_determines_test earlier extra same x]
    exact hx
  have redundant := redundant_of_earlier (pre.map family) (family earlier)
    (family extra) candidates occurredFilter implied
  exact ⟨redundant_output _ suffix _ candidates redundant,
    redundant_calls _ suffix _ candidates redundant⟩

/-- Tests known to pass throughout the input domain may be omitted anywhere.
The condition is inherited by every later survivor list. -/
theorem pipeline_filter_passed {Key : Type v}
    (family : Key → CertifiedFilter Good) (retain : Key → Bool)
    (keys : List Key) (candidates : List α)
    (passes : ∀ k, k ∈ keys → retain k = false →
      ∀ x, x ∈ candidates → (family k).keep x = true) :
    (pipeline ((keys.filter retain).map family) candidates).output =
        (pipeline (keys.map family) candidates).output ∧
      (pipeline ((keys.filter retain).map family) candidates).calls ≤
        (pipeline (keys.map family) candidates).calls := by
  induction keys generalizing candidates with
  | nil => simp [pipeline]
  | cons k ks ih =>
    cases hk : retain k with
    | false =>
      have self : run (family k) candidates = candidates :=
        run_eq_self_of_passes (family k) candidates (passes k (by simp) hk)
      have tailPasses : ∀ j, j ∈ ks → retain j = false →
          ∀ x, x ∈ candidates → (family j).keep x = true := by
        intro j hj hr x hx
        exact passes j (by simp [hj]) hr x hx
      have remaining := ih candidates tailPasses
      simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        pipeline_output_cons, pipeline_calls_cons, self]
      constructor
      · exact remaining.1
      · omega
    | true =>
      have tailPasses : ∀ j, j ∈ ks → retain j = false →
          ∀ x, x ∈ run (family k) candidates → (family j).keep x = true := by
        intro j hj hr x hx
        exact passes j (by simp [hj]) hr x
          (run_never_adds (family k) candidates x hx)
      have remaining := ih (run (family k) candidates) tailPasses
      simp only [List.filter_cons, hk, ↓reduceIte, List.map_cons,
        pipeline_output_cons, pipeline_calls_cons]
      exact ⟨remaining.1, Nat.add_le_add_left remaining.2 candidates.length⟩

/-- Stable key deduplication changes neither candidate order nor multiplicity. -/
theorem pipeline_eraseDups_output {Key : Type v} [BEq Key] [LawfulBEq Key]
    (family : Key → CertifiedFilter Good) (keys : List Key) (candidates : List α) :
    (pipeline (keys.eraseDups.map family) candidates).output =
      (pipeline (keys.map family) candidates).output := by
  simp only [pipeline_output]
  apply run_allFilters_same_tests
  intro f
  simp only [List.mem_map, List.mem_eraseDups]

/-- Retaining the first occurrence of each key cannot increase predicate calls.
This statement does not charge the preparation or key comparisons of `eraseDups`. -/
theorem pipeline_eraseDups_calls_le {Key : Type v} [BEq Key] [LawfulBEq Key]
    (family : Key → CertifiedFilter Good) (keys : List Key) (candidates : List α) :
    (pipeline (keys.eraseDups.map family) candidates).calls ≤
      (pipeline (keys.map family) candidates).calls := by
  match keys with
  | [] => simp [pipeline]
  | k :: ks =>
    rw [List.eraseDups_cons, List.map_cons, List.map_cons,
      pipeline_calls_cons, pipeline_calls_cons]
    have repeatsPass : ∀ j, j ∈ ks → (!(j == k)) = false →
        ∀ x, x ∈ run (family k) candidates → (family j).keep x = true := by
      intro j _ hr x hx
      have same : j = k := by simpa using hr
      subst j
      exact ((mem_run (family k) candidates x).mp hx).2
    have removed := (pipeline_filter_passed family (fun j => !(j == k)) ks
      (run (family k) candidates) repeatsPass).2
    have shortened := pipeline_eraseDups_calls_le family
      (ks.filter (fun j => !(j == k))) (run (family k) candidates)
    exact Nat.add_le_add_left (Nat.le_trans shortened removed) candidates.length
termination_by keys.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Sharing an indexed family through its stable distinct keys preserves output
and does not increase the instrumented predicate-call count. -/
theorem pipeline_shared_keys {Index : Type v} {Key : Type w}
    [BEq Key] [LawfulBEq Key] (key : Index → Key)
    (family : Key → CertifiedFilter Good) (indices : List Index) (candidates : List α) :
    (pipeline ((indices.map key).eraseDups.map family) candidates).output =
        (pipeline (indices.map (fun i => family (key i))) candidates).output ∧
      (pipeline ((indices.map key).eraseDups.map family) candidates).calls ≤
        (pipeline (indices.map (fun i => family (key i))) candidates).calls := by
  have output := pipeline_eraseDups_output family (indices.map key) candidates
  have calls := pipeline_eraseDups_calls_le family (indices.map key) candidates
  simpa [List.map_map, Function.comp_def] using And.intro output calls

end RSA.RedundantFilters

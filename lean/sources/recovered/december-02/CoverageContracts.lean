import Std

/-!
# Generic finite-search coverage and counted checker calls

This module concerns an arbitrary Boolean predicate and a supplied finite
candidate list. It contains no number-theoretic search or cryptographic code.

`counted` charges one event for each call to the Boolean predicate. It does not
charge candidate generation, predicate internals, allocation, list traversal,
filter construction, or physical machine time. Those costs need separate
refinements before these counters become an implementation complexity bound.

Preservation says that a prefilter retains valid candidates already in a list.
Coverage is the separate assertion that the supplied list contains a valid
candidate. The input-class theorem keeps coverage and the external relation's
checker contract explicit.
-/

namespace CoverageContracts

def search (good : α → Bool) : List α → Option α
  | [] => none
  | x :: xs => if good x then some x else search good xs

def counted (good : α → Bool) : List α → Option α × Nat
  | [] => (none, 0)
  | x :: xs =>
      if good x then (some x, 1)
      else
        let rest := counted good xs
        (rest.1, rest.2 + 1)

def Covers (good : α → Bool) (candidates : List α) : Prop :=
  ∃ x ∈ candidates, good x = true

def Preserves (good keep : α → Bool) (candidates : List α) : Prop :=
  ∀ x ∈ candidates, good x = true → keep x = true

theorem search_some_sound (good : α → Bool) (candidates : List α) (x : α)
    (found : search good candidates = some x) :
    x ∈ candidates ∧ good x = true := by
  induction candidates with
  | nil => simp [search] at found
  | cons y ys ih =>
      cases hy : good y with
      | false =>
          simp only [search, hy, Bool.false_eq_true, ↓reduceIte] at found
          have h := ih found
          exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      | true =>
          simp only [search, hy, ↓reduceIte, Option.some.injEq] at found
          subst x
          exact ⟨List.mem_cons_self, hy⟩

theorem search_none_iff (good : α → Bool) (candidates : List α) :
    search good candidates = none ↔ ∀ x ∈ candidates, good x = false := by
  induction candidates with
  | nil => simp [search]
  | cons x xs ih =>
      cases hx : good x <;> simp [search, hx, ih]

theorem search_complete_iff (good : α → Bool) (candidates : List α) :
    (∃ x, search good candidates = some x) ↔ Covers good candidates := by
  constructor
  · rintro ⟨x, found⟩
    have h := search_some_sound good candidates x found
    exact ⟨x, h.1, h.2⟩
  · rintro ⟨x, member, valid⟩
    cases result : search good candidates with
    | none =>
        have invalid := (search_none_iff good candidates).mp result x member
        simp [invalid] at valid
    | some y => exact ⟨y, rfl⟩

theorem counted_value (good : α → Bool) (candidates : List α) :
    (counted good candidates).1 = search good candidates := by
  induction candidates with
  | nil => rfl
  | cons x xs ih =>
      cases hx : good x <;> simp [counted, search, hx, ih]

theorem counted_calls_le (good : α → Bool) (candidates : List α) :
    (counted good candidates).2 ≤ candidates.length := by
  induction candidates with
  | nil => simp [counted]
  | cons x xs ih =>
      cases hx : good x <;> simp [counted, hx, Nat.add_le_add_right ih 1]

theorem counted_exhausted_exact (good : α → Bool) (candidates : List α)
    (exhausted : search good candidates = none) :
    (counted good candidates).2 = candidates.length := by
  induction candidates with
  | nil => rfl
  | cons x xs ih =>
      cases hx : good x with
      | true => simp [search, hx] at exhausted
      | false =>
          have tail : search good xs = none := by simpa [search, hx] using exhausted
          simp [counted, hx, ih tail]

theorem filter_preserves_exact_valid_list (good keep : α → Bool)
    (candidates : List α) (preserves : Preserves good keep candidates) :
    (candidates.filter keep).filter good = candidates.filter good := by
  induction candidates with
  | nil => rfl
  | cons x xs ih =>
      have tail : Preserves good keep xs := by
        intro y member valid
        exact preserves y (List.mem_cons_of_mem x member) valid
      have atHead : good x = true → keep x = true :=
        preserves x List.mem_cons_self
      cases hx : good x <;> cases hk : keep x <;>
        simp_all [List.filter_cons]

theorem filtered_coverage_iff (good keep : α → Bool) (candidates : List α)
    (preserves : Preserves good keep candidates) :
    Covers good (candidates.filter keep) ↔ Covers good candidates := by
  constructor
  · rintro ⟨x, member, valid⟩
    exact ⟨x, (List.mem_filter.mp member).1, valid⟩
  · rintro ⟨x, member, valid⟩
    exact ⟨x, List.mem_filter.mpr ⟨member, preserves x member valid⟩, valid⟩

theorem filtered_search_eq (good keep : α → Bool) (candidates : List α)
    (preserves : Preserves good keep candidates) :
    search good (candidates.filter keep) = search good candidates := by
  induction candidates with
  | nil => rfl
  | cons x xs ih =>
      have tail : Preserves good keep xs := by
        intro y member valid
        exact preserves y (List.mem_cons_of_mem x member) valid
      have atHead : good x = true → keep x = true :=
        preserves x List.mem_cons_self
      cases hx : good x <;> cases hk : keep x <;>
        simp_all [List.filter_cons, search]

/-- Coverage, checker exactness and a bound on the supplied list give a
correctness-and-checker-call contract. All generation and predicate-internal
costs remain outside this event model. -/
theorem input_class_contract (inputClass : ι → Prop)
    (candidates : ι → List α) (check : ι → α → Bool)
    (relation : ι → α → Prop) (budget : ι → Nat)
    (checker : ∀ i, inputClass i → ∀ x, check i x = true ↔ relation i x)
    (coverage : ∀ i, inputClass i → ∃ x ∈ candidates i, relation i x)
    (lengthBound : ∀ i, inputClass i → (candidates i).length ≤ budget i)
    (i : ι) (admitted : inputClass i) :
    ∃ x ∈ candidates i,
      (counted (check i) (candidates i)).1 = some x ∧ relation i x ∧
      (counted (check i) (candidates i)).2 ≤ budget i := by
  have covered : Covers (check i) (candidates i) := by
    rcases coverage i admitted with ⟨x, member, valid⟩
    exact ⟨x, member, (checker i admitted x).mpr valid⟩
  rcases (search_complete_iff (check i) (candidates i)).mpr covered with ⟨x, found⟩
  have sound := search_some_sound (check i) (candidates i) x found
  refine ⟨x, sound.1, ?_, (checker i admitted x).mp sound.2, ?_⟩
  · rw [counted_value]
    exact found
  · exact Nat.le_trans (counted_calls_le (check i) (candidates i)) (lengthBound i admitted)

/-- A perfectly preserving prefilter cannot supply a missing candidate. -/
theorem missing_witness_counterexample :
    let good : Nat → Bool := fun x => decide (x = 1)
    let keep : Nat → Bool := fun _ => true
    (∃ x, good x = true) ∧ Preserves good keep [0] ∧
      ¬ Covers good [0] ∧ search good ([0].filter keep) = none := by
  dsimp
  refine ⟨⟨1, by decide⟩, ?_, ?_, ?_⟩
  · intro x _ _
    rfl
  · simp [Covers]
  · decide

end CoverageContracts

#print axioms CoverageContracts.search_some_sound
#print axioms CoverageContracts.search_none_iff
#print axioms CoverageContracts.search_complete_iff
#print axioms CoverageContracts.counted_value
#print axioms CoverageContracts.counted_calls_le
#print axioms CoverageContracts.counted_exhausted_exact
#print axioms CoverageContracts.filter_preserves_exact_valid_list
#print axioms CoverageContracts.filtered_coverage_iff
#print axioms CoverageContracts.filtered_search_eq
#print axioms CoverageContracts.input_class_contract
#print axioms CoverageContracts.missing_witness_counterexample

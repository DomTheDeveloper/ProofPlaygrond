import Std

/-!
# Proof-carrying finite sieves

A `CertifiedFilter Good` carries a Boolean test and a proof that every genuine
solution passes it. Its executable operation is ordinary finite-list filtering.
This supplies rejection soundness and solution preservation, not a claim that
every surviving candidate is a solution. Exactness, finite-domain completeness,
branch coverage, and existence are separate hypotheses below.

All equalities between filtered lists preserve the input order and duplicate
multiplicity. The module asserts no running-time bound and supplies no search
procedure for any particular arithmetic or cryptographic problem.
-/

namespace RSA.GeneralizedSieve

universe u v

/-- A Boolean necessary condition, accompanied by its preservation proof.
Filtering is executable whenever the supplied test is executable. -/
structure CertifiedFilter {α : Type u} (Good : α → Prop) where
  keep : α → Bool
  preserves : ∀ x, Good x → keep x = true

variable {α : Type u} {β : Type v} {Good : α → Prop}

/-- Execute a certified test on an explicitly supplied finite domain. -/
def run (f : CertifiedFilter Good) (candidates : List α) : List α :=
  candidates.filter f.keep

/-- The initial finite domain contains every genuine solution. -/
def Complete (Good : α → Prop) (candidates : List α) : Prop :=
  ∀ x, Good x → x ∈ candidates

/-- Passing the test is sufficient on this domain, in addition to being necessary. -/
def SeparatingOn (f : CertifiedFilter Good) (candidates : List α) : Prop :=
  ∀ x, x ∈ candidates → f.keep x = true → Good x

theorem mem_run (f : CertifiedFilter Good) (candidates : List α) (x : α) :
    x ∈ run f candidates ↔ x ∈ candidates ∧ f.keep x = true := by
  simp [run]

theorem run_never_adds (f : CertifiedFilter Good) (candidates : List α)
    (x : α) (hx : x ∈ run f candidates) : x ∈ candidates :=
  ((mem_run f candidates x).mp hx).1

theorem run_preserves (f : CertifiedFilter Good) (candidates : List α)
    (x : α) (hx : x ∈ candidates) (hg : Good x) : x ∈ run f candidates :=
  (mem_run f candidates x).mpr ⟨hx, f.preserves x hg⟩

theorem rejection_refutes (f : CertifiedFilter Good) (x : α)
    (hx : f.keep x = false) : ¬ Good x := by
  intro hg
  have ht := f.preserves x hg
  simp [hx] at ht

theorem run_complete (f : CertifiedFilter Good) (candidates : List α)
    (complete : Complete Good candidates) : Complete Good (run f candidates) := by
  intro x hg
  exact run_preserves f candidates x (complete x hg) hg

theorem run_sublist (f : CertifiedFilter Good) (candidates : List α) :
    (run f candidates).Sublist candidates :=
  List.filter_sublist

theorem run_length_le (f : CertifiedFilter Good) (candidates : List α) :
    (run f candidates).length ≤ candidates.length :=
  List.length_filter_le f.keep candidates

/-- All candidates pass; this is a certified identity operation. -/
def acceptAll : CertifiedFilter Good where
  keep := fun _ => true
  preserves := fun _ _ => rfl

theorem run_acceptAll (candidates : List α) :
    run (acceptAll : CertifiedFilter Good) candidates = candidates := by
  simp [run, acceptAll]

/-- Necessary conditions may be intersected when both preserve the same predicate. -/
def andFilter (f g : CertifiedFilter Good) : CertifiedFilter Good where
  keep x := f.keep x && g.keep x
  preserves x hg := by simp [f.preserves x hg, g.preserves x hg]

theorem andFilter_accepts (f g : CertifiedFilter Good) (x : α) :
    (andFilter f g).keep x = true ↔ f.keep x = true ∧ g.keep x = true := by
  simp [andFilter]

/-- Equivalent tests on the actual domain give exactly equal output lists. -/
theorem run_congr_on (f g : CertifiedFilter Good) (candidates : List α)
    (h : ∀ x, x ∈ candidates → f.keep x = g.keep x) :
    run f candidates = run g candidates :=
  List.filter_congr h

theorem run_congr (f g : CertifiedFilter Good)
    (h : ∀ x, f.keep x = g.keep x) (candidates : List α) :
    run f candidates = run g candidates :=
  run_congr_on f g candidates (fun x _ => h x)

/-- Logical equivalence of Boolean acceptance also suffices for exact list equality. -/
theorem run_equivalent (f g : CertifiedFilter Good) (candidates : List α)
    (h : ∀ x, x ∈ candidates → (f.keep x = true ↔ g.keep x = true)) :
    run f candidates = run g candidates := by
  apply run_congr_on f g candidates
  intro x hx
  have he := h x hx
  cases hf : f.keep x <;> cases hg : g.keep x <;> simp_all

/-- Two sequential passes equal one pass with the conjunction. -/
theorem run_and (f g : CertifiedFilter Good) (candidates : List α) :
    run g (run f candidates) = run (andFilter f g) candidates := by
  simp only [run, List.filter_filter, andFilter]
  apply List.filter_congr
  intro x _
  exact Bool.and_comm (g.keep x) (f.keep x)

theorem run_order_independent (f g : CertifiedFilter Good) (candidates : List α) :
    run g (run f candidates) = run f (run g candidates) := by
  simp only [run, List.filter_filter]
  apply List.filter_congr
  intro x _
  exact Bool.and_comm (g.keep x) (f.keep x)

theorem run_idempotent (f : CertifiedFilter Good) (candidates : List α) :
    run f (run f candidates) = run f candidates := by
  simp only [run, List.filter_filter]
  apply List.filter_congr
  intro x _
  cases f.keep x <;> rfl

/-- Adding a certified condition can only remove candidates. -/
theorem run_and_refines (f g : CertifiedFilter Good) (candidates : List α)
    (x : α) (hx : x ∈ run (andFilter f g) candidates) :
    x ∈ run f candidates ∧ x ∈ run g candidates := by
  rcases (mem_run (andFilter f g) candidates x).mp hx with ⟨hd, ht⟩
  rcases (andFilter_accepts f g x).mp ht with ⟨hf, hg⟩
  exact ⟨(mem_run f candidates x).mpr ⟨hd, hf⟩,
    (mem_run g candidates x).mpr ⟨hd, hg⟩⟩

/-- Combine any explicitly supplied finite list of certified conditions. -/
def allFilters : List (CertifiedFilter Good) → CertifiedFilter Good
  | [] => acceptAll
  | f :: fs => andFilter f (allFilters fs)

theorem allFilters_accepts (filters : List (CertifiedFilter Good)) (x : α) :
    (allFilters filters).keep x = true ↔
      ∀ f, f ∈ filters → f.keep x = true := by
  induction filters with
  | nil => simp [allFilters, acceptAll]
  | cons f fs ih => simp [allFilters, andFilter, ih]

theorem mem_run_allFilters (filters : List (CertifiedFilter Good))
    (candidates : List α) (x : α) :
    x ∈ run (allFilters filters) candidates ↔
      x ∈ candidates ∧ ∀ f, f ∈ filters → f.keep x = true := by
  rw [mem_run, allFilters_accepts]

theorem allFilters_append (left right : List (CertifiedFilter Good)) (x : α) :
    (allFilters (left ++ right)).keep x =
      ((allFilters left).keep x && (allFilters right).keep x) := by
  induction left with
  | nil => simp [allFilters, acceptAll]
  | cons f fs ih => simp [allFilters, andFilter, ih, Bool.and_assoc]

theorem run_allFilters_append (left right : List (CertifiedFilter Good))
    (candidates : List α) :
    run (allFilters right) (run (allFilters left) candidates) =
      run (allFilters (left ++ right)) candidates := by
  rw [run_and]
  apply run_congr
  intro x
  exact (allFilters_append left right x).symm

/-- Repeated filters and reordering do not change the retained list. -/
theorem run_allFilters_same_tests (left right : List (CertifiedFilter Good))
    (same : ∀ f, f ∈ left ↔ f ∈ right) (candidates : List α) :
    run (allFilters left) candidates = run (allFilters right) candidates := by
  apply run_equivalent
  intro x _
  simp only [allFilters_accepts]
  constructor
  · intro h f hf
    exact h f ((same f).mpr hf)
  · intro h f hf
    exact h f ((same f).mp hf)

theorem run_allFilters_perm (left right : List (CertifiedFilter Good))
    (permutation : left.Perm right) (candidates : List α) :
    run (allFilters left) candidates = run (allFilters right) candidates :=
  run_allFilters_same_tests left right (fun _ => permutation.mem_iff) candidates

/-- Exactness is relative to the supplied domain and requires separation. -/
theorem exact_on (f : CertifiedFilter Good) (candidates : List α)
    (separating : SeparatingOn f candidates) (x : α) :
    x ∈ run f candidates ↔ x ∈ candidates ∧ Good x := by
  constructor
  · intro hx
    rcases (mem_run f candidates x).mp hx with ⟨hd, ht⟩
    exact ⟨hd, separating x hd ht⟩
  · rintro ⟨hd, hg⟩
    exact run_preserves f candidates x hd hg

theorem exact_of_complete (f : CertifiedFilter Good) (candidates : List α)
    (complete : Complete Good candidates) (separating : SeparatingOn f candidates)
    (x : α) : x ∈ run f candidates ↔ Good x := by
  rw [exact_on f candidates separating x]
  exact ⟨And.right, fun hg => ⟨complete x hg, hg⟩⟩

/-- An empty result rules out genuine solutions only under domain completeness. -/
theorem empty_complete_impossible (f : CertifiedFilter Good) (candidates : List α)
    (complete : Complete Good candidates) (empty : run f candidates = []) :
    ¬ ∃ x, Good x := by
  rintro ⟨x, hg⟩
  have hx := run_preserves f candidates x (complete x hg) hg
  simp [empty] at hx

/-- A singleton identifies every genuine solution, but alone proves no existence. -/
theorem singleton_identifies (f : CertifiedFilter Good) (candidates : List α)
    (complete : Complete Good candidates) (w : α)
    (singleton : run f candidates = [w]) (x : α) (hg : Good x) : x = w := by
  have hx := run_preserves f candidates x (complete x hg) hg
  rw [singleton] at hx
  exact List.mem_singleton.mp hx

/-- Existence and initial-domain coverage make singleton correctness nonvacuous. -/
theorem singleton_correct (f : CertifiedFilter Good) (candidates : List α)
    (complete : Complete Good candidates) (existsGood : ∃ x, Good x)
    (w : α) (singleton : run f candidates = [w]) : Good w := by
  rcases existsGood with ⟨x, hg⟩
  have he := singleton_identifies f candidates complete w singleton x hg
  exact he ▸ hg

/-- A proof that a Boolean exclusion region contains no genuine solution. -/
structure CertifiedExclusion (Good : α → Prop) where
  excludes : α → Bool
  refutes : ∀ x, excludes x = true → ¬ Good x

/-- Sound exclusion certificates become solution-preserving filters by complement. -/
def ofExclusion (certificate : CertifiedExclusion Good) : CertifiedFilter Good where
  keep x := !certificate.excludes x
  preserves x hg := by
    cases hx : certificate.excludes x with
    | false => rfl
    | true => exact False.elim (certificate.refutes x hx hg)

/-- Pull back a necessary condition along a map preserving the solution relation. -/
def pullback {OtherGood : β → Prop} (map : α → β)
    (f : CertifiedFilter OtherGood) (valid : ∀ x, Good x → OtherGood (map x)) :
    CertifiedFilter Good where
  keep x := f.keep (map x)
  preserves x hg := f.preserves (map x) (valid x hg)

theorem pullback_keep {OtherGood : β → Prop} (map : α → β)
    (f : CertifiedFilter OtherGood) (valid : ∀ x, Good x → OtherGood (map x))
    (x : α) : (pullback map f valid).keep x = f.keep (map x) := rfl

/-- Filtering with the induced predicate commutes with mapping the finite list. -/
theorem run_pullback_map {OtherGood : β → Prop} (map : α → β)
    (f : CertifiedFilter OtherGood) (valid : ∀ x, Good x → OtherGood (map x))
    (candidates : List α) :
    (run (pullback map f valid) candidates).map map = run f (candidates.map map) := by
  simp [run, pullback, List.filter_map, Function.comp_def]

/-- A branch-specific certificate need only preserve solutions in its own domain. -/
structure Branch (Good : α → Prop) where
  domain : List α
  filter : CertifiedFilter (fun x => Good x ∧ x ∈ domain)

def runBranch (branch : Branch Good) : List α := run branch.filter branch.domain

/-- Branch results are combined by union-as-concatenation, allowing overlaps. -/
def runBranches (branches : List (Branch Good)) : List α :=
  branches.flatMap runBranch

/-- Every genuine solution lies in at least one of the supplied branch domains. -/
def BranchCover (Good : α → Prop) (branches : List (Branch Good)) : Prop :=
  ∀ x, Good x → ∃ branch, branch ∈ branches ∧ x ∈ branch.domain

theorem branch_preserves (branch : Branch Good) (x : α)
    (hx : x ∈ branch.domain) (hg : Good x) : x ∈ runBranch branch :=
  run_preserves branch.filter branch.domain x hx ⟨hg, hx⟩

theorem branches_never_add (branches : List (Branch Good)) (x : α)
    (hx : x ∈ runBranches branches) :
    ∃ branch, branch ∈ branches ∧ x ∈ branch.domain := by
  rcases List.mem_flatMap.mp hx with ⟨branch, hb, hr⟩
  exact ⟨branch, hb, run_never_adds branch.filter branch.domain x hr⟩

theorem branches_complete (branches : List (Branch Good))
    (covered : BranchCover Good branches) : Complete Good (runBranches branches) := by
  intro x hg
  rcases covered x hg with ⟨branch, hb, hd⟩
  exact List.mem_flatMap.mpr ⟨branch, hb, branch_preserves branch x hd hg⟩

theorem branches_singleton_correct (branches : List (Branch Good))
    (covered : BranchCover Good branches) (existsGood : ∃ x, Good x)
    (w : α) (singleton : runBranches branches = [w]) : Good w := by
  rcases existsGood with ⟨x, hg⟩
  have hx := branches_complete branches covered x hg
  rw [singleton] at hx
  exact (List.mem_singleton.mp hx) ▸ hg

end RSA.GeneralizedSieve

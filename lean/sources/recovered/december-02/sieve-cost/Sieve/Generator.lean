import Sieve.Execution
import Sieve.Observation

/-!
# A finite, proof-carrying sieve generator

The search space is declared: all positional sublists of supplied primitive
labels, interpreted as conjunctions. It contains 2^n entries (including repeats
if labels repeat). This is not an enumeration of all mathematical algorithms.

A finite soundness checker evaluates a supplied Boolean reference predicate on
the explicit domain. Passing it certifies only that domain; the reference work
must be charged. Alternatively, universal primitive preservation proofs imply
preservation for every generated conjunction without enumerating valid points.

An exact final verifier makes outputs of different sound combinations identical.
Rejecting fewer candidates can therefore be compared fairly by charging the
extra verification. No truth labels or efficient validity tests are inferred.
-/

namespace CertifiedSieve.Generator

def selections {ι : Type} : List ι → List (List ι)
  | [] => [[]]
  | label :: rest =>
      let previous := selections rest
      previous ++ previous.map (List.cons label)

theorem mem_selections_iff {ι : Type} (labels selected : List ι) :
    selected ∈ selections labels ↔ selected.Sublist labels := by
  induction labels generalizing selected with
  | nil => simp [selections]
  | cons label rest ih =>
    simp only [selections, List.mem_append, List.mem_map, ih,
      List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨tail, ht, heq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨tail, heq.symm, ht⟩
    · rintro (h | ⟨tail, heq, ht⟩)
      · exact Or.inl h
      · exact Or.inr ⟨tail, ht, heq.symm⟩

theorem selections_length {ι : Type} (labels : List ι) :
    (selections labels).length = 2 ^ labels.length := by
  induction labels with
  | nil => rfl
  | cons label rest ih =>
    simp [selections, ih, Nat.pow_succ, Nat.mul_two]

theorem selections_contains_empty {ι : Type} (labels : List ι) :
    [] ∈ selections labels :=
  (mem_selections_iff labels []).mpr (List.nil_sublist labels)

theorem selections_contains_all {ι : Type} (labels : List ι) :
    labels ∈ selections labels :=
  (mem_selections_iff labels labels).mpr (List.Sublist.refl labels)

def test {α ι : Type} (eval : ι → α → Bool) (selected : List ι) : α → Bool :=
  keepAll (selected.map eval)

theorem test_accepts_iff {α ι : Type} (eval : ι → α → Bool)
    (selected : List ι) (x : α) :
    test eval selected x = true ↔ ∀ label, label ∈ selected → eval label x = true := by
  simp [test, keepAll_eq_true, Accept]

theorem generated_preserves_of_primitives {α ι : Type}
    (eval : ι → α → Bool) (Good : α → Prop) (labels selected : List ι)
    (generated : selected ∈ selections labels)
    (primitiveSound : ∀ label, label ∈ labels → ∀ x, Good x → eval label x = true)
    (x : α) (good : Good x) : test eval selected x = true := by
  apply (test_accepts_iff eval selected x).mpr
  intro label present
  exact primitiveSound label (((mem_selections_iff labels selected).mp generated).subset present)
    x good

def soundCheck {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (selected : List ι) : Bool :=
  domain.all (fun x => !good x || test eval selected x)

theorem soundCheck_iff {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (selected : List ι) :
    soundCheck eval good domain selected = true ↔
      ∀ x, x ∈ domain → good x = true → test eval selected x = true := by
  simp only [soundCheck, List.all_eq_true]
  constructor
  · intro h x hx hg
    simpa [hg] using h x hx
  · intro h x hx
    cases hg : good x <;> simp [hg, h x hx]

def exactCheck {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (selected : List ι) : Bool :=
  domain.all (fun x => test eval selected x == good x)

theorem exactCheck_iff {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (selected : List ι) :
    exactCheck eval good domain selected = true ↔
      ∀ x, x ∈ domain → test eval selected x = good x := by
  simp [exactCheck]

def generate {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (labels : List ι) : List (List ι) :=
  (selections labels).filter (soundCheck eval good domain)

theorem generate_sound_and_complete {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (labels selected : List ι) :
    selected ∈ generate eval good domain labels ↔
      selected.Sublist labels ∧
      (∀ x, x ∈ domain → good x = true → test eval selected x = true) := by
  simp [generate, mem_selections_iff, soundCheck_iff]

theorem generate_length_bound {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (labels : List ι) :
    (generate eval good domain labels).length ≤ 2 ^ labels.length := by
  have h := List.length_filter_le (soundCheck eval good domain) (selections labels)
  simpa only [generate, selections_length] using h

theorem generate_contains_empty {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (labels : List ι) :
    [] ∈ generate eval good domain labels := by
  apply (generate_sound_and_complete eval good domain labels []).mpr
  exact ⟨List.nil_sublist labels, by simp [test, keepAll]⟩

theorem soundCheck_iff_all_primitives {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (selected : List ι) :
    soundCheck eval good domain selected = true ↔
      ∀ label, label ∈ selected → soundCheck eval good domain [label] = true := by
  simp only [soundCheck_iff, test_accepts_iff]
  constructor
  · intro h label hl x hx hg other ho
    have heq : other = label := by simpa using ho
    subst other
    exact h x hx hg label hl
  · intro h x hx hg label hl
    exact h label hl x hx hg label (by simp)

theorem soundCheck_eq_all_primitives {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (selected : List ι) :
    soundCheck eval good domain selected =
      selected.all (fun label => soundCheck eval good domain [label]) := by
  apply Bool.eq_iff_iff.mpr
  rw [soundCheck_iff_all_primitives, List.all_eq_true]

theorem selections_filter {ι : Type} (p : ι → Bool) (labels : List ι) :
    (selections labels).filter (fun selected => selected.all p) =
      selections (labels.filter p) := by
  induction labels with
  | nil => rfl
  | cons label rest ih =>
    cases hp : p label <;>
      simp [selections, List.filter_map, Function.comp_def, hp, ih]

def safeLabels {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (labels : List ι) : List ι :=
  labels.filter (fun label => soundCheck eval good domain [label])

/-- Remove unsafe primitives before constructing their exponentially many subsets. -/
def generateFast {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (labels : List ι) : List (List ι) :=
  selections (safeLabels eval good domain labels)

theorem generateFast_eq_generate {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (labels : List ι) :
    generateFast eval good domain labels = generate eval good domain labels := by
  have hfun : soundCheck eval good domain =
      (fun selected => selected.all (fun label => soundCheck eval good domain [label])) := by
    funext selected
    exact soundCheck_eq_all_primitives eval good domain selected
  rw [generate, hfun]
  exact (selections_filter (fun label => soundCheck eval good domain [label]) labels).symm

theorem generateFast_cardinality {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (labels : List ι) :
    (generateFast eval good domain labels).length =
      2 ^ (safeLabels eval good domain labels).length :=
  selections_length _

def safeLabelsCounted {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (labels : List ι) : List ι × Nat :=
  Cost.countedFilter (fun label => soundCheck eval good domain [label]) labels

/-- Calls of the finite primitive checker, not the work internal to that checker. -/
theorem safeLabelsCounted_spec {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (labels : List ι) :
    safeLabelsCounted eval good domain labels =
      (safeLabels eval good domain labels, labels.length) := by
  exact Cost.countedFilter_spec _ _

theorem generated_preserves {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (labels selected : List ι)
    (generated : selected ∈ generate eval good domain labels)
    (x : α) (hx : x ∈ domain) (hg : good x = true) :
    x ∈ domain.filter (test eval selected) := by
  exact List.mem_filter.mpr ⟨hx,
    ((generate_sound_and_complete eval good domain labels selected).mp generated).2 x hx hg⟩

theorem final_verifier_exact {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (selected : List ι)
    (sound : soundCheck eval good domain selected = true) :
    (domain.filter (test eval selected)).filter good = domain.filter good := by
  induction domain with
  | nil => rfl
  | cons x xs ih =>
    have hs := (soundCheck_iff eval good (x :: xs) selected).mp sound
    have ht : soundCheck eval good xs selected = true :=
      (soundCheck_iff eval good xs selected).mpr (fun y hy => hs y (by simp [hy]))
    have hi := ih ht
    cases hg : good x <;> cases hp : test eval selected x <;>
      simp [hg, hp, hi] at *

theorem generated_final_results_equal {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (labels left right : List ι)
    (hl : left ∈ generate eval good domain labels)
    (hr : right ∈ generate eval good domain labels) :
    (domain.filter (test eval left)).filter good =
      (domain.filter (test eval right)).filter good := by
  have soundOf := fun selected h =>
    (soundCheck_iff eval good domain selected).mpr
      ((generate_sound_and_complete eval good domain labels selected).mp h).2
  rw [final_verifier_exact eval good domain left (soundOf left hl),
    final_verifier_exact eval good domain right (soundOf right hr)]

def combine {ι : Type} (groups : List (List ι)) : List ι := groups.flatten

theorem combine_accepts_iff {α ι : Type} (eval : ι → α → Bool)
    (groups : List (List ι)) (x : α) :
    test eval (combine groups) x = true ↔
      ∀ group, group ∈ groups → test eval group x = true := by
  simp only [test_accepts_iff, combine, List.mem_flatten]
  constructor
  · intro h group hg label hl
    exact h label ⟨group, hg, hl⟩
  · intro h label ⟨group, hg, hl⟩
    exact h group hg label hl

theorem combine_sound {α ι : Type} (eval : ι → α → Bool)
    (good : α → Bool) (domain : List α) (groups : List (List ι))
    (sound : ∀ group, group ∈ groups → soundCheck eval good domain group = true) :
    soundCheck eval good domain (combine groups) = true := by
  apply (soundCheck_iff eval good domain _).mpr
  intro x hx hg
  apply (combine_accepts_iff eval groups x).mpr
  intro group present
  exact (soundCheck_iff eval good domain group).mp (sound group present) x hx hg

theorem combine_length {ι : Type} (groups : List (List ι)) :
    (combine groups).length = (groups.map List.length).sum := by
  simp [combine, List.length_flatten]

def execute {α ι : Type} (eval : ι → α → Bool)
    (selected : List ι) (domain : List α) : List α × Nat :=
  Execution.rowPipeline (selected.map eval) domain

theorem execute_spec {α ι : Type} (eval : ι → α → Bool)
    (selected : List ι) (domain : List α) :
    execute eval selected domain = Cost.pipeline (selected.map eval) domain :=
  Execution.rowPipeline_eq_columnPipeline _ _

theorem combine_execution_call_bound {α ι : Type} (eval : ι → α → Bool)
    (groups : List (List ι)) (domain : List α) :
    (execute eval (combine groups) domain).2 ≤
      (groups.map List.length).sum * domain.length := by
  rw [execute_spec]
  simpa [combine_length] using Cost.pipeline_work_bound ((combine groups).map eval) domain

def observationFamily {α β : Type} [DecidableEq β]
    (domain : List α) (good : α → Bool) (observations : List (α → β)) :
    List (α → Bool) :=
  observations.map (Observation.observedKeep domain good)

theorem observationFamily_sound {α β : Type} [DecidableEq β]
    (domain : List α) (good : α → Bool) (observations : List (α → β)) :
    SoundOn domain (fun x => good x = true) (observationFamily domain good observations) := by
  intro x hx hg test ht
  obtain ⟨obs, _, rfl⟩ := List.mem_map.mp ht
  exact Observation.observedKeep_preserves domain good obs x hx hg

theorem observationFamily_cardinality {α β : Type} [DecidableEq β]
    (domain : List α) (good : α → Bool) (observations : List (α → β)) :
    (observationFamily domain good observations).length = observations.length := by
  simp [observationFamily]

theorem empty_generator_does_not_prove_validity :
    generate (fun _ : Nat => fun _ : Nat => true) (fun _ => false) [0, 1] [] = [[]] ∧
    execute (fun _ : Nat => fun _ : Nat => true) [] [0, 1] = ([0, 1], 0) := by
  decide

theorem finite_certificate_does_not_extend_to_unseen_points :
    soundCheck (fun _ : Nat => fun x : Nat => x == 0) (fun _ => true) [0] [0] = true ∧
    test (fun _ : Nat => fun x : Nat => x == 0) [0] 1 = false := by
  decide

theorem nway_combination_example :
    combine [[0, 1], [2], [], [3, 4]] = [0, 1, 2, 3, 4] ∧
    (selections ([0, 1, 2, 3] : List Nat)).length = 16 := by
  decide

end CertifiedSieve.Generator

#print axioms CertifiedSieve.Generator.mem_selections_iff
#print axioms CertifiedSieve.Generator.selections_length
#print axioms CertifiedSieve.Generator.selections_contains_empty
#print axioms CertifiedSieve.Generator.selections_contains_all
#print axioms CertifiedSieve.Generator.test_accepts_iff
#print axioms CertifiedSieve.Generator.generated_preserves_of_primitives
#print axioms CertifiedSieve.Generator.soundCheck_iff
#print axioms CertifiedSieve.Generator.exactCheck_iff
#print axioms CertifiedSieve.Generator.generate_sound_and_complete
#print axioms CertifiedSieve.Generator.generate_length_bound
#print axioms CertifiedSieve.Generator.generate_contains_empty
#print axioms CertifiedSieve.Generator.soundCheck_iff_all_primitives
#print axioms CertifiedSieve.Generator.soundCheck_eq_all_primitives
#print axioms CertifiedSieve.Generator.selections_filter
#print axioms CertifiedSieve.Generator.generateFast_eq_generate
#print axioms CertifiedSieve.Generator.generateFast_cardinality
#print axioms CertifiedSieve.Generator.safeLabelsCounted_spec
#print axioms CertifiedSieve.Generator.generated_preserves
#print axioms CertifiedSieve.Generator.final_verifier_exact
#print axioms CertifiedSieve.Generator.generated_final_results_equal
#print axioms CertifiedSieve.Generator.combine_accepts_iff
#print axioms CertifiedSieve.Generator.combine_sound
#print axioms CertifiedSieve.Generator.combine_length
#print axioms CertifiedSieve.Generator.execute_spec
#print axioms CertifiedSieve.Generator.combine_execution_call_bound
#print axioms CertifiedSieve.Generator.observationFamily_sound
#print axioms CertifiedSieve.Generator.observationFamily_cardinality
#print axioms CertifiedSieve.Generator.empty_generator_does_not_prove_validity
#print axioms CertifiedSieve.Generator.finite_certificate_does_not_extend_to_unseen_points
#print axioms CertifiedSieve.Generator.nway_combination_example

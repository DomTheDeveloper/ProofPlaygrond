import Std

/-!
# Certified arithmetic sieves: complete master port

By Dom the Developer.

This Lean4.35 source preserves the theorem statements of the original445
theorem release and the17-theorem aggregate-period extension. Compiler
compatibility edits update division lemmas, explicit simplification and
deprecated names; they add no hypotheses, axioms, or admitted proofs.
The original Lean4.19 sources remain in projects/certified-sieves.
-/


/-! Generated from the Sieve/*.lean source modules. -/


/-! ## Source module: Sieve/Algebra.lean -/

/-!
# Certified finite sieves

An executable finite sieve retains exactly those candidate-list entries that
pass every Boolean test.  The theorems below certify preservation, composition,
refinement and exactness under explicit hypotheses.  They neither instantiate
a cryptographic solver nor assert a machine-time bound.
-/

namespace CertifiedSieve

abbrev Test (α : Type) := α → Bool

def Accept {α : Type} (tests : List (Test α)) (x : α) : Prop :=
  ∀ p, p ∈ tests → p x = true

def keepAll {α : Type} : List (Test α) → α → Bool
  | [], _ => true
  | p :: ps, x => p x && keepAll ps x

def run {α : Type} (tests : List (Test α)) (candidates : List α) : List α :=
  candidates.filter (keepAll tests)

theorem keepAll_eq_true {α : Type} (tests : List (Test α)) (x : α) :
    keepAll tests x = true ↔ Accept tests x := by
  induction tests with
  | nil => simp [keepAll, Accept]
  | cons p ps ih => simp [keepAll, Accept, ih]

theorem mem_run {α : Type} (tests : List (Test α))
    (candidates : List α) (x : α) :
    x ∈ run tests candidates ↔ x ∈ candidates ∧ Accept tests x := by
  simp [run, keepAll_eq_true]

theorem run_never_adds {α : Type} (tests : List (Test α))
    (candidates : List α) (x : α) (h : x ∈ run tests candidates) :
    x ∈ candidates :=
  ((mem_run tests candidates x).mp h).1

theorem accept_nil {α : Type} (x : α) : Accept [] x := by
  simp [Accept]

theorem accept_cons {α : Type} (p : Test α) (ps : List (Test α)) (x : α) :
    Accept (p :: ps) x ↔ p x = true ∧ Accept ps x := by
  simp [Accept]

theorem accept_append {α : Type} (left right : List (Test α)) (x : α) :
    Accept (left ++ right) x ↔ Accept left x ∧ Accept right x := by
  simp [Accept, or_imp, forall_and]

theorem run_nil {α : Type} (candidates : List α) :
    run [] candidates = candidates := by
  simp [run, keepAll]

theorem keepAll_append {α : Type} (left right : List (Test α)) (x : α) :
    keepAll (left ++ right) x = (keepAll left x && keepAll right x) := by
  induction left with
  | nil => simp [keepAll]
  | cons p ps ih => simp [keepAll, ih, Bool.and_assoc]

theorem composition {α : Type} (left right : List (Test α))
    (candidates : List α) :
    run right (run left candidates) = run (left ++ right) candidates := by
  simp only [run, List.filter_filter]
  have hp : (fun x => keepAll right x && keepAll left x) =
      keepAll (left ++ right) := by
    funext x
    rw [keepAll_append, Bool.and_comm]
  rw [hp]

theorem composition_membership {α : Type} (left right : List (Test α))
    (candidates : List α) (x : α) :
    x ∈ run right (run left candidates) ↔
      x ∈ run (left ++ right) candidates := by
  simp [mem_run, accept_append, and_assoc]

def SameAcceptance {α : Type} (left right : List (Test α)) : Prop :=
  ∀ x, Accept left x ↔ Accept right x

theorem keepAll_congr {α : Type} {left right : List (Test α)}
    (h : SameAcceptance left right) (x : α) :
    keepAll left x = keepAll right x := by
  have ht : keepAll left x = true ↔ keepAll right x = true := by
    rw [keepAll_eq_true, keepAll_eq_true]
    exact h x
  cases hl : keepAll left x <;> cases hr : keepAll right x <;> simp_all

theorem run_congr {α : Type} {left right : List (Test α)}
    (h : SameAcceptance left right) (candidates : List α) :
    run left candidates = run right candidates := by
  unfold run
  have hp : keepAll left = keepAll right := by
    funext x
    exact keepAll_congr h x
  rw [hp]

theorem sameAcceptance_of_same_tests {α : Type}
    {left right : List (Test α)}
    (h : ∀ p, p ∈ left ↔ p ∈ right) : SameAcceptance left right := by
  intro x
  constructor
  · intro hx p hp
    exact hx p ((h p).mpr hp)
  · intro hx p hp
    exact hx p ((h p).mp hp)

theorem permutation_invariant {α : Type} {left right : List (Test α)}
    (h : left.Perm right) (candidates : List α) :
    run left candidates = run right candidates := by
  apply run_congr
  apply sameAcceptance_of_same_tests
  intro p
  exact h.mem_iff

theorem duplicate_test_invariant {α : Type} (p : Test α)
    (ps : List (Test α)) (candidates : List α) :
    run (p :: p :: ps) candidates = run (p :: ps) candidates := by
  apply run_congr
  intro x
  simp [accept_cons]

theorem duplicate_family_invariant {α : Type} (tests : List (Test α))
    (candidates : List α) :
    run (tests ++ tests) candidates = run tests candidates := by
  apply run_congr
  intro x
  simp [accept_append]

theorem implied_test_is_redundant {α : Type} (p : Test α)
    (tests : List (Test α))
    (implied : ∀ x, Accept tests x → p x = true)
    (candidates : List α) :
    run (p :: tests) candidates = run tests candidates := by
  apply run_congr
  intro x
  rw [accept_cons]
  constructor
  · exact And.right
  · intro hx
    exact ⟨implied x hx, hx⟩

def Refines {α : Type} (strong weak : List (Test α)) : Prop :=
  ∀ x, Accept strong x → Accept weak x

theorem sameAcceptance_iff_mutual_refinement {α : Type}
    (left right : List (Test α)) :
    SameAcceptance left right ↔ Refines left right ∧ Refines right left := by
  constructor
  · intro h
    exact ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩
  · rintro ⟨hl, hr⟩ x
    exact ⟨hl x, hr x⟩

theorem refines_refl {α : Type} (tests : List (Test α)) :
    Refines tests tests := by
  intro x hx
  exact hx

theorem refines_trans {α : Type} {a b c : List (Test α)}
    (hab : Refines a b) (hbc : Refines b c) : Refines a c := by
  intro x hx
  exact hbc x (hab x hx)

theorem refinement_survivors {α : Type} {strong weak : List (Test α)}
    (h : Refines strong weak) (candidates : List α) (x : α) :
    x ∈ run strong candidates → x ∈ run weak candidates := by
  intro hx
  rcases (mem_run strong candidates x).mp hx with ⟨hmem, hacc⟩
  exact (mem_run weak candidates x).mpr ⟨hmem, h x hacc⟩

theorem appended_family_refines_left {α : Type}
    (left right : List (Test α)) : Refines (left ++ right) left := by
  intro x hx
  exact ((accept_append left right x).mp hx).1

theorem appended_family_refines_right {α : Type}
    (left right : List (Test α)) : Refines (left ++ right) right := by
  intro x hx
  exact ((accept_append left right x).mp hx).2

def SoundOn {α : Type} (candidates : List α) (Good : α → Prop)
    (tests : List (Test α)) : Prop :=
  ∀ x, x ∈ candidates → Good x → Accept tests x

def SeparatingOn {α : Type} (candidates : List α) (Good : α → Prop)
    (tests : List (Test α)) : Prop :=
  ∀ x, x ∈ candidates → Accept tests x → Good x

theorem sound_preserves_valid {α : Type} {candidates : List α}
    {Good : α → Prop} {tests : List (Test α)}
    (sound : SoundOn candidates Good tests) (x : α)
    (hx : x ∈ candidates) (hg : Good x) : x ∈ run tests candidates :=
  (mem_run tests candidates x).mpr ⟨hx, sound x hx hg⟩

theorem sound_append {α : Type} {candidates : List α} {Good : α → Prop}
    {left right : List (Test α)}
    (hl : SoundOn candidates Good left)
    (hr : SoundOn candidates Good right) :
    SoundOn candidates Good (left ++ right) := by
  intro x hx hg
  exact (accept_append left right x).mpr ⟨hl x hx hg, hr x hx hg⟩

theorem exactness_of_sound_and_separating {α : Type}
    {candidates : List α} {Good : α → Prop} {tests : List (Test α)}
    (sound : SoundOn candidates Good tests)
    (separating : SeparatingOn candidates Good tests) (x : α) :
    x ∈ run tests candidates ↔ x ∈ candidates ∧ Good x := by
  constructor
  · intro h
    rcases (mem_run tests candidates x).mp h with ⟨hx, ha⟩
    exact ⟨hx, separating x hx ha⟩
  · rintro ⟨hx, hg⟩
    exact sound_preserves_valid sound x hx hg

def RejectsFalseOn {α : Type} (candidates : List α) (Good : α → Prop)
    (tests : List (Test α)) : Prop :=
  ∀ x, x ∈ candidates → ¬ Good x →
    ∃ p, p ∈ tests ∧ p x = false

theorem separating_of_rejects_false {α : Type}
    {candidates : List α} {Good : α → Prop} {tests : List (Test α)}
    (rejects : RejectsFalseOn candidates Good tests) :
    SeparatingOn candidates Good tests := by
  classical
  intro x hx ha
  by_cases hg : Good x
  · exact hg
  · rcases rejects x hx hg with ⟨p, hp, hfalse⟩
    have htrue := ha p hp
    rw [hfalse] at htrue
    cases htrue

theorem sound_unique_survivor {α : Type} {candidates : List α}
    {Good : α → Prop} {tests : List (Test α)}
    (sound : SoundOn candidates Good tests) (w : α)
    (unique : ∀ x, x ∈ run tests candidates → x = w) :
    ∀ x, x ∈ candidates → Good x → x = w := by
  intro x hx hg
  exact unique x (sound_preserves_valid sound x hx hg)

/- A singleton represents a valid answer only when validity is known to have
   a witness in the initial domain.  Soundness alone does not provide one. -/
theorem valid_unique_survivor_of_exists {α : Type} {candidates : List α}
    {Good : α → Prop} {tests : List (Test α)}
    (sound : SoundOn candidates Good tests) (w : α)
    (unique : ∀ x, x ∈ run tests candidates → x = w)
    (existsGood : ∃ x, x ∈ candidates ∧ Good x) : Good w := by
  rcases existsGood with ⟨x, hx, hg⟩
  have heq := sound_unique_survivor sound w unique x hx hg
  exact heq ▸ hg

/- Region-specific sieves preserve valid points in the union only when the
   regions cover those points.  Separate local correctness is insufficient
   to claim coverage of a larger domain. -/
theorem covered_union_preserves {α : Type} {left right : List α}
    {Good : α → Prop} {lf rf : List (Test α)}
    (sl : SoundOn left Good lf) (sr : SoundOn right Good rf)
    (x : α) (covered : x ∈ left ∨ x ∈ right) (hg : Good x) :
    x ∈ run lf left ++ run rf right := by
  apply List.mem_append.mpr
  rcases covered with hx | hx
  · exact Or.inl (sound_preserves_valid sl x hx hg)
  · exact Or.inr (sound_preserves_valid sr x hx hg)

end CertifiedSieve

-- Every theorem is audited transitively; no unfinished proof or custom axiom
-- is used.  Ordinary logical axioms may be reported by the Lean kernel.
#print axioms CertifiedSieve.keepAll_eq_true
#print axioms CertifiedSieve.mem_run
#print axioms CertifiedSieve.run_never_adds
#print axioms CertifiedSieve.accept_nil
#print axioms CertifiedSieve.accept_cons
#print axioms CertifiedSieve.accept_append
#print axioms CertifiedSieve.run_nil
#print axioms CertifiedSieve.keepAll_append
#print axioms CertifiedSieve.composition
#print axioms CertifiedSieve.composition_membership
#print axioms CertifiedSieve.keepAll_congr
#print axioms CertifiedSieve.run_congr
#print axioms CertifiedSieve.sameAcceptance_of_same_tests
#print axioms CertifiedSieve.permutation_invariant
#print axioms CertifiedSieve.duplicate_test_invariant
#print axioms CertifiedSieve.duplicate_family_invariant
#print axioms CertifiedSieve.implied_test_is_redundant
#print axioms CertifiedSieve.sameAcceptance_iff_mutual_refinement
#print axioms CertifiedSieve.refines_refl
#print axioms CertifiedSieve.refines_trans
#print axioms CertifiedSieve.refinement_survivors
#print axioms CertifiedSieve.appended_family_refines_left
#print axioms CertifiedSieve.appended_family_refines_right
#print axioms CertifiedSieve.sound_preserves_valid
#print axioms CertifiedSieve.sound_append
#print axioms CertifiedSieve.exactness_of_sound_and_separating
#print axioms CertifiedSieve.separating_of_rejects_false
#print axioms CertifiedSieve.sound_unique_survivor
#print axioms CertifiedSieve.valid_unique_survivor_of_exists
#print axioms CertifiedSieve.covered_union_preserves


/-! ## Source module: Sieve/Information.lean -/

/-!
# What a sieve can infer from a fixed observation

`bestObserved obs Good` is the saturation of `Good` along observation fibers.
It is an existential specification, not an efficient implementation.  Its
optimality is relative to one chosen observation map and one soundness notion;
it is not a lower bound against arbitrary algorithms.

The shared-witness and projection theorems make witness compatibility explicit.
Separate local existential statements can hold with incompatible witnesses.
-/

namespace CertifiedSieve.Information

def bestObserved {α β : Type} (obs : α → β) (Good : α → Prop)
    (x : α) : Prop :=
  ∃ y, Good y ∧ obs y = obs x

def PredicateSound {α : Type} (Good Keep : α → Prop) : Prop :=
  ∀ x, Good x → Keep x

def ObservationInvariant {α β : Type} (obs : α → β)
    (Keep : α → Prop) : Prop :=
  ∀ x y, obs x = obs y → (Keep x ↔ Keep y)

theorem bestObserved_sound {α β : Type} (obs : α → β)
    (Good : α → Prop) : PredicateSound Good (bestObserved obs Good) := by
  intro x hx
  exact ⟨x, hx, rfl⟩

theorem bestObserved_invariant {α β : Type} (obs : α → β)
    (Good : α → Prop) :
    ObservationInvariant obs (bestObserved obs Good) := by
  intro x y hxy
  constructor
  · rintro ⟨z, hz, hzx⟩
    exact ⟨z, hz, hzx.trans hxy⟩
  · rintro ⟨z, hz, hzy⟩
    exact ⟨z, hz, hzy.trans hxy.symm⟩

/- Any sound predicate restricted to the same observations must accept every
   point accepted by bestObserved.  "Strongest" means fewest accepted points. -/
theorem bestObserved_strongest {α β : Type} (obs : α → β)
    (Good Keep : α → Prop) (sound : PredicateSound Good Keep)
    (invariant : ObservationInvariant obs Keep) :
    ∀ x, bestObserved obs Good x → Keep x := by
  rintro x ⟨y, hy, hobs⟩
  exact (invariant y x hobs).mp (sound y hy)

theorem observed_predicate_is_invariant {α β : Type} (obs : α → β)
    (Q : β → Prop) : ObservationInvariant obs (fun x => Q (obs x)) := by
  intro x y hxy
  change Q (obs x) ↔ Q (obs y)
  rw [hxy]

theorem bestObserved_strongest_observed {α β : Type} (obs : α → β)
    (Good : α → Prop) (Q : β → Prop)
    (sound : ∀ x, Good x → Q (obs x)) :
    ∀ x, bestObserved obs Good x → Q (obs x) :=
  bestObserved_strongest obs Good (fun x => Q (obs x)) sound
    (observed_predicate_is_invariant obs Q)

theorem bestObserved_exact_iff_fiber_constant {α β : Type}
    (obs : α → β) (Good : α → Prop) :
    (∀ x, bestObserved obs Good x ↔ Good x) ↔
      ObservationInvariant obs Good := by
  constructor
  · intro exactness x y hxy
    constructor
    · intro hx
      exact (exactness y).mp ⟨x, hx, hxy⟩
    · intro hy
      exact (exactness x).mp ⟨y, hy, hxy.symm⟩
  · intro invariant x
    constructor
    · rintro ⟨y, hy, hobs⟩
      exact (invariant y x hobs).mp hy
    · intro hx
      exact bestObserved_sound obs Good x hx

theorem bestObserved_idempotent {α β : Type} (obs : α → β)
    (Good : α → Prop) (x : α) :
    bestObserved obs (bestObserved obs Good) x ↔ bestObserved obs Good x := by
  constructor
  · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
    exact ⟨z, hz, hzy.trans hyx⟩
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem bestObserved_monotone {α β : Type} (obs : α → β)
    {Good Better : α → Prop} (h : ∀ x, Good x → Better x) :
    ∀ x, bestObserved obs Good x → bestObserved obs Better x := by
  rintro x ⟨y, hy, hobs⟩
  exact ⟨y, h y hy, hobs⟩

theorem same_fiber_false_positive {α β : Type} (obs : α → β)
    (Good : α → Prop) (good bad : α) (hg : Good good)
    (hb : ¬ Good bad) (same : obs good = obs bad) :
    bestObserved obs Good bad ∧ ¬ Good bad :=
  ⟨⟨good, hg, same⟩, hb⟩

theorem no_exact_sound_observed_predicate {α β : Type} (obs : α → β)
    (Good : α → Prop) (good bad : α) (hg : Good good)
    (hb : ¬ Good bad) (same : obs good = obs bad) :
    ¬ ∃ Keep : α → Prop,
      PredicateSound Good Keep ∧ ObservationInvariant obs Keep ∧
      (∀ x, Keep x → Good x) := by
  rintro ⟨Keep, sound, invariant, exactness⟩
  have keptBad := (invariant good bad same).mp (sound good hg)
  exact hb (exactness bad keptBad)

def Determines {α β γ : Type} (fine : α → β) (coarse : α → γ) : Prop :=
  ∀ x y, fine x = fine y → coarse x = coarse y

theorem determines_of_decoder {α β γ : Type}
    (fine : α → β) (coarse : α → γ) (decode : β → γ)
    (h : ∀ x, coarse x = decode (fine x)) : Determines fine coarse := by
  intro x y hxy
  rw [h x, h y, hxy]

theorem finer_observation_refines {α β γ : Type}
    (fine : α → β) (coarse : α → γ) (Good : α → Prop)
    (determines : Determines fine coarse) :
    ∀ x, bestObserved fine Good x → bestObserved coarse Good x := by
  rintro x ⟨y, hy, hobs⟩
  exact ⟨y, hy, determines y x hobs⟩

theorem joint_observation_implies_separate {α β γ : Type}
    (left : α → β) (right : α → γ) (Good : α → Prop) (x : α) :
    bestObserved (fun y => (left y, right y)) Good x →
      bestObserved left Good x ∧ bestObserved right Good x := by
  rintro ⟨y, hy, hobs⟩
  exact ⟨⟨y, hy, congrArg Prod.fst hobs⟩,
         ⟨y, hy, congrArg Prod.snd hobs⟩⟩

def differentBits (x : Bool × Bool) : Prop := x.1 ≠ x.2

theorem separate_observations_counterexample :
    bestObserved Prod.fst differentBits (false, false) ∧
    bestObserved Prod.snd differentBits (false, false) ∧
    ¬ bestObserved (fun x : Bool × Bool => (x.1, x.2))
        differentBits (false, false) := by
  refine ⟨⟨(false, true), ?_, rfl⟩, ⟨(true, false), ?_, rfl⟩, ?_⟩
  · change false ≠ true
    intro h
    cases h
  · change true ≠ false
    intro h
    cases h
  · rintro ⟨⟨a, b⟩, hgood, hobs⟩
    have ha : a = false := congrArg Prod.fst hobs
    have hb : b = false := congrArg Prod.snd hobs
    exact hgood (ha.trans hb.symm)

theorem shared_witness_implies_individual {ι α : Type} (R : ι → α → Prop) :
    (∃ x, ∀ i, R i x) → ∀ i, ∃ x, R i x := by
  rintro ⟨x, hx⟩ i
  exact ⟨x, hx i⟩

theorem individual_witnesses_do_not_imply_shared :
    (∀ i : Bool, ∃ x : Bool, x = i) ∧
    ¬ (∃ x : Bool, ∀ i : Bool, x = i) := by
  constructor
  · intro i
    exact ⟨i, rfl⟩
  · rintro ⟨x, hx⟩
    have impossible : false = true := (hx false).symm.trans (hx true)
    cases impossible

def project {α β : Type} (f : α → β) (P : α → Prop) (y : β) : Prop :=
  ∃ x, P x ∧ f x = y

theorem projection_intersection_subset {α β : Type} (f : α → β)
    (P Q : α → Prop) (y : β) :
    project f (fun x => P x ∧ Q x) y → project f P y ∧ project f Q y := by
  rintro ⟨x, ⟨hp, hq⟩, hxy⟩
  exact ⟨⟨x, hp, hxy⟩, ⟨x, hq, hxy⟩⟩

theorem projection_intersection_exact_if_injective {α β : Type}
    (f : α → β) (injective : ∀ x z, f x = f z → x = z)
    (P Q : α → Prop) (y : β) :
    project f (fun x => P x ∧ Q x) y ↔ project f P y ∧ project f Q y := by
  constructor
  · exact projection_intersection_subset f P Q y
  · rintro ⟨⟨x, hp, hxy⟩, ⟨z, hq, hzy⟩⟩
    have hxz : x = z := injective x z (hxy.trans hzy.symm)
    exact ⟨x, ⟨hp, hxz.symm ▸ hq⟩, hxy⟩

theorem projection_intersection_can_be_strict :
    project (fun _ : Bool => ()) (fun x => x = false) () ∧
    project (fun _ : Bool => ()) (fun x => x = true) () ∧
    ¬ project (fun _ : Bool => ()) (fun x => x = false ∧ x = true) () := by
  refine ⟨⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩, ?_⟩
  rintro ⟨x, ⟨hf, ht⟩, _⟩
  have impossible : false = true := hf.symm.trans ht
  cases impossible

def pullback {α β : Type} (f : α → β) (Q : β → Prop) (x : α) : Prop :=
  Q (f x)

theorem pullback_sound {α β : Type} (f : α → β) (Good : α → Prop)
    (Keep : β → Prop) (sound : PredicateSound (project f Good) Keep) :
    PredicateSound Good (pullback f Keep) := by
  intro x hx
  exact sound (f x) ⟨x, hx, rfl⟩

theorem bestObserved_is_project_then_pullback {α β : Type}
    (obs : α → β) (Good : α → Prop) (x : α) :
    bestObserved obs Good x ↔ pullback obs (project obs Good) x := by
  rfl

end CertifiedSieve.Information

#print axioms CertifiedSieve.Information.bestObserved_sound
#print axioms CertifiedSieve.Information.bestObserved_invariant
#print axioms CertifiedSieve.Information.bestObserved_strongest
#print axioms CertifiedSieve.Information.observed_predicate_is_invariant
#print axioms CertifiedSieve.Information.bestObserved_strongest_observed
#print axioms CertifiedSieve.Information.bestObserved_exact_iff_fiber_constant
#print axioms CertifiedSieve.Information.bestObserved_idempotent
#print axioms CertifiedSieve.Information.bestObserved_monotone
#print axioms CertifiedSieve.Information.same_fiber_false_positive
#print axioms CertifiedSieve.Information.no_exact_sound_observed_predicate
#print axioms CertifiedSieve.Information.determines_of_decoder
#print axioms CertifiedSieve.Information.finer_observation_refines
#print axioms CertifiedSieve.Information.joint_observation_implies_separate
#print axioms CertifiedSieve.Information.separate_observations_counterexample
#print axioms CertifiedSieve.Information.shared_witness_implies_individual
#print axioms CertifiedSieve.Information.individual_witnesses_do_not_imply_shared
#print axioms CertifiedSieve.Information.projection_intersection_subset
#print axioms CertifiedSieve.Information.projection_intersection_exact_if_injective
#print axioms CertifiedSieve.Information.projection_intersection_can_be_strict
#print axioms CertifiedSieve.Information.pullback_sound
#print axioms CertifiedSieve.Information.bestObserved_is_project_then_pullback


/-! ## Source module: Sieve/Instances.lean -/

/-!
# Concrete mathematical kernels for sieve certificates

These definitions are congruence, square, product-map, and interval predicates.
They are not implementations or runtime certificates of complete factoring
algorithms. `ExactSquare` and `ModularSquare` are mathematical propositions;
no procedure for finding their witnesses is provided. All use of intervals
preserves a target only under an explicit coverage hypothesis.
-/

namespace CertifiedSieve.Instances

def Congruent (modulus a b : Nat) : Prop := a % modulus = b % modulus

def modularEqualityTest {α : Type} (modulus : Nat)
    (left right : α → Nat) (x : α) : Bool :=
  decide (left x % modulus = right x % modulus)

theorem modularEqualityTest_spec {α : Type} (modulus : Nat)
    (left right : α → Nat) (x : α) :
    modularEqualityTest modulus left right x = true ↔
      Congruent modulus (left x) (right x) := by
  simp [modularEqualityTest, Congruent]

theorem exact_equality_passes {α : Type} (modulus : Nat)
    (left right : α → Nat) (x : α) (h : left x = right x) :
    modularEqualityTest modulus left right x = true := by
  simp [modularEqualityTest, h]

theorem modulus_refinement {small large a b : Nat}
    (hdiv : small ∣ large) (h : Congruent large a b) :
    Congruent small a b := by
  unfold Congruent at h ⊢
  calc
    a % small = (a % large) % small := (Nat.mod_mod_of_dvd a hdiv).symm
    _ = (b % large) % small := congrArg (fun n => n % small) h
    _ = b % small := Nat.mod_mod_of_dvd b hdiv

theorem congruent_add {modulus a b c d : Nat}
    (hleft : Congruent modulus a b) (hright : Congruent modulus c d) :
    Congruent modulus (a + c) (b + d) := by
  unfold Congruent at *
  calc
    (a + c) % modulus = (a % modulus + c % modulus) % modulus :=
      Nat.add_mod a c modulus
    _ = (b % modulus + d % modulus) % modulus := by rw [hleft, hright]
    _ = (b + d) % modulus := (Nat.add_mod b d modulus).symm

theorem congruent_mul {modulus a b c d : Nat}
    (hleft : Congruent modulus a b) (hright : Congruent modulus c d) :
    Congruent modulus (a * c) (b * d) := by
  unfold Congruent at *
  calc
    (a * c) % modulus = (a % modulus * (c % modulus)) % modulus :=
      Nat.mul_mod a c modulus
    _ = (b % modulus * (d % modulus)) % modulus := by rw [hleft, hright]
    _ = (b * d) % modulus := (Nat.mul_mod b d modulus).symm

theorem sum_projection (modulus a b : Nat) :
    (a + b) % modulus = ((a % modulus) + (b % modulus)) % modulus :=
  Nat.add_mod a b modulus

theorem product_projection (modulus a b : Nat) :
    (a * b) % modulus = ((a % modulus) * (b % modulus)) % modulus :=
  Nat.mul_mod a b modulus

def ExactSquare (value : Nat) : Prop := ∃ root : Nat, root * root = value

def ModularSquare (modulus value : Nat) : Prop :=
  ∃ root : Nat, Congruent modulus (root * root) value

theorem exact_square_passes_modular_square {value : Nat}
    (h : ExactSquare value) (modulus : Nat) : ModularSquare modulus value := by
  obtain ⟨root, hroot⟩ := h
  exact ⟨root, congrArg (fun n => n % modulus) hroot⟩

theorem modular_square_modulus_refinement {small large value : Nat}
    (hdiv : small ∣ large) (h : ModularSquare large value) :
    ModularSquare small value := by
  obtain ⟨root, hroot⟩ := h
  exact ⟨root, modulus_refinement hdiv hroot⟩

theorem product_relation_map {α β : Type} [Mul α] [Mul β]
    (f : α → β) (hmul : ∀ x y, f (x * y) = f x * f y)
    (a b n : α) (hproduct : a * b = n) :
    f a * f b = f n := by
  rw [← hmul, hproduct]

theorem product_relation_map_iff_of_injective {α β : Type} [Mul α] [Mul β]
    (f : α → β) (hmul : ∀ x y, f (x * y) = f x * f y)
    (hinjective : ∀ {x y}, f x = f y → x = y) (a b n : α) :
    f a * f b = f n ↔ a * b = n := by
  constructor
  · intro h
    apply hinjective
    rw [hmul]
    exact h
  · exact product_relation_map f hmul a b n

def InClosedInterval (lo hi x : Nat) : Prop := lo ≤ x ∧ x ≤ hi

def intervalTest (lo hi x : Nat) : Bool := decide (lo ≤ x ∧ x ≤ hi)

theorem intervalTest_spec (lo hi x : Nat) :
    intervalTest lo hi x = true ↔ InClosedInterval lo hi x := by
  simp [intervalTest, InClosedInterval]

theorem interval_preserves_under_coverage (valid : Nat → Prop) (lo hi : Nat)
    (coverage : ∀ x, valid x → InClosedInterval lo hi x)
    (x : Nat) (hx : valid x) : intervalTest lo hi x = true :=
  (intervalTest_spec lo hi x).2 (coverage x hx)

theorem interval_intersection (lo₁ hi₁ lo₂ hi₂ x : Nat) :
    InClosedInterval (max lo₁ lo₂) (min hi₁ hi₂) x ↔
      InClosedInterval lo₁ hi₁ x ∧ InClosedInterval lo₂ hi₂ x := by
  unfold InClosedInterval
  omega

theorem reversed_interval_empty {lo hi x : Nat} (h : hi < lo) :
    ¬ InClosedInterval lo hi x := by
  unfold InClosedInterval
  omega

/- Signed arithmetic is required for unrestricted subtraction identities. -/
theorem signed_discriminant_identity (p q : Int) :
    (p + q) * (p + q) - 4 * (p * q) = (p - q) * (p - q) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  simp only [Int.mul_comm q p]
  omega

theorem signed_shared_curve_identity (a b p q : Int) :
    (a * q + b * p) * (a * q + b * p) -
      (a * q - b * p) * (a * q - b * p) =
      4 * (a * b) * (p * q) := by
  have h : ∀ x y : Int,
      (x + y) * (x + y) - (x - y) * (x - y) = 4 * (x * y) := by
    intro x y
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    simp only [Int.mul_comm y x]
    omega
  rw [h]
  ac_rfl

/- Closed counterexamples are checked by the ordinary kernel evaluator. -/
theorem natural_subtraction_congruence_pitfall :
    (5 : Nat) ∣ (1 * 1 - 2 * 2) ∧
      (1 * 1 : Nat) % 5 ≠ (2 * 2 : Nat) % 5 := by
  decide

theorem common_gcd_factor_cannot_be_dropped :
    Nat.gcd (5 * 3) (5 * 3) ≠ 3 := by
  decide

theorem local_square_condition_not_exact :
    ModularSquare 5 21 ∧ ¬ ExactSquare 21 := by
  constructor
  · exact ⟨1, by unfold Congruent; decide⟩
  · intro ⟨root, hroot⟩
    have hsmall : root < 5 := by
      have hbound : ¬ 5 ≤ root := by
        intro hle
        have hsq : 5 * 5 ≤ root * root := Nat.mul_le_mul hle hle
        omega
      omega
    have cases : root = 0 ∨ root = 1 ∨ root = 2 ∨ root = 3 ∨ root = 4 := by omega
    rcases cases with h | h | h | h | h <;> subst root <;> simp at hroot

end CertifiedSieve.Instances

#print axioms CertifiedSieve.Instances.modularEqualityTest_spec
#print axioms CertifiedSieve.Instances.exact_equality_passes
#print axioms CertifiedSieve.Instances.modulus_refinement
#print axioms CertifiedSieve.Instances.congruent_add
#print axioms CertifiedSieve.Instances.congruent_mul
#print axioms CertifiedSieve.Instances.sum_projection
#print axioms CertifiedSieve.Instances.product_projection
#print axioms CertifiedSieve.Instances.exact_square_passes_modular_square
#print axioms CertifiedSieve.Instances.modular_square_modulus_refinement
#print axioms CertifiedSieve.Instances.product_relation_map
#print axioms CertifiedSieve.Instances.product_relation_map_iff_of_injective
#print axioms CertifiedSieve.Instances.intervalTest_spec
#print axioms CertifiedSieve.Instances.interval_preserves_under_coverage
#print axioms CertifiedSieve.Instances.interval_intersection
#print axioms CertifiedSieve.Instances.reversed_interval_empty
#print axioms CertifiedSieve.Instances.signed_discriminant_identity
#print axioms CertifiedSieve.Instances.signed_shared_curve_identity
#print axioms CertifiedSieve.Instances.natural_subtraction_congruence_pitfall
#print axioms CertifiedSieve.Instances.common_gcd_factor_cannot_be_dropped
#print axioms CertifiedSieve.Instances.local_square_condition_not_exact


/-! ## Source module: Sieve/Cost.lean -/

/-!
# Exact predicate-call accounting for a finite sieve

Each invocation of one Boolean predicate on one candidate costs one unit in
this model. Arithmetic, allocation, and the internal work of predicates have no
machine-time bound here. These are operation-count certificates only.
-/

namespace CertifiedSieve.Cost

def countedFilter {α : Type} (p : α → Bool) : List α → List α × Nat
  | [] => ([], 0)
  | x :: xs =>
      let r := countedFilter p xs
      if p x then (x :: r.1, r.2 + 1) else (r.1, r.2 + 1)

theorem countedFilter_spec {α : Type} (p : α → Bool) (xs : List α) :
    countedFilter p xs = (xs.filter p, xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [countedFilter, ih, hp]

def pipeline {α : Type} : List (α → Bool) → List α → List α × Nat
  | [], xs => (xs, 0)
  | p :: ps, xs =>
      let first := countedFilter p xs
      let rest := pipeline ps first.1
      (rest.1, first.2 + rest.2)

theorem pipeline_cons {α : Type} (p : α → Bool)
    (ps : List (α → Bool)) (xs : List α) :
    pipeline (p :: ps) xs =
      ((pipeline ps (xs.filter p)).1,
       xs.length + (pipeline ps (xs.filter p)).2) := by
  simp [pipeline, countedFilter_spec]

theorem pipeline_work_bound {α : Type}
    (tests : List (α → Bool)) (xs : List α) :
    (pipeline tests xs).2 ≤ tests.length * xs.length := by
  induction tests generalizing xs with
  | nil => simp [pipeline]
  | cons p ps ih =>
    rw [pipeline_cons]
    simp only [List.length_cons]
    have hs : (xs.filter p).length ≤ xs.length := List.length_filter_le p xs
    have hm : ps.length * (xs.filter p).length ≤ ps.length * xs.length :=
      Nat.mul_le_mul_left ps.length hs
    calc
      xs.length + (pipeline ps (xs.filter p)).2
          ≤ xs.length + ps.length * xs.length :=
        Nat.add_le_add_left (Nat.le_trans (ih (xs.filter p)) hm) xs.length
      _ = (ps.length + 1) * xs.length := by
        simp [Nat.add_mul, Nat.add_comm]

theorem filter_idempotent {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).filter p = xs.filter p := by
  simp [List.filter_filter]

theorem duplicate_same_survivors {α : Type} (p : α → Bool)
    (ps : List (α → Bool)) (xs : List α) :
    (pipeline (p :: p :: ps) xs).1 = (pipeline (p :: ps) xs).1 := by
  simp [pipeline_cons]

theorem duplicate_extra_work {α : Type} (p : α → Bool)
    (ps : List (α → Bool)) (xs : List α) :
    (pipeline (p :: p :: ps) xs).2 =
      (pipeline (p :: ps) xs).2 + (xs.filter p).length := by
  simp [pipeline_cons,
    Nat.add_comm, Nat.add_left_comm]

theorem remove_duplicate_never_more_work {α : Type} (p : α → Bool)
    (ps : List (α → Bool)) (xs : List α) :
    (pipeline (p :: ps) xs).2 ≤ (pipeline (p :: p :: ps) xs).2 := by
  rw [duplicate_extra_work]
  omega

theorem order_can_change_work :
    (pipeline [(fun _ : Nat => true), (fun _ => false)] [0, 1, 2]).2 = 6 ∧
    (pipeline [(fun _ : Nat => false), (fun _ => true)] [0, 1, 2]).2 = 3 ∧
    (pipeline [(fun _ : Nat => true), (fun _ => false)] [0, 1, 2]).1 =
      (pipeline [(fun _ : Nat => false), (fun _ => true)] [0, 1, 2]).1 := by
  decide

theorem implied_filter_no_change {α : Type} (strong weak : α → Bool)
    (implied : ∀ x, strong x = true → weak x = true) (xs : List α) :
    (xs.filter strong).filter weak = xs.filter strong := by
  simp only [List.filter_filter]
  have heq : (fun x => weak x && strong x) = strong := by
    funext x
    cases hs : strong x with
    | false => simp
    | true => simp [implied x hs]
  rw [heq]

theorem implied_same_survivors {α : Type} (strong weak : α → Bool)
    (implied : ∀ x, strong x = true → weak x = true)
    (rest : List (α → Bool)) (xs : List α) :
    (pipeline (strong :: weak :: rest) xs).1 =
      (pipeline (strong :: rest) xs).1 := by
  simp [pipeline_cons, implied_filter_no_change strong weak implied]

theorem implied_extra_work {α : Type} (strong weak : α → Bool)
    (implied : ∀ x, strong x = true → weak x = true)
    (rest : List (α → Bool)) (xs : List α) :
    (pipeline (strong :: weak :: rest) xs).2 =
      (pipeline (strong :: rest) xs).2 + (xs.filter strong).length := by
  simp [pipeline_cons, implied_filter_no_change strong weak implied,
    Nat.add_comm, Nat.add_left_comm]

end CertifiedSieve.Cost

#print axioms CertifiedSieve.Cost.countedFilter_spec
#print axioms CertifiedSieve.Cost.pipeline_cons
#print axioms CertifiedSieve.Cost.pipeline_work_bound
#print axioms CertifiedSieve.Cost.filter_idempotent
#print axioms CertifiedSieve.Cost.duplicate_same_survivors
#print axioms CertifiedSieve.Cost.duplicate_extra_work
#print axioms CertifiedSieve.Cost.remove_duplicate_never_more_work
#print axioms CertifiedSieve.Cost.order_can_change_work
#print axioms CertifiedSieve.Cost.implied_filter_no_change
#print axioms CertifiedSieve.Cost.implied_same_survivors
#print axioms CertifiedSieve.Cost.implied_extra_work


/-! ## Source module: Sieve/Relations.lean -/

/-!
# Arithmetic relation certificates

These proofs combine supplied certificates. They do not discover relations,
select dependencies, compute algebraic square roots, or recover factors.
-/

namespace CertifiedSieve.Relations

def product : List Nat → Nat
  | [] => 1
  | x :: xs => x * product xs

def Congruent (modulus x y : Nat) : Prop := x % modulus = y % modulus

theorem congruent_mul {m a b c d : Nat}
    (h₁ : Congruent m a b) (h₂ : Congruent m c d) :
    Congruent m (a * c) (b * d) := by
  unfold Congruent at *
  calc
    (a * c) % m = ((a % m) * (c % m)) % m := Nat.mul_mod a c m
    _ = ((b % m) * (d % m)) % m := by rw [h₁, h₂]
    _ = (b * d) % m := (Nat.mul_mod b d m).symm

theorem products_congruent (m : Nat) (pairs : List (Nat × Nat))
    (certified : ∀ pair, pair ∈ pairs → Congruent m pair.1 pair.2) :
    Congruent m (product (pairs.map Prod.fst))
      (product (pairs.map Prod.snd)) := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    simp only [List.map_cons, product]
    apply congruent_mul
    · exact certified pair (by simp)
    · apply ih
      intro q hq
      exact certified q (by simp [hq])

theorem product_of_squares (xs : List Nat) :
    product (xs.map (fun x => x * x)) = product xs * product xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, product, ih]
    ac_rfl

def CertifiedSquareRelation (m : Nat) (pair : Nat × Nat) : Prop :=
  Congruent m (pair.1 * pair.1) pair.2

theorem combine_square_relations (m : Nat) (pairs : List (Nat × Nat))
    (certified : ∀ pair, pair ∈ pairs → CertifiedSquareRelation m pair)
    (root : Nat) (square_certificate : product (pairs.map Prod.snd) = root * root) :
    Congruent m
      (product (pairs.map Prod.fst) * product (pairs.map Prod.fst))
      (root * root) := by
  have h : Congruent m
      (product (pairs.map (fun pair => pair.1 * pair.1)))
      (product (pairs.map Prod.snd)) := by
    clear square_certificate
    induction pairs with
    | nil => rfl
    | cons pair pairs ih =>
      simp only [List.map_cons, product]
      apply congruent_mul
      · exact certified pair (by simp)
      · apply ih
        intro q hq
        exact certified q (by simp [hq])
  have squares : product (pairs.map (fun pair => pair.1 * pair.1)) =
      product (pairs.map Prod.fst) * product (pairs.map Prod.fst) := by
    simpa only [List.map_map, Function.comp_def] using product_of_squares (pairs.map Prod.fst)
  rw [squares, square_certificate] at h
  exact h

theorem even_exponent_square (base exponent : Nat) :
    base ^ (2 * exponent) = base ^ exponent * base ^ exponent := by
  have h : 2 * exponent = exponent + exponent := by omega
  rw [h, Nat.pow_add]

def evenPowerProduct (terms : List (Nat × Nat)) : Nat :=
  product (terms.map (fun term => term.1 ^ (2 * term.2)))

def halfPowerProduct (terms : List (Nat × Nat)) : Nat :=
  product (terms.map (fun term => term.1 ^ term.2))

theorem even_power_product_square (terms : List (Nat × Nat)) :
    evenPowerProduct terms = halfPowerProduct terms * halfPowerProduct terms := by
  unfold evenPowerProduct halfPowerProduct
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    simp only [List.map_cons, product]
    rw [even_exponent_square, ih]
    ac_rfl

end CertifiedSieve.Relations

#print axioms CertifiedSieve.Relations.congruent_mul
#print axioms CertifiedSieve.Relations.products_congruent
#print axioms CertifiedSieve.Relations.product_of_squares
#print axioms CertifiedSieve.Relations.combine_square_relations
#print axioms CertifiedSieve.Relations.even_exponent_square
#print axioms CertifiedSieve.Relations.even_power_product_square


/-! ## Source module: Sieve/Bridge.lean -/

/-! Output equivalence does not transfer a clock to an unrelated executable. -/

namespace CertifiedSieve.Bridge

theorem pipeline_result_eq_run {α : Type}
    (tests : List (α → Bool)) (xs : List α) :
    (Cost.pipeline tests xs).1 = run tests xs := by
  induction tests generalizing xs with
  | nil => simp [Cost.pipeline, run_nil]
  | cons p ps ih =>
    have single : run [p] xs = xs.filter p := by simp [run, keepAll]
    calc
      (Cost.pipeline (p :: ps) xs).1 = (Cost.pipeline ps (xs.filter p)).1 := by
        rw [Cost.pipeline_cons]
      _ = run ps (xs.filter p) := ih (xs.filter p)
      _ = run ps (run [p] xs) := by rw [single]
      _ = run (p :: ps) xs := by simpa using composition [p] ps xs

theorem modular_divisor_test_implied {α : Type}
    (small large : Nat) (divides : small ∣ large)
    (left right : α → Nat) :
    ∀ x, Instances.modularEqualityTest large left right x = true →
      Instances.modularEqualityTest small left right x = true := by
  intro x hx
  apply (Instances.modularEqualityTest_spec small left right x).mpr
  apply Instances.modulus_refinement divides
  exact (Instances.modularEqualityTest_spec large left right x).mp hx

theorem redundant_modulus_certificate {α : Type}
    (small large : Nat) (divides : small ∣ large)
    (left right : α → Nat) (rest : List (α → Bool)) (xs : List α) :
    let strong := Instances.modularEqualityTest large left right
    let weak := Instances.modularEqualityTest small left right
    (Cost.pipeline (strong :: weak :: rest) xs).1 =
      (Cost.pipeline (strong :: rest) xs).1 ∧
    (Cost.pipeline (strong :: weak :: rest) xs).2 =
      (Cost.pipeline (strong :: rest) xs).2 + (xs.filter strong).length := by
  dsimp
  have h := modular_divisor_test_implied small large divides left right
  exact ⟨Cost.implied_same_survivors _ _ h rest xs,
    Cost.implied_extra_work _ _ h rest xs⟩

end CertifiedSieve.Bridge

#print axioms CertifiedSieve.Bridge.pipeline_result_eq_run
#print axioms CertifiedSieve.Bridge.modular_divisor_test_implied
#print axioms CertifiedSieve.Bridge.redundant_modulus_certificate


/-! ## Source module: Sieve/PrimeSieve.lean -/

/-!
# Exhaustive proper-divisor filtering for finite prime generation

This is a deliberately simple, completely specified finite sieve:
test every candidate against its smaller possible divisors, then filter a
finite range. It is not the optimized marking algorithm of Eratosthenes.
The theorems below certify its accepted set and output membership.
They do not claim an optimized runtime or a machine-level complexity bound.
-/

namespace CertifiedSieve.PrimeSieve

/-- The elementary divisor-based specification of primality. -/
def primeSpec (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- Finite, executable proper-divisor filtering. -/
def passes (n : Nat) : Bool :=
  decide (2 ≤ n) &&
    (List.range n).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

/-- Every number from zero through the inclusive bound is tested. -/
def primeSieve (bound : Nat) : List Nat :=
  (List.range (bound + 1)).filter passes

theorem passes_iff_primeSpec (n : Nat) :
    passes n = true ↔ primeSpec n := by
  unfold passes primeSpec
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro d hd
    have hnpos : 0 < n := by omega
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hnpos
    have hdle : d ≤ n := Nat.le_of_dvd hnpos hd
    by_cases heq : d = n
    · exact Or.inr heq
    · have hdlt : d < n := by omega
      have htest := h.2 d hdlt
      have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hd
      have hsmall : d < 2 := by
        rcases htest with hsmall | hnot
        · exact hsmall
        · exact False.elim (hnot hmod)
      exact Or.inl (by omega)
  · intro h
    refine ⟨h.1, ?_⟩
    intro d hdlt
    by_cases hsmall : d < 2
    · exact Or.inl hsmall
    · apply Or.inr
      intro hmod
      have hd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases h.2 d hd with hunit | hself
      · omega
      · omega

theorem mem_primeSieve_iff (bound n : Nat) :
    n ∈ primeSieve bound ↔ n ≤ bound ∧ primeSpec n := by
  constructor
  · intro h
    have hfilter := List.mem_filter.mp h
    have hlt : n < bound + 1 := List.mem_range.mp hfilter.1
    exact ⟨by omega, (passes_iff_primeSpec n).1 hfilter.2⟩
  · intro h
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (by omega),
      (passes_iff_primeSpec n).2 h.2⟩

theorem primeSieve_sound {bound n : Nat}
    (h : n ∈ primeSieve bound) : primeSpec n :=
  ((mem_primeSieve_iff bound n).1 h).2

theorem primeSieve_complete {bound n : Nat}
    (hbound : n ≤ bound) (hprime : primeSpec n) :
    n ∈ primeSieve bound :=
  (mem_primeSieve_iff bound n).2 ⟨hbound, hprime⟩

end CertifiedSieve.PrimeSieve

#print axioms CertifiedSieve.PrimeSieve.passes_iff_primeSpec
#print axioms CertifiedSieve.PrimeSieve.mem_primeSieve_iff
#print axioms CertifiedSieve.PrimeSieve.primeSieve_sound
#print axioms CertifiedSieve.PrimeSieve.primeSieve_complete



/-! ## Source module: Sieve/Polynomial.lean -/

/-!
# A verified compiler for finite polynomial equation sieves

Arithmetic syntax has natural constants and variables, addition, multiplication,
and natural powers. An integer-coefficient polynomial equation over natural
variables can be represented after moving negative terms to the opposite side.
There is intentionally no truncated-subtraction constructor.

The modular evaluator reduces every arithmetic node. Powers use explicitly
repeated modular multiplication; no logarithmic exponentiation cost is claimed.
The compiler preserves all exact solutions of a supplied system in a supplied
finite candidate list. Neither candidate generation nor fast global solution
finding is part of the theorem.
-/

namespace CertifiedSieve.Polynomial

inductive Expr (ν : Type) where
  | const : Nat → Expr ν
  | var : ν → Expr ν
  | add : Expr ν → Expr ν → Expr ν
  | mul : Expr ν → Expr ν → Expr ν
  | pow : Expr ν → Nat → Expr ν

def eval {ν : Type} (assignment : ν → Nat) : Expr ν → Nat
  | .const n => n
  | .var v => assignment v
  | .add x y => eval assignment x + eval assignment y
  | .mul x y => eval assignment x * eval assignment y
  | .pow x n => eval assignment x ^ n

def powMod (modulus base : Nat) : Nat → Nat
  | 0 => 1 % modulus
  | n + 1 => (powMod modulus base n * (base % modulus)) % modulus

theorem powMod_eq_mod (modulus base exponent : Nat) :
    powMod modulus base exponent = base ^ exponent % modulus := by
  induction exponent with
  | zero => simp [powMod]
  | succ n ih =>
    rw [powMod, ih, Nat.pow_succ]
    exact (Nat.mul_mod _ _ _).symm

def evalMod {ν : Type} (modulus : Nat) (assignment : ν → Nat) : Expr ν → Nat
  | .const n => n % modulus
  | .var v => assignment v % modulus
  | .add x y => (evalMod modulus assignment x + evalMod modulus assignment y) % modulus
  | .mul x y => (evalMod modulus assignment x * evalMod modulus assignment y) % modulus
  | .pow x n => powMod modulus (evalMod modulus assignment x) n

theorem powMod_base_mod (modulus base exponent : Nat) :
    powMod modulus (base % modulus) exponent = powMod modulus base exponent := by
  induction exponent with
  | zero => rfl
  | succ n ih => simp [powMod, ih]

theorem evalMod_eq_mod {ν : Type} (modulus : Nat)
    (assignment : ν → Nat) (expression : Expr ν) :
    evalMod modulus assignment expression = eval assignment expression % modulus := by
  induction expression with
  | const n => rfl
  | var v => rfl
  | add x y ihx ihy =>
    simp only [evalMod, eval, ihx, ihy]
    exact (Nat.add_mod _ _ _).symm
  | mul x y ihx ihy =>
    simp only [evalMod, eval, ihx, ihy]
    exact (Nat.mul_mod _ _ _).symm
  | pow x n ih =>
    change powMod modulus (evalMod modulus assignment x) n = eval assignment x ^ n % modulus
    rw [ih, powMod_base_mod, powMod_eq_mod]

theorem evalMod_lt {ν : Type} {modulus : Nat} (positive : 0 < modulus)
    (assignment : ν → Nat) (expression : Expr ν) :
    evalMod modulus assignment expression < modulus := by
  rw [evalMod_eq_mod]
  exact Nat.mod_lt _ positive

theorem evalMod_assignment_congr {ν : Type} (modulus : Nat)
    (left right : ν → Nat)
    (same : ∀ v, left v % modulus = right v % modulus) (expression : Expr ν) :
    evalMod modulus left expression = evalMod modulus right expression := by
  induction expression with
  | const n => rfl
  | var v => exact same v
  | add x y ihx ihy => simp only [evalMod, ihx, ihy]
  | mul x y ihx ihy => simp only [evalMod, ihx, ihy]
  | pow x n ih => simp only [evalMod, ih]

theorem eval_congruent_assignments {ν : Type} (modulus : Nat)
    (left right : ν → Nat)
    (same : ∀ v, left v % modulus = right v % modulus) (expression : Expr ν) :
    eval left expression % modulus = eval right expression % modulus := by
  rw [← evalMod_eq_mod, ← evalMod_eq_mod]
  exact evalMod_assignment_congr modulus left right same expression

structure Equation (ν : Type) where
  left : Expr ν
  right : Expr ν

def Holds {ν : Type} (equation : Equation ν) (assignment : ν → Nat) : Prop :=
  eval assignment equation.left = eval assignment equation.right

def equationTest {ν : Type} (modulus : Nat) (equation : Equation ν)
    (assignment : ν → Nat) : Bool :=
  decide (evalMod modulus assignment equation.left =
    evalMod modulus assignment equation.right)

theorem equationTest_spec {ν : Type} (modulus : Nat) (equation : Equation ν)
    (assignment : ν → Nat) :
    equationTest modulus equation assignment = true ↔
      Instances.Congruent modulus (eval assignment equation.left)
        (eval assignment equation.right) := by
  simp [equationTest, evalMod_eq_mod, Instances.Congruent]

theorem exact_equation_passes {ν : Type} (modulus : Nat) (equation : Equation ν)
    (assignment : ν → Nat) (exactness : Holds equation assignment) :
    equationTest modulus equation assignment = true := by
  apply (equationTest_spec modulus equation assignment).mpr
  exact congrArg (fun n => n % modulus) exactness

theorem equationTest_refinement {ν : Type} {small large : Nat}
    (divides : small ∣ large) (equation : Equation ν) (assignment : ν → Nat) :
    equationTest large equation assignment = true →
      equationTest small equation assignment = true := by
  intro h
  apply (equationTest_spec small equation assignment).mpr
  apply Instances.modulus_refinement divides
  exact (equationTest_spec large equation assignment).mp h

theorem modulus_zero_is_exact {ν : Type} (equation : Equation ν)
    (assignment : ν → Nat) :
    equationTest 0 equation assignment = true ↔ Holds equation assignment := by
  simp [equationTest, evalMod_eq_mod, Holds]

theorem modulus_one_is_vacuous {ν : Type} (equation : Equation ν)
    (assignment : ν → Nat) : equationTest 1 equation assignment = true := by
  simp [equationTest, evalMod_eq_mod, Nat.mod_one]

def swap {ν : Type} (equation : Equation ν) : Equation ν :=
  ⟨equation.right, equation.left⟩

theorem swap_test {ν : Type} (modulus : Nat) (equation : Equation ν)
    (assignment : ν → Nat) :
    equationTest modulus (swap equation) assignment = equationTest modulus equation assignment := by
  by_cases h : evalMod modulus assignment equation.left = evalMod modulus assignment equation.right
  · simp [equationTest, swap, h]
  · simp [equationTest, swap, h, Ne.symm h]

def Satisfies {ν : Type} (system : List (Equation ν)) (assignment : ν → Nat) : Prop :=
  ∀ equation, equation ∈ system → Holds equation assignment

def systemTests {ν : Type} (modulus : Nat) (system : List (Equation ν)) :
    List ((ν → Nat) → Bool) :=
  system.map (equationTest modulus)

theorem accept_systemTests {ν : Type} (modulus : Nat) (system : List (Equation ν))
    (assignment : ν → Nat) :
    Accept (systemTests modulus system) assignment ↔
      ∀ equation, equation ∈ system → equationTest modulus equation assignment = true := by
  simp [Accept, systemTests]

theorem exact_system_passes {ν : Type} (modulus : Nat) (system : List (Equation ν))
    (assignment : ν → Nat) (exactness : Satisfies system assignment) :
    Accept (systemTests modulus system) assignment := by
  apply (accept_systemTests modulus system assignment).mpr
  intro equation member
  exact exact_equation_passes modulus equation assignment (exactness equation member)

theorem compiled_system_sound {ν : Type} (modulus : Nat) (system : List (Equation ν))
    (candidates : List (ν → Nat)) :
    SoundOn candidates (Satisfies system) (systemTests modulus system) := by
  intro assignment _ exactness
  exact exact_system_passes modulus system assignment exactness

theorem compiled_system_preserves {ν : Type} (modulus : Nat) (system : List (Equation ν))
    (candidates : List (ν → Nat)) (assignment : ν → Nat)
    (member : assignment ∈ candidates) (exactness : Satisfies system assignment) :
    assignment ∈ run (systemTests modulus system) candidates := by
  exact sound_preserves_valid (compiled_system_sound modulus system candidates)
    assignment member exactness

theorem compiled_system_refines {ν : Type} {small large : Nat}
    (divides : small ∣ large) (system : List (Equation ν)) :
    Refines (systemTests large system) (systemTests small system) := by
  intro assignment accepted
  apply (accept_systemTests small system assignment).mpr
  intro equation member
  exact equationTest_refinement divides equation assignment
    ((accept_systemTests large system assignment).mp accepted equation member)

theorem compiled_divisor_modulus_redundant {ν : Type} {small large : Nat}
    (divides : small ∣ large) (system : List (Equation ν))
    (candidates : List (ν → Nat)) :
    run (systemTests large system ++ systemTests small system) candidates =
      run (systemTests large system) candidates := by
  apply run_congr
  intro assignment
  rw [accept_append]
  constructor
  · exact And.left
  · intro accepted
    exact ⟨accepted, compiled_system_refines divides system assignment accepted⟩

/- A list of moduli supplies a collection of necessary conditions. -/
def compile {ν : Type} (moduli : List Nat) (system : List (Equation ν)) :
    List ((ν → Nat) → Bool) :=
  moduli.flatMap (fun modulus => systemTests modulus system)

theorem accept_compile {ν : Type} (moduli : List Nat) (system : List (Equation ν))
    (assignment : ν → Nat) :
    Accept (compile moduli system) assignment ↔
      ∀ modulus, modulus ∈ moduli → Accept (systemTests modulus system) assignment := by
  simp only [Accept, compile, List.mem_flatMap]
  constructor
  · intro accepted modulus member p hp
    exact accepted p ⟨modulus, member, hp⟩
  · intro accepted p hp
    rcases hp with ⟨modulus, member, hp⟩
    exact accepted modulus member p hp

theorem compiled_family_sound {ν : Type} (moduli : List Nat) (system : List (Equation ν))
    (candidates : List (ν → Nat)) :
    SoundOn candidates (Satisfies system) (compile moduli system) := by
  intro assignment _ exactness
  apply (accept_compile moduli system assignment).mpr
  intro modulus _
  exact exact_system_passes modulus system assignment exactness

theorem compiled_family_membership {ν : Type} (moduli : List Nat)
    (system : List (Equation ν)) (candidates : List (ν → Nat)) (assignment : ν → Nat) :
    assignment ∈ run (compile moduli system) candidates ↔
      assignment ∈ candidates ∧
        ∀ modulus, modulus ∈ moduli →
          ∀ equation, equation ∈ system →
            eval assignment equation.left % modulus =
              eval assignment equation.right % modulus := by
  simp [mem_run, accept_compile, accept_systemTests, equationTest_spec,
    Instances.Congruent]

/- The same residue assignments cannot be distinguished by this compiled
   observation family, even when the expression syntax has arbitrarily high degree. -/
theorem compile_residue_invariant {ν : Type} (moduli : List Nat)
    (system : List (Equation ν)) (left right : ν → Nat)
    (same : ∀ modulus, modulus ∈ moduli →
      ∀ v, left v % modulus = right v % modulus) :
    Accept (compile moduli system) left ↔ Accept (compile moduli system) right := by
  rw [accept_compile, accept_compile]
  constructor
  · intro accepted modulus member
    apply (accept_systemTests modulus system right).mpr
    intro equation eqmember
    have h := (accept_systemTests modulus system left).mp
      (accepted modulus member) equation eqmember
    simpa only [equationTest,
      evalMod_assignment_congr modulus left right (same modulus member)] using h
  · intro accepted modulus member
    apply (accept_systemTests modulus system left).mpr
    intro equation eqmember
    have h := (accept_systemTests modulus system right).mp
      (accepted modulus member) equation eqmember
    simpa only [equationTest,
      evalMod_assignment_congr modulus left right (same modulus member)] using h

/- Modular equality is exact when both nonnegative values are below the modulus.
   This is a representation bound, not a cheaply discoverable bound. -/
theorem exact_if_both_values_below_modulus {ν : Type} (modulus : Nat)
    (equation : Equation ν) (assignment : ν → Nat)
    (left_bound : eval assignment equation.left < modulus)
    (right_bound : eval assignment equation.right < modulus) :
    equationTest modulus equation assignment = true ↔ Holds equation assignment := by
  rw [equationTest_spec]
  unfold Instances.Congruent Holds
  rw [Nat.mod_eq_of_lt left_bound, Nat.mod_eq_of_lt right_bound]


/- Equations derived solely by these algebraic rules do not cut down the
   modular survivor set once all their premises have been tested. -/
def addEquations {ν : Type} (left right : Equation ν) : Equation ν :=
  ⟨.add left.left right.left, .add left.right right.right⟩

def multiplyEquations {ν : Type} (left right : Equation ν) : Equation ν :=
  ⟨.mul left.left right.left, .mul left.right right.right⟩

def powerEquation {ν : Type} (equation : Equation ν) (exponent : Nat) : Equation ν :=
  ⟨.pow equation.left exponent, .pow equation.right exponent⟩

theorem add_equations_pass {ν : Type} (modulus : Nat)
    (left right : Equation ν) (assignment : ν → Nat)
    (hl : equationTest modulus left assignment = true)
    (hr : equationTest modulus right assignment = true) :
    equationTest modulus (addEquations left right) assignment = true := by
  apply (equationTest_spec modulus _ assignment).mpr
  exact Instances.congruent_add ((equationTest_spec modulus left assignment).mp hl)
    ((equationTest_spec modulus right assignment).mp hr)

theorem multiply_equations_pass {ν : Type} (modulus : Nat)
    (left right : Equation ν) (assignment : ν → Nat)
    (hl : equationTest modulus left assignment = true)
    (hr : equationTest modulus right assignment = true) :
    equationTest modulus (multiplyEquations left right) assignment = true := by
  apply (equationTest_spec modulus _ assignment).mpr
  exact Instances.congruent_mul ((equationTest_spec modulus left assignment).mp hl)
    ((equationTest_spec modulus right assignment).mp hr)

theorem power_equation_pass {ν : Type} (modulus : Nat)
    (equation : Equation ν) (exponent : Nat) (assignment : ν → Nat)
    (h : equationTest modulus equation assignment = true) :
    equationTest modulus (powerEquation equation exponent) assignment = true := by
  have equality : evalMod modulus assignment equation.left =
      evalMod modulus assignment equation.right := by
    simpa only [equationTest, decide_eq_true_eq] using h
  simp only [equationTest, powerEquation, evalMod, equality, decide_true]

inductive Derivation {ν : Type} (system : List (Equation ν)) : Equation ν → Type where
  | premise (equation : Equation ν) (member : equation ∈ system) :
      Derivation system equation
  | refl (expression : Expr ν) : Derivation system ⟨expression, expression⟩
  | symm {equation : Equation ν} (proof : Derivation system equation) :
      Derivation system (swap equation)
  | add {left right : Equation ν}
      (left_proof : Derivation system left) (right_proof : Derivation system right) :
      Derivation system (addEquations left right)
  | mul {left right : Equation ν}
      (left_proof : Derivation system left) (right_proof : Derivation system right) :
      Derivation system (multiplyEquations left right)
  | pow {equation : Equation ν} (proof : Derivation system equation) (exponent : Nat) :
      Derivation system (powerEquation equation exponent)
  | trans (left middle right : Expr ν)
      (first : Derivation system ⟨left, middle⟩)
      (second : Derivation system ⟨middle, right⟩) :
      Derivation system ⟨left, right⟩

theorem derivation_modular_sound {ν : Type} {system : List (Equation ν)}
    {equation : Equation ν} (derivation : Derivation system equation)
    (modulus : Nat) (assignment : ν → Nat)
    (premises : Accept (systemTests modulus system) assignment) :
    equationTest modulus equation assignment = true := by
  induction derivation with
  | premise equation member =>
    exact (accept_systemTests modulus system assignment).mp premises equation member
  | refl expression => simp [equationTest]
  | symm proof ih => rw [swap_test]; exact ih
  | add left_proof right_proof ihl ihr => exact add_equations_pass modulus _ _ assignment ihl ihr
  | mul left_proof right_proof ihl ihr => exact multiply_equations_pass modulus _ _ assignment ihl ihr
  | pow proof exponent ih => exact power_equation_pass modulus _ exponent assignment ih
  | trans left middle right first second ihfirst ihsecond =>
    apply (equationTest_spec modulus _ assignment).mpr
    have hfirst := (equationTest_spec modulus _ assignment).mp ihfirst
    have hsecond := (equationTest_spec modulus _ assignment).mp ihsecond
    exact hfirst.trans hsecond

theorem derivation_exact_sound {ν : Type} {system : List (Equation ν)}
    {equation : Equation ν} (derivation : Derivation system equation)
    (assignment : ν → Nat) (premises : Satisfies system assignment) :
    Holds equation assignment := by
  apply (modulus_zero_is_exact equation assignment).mp
  exact derivation_modular_sound derivation 0 assignment
    (exact_system_passes 0 system assignment premises)

theorem derived_equation_redundant {ν : Type} {system : List (Equation ν)}
    {equation : Equation ν} (derivation : Derivation system equation)
    (modulus : Nat) (candidates : List (ν → Nat)) :
    run (equationTest modulus equation :: systemTests modulus system) candidates =
      run (systemTests modulus system) candidates := by
  apply implied_test_is_redundant
  intro assignment premises
  exact derivation_modular_sound derivation modulus assignment premises

theorem derived_equation_redundant_in_compilation {ν : Type}
    {system : List (Equation ν)} {equation : Equation ν}
    (derivation : Derivation system equation) (moduli : List Nat) (modulus : Nat)
    (member : modulus ∈ moduli) (candidates : List (ν → Nat)) :
    run (equationTest modulus equation :: compile moduli system) candidates =
      run (compile moduli system) candidates := by
  apply implied_test_is_redundant
  intro assignment premises
  exact derivation_modular_sound derivation modulus assignment
    ((accept_compile moduli system assignment).mp premises modulus member)

end CertifiedSieve.Polynomial

#print axioms CertifiedSieve.Polynomial.powMod_eq_mod
#print axioms CertifiedSieve.Polynomial.powMod_base_mod
#print axioms CertifiedSieve.Polynomial.evalMod_eq_mod
#print axioms CertifiedSieve.Polynomial.evalMod_lt
#print axioms CertifiedSieve.Polynomial.evalMod_assignment_congr
#print axioms CertifiedSieve.Polynomial.eval_congruent_assignments
#print axioms CertifiedSieve.Polynomial.equationTest_spec
#print axioms CertifiedSieve.Polynomial.exact_equation_passes
#print axioms CertifiedSieve.Polynomial.equationTest_refinement
#print axioms CertifiedSieve.Polynomial.modulus_zero_is_exact
#print axioms CertifiedSieve.Polynomial.modulus_one_is_vacuous
#print axioms CertifiedSieve.Polynomial.swap_test
#print axioms CertifiedSieve.Polynomial.accept_systemTests
#print axioms CertifiedSieve.Polynomial.exact_system_passes
#print axioms CertifiedSieve.Polynomial.compiled_system_sound
#print axioms CertifiedSieve.Polynomial.compiled_system_preserves
#print axioms CertifiedSieve.Polynomial.compiled_system_refines
#print axioms CertifiedSieve.Polynomial.compiled_divisor_modulus_redundant
#print axioms CertifiedSieve.Polynomial.accept_compile
#print axioms CertifiedSieve.Polynomial.compiled_family_sound
#print axioms CertifiedSieve.Polynomial.compiled_family_membership
#print axioms CertifiedSieve.Polynomial.compile_residue_invariant
#print axioms CertifiedSieve.Polynomial.exact_if_both_values_below_modulus
#print axioms CertifiedSieve.Polynomial.add_equations_pass
#print axioms CertifiedSieve.Polynomial.multiply_equations_pass
#print axioms CertifiedSieve.Polynomial.derivation_modular_sound
#print axioms CertifiedSieve.Polynomial.derivation_exact_sound
#print axioms CertifiedSieve.Polynomial.derived_equation_redundant
#print axioms CertifiedSieve.Polynomial.derived_equation_redundant_in_compilation

#print axioms CertifiedSieve.Polynomial.power_equation_pass


/-! ## Source module: Sieve/Cancellation.lean -/

/-!
# Exact floor-difference cancellation

All divisions in this module are Int Euclidean divisions, so with D > 0 they
are mathematical floors even when P is negative. The identities apply to
arbitrary integer-valued data; no polynomial, reflection, or complete-period
hypothesis is needed for the identities themselves. Enumeration-free evaluation
of the resulting root counts is a separate algorithmic problem.
-/

namespace CertifiedSieve.Cancellation

def floorDiff (P E D : Int) : Int := (P + E) / D - P / D

def carry (P E D : Int) : Int := if D ≤ P % D + E then 1 else 0

theorem arbitrary_offset_decomposition (P E D : Int) (hD : 0 < D) :
    floorDiff P E D = E / D + carry P (E % D) D := by
  unfold floorDiff carry
  rw [Int.add_ediv_of_pos hD]
  omega

theorem small_offset_cancellation (P E D : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    floorDiff P E D = carry P E D := by
  rw [arbitrary_offset_decomposition P E D hD,
    Int.ediv_eq_zero_of_lt hE hED, Int.emod_eq_of_lt hE hED]
  omega

theorem small_offset_zero_or_one (P E D : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    floorDiff P E D = 0 ∨ floorDiff P E D = 1 := by
  rw [small_offset_cancellation P E D hD hE hED]
  unfold carry
  split <;> simp

theorem small_offset_eq_one_iff (P E D : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    floorDiff P E D = 1 ↔ D ≤ P % D + E := by
  rw [small_offset_cancellation P E D hD hE hED]
  unfold carry
  split <;> simp_all

theorem small_offset_eq_zero_iff (P E D : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    floorDiff P E D = 0 ↔ P % D + E < D := by
  rw [small_offset_cancellation P E D hD hE hED]
  unfold carry
  split <;> simp_all <;> omega

theorem short_root_iff (P D j : Int) (hD : 0 < D)
    (hj : 1 ≤ j) (hjD : j < D) :
    (P + j) % D = 0 ↔ P % D + j = D := by
  have hr0 : 0 ≤ P % D := Int.emod_nonneg P (by omega)
  have hrD : P % D < D := Int.emod_lt_of_pos P hD
  rw [← Int.emod_add_emod P D j]
  constructor
  · intro hz
    by_cases hsmall : P % D + j < D
    · rw [Int.emod_eq_of_lt (by omega) hsmall] at hz
      omega
    · have hs : 0 ≤ P % D + j - D := by omega
      have ht : P % D + j - D < D := by omega
      have heq := Int.emod_eq_of_lt hs ht
      rw [Int.sub_emod_right] at heq
      omega
  · intro h
    rw [h]
    simp

theorem carry_iff_root_offset (P E D : Int)
    (hD : 0 < D) (_hE : 0 ≤ E) (hED : E < D) :
    D ≤ P % D + E ↔ ∃ j : Int, 1 ≤ j ∧ j ≤ E ∧ (P + j) % D = 0 := by
  have hr0 : 0 ≤ P % D := Int.emod_nonneg P (by omega)
  have hrD : P % D < D := Int.emod_lt_of_pos P hD
  constructor
  · intro hc
    refine ⟨D - P % D, by omega, by omega, ?_⟩
    apply (short_root_iff P D (D - P % D) hD (by omega) (by omega)).mpr
    omega
  · rintro ⟨j, hj, hjE, hroot⟩
    have h := (short_root_iff P D j hD hj (by omega)).mp hroot
    omega

theorem small_offset_root_characterization (P E D : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    floorDiff P E D = 1 ↔
      ∃ j : Int, 1 ≤ j ∧ j ≤ E ∧ (P + j) % D = 0 := by
  rw [small_offset_eq_one_iff P E D hD hE hED]
  exact carry_iff_root_offset P E D hD hE hED

theorem short_root_unique (P E D j k : Int)
    (hD : 0 < D) (hED : E < D)
    (hj : 1 ≤ j) (hjE : j ≤ E) (hk : 1 ≤ k) (hkE : k ≤ E)
    (hrj : (P + j) % D = 0) (hrk : (P + k) % D = 0) : j = k := by
  have h1 := (short_root_iff P D j hD hj (by omega)).mp hrj
  have h2 := (short_root_iff P D k hD hk (by omega)).mp hrk
  omega

theorem root_offset_is_explicit (P E D j : Int)
    (hD : 0 < D) (hED : E < D) (hj : 1 ≤ j) (hjE : j ≤ E)
    (hrj : (P + j) % D = 0) : j = D - P % D := by
  have h := (short_root_iff P D j hD hj (by omega)).mp hrj
  omega

theorem floorDiff_nonnegative (P E D : Int) (hD : 0 < D) (hE : 0 ≤ E) :
    0 ≤ floorDiff P E D := by
  have h := Int.ediv_le_ediv hD (show P ≤ P + E by omega)
  unfold floorDiff
  omega

theorem floorDiff_monotone_offset (P E F D : Int) (hD : 0 < D) (hEF : E ≤ F) :
    floorDiff P E D ≤ floorDiff P F D := by
  have h := Int.ediv_le_ediv hD (show P + E ≤ P + F by omega)
  unfold floorDiff
  omega

theorem single_step (P D : Int) (hD : 0 < D) :
    floorDiff P 1 D = if (P + 1) % D = 0 then 1 else 0 := by
  by_cases hD1 : D = 1
  · subst D
    simp only [floorDiff, Int.ediv_one, Int.emod_one, ite_true]
    omega
  · have h1D : (1 : Int) < D := by omega
    rw [small_offset_cancellation P 1 D hD (by omega) h1D]
    unfold carry
    have hrD := Int.emod_lt_of_pos P hD
    have hc : D ≤ P % D + 1 ↔ (P + 1) % D = 0 := by
      rw [short_root_iff P D 1 hD (by omega) h1D]
      omega
    simp [hc]

/- Finite sums are kept explicit to make the executable semantics independent
   of an external algebra library. sumUpto n f means sum f(1),...,f(n). -/
def zsum {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + zsum xs f

def sumUpto : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumUpto n f + f (n + 1)

theorem zsum_add {α : Type} (xs : List α) (f g : α → Int) :
    zsum xs (fun x => f x + g x) = zsum xs f + zsum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [zsum, ih]; omega

theorem zsum_congr {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x, x ∈ xs → f x = g x) : zsum xs f = zsum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [zsum, zsum, h x (by simp), ih (by intro y hy; exact h y (by simp [hy]))]

theorem zsum_zero {α : Type} (xs : List α) : zsum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [zsum, ih]

theorem sumUpto_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ j, 1 ≤ j → j ≤ n → f j = g j) : sumUpto n f = sumUpto n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumUpto, sumUpto, h (n + 1) (by omega) (by omega)]
    rw [ih (by intro j hj hjn; exact h j hj (by omega))]

theorem sumUpto_cutoff (E B : Nat) (hEB : E ≤ B) (f : Nat → Int)
    (hzero : ∀ j, E < j → f j = 0) : sumUpto B f = sumUpto E f := by
  induction B with
  | zero =>
    have hE : E = 0 := by omega
    subst E
    rfl
  | succ B ih =>
    by_cases heq : E = B + 1
    · rw [heq]
    · have hEB' : E ≤ B := by omega
      rw [sumUpto, hzero (B + 1) (by omega), ih hEB']
      omega

theorem sumUpto_zsum_exchange {α : Type} (xs : List α) (B : Nat)
    (f : α → Nat → Int) :
    zsum xs (fun x => sumUpto B (f x)) =
      sumUpto B (fun j => zsum xs (fun x => f x j)) := by
  induction B with
  | zero => simpa [sumUpto] using zsum_zero xs
  | succ B ih =>
    simp only [sumUpto]
    rw [zsum_add, ih]

/-- Counts every crossed multiple; E is unrestricted and may exceed D. -/
theorem floorDiff_eq_root_sum (P D : Int) (E : Nat) (hD : 0 < D) :
    floorDiff P (E : Int) D =
      sumUpto E (fun j => if (P + (j : Int)) % D = 0 then 1 else 0) := by
  induction E with
  | zero => simp [floorDiff, sumUpto]
  | succ E ih =>
    rw [sumUpto, ← ih]
    have hstep := single_step (P + (E : Int)) D hD
    have hcast : ((E + 1 : Nat) : Int) = (E : Int) + 1 := by omega
    rw [hcast]
    have hadd : P + ((E : Int) + 1) = P + (E : Int) + 1 := by omega
    rw [hadd]
    unfold floorDiff at *
    simp only [Int.add_assoc] at *
    omega

theorem floorDiff_eq_masked_root_sum (P D : Int) (E B : Nat)
    (hD : 0 < D) (hEB : E ≤ B) :
    floorDiff P (E : Int) D =
      sumUpto B (fun j => if j ≤ E ∧ (P + (j : Int)) % D = 0 then 1 else 0) := by
  rw [sumUpto_cutoff E B hEB _ (by intro j hj; simp [show ¬ j ≤ E by omega])]
  rw [floorDiff_eq_root_sum P D E hD]
  apply sumUpto_congr
  intro j hj hjE
  simp [hjE]

/-- Exact nonlinear cancellation with arbitrary numerators and variable offsets.
    The right side groups work by modular roots, with a bound on the offsets. -/
theorem nonlinear_cancellation {α : Type} (xs : List α)
    (P : α → Int) (E : α → Nat) (D : Int) (B : Nat)
    (hD : 0 < D) (hEB : ∀ x, x ∈ xs → E x ≤ B) :
    zsum xs (fun x => floorDiff (P x) (E x : Int) D) =
      sumUpto B (fun j => zsum xs (fun x =>
        if j ≤ E x ∧ (P x + (j : Int)) % D = 0 then 1 else 0)) := by
  calc
    zsum xs (fun x => floorDiff (P x) (E x : Int) D) =
      zsum xs (fun x => sumUpto B (fun j =>
        if j ≤ E x ∧ (P x + (j : Int)) % D = 0 then 1 else 0)) := by
          apply zsum_congr
          intro x hx
          exact floorDiff_eq_masked_root_sum (P x) D (E x) B hD (hEB x hx)
    _ = _ := sumUpto_zsum_exchange xs B _

theorem small_offsets_sum_cancellation {α : Type} (xs : List α)
    (P E : α → Int) (D : Int) (hD : 0 < D)
    (hE : ∀ x, x ∈ xs → 0 ≤ E x ∧ E x < D) :
    zsum xs (fun x => floorDiff (P x) (E x) D) =
      zsum xs (fun x => carry (P x) (E x) D) := by
  apply zsum_congr
  intro x hx
  exact small_offset_cancellation (P x) (E x) D hD (hE x hx).1 (hE x hx).2

theorem negative_numerator_control :
    floorDiff (-11) 2 5 = 1 ∧ floorDiff (-10) 2 5 = 0 := by
  decide

end CertifiedSieve.Cancellation

#print axioms CertifiedSieve.Cancellation.arbitrary_offset_decomposition
#print axioms CertifiedSieve.Cancellation.small_offset_cancellation
#print axioms CertifiedSieve.Cancellation.small_offset_zero_or_one
#print axioms CertifiedSieve.Cancellation.small_offset_eq_one_iff
#print axioms CertifiedSieve.Cancellation.small_offset_eq_zero_iff
#print axioms CertifiedSieve.Cancellation.short_root_iff
#print axioms CertifiedSieve.Cancellation.carry_iff_root_offset
#print axioms CertifiedSieve.Cancellation.small_offset_root_characterization
#print axioms CertifiedSieve.Cancellation.short_root_unique
#print axioms CertifiedSieve.Cancellation.root_offset_is_explicit
#print axioms CertifiedSieve.Cancellation.floorDiff_nonnegative
#print axioms CertifiedSieve.Cancellation.floorDiff_monotone_offset
#print axioms CertifiedSieve.Cancellation.single_step
#print axioms CertifiedSieve.Cancellation.zsum_add
#print axioms CertifiedSieve.Cancellation.zsum_congr
#print axioms CertifiedSieve.Cancellation.zsum_zero
#print axioms CertifiedSieve.Cancellation.sumUpto_congr
#print axioms CertifiedSieve.Cancellation.sumUpto_cutoff
#print axioms CertifiedSieve.Cancellation.sumUpto_zsum_exchange
#print axioms CertifiedSieve.Cancellation.floorDiff_eq_root_sum
#print axioms CertifiedSieve.Cancellation.floorDiff_eq_masked_root_sum
#print axioms CertifiedSieve.Cancellation.nonlinear_cancellation
#print axioms CertifiedSieve.Cancellation.small_offsets_sum_cancellation
#print axioms CertifiedSieve.Cancellation.negative_numerator_control


/-! ## Source module: Sieve/HigherOrder.lean -/

/-!
# Higher-order weighted algebra

Exact second-order polynomial cancellation, with no analytic or algorithmic
complexity conclusion.  The weighted family is motivated by Hales and Hiary,
*A generalization of Lehman's method* (2024), equation (7):
https://doi.org/10.1007/s11139-024-00959-7 .
-/

namespace CertifiedSieve.HigherOrder

/-- The exact integral quotient in the first-order expansion of a positive
power.  Index `n` corresponds to exponent `n + 1`. -/
def powerRemainder (base step : Int) : Nat → Int
  | 0 => 0
  | n + 1 => (base + step) * powerRemainder base step n +
      ((n + 1 : Nat) : Int) * base ^ n

/-- Exact first-order expansion, with a remainder divisible by `step²`. -/
theorem power_taylor_identity (base step : Int) (n : Nat) :
    (base + step) ^ (n + 1) =
      base ^ (n + 1) + ((n + 1 : Nat) : Int) * base ^ n * step +
      step * step * powerRemainder base step n := by
  induction n with
  | zero => simp [powerRemainder, Int.pow_succ, Int.pow_zero]
  | succ n ih =>
    rw [Int.pow_succ, ih]
    simp only [powerRemainder, Int.natCast_succ, Int.pow_succ,
      Int.add_mul, Int.mul_add, Int.one_mul]
    ac_rfl


/-- Powers respect multiplication over the integers. -/
theorem power_mul (x y : Int) (n : Nat) :
    (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Int.pow_succ, ih]
    ac_rfl

/-- The first-order remainder has an explicit integral quotient. -/
theorem power_taylor_divisible (base step : Int) (n : Nat) :
    step * step ∣ (base + step) ^ (n + 1) -
      (base ^ (n + 1) + ((n + 1 : Nat) : Int) * base ^ n * step) := by
  refine ⟨powerRemainder base step n, ?_⟩
  have h := power_taylor_identity base step n
  omega

/-- Exact weighted cancellation for every nonnegative integer parameter `r`.
The integral remainder is constructive, including `r = 0` and `x = y`. -/
theorem weighted_power_identity (x y : Int) (r : Nat) :
    (x + (r : Int) * y) ^ (r + 1) =
      (((r + 1 : Nat) : Int) ^ (r + 1)) * x * y ^ r +
      (x - y) * (x - y) *
        powerRemainder (((r + 1 : Nat) : Int) * y) (x - y) r := by
  have center : ((r + 1 : Nat) : Int) * y + (x - y) =
      x + (r : Int) * y := by
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega
  have lead :
      (((r + 1 : Nat) : Int) * y) ^ (r + 1) =
        ((r + 1 : Nat) : Int) *
          (((r + 1 : Nat) : Int) * y) ^ r * y := by
    rw [Int.pow_succ]
    ac_rfl
  have coeff :
      ((r + 1 : Nat) : Int) *
        (((r + 1 : Nat) : Int) * y) ^ r * x =
      (((r + 1 : Nat) : Int) ^ (r + 1)) * x * y ^ r := by
    rw [power_mul, Int.pow_succ]
    ac_rfl
  have h := power_taylor_identity (((r + 1 : Nat) : Int) * y) (x - y) r
  rw [center, lead, Int.mul_sub] at h
  rw [← coeff]
  omega

/-- The whole Hales–Hiary weighted family has a second-order zero at the
integer diagonal.  This is an algebraic theorem, with no positivity, locality,
or efficient search hypothesis. -/
theorem weighted_power_divisible (x y : Int) (r : Nat) :
    (x - y) ^ 2 ∣
      (x + (r : Int) * y) ^ (r + 1) -
        (((r + 1 : Nat) : Int) ^ (r + 1)) * x * y ^ r := by
  refine ⟨powerRemainder (((r + 1 : Nat) : Int) * y) (x - y) r, ?_⟩
  have h := weighted_power_identity x y r
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at h ⊢
  omega

/-- The cubic instance has an explicit linear quotient. -/
theorem weighted_cubic_identity (x y : Int) :
    (x + 2 * y) ^ 3 - 27 * x * y ^ 2 =
      (x - y) ^ 2 * (x + 8 * y) := by
  have rem : powerRemainder (3 * y) (x - y) 2 = x + 8 * y := by
    simp [powerRemainder, Int.pow_succ, Int.pow_zero]

    omega
  have h := weighted_power_identity x y 2
  change (x + 2 * y) ^ 3 = 27 * x * y ^ 2 +
    (x - y) * (x - y) * powerRemainder (3 * y) (x - y) 2 at h
  rw [rem] at h
  have hs : (x - y) ^ 2 = (x - y) * (x - y) := by
    simp [Int.pow_succ, Int.pow_zero]
  rw [hs]
  omega

/-- The quartic instance has an explicit quadratic quotient. -/
theorem weighted_quartic_identity (x y : Int) :
    (x + 3 * y) ^ 4 - 256 * x * y ^ 3 =
      (x - y) ^ 2 * (x ^ 2 + 14 * x * y + 81 * y ^ 2) := by
  have rem2 : powerRemainder (4 * y) (x - y) 2 = x + 11 * y := by
    simp [powerRemainder, Int.pow_succ, Int.pow_zero]

    omega
  have center : 4 * y + (x - y) = x + 3 * y := by omega
  have expansion (a b c : Int) :
      (x + a * y) * (x + b * y) + c * (y * y) =
        x * x + (a + b) * x * y + (a * b + c) * (y * y) := by
    simp only [Int.add_mul, Int.mul_add]
    ac_rfl
  have square : (4 * y) ^ 2 = 16 * (y * y) := by
    rw [power_mul]
    change 16 * y ^ 2 = 16 * (y * y)
    simp [Int.pow_succ, Int.pow_zero]
  have rem : powerRemainder (4 * y) (x - y) 3 =
      x ^ 2 + 14 * x * y + 81 * y ^ 2 := by
    change (4 * y + (x - y)) * powerRemainder (4 * y) (x - y) 2 +
      3 * (4 * y) ^ 2 = _
    rw [rem2, center, square]
    have hc : (3 : Int) * (16 * (y * y)) = 48 * (y * y) := by
      rw [← Int.mul_assoc]
      rfl
    rw [hc, expansion]
    simp [Int.pow_succ, Int.pow_zero]
  have h := weighted_power_identity x y 3
  change (x + 3 * y) ^ 4 = 256 * x * y ^ 3 +
    (x - y) * (x - y) * powerRemainder (4 * y) (x - y) 3 at h
  rw [rem] at h
  have hs : (x - y) ^ 2 = (x - y) * (x - y) := by
    simp [Int.pow_succ, Int.pow_zero]
  rw [hs]
  omega

end CertifiedSieve.HigherOrder

#print axioms CertifiedSieve.HigherOrder.power_taylor_identity
#print axioms CertifiedSieve.HigherOrder.power_mul
#print axioms CertifiedSieve.HigherOrder.power_taylor_divisible
#print axioms CertifiedSieve.HigherOrder.weighted_power_identity
#print axioms CertifiedSieve.HigherOrder.weighted_power_divisible

#print axioms CertifiedSieve.HigherOrder.weighted_cubic_identity
#print axioms CertifiedSieve.HigherOrder.weighted_quartic_identity


/-! ## Source module: Sieve/Atlas.lean -/

/-!
# Exact discrete interval geometry and exclusion certificates

Intervals are half-open integer intervals [lo,hi). Reversed or zero-width
intervals are empty. Endpoint formulas are discrete and exact. No logarithmic
measure, real transcendental geometry, asymptotic coverage, or fast location
claim is encoded by these theorems.
-/

namespace CertifiedSieve.Atlas

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def Contains (I : Interval) (x : Int) : Prop := I.lo ≤ x ∧ x < I.hi

def size (I : Interval) : Nat := (I.hi - I.lo).toNat

def enumerate (I : Interval) : List Int :=
  (List.range (size I)).map (fun j : Nat => I.lo + (j : Int))

def intersection (I J : Interval) : Interval :=
  ⟨max I.lo J.lo, min I.hi J.hi⟩

def hull (I J : Interval) : Interval :=
  ⟨min I.lo J.lo, max I.hi J.hi⟩

def translate (t : Int) (I : Interval) : Interval := ⟨I.lo + t, I.hi + t⟩

/-- Under increasing lower endpoints, this is the part of J not already in I. -/
def newPart (I J : Interval) : Interval := ⟨max I.hi J.lo, J.hi⟩

theorem mem_enumerate (I : Interval) (x : Int) :
    x ∈ enumerate I ↔ Contains I x := by
  simp only [enumerate, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    unfold size at hj
    unfold Contains
    omega
  · intro hx
    refine ⟨(x - I.lo).toNat, ?_, ?_⟩
    · unfold size
      unfold Contains at hx
      omega
    · unfold Contains at hx
      omega

theorem enumerate_length (I : Interval) : (enumerate I).length = size I := by
  simp [enumerate]

theorem enumerate_nodup (I : Interval) : (enumerate I).Nodup := by
  apply List.Pairwise.map (R := fun a b : Nat => a ≠ b)
  · intro a b hne heq
    apply hne
    omega
  · exact List.nodup_range

theorem reversed_empty (I : Interval) (h : I.hi ≤ I.lo) :
    ∀ x, ¬ Contains I x := by
  unfold Contains
  omega

theorem size_zero_iff (I : Interval) : size I = 0 ↔ I.hi ≤ I.lo := by
  unfold size
  omega

theorem no_members_iff_size_zero (I : Interval) :
    (∀ x, ¬ Contains I x) ↔ size I = 0 := by
  rw [size_zero_iff]
  constructor
  · intro h
    have hh := h I.lo
    unfold Contains at hh
    omega
  · exact reversed_empty I

theorem mem_intersection (I J : Interval) (x : Int) :
    Contains (intersection I J) x ↔ Contains I x ∧ Contains J x := by
  unfold Contains intersection
  simp only
  omega

theorem intersection_comm (I J : Interval) : intersection I J = intersection J I := by
  simp [intersection, Int.max_comm, Int.min_comm]

theorem intersection_idempotent (I : Interval) : intersection I I = I := by
  cases I
  simp [intersection]

theorem mem_hull_of_left (I J : Interval) (x : Int) (h : Contains I x) :
    Contains (hull I J) x := by
  unfold Contains hull at *
  simp only
  omega

theorem mem_hull_of_right (I J : Interval) (x : Int) (h : Contains J x) :
    Contains (hull I J) x := by
  unfold Contains hull at *
  simp only
  omega

theorem sorted_touching_hull_exact (I J : Interval)
    (hsorted : I.lo ≤ J.lo) (htouch : J.lo ≤ I.hi) (x : Int) :
    Contains (hull I J) x ↔ Contains I x ∨ Contains J x := by
  unfold Contains hull
  simp only
  omega

/-- Nonempty intervals with increasing lower endpoints merge exactly when
    they overlap or touch. A positive gap prevents exact replacement by a hull. -/
theorem sorted_hull_exact_iff (I J : Interval)
    (_hI : I.lo < I.hi) (hJ : J.lo < J.hi) (hsorted : I.lo ≤ J.lo) :
    (∀ x, Contains (hull I J) x ↔ Contains I x ∨ Contains J x) ↔
      J.lo ≤ I.hi := by
  constructor
  · intro h
    have hh := h I.hi
    unfold Contains hull at hh
    simp only at hh
    omega
  · intro h x
    exact sorted_touching_hull_exact I J hsorted h x

theorem touching_size_identity (I J : Interval)
    (hI : I.lo ≤ I.hi) (hJ : J.lo ≤ J.hi)
    (hsorted : I.lo ≤ J.lo) (htouch : J.lo ≤ I.hi) :
    size (hull I J) + size (intersection I J) = size I + size J := by
  unfold size hull intersection
  simp only
  omega

theorem mem_newPart (I J : Interval) (hsorted : I.lo ≤ J.lo) (x : Int) :
    Contains (newPart I J) x ↔ Contains J x ∧ ¬ Contains I x := by
  unfold Contains newPart
  simp only
  omega

theorem newPart_disjoint (I J : Interval) (hsorted : I.lo ≤ J.lo) (x : Int) :
    ¬ (Contains I x ∧ Contains (newPart I J) x) := by
  rw [mem_newPart I J hsorted]
  rintro ⟨hI, _, hnot⟩
  exact hnot hI

theorem overlap_plus_newPart (I J : Interval)
    (_hI : I.lo ≤ I.hi) (hJ : J.lo ≤ J.hi) (hsorted : I.lo ≤ J.lo) :
    size (intersection I J) + size (newPart I J) = size J := by
  unfold size intersection newPart
  simp only
  omega

theorem mem_translate (I : Interval) (t x : Int) :
    Contains (translate t I) (x + t) ↔ Contains I x := by
  unfold Contains translate
  simp only
  omega

theorem size_translate (I : Interval) (t : Int) :
    size (translate t I) = size I := by
  unfold size translate
  simp only
  congr 1
  omega

theorem equal_width_intersection (lo : Int) (width gap : Nat) :
    size (intersection ⟨lo, lo + (width : Int)⟩
      ⟨lo + (gap : Int), lo + (gap : Int) + (width : Int)⟩) = width - gap := by
  unfold size intersection
  simp only
  omega

theorem equal_width_new_coverage (lo : Int) (width gap : Nat) :
    size (newPart ⟨lo, lo + (width : Int)⟩
      ⟨lo + (gap : Int), lo + (gap : Int) + (width : Int)⟩) = min width gap := by
  unfold size newPart
  simp only
  omega

theorem equal_width_hull_size (lo : Int) (width gap : Nat) :
    size (hull ⟨lo, lo + (width : Int)⟩
      ⟨lo + (gap : Int), lo + (gap : Int) + (width : Int)⟩) = width + gap := by
  unfold size hull
  simp only
  omega

/- Exclusion certificates have no connection to a particular target property
   unless that property is explicitly supplied as Good. -/
def EmptyFor (Good : Int → Prop) (I : Interval) : Prop :=
  ∀ x, Contains I x → ¬ Good x

def InUnion (regions : List Interval) (x : Int) : Prop :=
  ∃ I, I ∈ regions ∧ Contains I x

def CertifiedUnion (Good : Int → Prop) (regions : List Interval) : Prop :=
  ∀ I, I ∈ regions → EmptyFor Good I

def Covers (domain : Interval) (regions : List Interval) : Prop :=
  ∀ x, Contains domain x → InUnion regions x

theorem emptyFor_reversed (Good : Int → Prop) (I : Interval)
    (h : I.hi ≤ I.lo) : EmptyFor Good I := by
  intro x hx
  exact False.elim (reversed_empty I h x hx)

theorem emptyFor_subregion (Good : Int → Prop) (I J : Interval)
    (hI : EmptyFor Good I) (hsub : ∀ x, Contains J x → Contains I x) :
    EmptyFor Good J := by
  intro x hx
  exact hI x (hsub x hx)

theorem emptyFor_clipping_left (Good : Int → Prop) (I J : Interval)
    (hI : EmptyFor Good I) : EmptyFor Good (intersection I J) := by
  apply emptyFor_subregion Good I (intersection I J) hI
  intro x hx
  exact ((mem_intersection I J x).mp hx).1

theorem emptyFor_clipping_right (Good : Int → Prop) (I J : Interval)
    (hJ : EmptyFor Good J) : EmptyFor Good (intersection I J) := by
  apply emptyFor_subregion Good J (intersection I J) hJ
  intro x hx
  exact ((mem_intersection I J x).mp hx).2

theorem emptyFor_valid_merge (Good : Int → Prop) (I J : Interval)
    (hI : EmptyFor Good I) (hJ : EmptyFor Good J)
    (hsorted : I.lo ≤ J.lo) (htouch : J.lo ≤ I.hi) :
    EmptyFor Good (hull I J) := by
  intro x hx
  rcases (sorted_touching_hull_exact I J hsorted htouch x).mp hx with hx | hx
  · exact hI x hx
  · exact hJ x hx

theorem certified_union_excludes (Good : Int → Prop) (regions : List Interval)
    (hcert : CertifiedUnion Good regions) (x : Int) (hx : InUnion regions x) :
    ¬ Good x := by
  rcases hx with ⟨I, hI, hx⟩
  exact hcert I hI x hx

theorem certified_union_append (Good : Int → Prop) (left right : List Interval) :
    CertifiedUnion Good (left ++ right) ↔
      CertifiedUnion Good left ∧ CertifiedUnion Good right := by
  simp [CertifiedUnion, or_imp, forall_and]

theorem covered_domain_empty (Good : Int → Prop) (domain : Interval)
    (regions : List Interval) (hcert : CertifiedUnion Good regions)
    (hcover : Covers domain regions) : EmptyFor Good domain := by
  intro x hx
  exact certified_union_excludes Good regions hcert x (hcover x hx)

theorem true_point_outside_certified_union (Good : Int → Prop)
    (regions : List Interval) (hcert : CertifiedUnion Good regions)
    (x : Int) (hx : Good x) : ¬ InUnion regions x := by
  intro hmem
  exact certified_union_excludes Good regions hcert x hmem hx

/-- Merging across a gap invents coverage and may discard a valid point. -/
theorem gap_merging_counterexample :
    EmptyFor (fun x => x = 1) ⟨0, 1⟩ ∧
    EmptyFor (fun x => x = 1) ⟨2, 3⟩ ∧
    ¬ EmptyFor (fun x => x = 1) (hull ⟨0, 1⟩ ⟨2, 3⟩) := by
  constructor
  · intro x hx
    unfold Contains at hx
    simp only at hx
    omega
  · constructor
    · intro x hx
      unfold Contains at hx
      simp only at hx
      omega
    · intro h
      exact h 1 (by unfold Contains hull; decide) rfl

end CertifiedSieve.Atlas

#print axioms CertifiedSieve.Atlas.mem_enumerate
#print axioms CertifiedSieve.Atlas.enumerate_length
#print axioms CertifiedSieve.Atlas.enumerate_nodup
#print axioms CertifiedSieve.Atlas.reversed_empty
#print axioms CertifiedSieve.Atlas.size_zero_iff
#print axioms CertifiedSieve.Atlas.no_members_iff_size_zero
#print axioms CertifiedSieve.Atlas.mem_intersection
#print axioms CertifiedSieve.Atlas.intersection_comm
#print axioms CertifiedSieve.Atlas.intersection_idempotent
#print axioms CertifiedSieve.Atlas.mem_hull_of_left
#print axioms CertifiedSieve.Atlas.mem_hull_of_right
#print axioms CertifiedSieve.Atlas.sorted_touching_hull_exact
#print axioms CertifiedSieve.Atlas.sorted_hull_exact_iff
#print axioms CertifiedSieve.Atlas.touching_size_identity
#print axioms CertifiedSieve.Atlas.mem_newPart
#print axioms CertifiedSieve.Atlas.newPart_disjoint
#print axioms CertifiedSieve.Atlas.overlap_plus_newPart
#print axioms CertifiedSieve.Atlas.mem_translate
#print axioms CertifiedSieve.Atlas.size_translate
#print axioms CertifiedSieve.Atlas.equal_width_intersection
#print axioms CertifiedSieve.Atlas.equal_width_new_coverage
#print axioms CertifiedSieve.Atlas.equal_width_hull_size
#print axioms CertifiedSieve.Atlas.emptyFor_reversed
#print axioms CertifiedSieve.Atlas.emptyFor_subregion
#print axioms CertifiedSieve.Atlas.emptyFor_clipping_left
#print axioms CertifiedSieve.Atlas.emptyFor_clipping_right
#print axioms CertifiedSieve.Atlas.emptyFor_valid_merge
#print axioms CertifiedSieve.Atlas.certified_union_excludes
#print axioms CertifiedSieve.Atlas.certified_union_append
#print axioms CertifiedSieve.Atlas.covered_domain_empty
#print axioms CertifiedSieve.Atlas.true_point_outside_certified_union
#print axioms CertifiedSieve.Atlas.gap_merging_counterexample


/-! ## Source module: Sieve/PolynomialCost.lean -/

/-!
# Exact arithmetic-operation accounting for the polynomial interpreter

This is an instrumentation of `Polynomial.powMod`, `Polynomial.evalMod`, and
`Polynomial.equationTest`. Each natural remainder, addition, and multiplication
costs one unit; the equation predicate also charges one equality comparison.
The base remainder inside every power step is charged because the existing
interpreter actually recomputes it.

Recursive control, function calls, constructors, assignment lookup, allocation,
and the arithmetic used to maintain this instrumentation are not charged.
Arithmetic operands have unbounded natural size. Consequently these exact
counts are not bit-time or machine-time bounds. In particular an exponent is
stored as a `Nat`, and repeated multiplication uses a number of charged steps
linear in its numeric value, not its binary encoding length. No polynomial bit-time claim for
unbounded encoded exponents follows from this module.
-/

namespace CertifiedSieve.PolynomialCost

open Polynomial

/-- Charge one remainder at zero; each successor charges base remainder,
    multiplication, and final remainder. -/
def countedPowMod (modulus base : Nat) : Nat → Nat × Nat
  | 0 => (1 % modulus, 1)
  | exponent + 1 =>
      let previous := countedPowMod modulus base exponent
      ((previous.1 * (base % modulus)) % modulus, previous.2 + 3)

theorem countedPowMod_spec (modulus base exponent : Nat) :
    countedPowMod modulus base exponent =
      (powMod modulus base exponent, 3 * exponent + 1) := by
  induction exponent with
  | zero => rfl
  | succ exponent ih =>
    simp only [countedPowMod, powMod, ih]
    congr 1

/-- Exact count of the charged operations in one expression evaluation. -/
def work {ν : Type} : Expr ν → Nat
  | .const _ => 1
  | .var _ => 1
  | .add left right => work left + work right + 2
  | .mul left right => work left + work right + 2
  | .pow base exponent => work base + 3 * exponent + 1

def countedEvalMod {ν : Type} (modulus : Nat) (assignment : ν → Nat) :
    Expr ν → Nat × Nat
  | .const n => (n % modulus, 1)
  | .var v => (assignment v % modulus, 1)
  | .add left right =>
      let leftResult := countedEvalMod modulus assignment left
      let rightResult := countedEvalMod modulus assignment right
      ((leftResult.1 + rightResult.1) % modulus,
       leftResult.2 + rightResult.2 + 2)
  | .mul left right =>
      let leftResult := countedEvalMod modulus assignment left
      let rightResult := countedEvalMod modulus assignment right
      ((leftResult.1 * rightResult.1) % modulus,
       leftResult.2 + rightResult.2 + 2)
  | .pow base exponent =>
      let baseResult := countedEvalMod modulus assignment base
      let powerResult := countedPowMod modulus baseResult.1 exponent
      (powerResult.1, baseResult.2 + powerResult.2)

theorem countedEvalMod_spec {ν : Type} (modulus : Nat)
    (assignment : ν → Nat) (expression : Expr ν) :
    countedEvalMod modulus assignment expression =
      (evalMod modulus assignment expression, work expression) := by
  induction expression with
  | const n => rfl
  | var v => rfl
  | add left right ihl ihr =>
    simp only [countedEvalMod, evalMod, work, ihl, ihr]
  | mul left right ihl ihr =>
    simp only [countedEvalMod, evalMod, work, ihl, ihr]
  | pow base exponent ih =>
    simp only [countedEvalMod, evalMod, work, ih, countedPowMod_spec,
      Nat.add_assoc]

theorem countedEvalMod_value {ν : Type} (modulus : Nat)
    (assignment : ν → Nat) (expression : Expr ν) :
    (countedEvalMod modulus assignment expression).1 =
      evalMod modulus assignment expression := by
  rw [countedEvalMod_spec]

theorem countedEvalMod_work {ν : Type} (modulus : Nat)
    (assignment : ν → Nat) (expression : Expr ν) :
    (countedEvalMod modulus assignment expression).2 = work expression := by
  rw [countedEvalMod_spec]

def countedEquationTest {ν : Type} (modulus : Nat) (equation : Equation ν)
    (assignment : ν → Nat) : Bool × Nat :=
  let leftResult := countedEvalMod modulus assignment equation.left
  let rightResult := countedEvalMod modulus assignment equation.right
  (decide (leftResult.1 = rightResult.1), leftResult.2 + rightResult.2 + 1)

theorem countedEquationTest_spec {ν : Type} (modulus : Nat)
    (equation : Equation ν) (assignment : ν → Nat) :
    countedEquationTest modulus equation assignment =
      (equationTest modulus equation assignment,
       work equation.left + work equation.right + 1) := by
  simp only [countedEquationTest, countedEvalMod_spec, equationTest]

theorem countedEquationTest_value {ν : Type} (modulus : Nat)
    (equation : Equation ν) (assignment : ν → Nat) :
    (countedEquationTest modulus equation assignment).1 =
      equationTest modulus equation assignment := by
  rw [countedEquationTest_spec]

/- The numeric exponent itself is a lower bound on these charged operations;
   suppressing it in a binary-input complexity statement would be unjustified. -/
theorem exponent_le_power_work {ν : Type} (base : Expr ν) (exponent : Nat) :
    exponent ≤ work (.pow base exponent) := by
  simp only [work]
  omega

end CertifiedSieve.PolynomialCost

#print axioms CertifiedSieve.PolynomialCost.countedPowMod_spec
#print axioms CertifiedSieve.PolynomialCost.countedEvalMod_spec
#print axioms CertifiedSieve.PolynomialCost.countedEvalMod_value
#print axioms CertifiedSieve.PolynomialCost.countedEvalMod_work
#print axioms CertifiedSieve.PolynomialCost.countedEquationTest_spec
#print axioms CertifiedSieve.PolynomialCost.countedEquationTest_value
#print axioms CertifiedSieve.PolynomialCost.exponent_le_power_work


/-! ## Source module: Sieve/Families.lean -/

/-!
# Concrete equation families compiled by the verified sieve

There are exactly two variables, indexed by `Bool`, and both variables take
natural values. These instances are algebraic predicates and preservation
certificates for supplied exact witnesses in supplied candidate lists. They
provide no search, witness-location, decoding, or cryptographic procedure.

The weighted equation uses a nonnegative gap coordinate. The norm-conic
coefficient is a natural number, so this instance covers nonnegative `a`.
Cancellation over the integers must not be silently used as a cancellation rule
modulo a nonunit: an explicit example below separates those claims.
-/

namespace CertifiedSieve.Families

open Polynomial

def assignment (x y : Nat) : Bool → Nat
  | false => x
  | true => y

def productEquation (N : Nat) : Equation Bool :=
  ⟨.mul (.var false) (.var true), .const N⟩

def weightedQuadratic (M N : Nat) : Equation Bool :=
  ⟨.pow (.var false) 2,
   .add (.pow (.var true) 2) (.mul (.const 4) (.mul (.const M) (.const N)))⟩

def normConic (a : Nat) : Equation Bool :=
  ⟨.pow (.var false) 2,
   .add (.const 1) (.mul (.const a) (.pow (.var true) 2))⟩

def circle : Equation Bool :=
  ⟨.add (.pow (.var false) 2) (.pow (.var true) 2), .const 25⟩

theorem product_semantics (N x y : Nat) :
    Holds (productEquation N) (assignment x y) ↔ x * y = N := by
  rfl

theorem weighted_quadratic_semantics (M N S D : Nat) :
    Holds (weightedQuadratic M N) (assignment S D) ↔
      S ^ 2 = D ^ 2 + 4 * M * N := by
  simp only [Holds, weightedQuadratic, eval, assignment, Nat.mul_assoc]

theorem norm_conic_semantics (a x y : Nat) :
    Holds (normConic a) (assignment x y) ↔ x ^ 2 = 1 + a * y ^ 2 := by
  rfl

theorem circle_semantics (x y : Nat) :
    Holds circle (assignment x y) ↔ x ^ 2 + y ^ 2 = 25 := by
  rfl

/-- A supplied exact solution is preserved by every finite modulus compilation. -/
theorem singleton_equation_preserves (equation : Equation Bool) (x y : Nat)
    (moduli : List Nat) (candidates : List (Bool → Nat))
    (member : assignment x y ∈ candidates)
    (exactness : Holds equation (assignment x y)) :
    assignment x y ∈ run (compile moduli [equation]) candidates := by
  apply sound_preserves_valid (compiled_family_sound moduli [equation] candidates)
    (assignment x y) member
  intro other hother
  have heq : other = equation := List.mem_singleton.mp hother
  exact heq ▸ exactness

theorem product_witness_preserved (N x y : Nat)
    (moduli : List Nat) (candidates : List (Bool → Nat))
    (member : assignment x y ∈ candidates) (witness : x * y = N) :
    assignment x y ∈ run (compile moduli [productEquation N]) candidates := by
  exact singleton_equation_preserves (productEquation N) x y moduli candidates member
    ((product_semantics N x y).mpr witness)

theorem weighted_witness_preserved (M N S D : Nat)
    (moduli : List Nat) (candidates : List (Bool → Nat))
    (member : assignment S D ∈ candidates) (witness : S ^ 2 = D ^ 2 + 4 * M * N) :
    assignment S D ∈ run (compile moduli [weightedQuadratic M N]) candidates := by
  exact singleton_equation_preserves (weightedQuadratic M N) S D moduli candidates member
    ((weighted_quadratic_semantics M N S D).mpr witness)

theorem norm_witness_preserved (a x y : Nat)
    (moduli : List Nat) (candidates : List (Bool → Nat))
    (member : assignment x y ∈ candidates) (witness : x ^ 2 = 1 + a * y ^ 2) :
    assignment x y ∈ run (compile moduli [normConic a]) candidates := by
  exact singleton_equation_preserves (normConic a) x y moduli candidates member
    ((norm_conic_semantics a x y).mpr witness)

theorem circle_witness_preserved (x y : Nat)
    (moduli : List Nat) (candidates : List (Bool → Nat))
    (member : assignment x y ∈ candidates) (witness : x ^ 2 + y ^ 2 = 25) :
    assignment x y ∈ run (compile moduli [circle]) candidates := by
  exact singleton_equation_preserves circle x y moduli candidates member
    ((circle_semantics x y).mpr witness)

/- A concrete exact example for the circle, checked by the ordinary kernel. -/
theorem circle_three_four : Holds circle (assignment 3 4) := by
  unfold Holds
  decide

def doubledEqualsTwo : Equation Bool :=
  ⟨.mul (.const 2) (.var false), .const 2⟩

def equalsOne : Equation Bool := ⟨.var false, .const 1⟩

def squareEqualsOne : Equation Bool := ⟨.pow (.var false) 2, .const 1⟩

theorem exact_cancellation (x y : Nat)
    (h : Holds doubledEqualsTwo (assignment x y)) :
    Holds equalsOne (assignment x y) := by
  change 2 * x = 2 at h
  change x = 1
  omega

theorem nonunit_cancellation_modular_counterexample :
    equationTest 2 doubledEqualsTwo (assignment 0 0) = true ∧
      equationTest 2 equalsOne (assignment 0 0) = false := by
  decide

/-- Even though exact cancellation is valid, it is not derivable by the
    congruence-preserving algebraic rules at arbitrary moduli. -/
theorem no_nonunit_cancellation_derivation :
    ¬ Nonempty (Derivation [doubledEqualsTwo] equalsOne) := by
  rintro ⟨derivation⟩
  have premises : Accept (systemTests 2 [doubledEqualsTwo]) (assignment 0 0) := by
    apply (accept_systemTests 2 [doubledEqualsTwo] (assignment 0 0)).mpr
    intro equation member
    have heq : equation = doubledEqualsTwo := List.mem_singleton.mp member
    subst equation
    exact nonunit_cancellation_modular_counterexample.1
  have accepted := derivation_modular_sound derivation 2 (assignment 0 0) premises
  have rejected := nonunit_cancellation_modular_counterexample.2
  rw [rejected] at accepted
  cases accepted

theorem square_false_positive :
    Holds squareEqualsOne (assignment 1 0) ∧
      ¬ Holds squareEqualsOne (assignment 4 0) ∧
      equationTest 3 squareEqualsOne (assignment 4 0) = true := by
  unfold Holds
  decide

/-- Every compiled polynomial test system restricted to modulus three treats
    these assignments identically. This concerns the specified observation
    model, not unrestricted computation on the natural inputs. -/
theorem one_four_indistinguishable (system : List (Equation Bool)) :
    Accept (compile [3] system) (assignment 1 0) ↔
      Accept (compile [3] system) (assignment 4 0) := by
  apply compile_residue_invariant
  intro modulus member v
  have hmod : modulus = 3 := List.mem_singleton.mp member
  subst modulus
  cases v <;> decide

/-- Consequently every such system that preserves this exact witness also
    preserves the displayed false witness; no new polynomial degree fixes it. -/
theorem preserving_one_preserves_false_four (system : List (Equation Bool))
    (keeps_one : Accept (compile [3] system) (assignment 1 0)) :
    Accept (compile [3] system) (assignment 4 0) ∧
      ¬ Holds squareEqualsOne (assignment 4 0) := by
  exact ⟨(one_four_indistinguishable system).mp keeps_one, square_false_positive.2.1⟩

end CertifiedSieve.Families

#print axioms CertifiedSieve.Families.product_semantics
#print axioms CertifiedSieve.Families.weighted_quadratic_semantics
#print axioms CertifiedSieve.Families.norm_conic_semantics
#print axioms CertifiedSieve.Families.circle_semantics
#print axioms CertifiedSieve.Families.singleton_equation_preserves
#print axioms CertifiedSieve.Families.product_witness_preserved
#print axioms CertifiedSieve.Families.weighted_witness_preserved
#print axioms CertifiedSieve.Families.norm_witness_preserved
#print axioms CertifiedSieve.Families.circle_witness_preserved
#print axioms CertifiedSieve.Families.circle_three_four
#print axioms CertifiedSieve.Families.exact_cancellation
#print axioms CertifiedSieve.Families.nonunit_cancellation_modular_counterexample
#print axioms CertifiedSieve.Families.no_nonunit_cancellation_derivation
#print axioms CertifiedSieve.Families.square_false_positive
#print axioms CertifiedSieve.Families.one_four_indistinguishable
#print axioms CertifiedSieve.Families.preserving_one_preserves_false_four


/-! ## Source module: Sieve/IntegerPolynomial.lean -/

/-!
# Signed polynomial certificates

A polynomial is a finite list of integer coefficients in increasing degree
order.  `eval` uses Horner evaluation.  All transformations are proved to
preserve their stated evaluation semantics.

`antiderivativeCheck A E a` checks an explicit coefficient certificate for
A(x+1)-A(x)=a E(x).  The identity needs no sign assumption on a; clients
interpreting a as a positive common denominator must impose positivity there.
The checker makes no assertion about finding certificates, parser correctness,
or runtime bounds.  Trailing zero coefficients are permitted.
-/

namespace CertifiedSieve.IntegerPolynomial

abbrev Poly := List Int

def eval : Poly → Int → Int
  | [], _ => 0
  | c :: p, x => c + x * eval p x

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | c :: p, d :: q => (c + d) :: add p q

def scale (a : Int) : Poly → Poly
  | [] => []
  | c :: p => (a * c) :: scale a p

def neg (p : Poly) : Poly := scale (-1) p

def sub (p q : Poly) : Poly := add p (neg q)

/-- Multiply the represented polynomial by its variable. -/
def shiftDegree (p : Poly) : Poly := 0 :: p

/-- Substitute x+h, retaining an explicit integral coefficient list. -/
def shiftBy : Poly → Int → Poly
  | [], _ => []
  | c :: p, h =>
      let q := shiftBy p h
      add [c] (add (shiftDegree q) (scale h q))

def shiftOne (p : Poly) : Poly := shiftBy p 1

def zeroCheck : Poly → Bool
  | [] => true
  | c :: p => decide (c = 0) && zeroCheck p

theorem eval_nil (x : Int) : eval [] x = 0 := rfl

theorem eval_constant (c x : Int) : eval [c] x = c := by
  simp [eval]

theorem eval_add (p q : Poly) (x : Int) :
    eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons c p ih =>
    cases q with
    | nil => simp [add, eval]
    | cons d q =>
      simp only [add, eval, ih, Int.mul_add]
      omega

theorem eval_scale (a : Int) (p : Poly) (x : Int) :
    eval (scale a p) x = a * eval p x := by
  induction p with
  | nil => simp [scale, eval]
  | cons c p ih =>
    simp only [scale, eval, ih, Int.mul_add]
    ac_rfl

theorem eval_neg (p : Poly) (x : Int) : eval (neg p) x = -eval p x := by
  simp [neg, eval_scale]

theorem eval_sub (p q : Poly) (x : Int) :
    eval (sub p q) x = eval p x - eval q x := by
  rw [sub, eval_add, eval_neg]
  omega

theorem eval_shiftDegree (p : Poly) (x : Int) :
    eval (shiftDegree p) x = x * eval p x := by
  simp [shiftDegree, eval]

theorem eval_shiftBy (p : Poly) (h x : Int) :
    eval (shiftBy p h) x = eval p (x + h) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [shiftBy, eval_add, eval_shiftDegree,
      eval_scale, ih, eval, Int.add_mul]
    omega

theorem eval_shiftOne (p : Poly) (x : Int) :
    eval (shiftOne p) x = eval p (x + 1) :=
  eval_shiftBy p 1 x

theorem zeroCheck_eq_true_iff (p : Poly) :
    zeroCheck p = true ↔ ∀ c, c ∈ p → c = 0 := by
  induction p with
  | nil => simp [zeroCheck]
  | cons c p ih => simp [zeroCheck, ih]

theorem zeroCheck_sound (p : Poly) (accepted : zeroCheck p = true) (x : Int) :
    eval p x = 0 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    have ha : c = 0 ∧ zeroCheck p = true := by
      simpa [zeroCheck] using accepted
    simp [eval, ha.1, ih ha.2]

/-- Coefficient residual for a discrete antiderivative identity. -/
def differenceResidual (A E : Poly) (a : Int) : Poly :=
  sub (sub (shiftOne A) A) (scale a E)

def antiderivativeCheck (A E : Poly) (a : Int) : Bool :=
  zeroCheck (differenceResidual A E a)

theorem eval_differenceResidual (A E : Poly) (a x : Int) :
    eval (differenceResidual A E a) x =
      eval A (x + 1) - eval A x - a * eval E x := by
  simp only [differenceResidual, eval_sub, eval_shiftOne, eval_scale]

theorem antiderivativeCheck_sound (A E : Poly) (a : Int)
    (accepted : antiderivativeCheck A E a = true) (x : Int) :
    eval A (x + 1) - eval A x = a * eval E x := by
  have hz := zeroCheck_sound (differenceResidual A E a) accepted x
  rw [eval_differenceResidual] at hz
  omega

/-- Integer polynomials respect congruent inputs, including zero or negative
moduli under Lean's Euclidean remainder convention. -/
theorem eval_congruent (p : Poly) (D x y : Int)
    (same : x % D = y % D) : eval p x % D = eval p y % D := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [eval]
    rw [Int.add_emod c (x * eval p x), Int.add_emod c (y * eval p y),
      Int.mul_emod x (eval p x) D, Int.mul_emod y (eval p y) D, same, ih]

theorem eval_periodic_mod (p : Poly) (D n : Int) :
    eval p (n + D) % D = eval p n % D := by
  apply eval_congruent
  exact Int.add_emod_right _ _

/-- A kernel-evaluated certificate for a discrete antiderivative of x². -/
theorem square_antiderivative_certificate :
    antiderivativeCheck [0, 1, -3, 2] [0, 0, 1] 6 = true := by
  decide

/-- A kernel-evaluated certificate for a discrete antiderivative of x³. -/
theorem cubic_antiderivative_certificate :
    antiderivativeCheck [0, 0, 1, -2, 1] [0, 0, 0, 1] 4 = true := by
  decide

end CertifiedSieve.IntegerPolynomial

#print axioms CertifiedSieve.IntegerPolynomial.eval_nil
#print axioms CertifiedSieve.IntegerPolynomial.eval_constant
#print axioms CertifiedSieve.IntegerPolynomial.eval_add
#print axioms CertifiedSieve.IntegerPolynomial.eval_scale
#print axioms CertifiedSieve.IntegerPolynomial.eval_neg
#print axioms CertifiedSieve.IntegerPolynomial.eval_sub
#print axioms CertifiedSieve.IntegerPolynomial.eval_shiftDegree
#print axioms CertifiedSieve.IntegerPolynomial.eval_shiftBy
#print axioms CertifiedSieve.IntegerPolynomial.eval_shiftOne
#print axioms CertifiedSieve.IntegerPolynomial.zeroCheck_eq_true_iff
#print axioms CertifiedSieve.IntegerPolynomial.zeroCheck_sound
#print axioms CertifiedSieve.IntegerPolynomial.eval_differenceResidual
#print axioms CertifiedSieve.IntegerPolynomial.antiderivativeCheck_sound
#print axioms CertifiedSieve.IntegerPolynomial.eval_congruent
#print axioms CertifiedSieve.IntegerPolynomial.eval_periodic_mod

#print axioms CertifiedSieve.IntegerPolynomial.square_antiderivative_certificate
#print axioms CertifiedSieve.IntegerPolynomial.cubic_antiderivative_certificate


/-! ## Source module: Sieve/ExactTransform.lean -/

/-!
# Exact normalization and justified modular cancellation

A supplied nonzero common integer factor can be removed from an exact equation.
Testing the resulting equation modulo the *same* modulus can be strictly
stronger than testing the original equation. This transformation uses exact
arithmetic information, not cancellation of a nonunit inside a residue ring.

Removing a multiplier `a` while replacing modulus `a*m` by modulus `m` is always
valid for `a != 0`. Cancellation without changing the modulus instead requires
additional information; a supplied modular inverse suffices and is certified.

The content certificates and coefficient factorizations below are supplied
explicitly. There is no procedure here for discovering an unknown multiplier,
finding roots, locating witnesses, or factoring any target.
-/

namespace CertifiedSieve.ExactTransform

def Congruent (modulus left right : Int) : Prop :=
  left % modulus = right % modulus

theorem congruent_iff_divides_difference (modulus left right : Int) :
    Congruent modulus left right ↔ modulus ∣ left - right := by
  unfold Congruent
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.dvd_iff_emod_eq_zero]

theorem exact_nonzero_cancellation (a left right : Int) (nonzero : a ≠ 0) :
    a * left = a * right ↔ left = right :=
  Int.mul_eq_mul_left_iff nonzero

/-- The modulus changes together with the multiplier; positivity is not needed. -/
theorem scaled_modulus_cancellation (a modulus left right : Int)
    (nonzero : a ≠ 0) :
    Congruent (a * modulus) (a * left) (a * right) ↔
      Congruent modulus left right := by
  rw [congruent_iff_divides_difference, congruent_iff_divides_difference]
  rw [← Int.mul_sub]
  exact Int.mul_dvd_mul_iff_left nonzero

theorem multiply_preserves_congruence (a modulus left right : Int)
    (h : Congruent modulus left right) :
    Congruent modulus (a * left) (a * right) := by
  unfold Congruent at h ⊢
  calc
    (a * left) % modulus = (a % modulus * (left % modulus)) % modulus :=
      Int.mul_emod a left modulus
    _ = (a % modulus * (right % modulus)) % modulus := by rw [h]
    _ = (a * right) % modulus := (Int.mul_emod a right modulus).symm

/-- Cancellation at the same modulus is valid with an actual inverse certificate. -/
theorem inverse_modular_cancellation (a inverse modulus left right : Int)
    (inverse_certificate : Congruent modulus (inverse * a) 1) :
    Congruent modulus (a * left) (a * right) ↔
      Congruent modulus left right := by
  constructor
  · intro scaled
    have twice := multiply_preserves_congruence inverse modulus (a * left) (a * right) scaled
    have inverse_left := multiply_preserves_congruence left modulus (inverse * a) 1 inverse_certificate
    have inverse_right := multiply_preserves_congruence right modulus (inverse * a) 1 inverse_certificate
    have arrange_left : left * (inverse * a) = inverse * (a * left) := by ac_rfl
    have arrange_right : right * (inverse * a) = inverse * (a * right) := by ac_rfl
    unfold Congruent at *
    rw [arrange_left, Int.mul_one] at inverse_left
    rw [arrange_right, Int.mul_one] at inverse_right
    exact inverse_left.symm.trans (twice.trans inverse_right)
  · exact multiply_preserves_congruence a modulus left right

/-- A supplied Bezout equality is sufficient; no inverse-finding algorithm is hidden. -/
theorem bezout_supplies_inverse (a inverse modulus multiple : Int)
    (certificate : inverse * a + multiple * modulus = 1) :
    Congruent modulus (inverse * a) 1 := by
  have h := congrArg (fun z : Int => z % modulus) certificate
  simpa [Congruent, Int.add_emod] using h

/-- A transparent univariate coefficient list, in increasing degree order. -/
def horner : List Int → Int → Int
  | [], _ => 0
  | coefficient :: tail, x => coefficient + x * horner tail x

theorem horner_scaled_coefficients (a : Int) (coefficients : List Int) (x : Int) :
    horner (coefficients.map (fun coefficient => a * coefficient)) x =
      a * horner coefficients x := by
  induction coefficients with
  | nil => simp [horner]
  | cons coefficient tail ih =>
    simp only [List.map_cons, horner, ih, Int.mul_add]
    congr 1
    ac_rfl

/-- Exact root sets agree after removing the supplied nonzero coefficient content. -/
theorem horner_content_root_equivalence (a : Int) (nonzero : a ≠ 0)
    (primitive_coefficients : List Int) (x : Int) :
    horner (primitive_coefficients.map (fun coefficient => a * coefficient)) x = 0 ↔
      horner primitive_coefficients x = 0 := by
  rw [horner_scaled_coefficients]
  have h := exact_nonzero_cancellation a (horner primitive_coefficients x) 0 nonzero
  simpa only [Int.mul_zero] using h

/-- An exact factor-content certificate for arbitrary integer-valued expressions.
The name `primitiveLeft` does not assert their coefficient gcd is one; it denotes
only the explicitly supplied expressions after removing this common factor. -/
structure ContentCertificate {α : Type} (originalLeft originalRight : α → Int) where
  content : Int
  nonzero : content ≠ 0
  primitiveLeft : α → Int
  primitiveRight : α → Int
  left_factorization : ∀ x, originalLeft x = content * primitiveLeft x
  right_factorization : ∀ x, originalRight x = content * primitiveRight x

def equalityTest {α : Type} (modulus : Int) (left right : α → Int) (x : α) : Bool :=
  decide (left x % modulus = right x % modulus)

def primitiveTest {α : Type} {left right : α → Int}
    (certificate : ContentCertificate left right) (modulus : Int) : α → Bool :=
  equalityTest modulus certificate.primitiveLeft certificate.primitiveRight

theorem content_exact_equivalence {α : Type} {left right : α → Int}
    (certificate : ContentCertificate left right) (x : α) :
    left x = right x ↔ certificate.primitiveLeft x = certificate.primitiveRight x := by
  rw [certificate.left_factorization, certificate.right_factorization]
  exact exact_nonzero_cancellation _ _ _ certificate.nonzero

theorem primitive_test_sound {α : Type} {left right : α → Int}
    (certificate : ContentCertificate left right) (modulus : Int) (x : α)
    (exactness : left x = right x) :
    primitiveTest certificate modulus x = true := by
  have h := (content_exact_equivalence certificate x).mp exactness
  simp only [primitiveTest, equalityTest, h, decide_true]

/-- The normalized condition is at least as strong at the same modulus. -/
theorem normalized_refines_original {α : Type} {left right : α → Int}
    (certificate : ContentCertificate left right) (modulus : Int) (x : α)
    (normalized : primitiveTest certificate modulus x = true) :
    equalityTest modulus left right x = true := by
  have primitive : Congruent modulus (certificate.primitiveLeft x)
      (certificate.primitiveRight x) := by
    simpa only [primitiveTest, equalityTest, decide_eq_true_eq, Congruent] using normalized
  have multiplied := multiply_preserves_congruence certificate.content modulus _ _ primitive
  rw [← certificate.left_factorization, ← certificate.right_factorization] at multiplied
  simpa only [equalityTest, decide_eq_true_eq, Congruent] using multiplied

/-- The strengthening has an exact explanation: the old equation at the lifted
modulus is equivalent to the normalized equation at the original modulus. -/
theorem lifted_modulus_equivalent_normalized {α : Type} {left right : α → Int}
    (certificate : ContentCertificate left right) (modulus : Int) (x : α) :
    equalityTest (certificate.content * modulus) left right x = true ↔
      primitiveTest certificate modulus x = true := by
  simp only [equalityTest, primitiveTest, decide_eq_true_eq]
  rw [certificate.left_factorization, certificate.right_factorization]
  exact scaled_modulus_cancellation _ _ _ _ certificate.nonzero

theorem normalization_preserves_exact_candidates {α : Type} {left right : α → Int}
    (certificate : ContentCertificate left right) (modulus : Int)
    (candidates : List α) (x : α) (member : x ∈ candidates)
    (exactness : left x = right x) :
    x ∈ run [primitiveTest certificate modulus] candidates := by
  apply (mem_run [primitiveTest certificate modulus] candidates x).mpr
  refine ⟨member, ?_⟩
  apply (accept_cons _ [] x).mpr
  exact ⟨primitive_test_sound certificate modulus x exactness, accept_nil x⟩

/- Strict strengthening and the necessity of the nonzero hypothesis are
checked by Lean's ordinary kernel evaluation on explicit integer values. -/
theorem normalization_can_strictly_strengthen :
    Congruent 2 (2 * 0) (2 * 1) ∧ ¬ Congruent 2 0 1 ∧
      ¬ Congruent (2 * 2) (2 * 0) (2 * 1) := by
  unfold Congruent
  decide

theorem zero_multiplier_cannot_be_cancelled :
    (0 : Int) * 0 = 0 * 1 ∧ (0 : Int) ≠ 1 := by
  decide

end CertifiedSieve.ExactTransform

#print axioms CertifiedSieve.ExactTransform.congruent_iff_divides_difference
#print axioms CertifiedSieve.ExactTransform.exact_nonzero_cancellation
#print axioms CertifiedSieve.ExactTransform.scaled_modulus_cancellation
#print axioms CertifiedSieve.ExactTransform.multiply_preserves_congruence
#print axioms CertifiedSieve.ExactTransform.inverse_modular_cancellation
#print axioms CertifiedSieve.ExactTransform.bezout_supplies_inverse
#print axioms CertifiedSieve.ExactTransform.horner_scaled_coefficients
#print axioms CertifiedSieve.ExactTransform.horner_content_root_equivalence
#print axioms CertifiedSieve.ExactTransform.content_exact_equivalence
#print axioms CertifiedSieve.ExactTransform.primitive_test_sound
#print axioms CertifiedSieve.ExactTransform.normalized_refines_original
#print axioms CertifiedSieve.ExactTransform.lifted_modulus_equivalent_normalized
#print axioms CertifiedSieve.ExactTransform.normalization_preserves_exact_candidates
#print axioms CertifiedSieve.ExactTransform.normalization_can_strictly_strengthen
#print axioms CertifiedSieve.ExactTransform.zero_multiplier_cannot_be_cancelled


/-! ## Source module: Sieve/Periodic.lean -/

/-!
# Certified periodic bulk summation

The «prefix» sums below are sums of integer-valued sequences at indices 0,...,n-1.
Periodicity is a supplied theorem, never inferred from samples. The block formula
replaces dependence on a long «prefix» by a whole-period sum and a shorter tail.
Computing a period still takes work proportional to its length in the direct
implementation; no bound logarithmic in the period is claimed here.
-/

namespace CertifiedSieve.Periodic

def «prefix» (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => «prefix» f n + f n

def HasPeriod (f : Nat → Int) (m : Nat) : Prop := ∀ n, f (n + m) = f n

def correction (P E : Nat → Int) (D : Int) (i : Nat) : Int :=
  P i % D - (P i + E i) % D

theorem prefix_zero (f : Nat → Int) : «prefix» f 0 = 0 := rfl

theorem prefix_succ (f : Nat → Int) (n : Nat) :
    «prefix» f (n + 1) = «prefix» f n + f n := rfl

theorem prefix_congr (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i < n → f i = g i) : «prefix» f n = «prefix» g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefix_succ, prefix_succ, h n (by omega), ih (by
      intro i hi
      exact h i (by omega))]

theorem prefix_add (f g : Nat → Int) (n : Nat) :
    «prefix» (fun i => f i + g i) n = «prefix» f n + «prefix» g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefix_succ, ih]; omega

theorem prefix_scale (a : Int) (f : Nat → Int) (n : Nat) :
    «prefix» (fun i => a * f i) n = a * «prefix» f n := by
  induction n with
  | zero => simp [«prefix»]
  | succ n ih => simp only [prefix_succ, ih, Int.mul_add]

theorem prefix_split (f : Nat → Int) (n k : Nat) :
    «prefix» f (n + k) = «prefix» f n + «prefix» (fun i => f (n + i)) k := by
  induction k with
  | zero => simp [«prefix»]
  | succ k ih =>
    rw [Nat.add_succ, prefix_succ, ih, prefix_succ]
    omega

theorem periodic_add_mul (f : Nat → Int) (m : Nat) (hp : HasPeriod f m)
    (k n : Nat) : f (n + k * m) = f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have harg : n + (k + 1) * m = (n + k * m) + m := by
      simp [Nat.add_mul, Nat.add_assoc]
    rw [harg, hp (n + k * m), ih]

theorem periodic_mod (f : Nat → Int) (m n : Nat) (hp : HasPeriod f m) :
    f n = f (n % m) := by
  have hd : n = n % m + (n / m) * m := by
    have h := Nat.mod_add_div n m
    rw [Nat.mul_comm m (n / m)] at h
    exact h.symm
  calc
    f n = f (n % m + (n / m) * m) := congrArg f hd
    _ = f (n % m) := periodic_add_mul f m hp (n / m) (n % m)

theorem periodic_prefix_shift (f : Nat → Int) (m : Nat) (hp : HasPeriod f m)
    (k n : Nat) : «prefix» (fun i => f (k * m + i)) n = «prefix» f n := by
  apply prefix_congr
  intro i _
  rw [Nat.add_comm (k * m) i]
  exact periodic_add_mul f m hp k i

theorem prefix_whole_periods (f : Nat → Int) (m : Nat) (hp : HasPeriod f m)
    (k : Nat) : «prefix» f (k * m) = (k : Int) * «prefix» f m := by
  induction k with
  | zero => simp [«prefix»]
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul, prefix_split,
      periodic_prefix_shift f m hp k m, ih]
    simp [Int.natCast_succ, Int.add_mul]

theorem prefix_periodic (f : Nat → Int) (m n : Nat)
    (_hm : 0 < m) (hp : HasPeriod f m) :
    «prefix» f n = (n / m : Nat) * «prefix» f m + «prefix» f (n % m) := by
  have hd : n = (n / m) * m + n % m := by
    have h := Nat.div_add_mod n m
    rw [Nat.mul_comm m (n / m)] at h
    exact h.symm
  calc
    «prefix» f n = «prefix» f ((n / m) * m + n % m) := congrArg («prefix» f) hd
    _ = «prefix» f ((n / m) * m) +
        «prefix» (fun i => f ((n / m) * m + i)) (n % m) := prefix_split _ _ _
    _ = (n / m : Nat) * «prefix» f m + «prefix» f (n % m) := by
      rw [prefix_whole_periods f m hp, periodic_prefix_shift f m hp]

theorem prefix_periodic_with_short_tail (f : Nat → Int) (m n : Nat)
    (hm : 0 < m) (hp : HasPeriod f m) :
    «prefix» f n = (n / m : Nat) * «prefix» f m + «prefix» f (n % m) ∧ n % m < m :=
  ⟨prefix_periodic f m n hm hp, Nat.mod_lt n hm⟩

theorem telescoping (A : Nat → Int) (n : Nat) :
    «prefix» (fun i => A (i + 1) - A i) n = A n - A 0 := by
  induction n with
  | zero => simp [«prefix»]
  | succ n ih => rw [prefix_succ, ih]; omega

theorem scaled_telescoping (a : Int) (f A : Nat → Int)
    (hA : ∀ i, a * f i = A (i + 1) - A i) (n : Nat) :
    a * «prefix» f n = A n - A 0 := by
  rw [← prefix_scale]
  calc
    «prefix» (fun i => a * f i) n =
      «prefix» (fun i => A (i + 1) - A i) n := by
        apply prefix_congr
        intro i _
        exact hA i
    _ = A n - A 0 := telescoping A n

/-- This Euclidean-division identity is valid even for signed offsets. -/
theorem floorDiff_correction (P E D : Int) :
    D * Cancellation.floorDiff P E D = E + (P % D - (P + E) % D) := by
  have hP := Int.mul_ediv_add_emod P D
  have hPE := Int.mul_ediv_add_emod (P + E) D
  unfold Cancellation.floorDiff
  rw [Int.mul_sub]
  omega

theorem prefix_floorDiff_correction (P E : Nat → Int) (D : Int) (n : Nat) :
    D * «prefix» (fun i => Cancellation.floorDiff (P i) (E i) D) n =
      «prefix» E n + «prefix» (correction P E D) n := by
  rw [← prefix_scale]
  calc
    «prefix» (fun i => D * Cancellation.floorDiff (P i) (E i) D) n =
      «prefix» (fun i => E i + correction P E D i) n := by
        apply prefix_congr
        intro i _
        exact floorDiff_correction (P i) (E i) D
    _ = _ := prefix_add E (correction P E D) n

/-- The exact bulk numerator. Its two explicit sums have lengths m and n % m. -/
def bulkNumerator (P E A : Nat → Int) (a D : Int) (m n : Nat) : Int :=
  A n - A 0 + a * ((n / m : Nat) * «prefix» (correction P E D) m +
    «prefix» (correction P E D) (n % m))

theorem scaled_bulk_cancellation (P E A : Nat → Int) (a D : Int) (m n : Nat)
    (hm : 0 < m) (hp : HasPeriod (correction P E D) m)
    (hA : ∀ i, a * E i = A (i + 1) - A i) :
    (a * D) * «prefix» (fun i => Cancellation.floorDiff (P i) (E i) D) n =
      A n - A 0 + a * ((n / m : Nat) * «prefix» (correction P E D) m +
        «prefix» (correction P E D) (n % m)) := by
  have h := congrArg (fun z : Int => a * z) (prefix_floorDiff_correction P E D n)

  rw [Int.mul_add, scaled_telescoping a E A hA n,
    prefix_periodic (correction P E D) m n hm hp] at h
  simpa only [Int.mul_assoc] using h

def bulkEvaluate (P E A : Nat → Int) (a D : Int) (m n : Nat) : Int :=
  bulkNumerator P E A a D m n / (a * D)

theorem bulkEvaluate_correct (P E A : Nat → Int) (a D : Int) (m n : Nat)
    (hm : 0 < m) (hp : HasPeriod (correction P E D) m)
    (hA : ∀ i, a * E i = A (i + 1) - A i) (hnz : a * D ≠ 0) :
    bulkEvaluate P E A a D m n =
      «prefix» (fun i => Cancellation.floorDiff (P i) (E i) D) n := by
  unfold bulkEvaluate bulkNumerator
  rw [← scaled_bulk_cancellation P E A a D m n hm hp hA]
  exact Int.mul_ediv_cancel_left _ hnz

/-- Direct evaluation uses m + n % m correction terms, hence fewer than 2m.
    This counts sequence evaluations, not arithmetic bit operations. -/
theorem direct_bulk_term_bound (m n : Nat) (hm : 0 < m) : m + n % m < 2 * m := by
  have h := Nat.mod_lt n hm
  omega


/-! A reusable table contains all partial sums of one period. The builder
     advances its accumulator once per source term. Its returned counter counts
     only evaluations of f; allocation and arithmetic bit costs are separate. -/
def buildPrefixAux (f : Nat → Int) (start : Nat) (acc : Int) :
    Nat → List Int × Nat
  | 0 => ([acc], 0)
  | n + 1 =>
      let rest := buildPrefixAux f (start + 1) (acc + f start) n
      (acc :: rest.1, rest.2 + 1)

theorem buildPrefixAux_calls (f : Nat → Int) (start : Nat) (acc : Int) (n : Nat) :
    (buildPrefixAux f start acc n).2 = n := by
  induction n generalizing start acc with
  | zero => rfl
  | succ n ih => simp [buildPrefixAux, ih]

theorem buildPrefixAux_length (f : Nat → Int) (start : Nat) (acc : Int) (n : Nat) :
    (buildPrefixAux f start acc n).1.length = n + 1 := by
  induction n generalizing start acc with
  | zero => rfl
  | succ n ih => simp [buildPrefixAux, ih]

theorem prefix_shift_first (f : Nat → Int) (start n : Nat) :
    «prefix» (fun i => f (start + i)) (n + 1) =
      f start + «prefix» (fun i => f (start + 1 + i)) n := by
  induction n with
  | zero => simp [«prefix»]
  | succ n ih =>
    rw [prefix_succ, ih, prefix_succ]
    have harg : start + (n + 1) = start + 1 + n := by omega
    rw [harg]
    omega

theorem buildPrefixAux_entry (f : Nat → Int) (start : Nat) (acc : Int)
    (n j : Nat) (hj : j ≤ n) :
    (buildPrefixAux f start acc n).1[j]? =
      some (acc + «prefix» (fun i => f (start + i)) j) := by
  induction n generalizing start acc j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst j
    simp [buildPrefixAux, «prefix»]
  | succ n ih =>
    cases j with
    | zero => simp [buildPrefixAux, «prefix»]
    | succ j =>
      simp only [buildPrefixAux, List.getElem?_cons_succ]
      rw [ih (start + 1) (acc + f start) j (by omega), prefix_shift_first]
      congr 1
      omega

def prefixCache (f : Nat → Int) (m : Nat) : Array Int :=
  (buildPrefixAux f 0 0 m).1.toArray

def cacheRead (cache : Array Int) (j : Nat) : Int := cache[j]?.getD 0

theorem prefixCache_size (f : Nat → Int) (m : Nat) :
    (prefixCache f m).size = m + 1 := by
  simp [prefixCache, buildPrefixAux_length]

theorem prefixCache_entry (f : Nat → Int) (m j : Nat) (hj : j ≤ m) :
    cacheRead (prefixCache f m) j = «prefix» f j := by
  unfold cacheRead prefixCache
  rw [List.getElem?_toArray, buildPrefixAux_entry f 0 0 m j hj]
  simp

/-- Reuse one table for any query length. This expression performs two table
    reads; it contains no call to f and no loop over n or m. -/
def cachedPeriodSum (cache : Array Int) (m n : Nat) : Int :=
  (n / m : Nat) * cacheRead cache m + cacheRead cache (n % m)

theorem cachedPeriodSum_correct (f : Nat → Int) (m n : Nat)
    (hm : 0 < m) (hp : HasPeriod f m) :
    cachedPeriodSum (prefixCache f m) m n = «prefix» f n := by
  unfold cachedPeriodSum
  rw [prefixCache_entry f m m (by omega),
    prefixCache_entry f m (n % m) (by have h := Nat.mod_lt n hm; omega)]
  exact (prefix_periodic f m n hm hp).symm

/-- Prepared-query interface: the caller can retain cache across queries. -/
def cachedBulkEvaluate (cache : Array Int) (A : Nat → Int)
    (a D : Int) (m n : Nat) : Int :=
  (A n - A 0 + a * cachedPeriodSum cache m n) / (a * D)

theorem cachedBulkEvaluate_correct (P E A : Nat → Int) (a D : Int) (m n : Nat)
    (hm : 0 < m) (hp : HasPeriod (correction P E D) m)
    (hA : ∀ i, a * E i = A (i + 1) - A i) (hnz : a * D ≠ 0) :
    cachedBulkEvaluate (prefixCache (correction P E D) m) A a D m n =
      «prefix» (fun i => Cancellation.floorDiff (P i) (E i) D) n := by
  unfold cachedBulkEvaluate
  rw [cachedPeriodSum_correct (correction P E D) m n hm hp,
    prefix_periodic (correction P E D) m n hm hp]
  exact bulkEvaluate_correct P E A a D m n hm hp hA hnz


/-! Supplied-cache certification. The recurrence is sufficient regardless of
     how an external implementation constructed its entries. -/
theorem prefix_of_recurrence (f entry : Nat → Int) (m : Nat)
    (hzero : entry 0 = 0)
    (hstep : ∀ i, i < m → entry (i + 1) = entry i + f i)
    (r : Nat) (hr : r ≤ m) : entry r = «prefix» f r := by
  induction r with
  | zero => simpa [«prefix»] using hzero
  | succ r ih =>
    rw [hstep r (by omega), ih (by omega), prefix_succ]

def checkRecurrences (f entry : Nat → Int) : Nat → Bool
  | 0 => true
  | n + 1 => checkRecurrences f entry n && decide (entry (n + 1) = entry n + f n)

theorem checkRecurrences_spec (f entry : Nat → Int) (m : Nat) :
    checkRecurrences f entry m = true ↔
      ∀ i, i < m → entry (i + 1) = entry i + f i := by
  induction m with
  | zero => simp [checkRecurrences]
  | succ m ih =>
    simp only [checkRecurrences, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hsmall, hlast⟩ i hi
      by_cases heq : i = m
      · simpa [heq] using hlast
      · exact hsmall i (by omega)
    · intro h
      exact ⟨(by intro i hi; exact h i (by omega)), h m (by omega)⟩

def cacheCheck (f : Nat → Int) (m : Nat) (cache : Array Int) : Bool :=
  decide (cache.size = m + 1) && decide (cacheRead cache 0 = 0) &&
    checkRecurrences f (cacheRead cache) m

theorem cacheCheck_spec (f : Nat → Int) (m : Nat) (cache : Array Int) :
    cacheCheck f m cache = true ↔
      cache.size = m + 1 ∧ cacheRead cache 0 = 0 ∧
        ∀ i, i < m → cacheRead cache (i + 1) = cacheRead cache i + f i := by
  simp [cacheCheck, checkRecurrences_spec, and_assoc]

theorem checked_cache_entry (f : Nat → Int) (m : Nat) (cache : Array Int)
    (hcheck : cacheCheck f m cache = true) (r : Nat) (hr : r ≤ m) :
    cacheRead cache r = «prefix» f r := by
  obtain ⟨_, hzero, hstep⟩ := (cacheCheck_spec f m cache).mp hcheck
  exact prefix_of_recurrence f (cacheRead cache) m hzero hstep r hr

theorem prefixCache_check (f : Nat → Int) (m : Nat) :
    cacheCheck f m (prefixCache f m) = true := by
  apply (cacheCheck_spec f m (prefixCache f m)).mpr
  refine ⟨prefixCache_size f m, ?_, ?_⟩
  · rw [prefixCache_entry f m 0 (by omega)]
    rfl
  · intro i hi
    rw [prefixCache_entry f m (i + 1) (by omega),
      prefixCache_entry f m i (by omega)]
    rfl

theorem checked_cachedPeriodSum (f : Nat → Int) (m n : Nat) (cache : Array Int)
    (hm : 0 < m) (hp : HasPeriod f m) (hcheck : cacheCheck f m cache = true) :
    cachedPeriodSum cache m n = «prefix» f n := by
  unfold cachedPeriodSum
  rw [checked_cache_entry f m cache hcheck m (by omega),
    checked_cache_entry f m cache hcheck (n % m) (by
      have h := Nat.mod_lt n hm
      omega)]
  exact (prefix_periodic f m n hm hp).symm

theorem checked_cachedBulkEvaluate (P E A : Nat → Int) (a D : Int) (m n : Nat)
    (cache : Array Int) (hm : 0 < m) (hp : HasPeriod (correction P E D) m)
    (hA : ∀ i, a * E i = A (i + 1) - A i) (hnz : a * D ≠ 0)
    (hcheck : cacheCheck (correction P E D) m cache = true) :
    cachedBulkEvaluate cache A a D m n =
      «prefix» (fun i => Cancellation.floorDiff (P i) (E i) D) n := by
  unfold cachedBulkEvaluate
  rw [checked_cachedPeriodSum (correction P E D) m n cache hm hp hcheck,
    prefix_periodic (correction P E D) m n hm hp]
  exact bulkEvaluate_correct P E A a D m n hm hp hA hnz

theorem checked_cachedBulkEvaluate_pos (P E A : Nat → Int) (a D : Int) (m n : Nat)
    (cache : Array Int) (hm : 0 < m) (hp : HasPeriod (correction P E D) m)
    (hA : ∀ i, a * E i = A (i + 1) - A i) (ha : 0 < a) (hD : 0 < D)
    (hcheck : cacheCheck (correction P E D) m cache = true) :
    cachedBulkEvaluate cache A a D m n =
      «prefix» (fun i => Cancellation.floorDiff (P i) (E i) D) n :=
  checked_cachedBulkEvaluate P E A a D m n cache hm hp hA
    (Int.ne_of_gt (Int.mul_pos ha hD)) hcheck

theorem corrupt_cache_rejected :
    cacheCheck (fun _ => 1) 2 #[0, 1, 3] = false := by decide

end CertifiedSieve.Periodic

#print axioms CertifiedSieve.Periodic.prefix_zero
#print axioms CertifiedSieve.Periodic.prefix_succ
#print axioms CertifiedSieve.Periodic.prefix_congr
#print axioms CertifiedSieve.Periodic.prefix_add
#print axioms CertifiedSieve.Periodic.prefix_scale
#print axioms CertifiedSieve.Periodic.prefix_split
#print axioms CertifiedSieve.Periodic.periodic_add_mul
#print axioms CertifiedSieve.Periodic.periodic_mod
#print axioms CertifiedSieve.Periodic.periodic_prefix_shift
#print axioms CertifiedSieve.Periodic.prefix_whole_periods
#print axioms CertifiedSieve.Periodic.prefix_periodic
#print axioms CertifiedSieve.Periodic.prefix_periodic_with_short_tail
#print axioms CertifiedSieve.Periodic.telescoping
#print axioms CertifiedSieve.Periodic.scaled_telescoping
#print axioms CertifiedSieve.Periodic.floorDiff_correction
#print axioms CertifiedSieve.Periodic.prefix_floorDiff_correction
#print axioms CertifiedSieve.Periodic.scaled_bulk_cancellation
#print axioms CertifiedSieve.Periodic.bulkEvaluate_correct
#print axioms CertifiedSieve.Periodic.direct_bulk_term_bound

#print axioms CertifiedSieve.Periodic.buildPrefixAux_calls
#print axioms CertifiedSieve.Periodic.buildPrefixAux_length
#print axioms CertifiedSieve.Periodic.prefix_shift_first
#print axioms CertifiedSieve.Periodic.buildPrefixAux_entry
#print axioms CertifiedSieve.Periodic.prefixCache_size
#print axioms CertifiedSieve.Periodic.prefixCache_entry
#print axioms CertifiedSieve.Periodic.cachedPeriodSum_correct
#print axioms CertifiedSieve.Periodic.cachedBulkEvaluate_correct

#print axioms CertifiedSieve.Periodic.prefix_of_recurrence
#print axioms CertifiedSieve.Periodic.checkRecurrences_spec
#print axioms CertifiedSieve.Periodic.cacheCheck_spec
#print axioms CertifiedSieve.Periodic.checked_cache_entry
#print axioms CertifiedSieve.Periodic.prefixCache_check
#print axioms CertifiedSieve.Periodic.checked_cachedPeriodSum
#print axioms CertifiedSieve.Periodic.checked_cachedBulkEvaluate
#print axioms CertifiedSieve.Periodic.checked_cachedBulkEvaluate_pos
#print axioms CertifiedSieve.Periodic.corrupt_cache_rejected


/-! ## Source module: Sieve/BulkPolynomial.lean -/

/-!
# Certified prepared bulk evaluation for signed integer polynomials

The constructor accepts a polynomial antiderivative certificate and positive
scale/modulus, then prepares the correction cache. Every returned Plan carries
its proof obligations. Queries use the cache; they do not traverse the long
summation prefix. Constructing the cache still requires one complete period.
-/

namespace CertifiedSieve.BulkPolynomial

open IntegerPolynomial

def sequence (p : Poly) (n : Nat) : Int := eval p (n : Int)

def remainderCorrection (P E : Poly) (D : Nat) : Nat → Int :=
  Periodic.correction (sequence P) (sequence E) (D : Int)

theorem correction_period (P E : Poly) (D : Nat) :
    Periodic.HasPeriod (remainderCorrection P E D) D := by
  intro n
  have hp := eval_periodic_mod P (D : Int) (n : Int)
  have hpe := eval_periodic_mod (add P E) (D : Int) (n : Int)
  rw [eval_add, eval_add] at hpe
  unfold remainderCorrection Periodic.correction sequence
  simp only [Int.natCast_add]
  rw [hp, hpe]

theorem certificate_sequence (A E : Poly) (a : Int)
    (hcert : antiderivativeCheck A E a = true) :
    ∀ i, a * sequence E i = sequence A (i + 1) - sequence A i := by
  intro i
  have h := antiderivativeCheck_sound A E a hcert (i : Int)
  unfold sequence
  rw [Int.natCast_succ]
  exact h.symm

def prepare (P E : Poly) (D : Nat) : Array Int :=
  Periodic.prefixCache (remainderCorrection P E D) D

theorem prepare_size (P E : Poly) (D : Nat) : (prepare P E D).size = D + 1 :=
  Periodic.prefixCache_size (remainderCorrection P E D) D

theorem prepare_check (P E : Poly) (D : Nat) :
    Periodic.cacheCheck (remainderCorrection P E D) D (prepare P E D) = true :=
  Periodic.prefixCache_check (remainderCorrection P E D) D

def evaluatePrepared (cache : Array Int) (A : Poly) (a : Int) (D n : Nat) : Int :=
  Periodic.cachedBulkEvaluate cache (sequence A) a (D : Int) D n

theorem evaluatePrepared_checked (P E A : Poly) (a : Int) (D n : Nat)
    (cache : Array Int) (ha : 0 < a) (hD : 0 < D)
    (hcert : antiderivativeCheck A E a = true)
    (hcache : Periodic.cacheCheck (remainderCorrection P E D) D cache = true) :
    evaluatePrepared cache A a D n =
      Periodic.prefix (fun i => Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n := by
  apply Periodic.checked_cachedBulkEvaluate_pos
    (sequence P) (sequence E) (sequence A) a (D : Int) D n cache hD
    (correction_period P E D) (certificate_sequence A E a hcert) ha
  · omega
  · exact hcache

theorem evaluatePrepared_correct (P E A : Poly) (a : Int) (D n : Nat)
    (ha : 0 < a) (hD : 0 < D) (hcert : antiderivativeCheck A E a = true) :
    evaluatePrepared (prepare P E D) A a D n =
      Periodic.prefix (fun i => Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n :=
  evaluatePrepared_checked P E A a D n (prepare P E D) ha hD hcert (prepare_check P E D)

structure Plan where
  P : Poly
  E : Poly
  A : Poly
  a : Int
  D : Nat
  positiveScale : 0 < a
  positiveModulus : 0 < D
  certificate : antiderivativeCheck A E a = true
  cache : Array Int
  cacheCorrect : Periodic.cacheCheck (remainderCorrection P E D) D cache = true

def build (P E A : Poly) (a : Int) (D : Nat) : Option Plan :=
  if ha : 0 < a then
    if hD : 0 < D then
      if hcert : antiderivativeCheck A E a = true then
        some (Plan.mk P E A a D ha hD hcert (prepare P E D) (prepare_check P E D))
      else none
    else none
  else none

def query (plan : Plan) (n : Nat) : Int :=
  evaluatePrepared plan.cache plan.A plan.a plan.D n

theorem query_correct (plan : Plan) (n : Nat) :
    query plan n = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence plan.P i) (sequence plan.E i) (plan.D : Int)) n :=
  evaluatePrepared_checked plan.P plan.E plan.A plan.a plan.D n plan.cache
    plan.positiveScale plan.positiveModulus plan.certificate plan.cacheCorrect

theorem query_zero (plan : Plan) : query plan 0 = 0 := by
  rw [query_correct]
  rfl

theorem build_accepts_iff (P E A : Poly) (a : Int) (D : Nat) :
    (build P E A a D).isSome = true ↔
      0 < a ∧ 0 < D ∧ antiderivativeCheck A E a = true := by
  unfold build
  split <;> rename_i ha
  · split <;> rename_i hD
    · split <;> rename_i hc <;> simp_all
    · simp_all
  · simp_all <;> omega

theorem build_rejects_scale (P E A : Poly) (a : Int) (D : Nat) (ha : a ≤ 0) :
    build P E A a D = none := by
  simp [build, show ¬ 0 < a by omega]

theorem build_rejects_zero_modulus (P E A : Poly) (a : Int) :
    build P E A a 0 = none := by
  simp [build]

theorem build_rejects_bad_certificate (P E A : Poly) (a : Int) (D : Nat)
    (hcert : antiderivativeCheck A E a = false) : build P E A a D = none := by
  simp [build, hcert]

theorem build_returns_requested (P E A : Poly) (a : Int) (D : Nat) (plan : Plan)
    (hbuild : build P E A a D = some plan) :
    plan.P = P ∧ plan.E = E ∧ plan.A = A ∧ plan.a = a ∧ plan.D = D := by
  unfold build at hbuild
  split at hbuild <;> rename_i ha
  · split at hbuild <;> rename_i hD
    · split at hbuild <;> rename_i hc
      · cases hbuild
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · cases hbuild
    · cases hbuild
  · cases hbuild

theorem build_query_correct (P E A : Poly) (a : Int) (D : Nat) (plan : Plan)
    (hbuild : build P E A a D = some plan) (n : Nat) :
    query plan n = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n := by
  obtain ⟨hp, he, _, _, hd⟩ := build_returns_requested P E A a D plan hbuild
  simpa [hp, he, hd] using query_correct plan n

/-- Exact sum on [start,start+count), obtained using two prepared queries. -/
def queryInterval (plan : Plan) (start count : Nat) : Int :=
  query plan (start + count) - query plan start

theorem queryInterval_correct (plan : Plan) (start count : Nat) :
    queryInterval plan start count = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence plan.P (start + i))
        (sequence plan.E (start + i)) (plan.D : Int)) count := by
  unfold queryInterval
  rw [query_correct, query_correct, Periodic.prefix_split]
  omega

/-- Accept an externally constructed array only after checking its complete
    prefix recurrence. This validates finite cache entries, not sampled periods. -/
def buildWithCache (P E A : Poly) (a : Int) (D : Nat) (cache : Array Int) : Option Plan :=
  if ha : 0 < a then
    if hD : 0 < D then
      if hcert : antiderivativeCheck A E a = true then
        if hcache : Periodic.cacheCheck (remainderCorrection P E D) D cache = true then
          some (Plan.mk P E A a D ha hD hcert cache hcache)
        else none
      else none
    else none
  else none

theorem buildWithCache_accepts_iff (P E A : Poly) (a : Int) (D : Nat) (cache : Array Int) :
    (buildWithCache P E A a D cache).isSome = true ↔
      0 < a ∧ 0 < D ∧ antiderivativeCheck A E a = true ∧
        Periodic.cacheCheck (remainderCorrection P E D) D cache = true := by
  unfold buildWithCache
  split <;> rename_i ha
  · split <;> rename_i hD
    · split <;> rename_i hc
      · split <;> rename_i hcache <;> simp_all
      · simp_all
    · simp_all
  · simp_all <;> omega

theorem buildWithCache_rejects_invalid (P E A : Poly) (a : Int) (D : Nat)
    (cache : Array Int)
    (hcache : Periodic.cacheCheck (remainderCorrection P E D) D cache = false) :
    buildWithCache P E A a D cache = none := by
  simp [buildWithCache, hcache]

theorem buildWithCache_returns_requested (P E A : Poly) (a : Int) (D : Nat)
    (cache : Array Int) (plan : Plan)
    (hbuild : buildWithCache P E A a D cache = some plan) :
    plan.P = P ∧ plan.E = E ∧ plan.A = A ∧ plan.a = a ∧ plan.D = D ∧ plan.cache = cache := by
  unfold buildWithCache at hbuild
  split at hbuild <;> rename_i ha
  · split at hbuild <;> rename_i hD
    · split at hbuild <;> rename_i hc
      · split at hbuild <;> rename_i hcache
        · cases hbuild
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases hbuild
      · cases hbuild
    · cases hbuild
  · cases hbuild

theorem buildWithCache_query_correct (P E A : Poly) (a : Int) (D : Nat)
    (cache : Array Int) (plan : Plan)
    (hbuild : buildWithCache P E A a D cache = some plan) (n : Nat) :
    query plan n = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n := by
  obtain ⟨hp, he, _, _, hd, _⟩ := buildWithCache_returns_requested P E A a D cache plan hbuild
  simpa [hp, he, hd] using query_correct plan n

end CertifiedSieve.BulkPolynomial

#print axioms CertifiedSieve.BulkPolynomial.correction_period
#print axioms CertifiedSieve.BulkPolynomial.certificate_sequence
#print axioms CertifiedSieve.BulkPolynomial.prepare_size
#print axioms CertifiedSieve.BulkPolynomial.prepare_check
#print axioms CertifiedSieve.BulkPolynomial.evaluatePrepared_checked
#print axioms CertifiedSieve.BulkPolynomial.evaluatePrepared_correct
#print axioms CertifiedSieve.BulkPolynomial.query_correct
#print axioms CertifiedSieve.BulkPolynomial.query_zero
#print axioms CertifiedSieve.BulkPolynomial.build_accepts_iff
#print axioms CertifiedSieve.BulkPolynomial.build_rejects_scale
#print axioms CertifiedSieve.BulkPolynomial.build_rejects_zero_modulus
#print axioms CertifiedSieve.BulkPolynomial.build_rejects_bad_certificate
#print axioms CertifiedSieve.BulkPolynomial.build_returns_requested
#print axioms CertifiedSieve.BulkPolynomial.build_query_correct
#print axioms CertifiedSieve.BulkPolynomial.queryInterval_correct
#print axioms CertifiedSieve.BulkPolynomial.buildWithCache_accepts_iff
#print axioms CertifiedSieve.BulkPolynomial.buildWithCache_rejects_invalid
#print axioms CertifiedSieve.BulkPolynomial.buildWithCache_returns_requested
#print axioms CertifiedSieve.BulkPolynomial.buildWithCache_query_correct


/-! ## Source module: Sieve/BulkBounds.lean -/

/-!
# Magnitude bounds for periodic correction tables

The bounds apply to arbitrary signed integer-valued sequences. No polynomial
hypothesis is needed. They certify magnitudes, table length, and the existing
builder's declared source-evaluation count. They do not formalize bit lengths,
allocation overhead, elapsed time, or a machine-level storage bound.

With ordinary signed binary encoding, the proved D+1 table entries and
D*(D-1) magnitude bound imply O(D log(D+1)) bits for the integer payload.
This prose consequence assumes that encoding; it is not a Lean bit-cost theorem.
-/

namespace CertifiedSieve.BulkBounds

/-- The difference between two Euclidean remainders has magnitude at most D-1. -/
theorem remainder_difference_bound (u v D : Int) (positive : 0 < D) :
    -(D - 1) ≤ u % D - v % D ∧ u % D - v % D ≤ D - 1 := by
  have hu0 := Int.emod_nonneg u (show D ≠ 0 by omega)
  have huD := Int.emod_lt_of_pos u positive
  have hv0 := Int.emod_nonneg v (show D ≠ 0 by omega)
  have hvD := Int.emod_lt_of_pos v positive
  omega

/-- The floor-difference correction bound allows signed numerators and offsets. -/
theorem correction_bound (P E : Nat → Int) (D : Int)
    (positive : 0 < D) (i : Nat) :
    -(D - 1) ≤ Periodic.correction P E D i ∧
      Periodic.correction P E D i ≤ D - 1 := by
  exact remainder_difference_bound (P i) (P i + E i) D positive

/-- A finite signed sequence with pointwise bounds has the corresponding sum
bounds. A separate b>=0 hypothesis is unnecessary: the hypotheses already
suffice, including the empty prefix. -/
theorem prefix_bounded (f : Nat → Int) (b : Int) (n : Nat)
    (bounds : ∀ i, i < n → -b ≤ f i ∧ f i ≤ b) :
    -((n : Int) * b) ≤ Periodic.«prefix» f n ∧
      Periodic.«prefix» f n ≤ (n : Int) * b := by
  induction n with
  | zero => simp [Periodic.«prefix»]
  | succ n ih =>
    have last := bounds n (by omega)
    have previous := ih (by intro i hi; exact bounds i (by omega))
    rw [Periodic.prefix_succ]
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- A nonnegative per-term bound can be charged against a longer supplied
length cap, while retaining the sharper prefix theorem above. -/
theorem prefix_bounded_by_cap (f : Nat → Int) (b : Int)
    (nonnegative : 0 ≤ b) (n cap : Nat) (length_bound : n ≤ cap)
    (bounds : ∀ i, i < n → -b ≤ f i ∧ f i ≤ b) :
    -((cap : Int) * b) ≤ Periodic.«prefix» f n ∧
      Periodic.«prefix» f n ≤ (cap : Int) * b := by
  have hp := prefix_bounded f b n bounds
  have hm : (n : Int) * b ≤ (cap : Int) * b :=
    Int.mul_le_mul_of_nonneg_right (by omega) nonnegative
  omega

/-- Any correction prefix is bounded by its own length times D-1. -/
theorem correction_prefix_bounded (P E : Nat → Int) (D : Int)
    (positive : 0 < D) (n : Nat) :
    -((n : Int) * (D - 1)) ≤ Periodic.«prefix» (Periodic.correction P E D) n ∧
      Periodic.«prefix» (Periodic.correction P E D) n ≤ (n : Int) * (D - 1) := by
  apply prefix_bounded
  intro i _
  exact correction_bound P E D positive i

/-- Every prefix within a full residue period has the common magnitude bound. -/
theorem correction_prefix_within_period (P E : Nat → Int) (D n : Nat)
    (positive : 0 < D) (within : n ≤ D) :
    -((D : Int) * ((D : Int) - 1)) ≤
        Periodic.«prefix» (Periodic.correction P E (D : Int)) n ∧
      Periodic.«prefix» (Periodic.correction P E (D : Int)) n ≤
        (D : Int) * ((D : Int) - 1) := by
  apply prefix_bounded_by_cap _ ((D : Int) - 1) (by omega) n D within
  intro i _
  exact correction_bound P E (D : Int) (by omega) i

/-- The actual cached entry equals the proved bounded prefix. -/
theorem correction_cache_entry_bounded (P E : Nat → Int) (D j : Nat)
    (positive : 0 < D) (within : j ≤ D) :
    -((D : Int) * ((D : Int) - 1)) ≤
        Periodic.cacheRead (Periodic.prefixCache (Periodic.correction P E (D : Int)) D) j ∧
      Periodic.cacheRead (Periodic.prefixCache (Periodic.correction P E (D : Int)) D) j ≤
        (D : Int) * ((D : Int) - 1) := by
  rw [Periodic.prefixCache_entry _ D j within]
  exact correction_prefix_within_period P E D j positive within

/-- A complete representation certificate: D+1 entries, exactly D declared
source evaluations, and the signed magnitude bound on every valid table entry.
The source count deliberately excludes arithmetic and allocation costs. -/
theorem correction_cache_certificate (P E : Nat → Int) (D : Nat)
    (positive : 0 < D) :
    (Periodic.prefixCache (Periodic.correction P E (D : Int)) D).size = D + 1 ∧
    (Periodic.buildPrefixAux (Periodic.correction P E (D : Int)) 0 0 D).2 = D ∧
    (∀ j, j ≤ D →
      -((D : Int) * ((D : Int) - 1)) ≤
          Periodic.cacheRead (Periodic.prefixCache (Periodic.correction P E (D : Int)) D) j ∧
        Periodic.cacheRead (Periodic.prefixCache (Periodic.correction P E (D : Int)) D) j ≤
          (D : Int) * ((D : Int) - 1)) := by
  refine ⟨Periodic.prefixCache_size _ D, Periodic.buildPrefixAux_calls _ 0 0 D, ?_⟩
  intro j hj
  exact correction_cache_entry_bounded P E D j positive hj

end CertifiedSieve.BulkBounds

#print axioms CertifiedSieve.BulkBounds.remainder_difference_bound
#print axioms CertifiedSieve.BulkBounds.correction_bound
#print axioms CertifiedSieve.BulkBounds.prefix_bounded
#print axioms CertifiedSieve.BulkBounds.prefix_bounded_by_cap
#print axioms CertifiedSieve.BulkBounds.correction_prefix_bounded
#print axioms CertifiedSieve.BulkBounds.correction_prefix_within_period
#print axioms CertifiedSieve.BulkBounds.correction_cache_entry_bounded
#print axioms CertifiedSieve.BulkBounds.correction_cache_certificate


/-! ## Source module: Sieve/BulkExclusion.lean -/

/-!
# Prepared floor sums as discrete exclusion certificates

An exact zero sum excludes positive crossings only with an explicit
nonnegativity premise. This module supplies that premise from nonnegative
polynomial offsets on the requested interval, then connects the actual
prepared-query result to Atlas.EmptyFor. Local certificates transfer to a
covered domain only under the supplied coverage theorem.

The generic prefix lemmas concern arbitrary signed integer-valued sequences.
No real logarithmic geometry, factor-location algorithm, or runtime bound is
claimed. A closed prepared-plan counterexample records why signed offsets
cannot silently be treated as nonnegative.
-/

namespace CertifiedSieve.BulkExclusion

/-- A nonnegative finite sequence has a nonnegative prefix sum. -/
theorem prefix_nonnegative (f : Nat → Int) (n : Nat)
    (nonnegative : ∀ i, i < n → 0 ≤ f i) : 0 ≤ Periodic.«prefix» f n := by
  induction n with
  | zero => simp [Periodic.«prefix»]
  | succ n ih =>
    have previous := ih (by intro i hi; exact nonnegative i (by omega))
    have last := nonnegative n (by omega)
    rw [Periodic.prefix_succ]
    omega

/-- Zero is an exact emptiness certificate for a nonnegative finite sequence. -/
theorem prefix_zero_iff_all_zero (f : Nat → Int) (n : Nat)
    (nonnegative : ∀ i, i < n → 0 ≤ f i) :
    Periodic.«prefix» f n = 0 ↔ ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => simp [Periodic.«prefix»]
  | succ n ih =>
    have hn : ∀ i, i < n → 0 ≤ f i := by
      intro i hi
      exact nonnegative i (by omega)
    have previous_nonnegative := prefix_nonnegative f n hn
    have last_nonnegative := nonnegative n (by omega)
    rw [Periodic.prefix_succ]
    constructor
    · intro zero_sum i hi
      have previous_zero : Periodic.«prefix» f n = 0 := by omega
      have last_zero : f n = 0 := by omega
      by_cases heq : i = n
      · simpa [heq] using last_zero
      · exact (ih hn).mp previous_zero i (by omega)
    · intro all_zero
      have previous_zero := (ih hn).mpr (by
        intro i hi
        exact all_zero i (by omega))
      have last_zero := all_zero n (by omega)
      omega

/-- The integer interval corresponding to natural indices [start,start+count). -/
def indexInterval (start count : Nat) : Atlas.Interval :=
  ⟨(start : Int), ((start + count : Nat) : Int)⟩

theorem contains_indexInterval (start count : Nat) (x : Int) :
    Atlas.Contains (indexInterval start count) x ↔
      ∃ i : Nat, i < count ∧ x = ((start + i : Nat) : Int) := by
  unfold Atlas.Contains indexInterval
  simp only
  constructor
  · intro hx
    refine ⟨(x - (start : Int)).toNat, ?_, ?_⟩ <;> omega
  · rintro ⟨i, hi, hx⟩
    omega

/-- The actual floor increment at an integer argument. -/
def floorIncrement (plan : BulkPolynomial.Plan) (x : Int) : Int :=
  Cancellation.floorDiff (IntegerPolynomial.eval plan.P x)
    (IntegerPolynomial.eval plan.E x) (plan.D : Int)

def PositiveCrossing (plan : BulkPolynomial.Plan) (x : Int) : Prop :=
  0 < floorIncrement plan x

/-- Nonnegativity is required only over the queried interval, not globally. -/
def NonnegativeOffsets (plan : BulkPolynomial.Plan) (start count : Nat) : Prop :=
  ∀ i, i < count → 0 ≤ BulkPolynomial.sequence plan.E (start + i)

theorem increment_nonnegative (plan : BulkPolynomial.Plan) (start count : Nat)
    (offsets : NonnegativeOffsets plan start count) (i : Nat) (within : i < count) :
    0 ≤ floorIncrement plan ((start + i : Nat) : Int) := by
  apply Cancellation.floorDiff_nonnegative
  · have positive := plan.positiveModulus
    omega
  · exact offsets i within

/-- A zero answer from the actual prepared query makes every increment zero. -/
theorem queryInterval_zero_iff_all_zero (plan : BulkPolynomial.Plan)
    (start count : Nat) (offsets : NonnegativeOffsets plan start count) :
    BulkPolynomial.queryInterval plan start count = 0 ↔
      ∀ i, i < count → floorIncrement plan ((start + i : Nat) : Int) = 0 := by
  rw [BulkPolynomial.queryInterval_correct]
  apply prefix_zero_iff_all_zero
  intro i hi
  exact increment_nonnegative plan start count offsets i hi

/-- The evaluator-to-atlas bridge: the equivalence has an explicit positivity
premise on offsets. Neither signed cancellation nor sampled nonnegativity is
used as an exclusion certificate. -/
theorem queryInterval_zero_iff_empty (plan : BulkPolynomial.Plan)
    (start count : Nat) (offsets : NonnegativeOffsets plan start count) :
    BulkPolynomial.queryInterval plan start count = 0 ↔
      Atlas.EmptyFor (PositiveCrossing plan) (indexInterval start count) := by
  rw [queryInterval_zero_iff_all_zero plan start count offsets]
  constructor
  · intro zeros x hx
    obtain ⟨i, hi, rfl⟩ := (contains_indexInterval start count x).mp hx
    have hz := zeros i hi
    unfold PositiveCrossing
    omega
  · intro empty i hi
    have hx : Atlas.Contains (indexInterval start count) ((start + i : Nat) : Int) :=
      (contains_indexInterval start count _).mpr ⟨i, hi, rfl⟩
    have no_positive := empty _ hx
    have nonnegative := increment_nonnegative plan start count offsets i hi
    unfold PositiveCrossing at no_positive
    omega

theorem queryInterval_zero_excludes (plan : BulkPolynomial.Plan)
    (start count : Nat) (offsets : NonnegativeOffsets plan start count)
    (zero_query : BulkPolynomial.queryInterval plan start count = 0) :
    Atlas.EmptyFor (PositiveCrossing plan) (indexInterval start count) :=
  (queryInterval_zero_iff_empty plan start count offsets).mp zero_query

/-- Any other target property needs its own explicit detection implication. -/
theorem queryInterval_zero_excludes_good (Good : Int → Prop)
    (plan : BulkPolynomial.Plan) (start count : Nat)
    (offsets : NonnegativeOffsets plan start count)
    (zero_query : BulkPolynomial.queryInterval plan start count = 0)
    (detects : ∀ x, Atlas.Contains (indexInterval start count) x →
      Good x → PositiveCrossing plan x) :
    Atlas.EmptyFor Good (indexInterval start count) := by
  have empty := queryInterval_zero_excludes plan start count offsets zero_query
  intro x hx hg
  exact empty x hx (detects x hx hg)

/-- A local certificate supplies all mathematical obligations, including its
connection to Good. This structure does not find or guess those obligations. -/
structure ExclusionCertificate (Good : Int → Prop) where
  plan : BulkPolynomial.Plan
  start : Nat
  count : Nat
  nonnegative : NonnegativeOffsets plan start count
  zero_query : BulkPolynomial.queryInterval plan start count = 0
  detects : ∀ x, Atlas.Contains (indexInterval start count) x →
    Good x → PositiveCrossing plan x

def ExclusionCertificate.region {Good : Int → Prop}
    (certificate : ExclusionCertificate Good) : Atlas.Interval :=
  indexInterval certificate.start certificate.count

theorem certificate_empty {Good : Int → Prop}
    (certificate : ExclusionCertificate Good) :
    Atlas.EmptyFor Good certificate.region :=
  queryInterval_zero_excludes_good Good certificate.plan certificate.start
    certificate.count certificate.nonnegative certificate.zero_query certificate.detects

def certificateRegions {Good : Int → Prop}
    (certificates : List (ExclusionCertificate Good)) : List Atlas.Interval :=
  certificates.map ExclusionCertificate.region

theorem certificates_form_certified_union {Good : Int → Prop}
    (certificates : List (ExclusionCertificate Good)) :
    Atlas.CertifiedUnion Good (certificateRegions certificates) := by
  intro region member
  obtain ⟨certificate, _, rfl⟩ := List.mem_map.mp member
  exact certificate_empty certificate

/-- Complete domain exclusion additionally requires actual domain coverage. -/
theorem covered_certificates_exclude {Good : Int → Prop}
    (domain : Atlas.Interval) (certificates : List (ExclusionCertificate Good))
    (coverage : Atlas.Covers domain (certificateRegions certificates)) :
    Atlas.EmptyFor Good domain :=
  Atlas.covered_domain_empty Good domain (certificateRegions certificates)
    (certificates_form_certified_union certificates) coverage

/-- Tiny prepared plan: E(x)=1-2x, A(x)=2x-x², and denominator one. -/
def signedCancellationPlan : BulkPolynomial.Plan where
  P := []
  E := [1, -2]
  A := [0, 2, -1]
  a := 1
  D := 1
  positiveScale := by decide
  positiveModulus := by decide
  certificate := by decide
  cache := #[0, 0]
  cacheCorrect := by decide

/-- A signed exact query can be zero while its interval contains a positive
crossing: the two summands are 1 and -1. Nonnegativity cannot be omitted. -/
theorem signed_cancellation_counterexample :
    BulkPolynomial.queryInterval signedCancellationPlan 0 2 = 0 ∧
      PositiveCrossing signedCancellationPlan 0 ∧
      floorIncrement signedCancellationPlan 1 = -1 := by
  unfold PositiveCrossing
  decide

end CertifiedSieve.BulkExclusion

#print axioms CertifiedSieve.BulkExclusion.prefix_nonnegative
#print axioms CertifiedSieve.BulkExclusion.prefix_zero_iff_all_zero
#print axioms CertifiedSieve.BulkExclusion.contains_indexInterval
#print axioms CertifiedSieve.BulkExclusion.increment_nonnegative
#print axioms CertifiedSieve.BulkExclusion.queryInterval_zero_iff_all_zero
#print axioms CertifiedSieve.BulkExclusion.queryInterval_zero_iff_empty
#print axioms CertifiedSieve.BulkExclusion.queryInterval_zero_excludes
#print axioms CertifiedSieve.BulkExclusion.queryInterval_zero_excludes_good
#print axioms CertifiedSieve.BulkExclusion.certificate_empty
#print axioms CertifiedSieve.BulkExclusion.certificates_form_certified_union
#print axioms CertifiedSieve.BulkExclusion.covered_certificates_exclude
#print axioms CertifiedSieve.BulkExclusion.signed_cancellation_counterexample


/-! ## Source module: Sieve/Normalization.lean -/

/-!
# Checked automatic normalization of signed integer polynomials

The finite checker verifies a nonzero factor and exact reconstruction of the
original coefficient list. `normalizeBy` divides by a supplied signed factor
and returns the quotient only after this check. Coefficient order, length, and
trailing zeros are retained.

`coefficientGcd` computes the gcd of the absolute values of all coefficients.
`contentCandidate` chooses this positive gcd, with factor 1 for every all-zero
list, including the empty list. The gcd, divisibility, positivity, successful
reconstruction, and primitiveness of every nonzero automatic quotient are
proved below. `autoNormalize` therefore always succeeds. The separate result
record also retains the original input for inspection.

Exact root equivalence and modular refinement reuse `ExactTransform`.
No theorem asserts same-modulus cancellation by an arbitrary nonunit. No root
search, integer factorization, or number-theoretic witness search is performed.
-/

namespace CertifiedSieve.Normalization

open IntegerPolynomial

/-- Check a nonzero factor and exact equality of finite coefficient lists. -/
def factorCheck (P Q : Poly) (a : Int) : Bool :=
  decide (a ≠ 0 ∧ P = scale a Q)

theorem factorCheck_eq_true_iff (P Q : Poly) (a : Int) :
    factorCheck P Q a = true ↔ a ≠ 0 ∧ P = scale a Q := by
  simp only [factorCheck, decide_eq_true_eq]

theorem factorCheck_eval (P Q : Poly) (a : Int)
    (accepted : factorCheck P Q a = true) (x : Int) :
    eval P x = a * eval Q x := by
  rw [(factorCheck_eq_true_iff P Q a).mp accepted |>.2, eval_scale]

theorem factorCheck_roots (P Q : Poly) (a : Int)
    (accepted : factorCheck P Q a = true) (x : Int) :
    eval P x = 0 ↔ eval Q x = 0 := by
  rw [factorCheck_eval P Q a accepted x]
  have h := ExactTransform.exact_nonzero_cancellation a (eval Q x) 0
    ((factorCheck_eq_true_iff P Q a).mp accepted).1
  simpa only [Int.mul_zero] using h

/-- Euclidean integer division is used only to propose coefficients; the
constructor below checks exact reconstruction before returning them. -/
def divideCoefficients (P : Poly) (a : Int) : Poly :=
  P.map (fun c => c / a)

theorem divideCoefficients_length (P : Poly) (a : Int) :
    (divideCoefficients P a).length = P.length := by
  simp [divideCoefficients]

theorem reconstruct_of_divides (P : Poly) (a : Int)
    (divides : ∀ c, c ∈ P → a ∣ c) :
    scale a (divideCoefficients P a) = P := by
  induction P with
  | nil => rfl
  | cons c P ih =>
    have hc : a ∣ c := divides c (by simp)
    have hP : ∀ d, d ∈ P → a ∣ d := fun d hd => divides d (by simp [hd])
    simp only [divideCoefficients, List.map_cons, scale]
    rw [Int.mul_ediv_cancel_of_dvd hc]
    exact congrArg (List.cons c) (ih hP)

/-- Preserve the original input and reject zero or inexact supplied factors. -/
def normalizeBy (P : Poly) (a : Int) : Option Poly :=
  let Q := divideCoefficients P a
  if factorCheck P Q a then some Q else none

theorem normalizeBy_eq_some_iff (P Q : Poly) (a : Int) :
    normalizeBy P a = some Q ↔
      Q = divideCoefficients P a ∧ factorCheck P Q a = true := by
  simp only [normalizeBy]
  split
  next accepted =>
    constructor
    · intro h
      have hQ := Option.some.inj h
      exact ⟨hQ.symm, hQ ▸ accepted⟩
    · rintro ⟨hQ, _⟩
      rw [hQ]
  next rejected =>
    constructor
    · intro h
      cases h
    · rintro ⟨hQ, accepted⟩
      exact False.elim (rejected (hQ ▸ accepted))

theorem normalizeBy_sound (P Q : Poly) (a : Int)
    (returned : normalizeBy P a = some Q) :
    factorCheck P Q a = true :=
  ((normalizeBy_eq_some_iff P Q a).mp returned).2

theorem normalizeBy_complete (P : Poly) (a : Int) (nonzero : a ≠ 0)
    (divides : ∀ c, c ∈ P → a ∣ c) :
    normalizeBy P a = some (divideCoefficients P a) := by
  apply (normalizeBy_eq_some_iff P _ a).mpr
  refine ⟨rfl, (factorCheck_eq_true_iff P _ a).mpr ?_⟩
  exact ⟨nonzero, (reconstruct_of_divides P a divides).symm⟩

theorem normalizeBy_zero (P : Poly) : normalizeBy P 0 = none := by
  simp [normalizeBy, factorCheck]

/-- Gcd of all absolute coefficients; the empty/all-zero value is zero. -/
def coefficientGcd : Poly → Nat
  | [] => 0
  | c :: P => Nat.gcd c.natAbs (coefficientGcd P)

theorem coefficientGcd_dvd (P : Poly) (c : Int) (member : c ∈ P) :
    coefficientGcd P ∣ c.natAbs := by
  induction P with
  | nil => simp at member
  | cons d P ih =>
    rcases List.mem_cons.mp member with equal | tail
    · subst c
      exact Nat.gcd_dvd_left d.natAbs (coefficientGcd P)
    · exact Nat.dvd_trans (Nat.gcd_dvd_right d.natAbs (coefficientGcd P)) (ih tail)

theorem dvd_coefficientGcd (P : Poly) (d : Nat)
    (divides : ∀ c, c ∈ P → d ∣ c.natAbs) : d ∣ coefficientGcd P := by
  induction P with
  | nil => exact Nat.dvd_zero d
  | cons c P ih =>
    apply Nat.dvd_gcd
    · exact divides c (by simp)
    · exact ih (fun e he => divides e (by simp [he]))

theorem coefficientGcd_eq_zero_iff (P : Poly) :
    coefficientGcd P = 0 ↔ ∀ c, c ∈ P → c = 0 := by
  induction P with
  | nil => simp [coefficientGcd]
  | cons c P ih =>
    simp [coefficientGcd, Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero, ih]

theorem coefficientGcd_scale (P : Poly) (a : Int) :
    coefficientGcd (scale a P) = a.natAbs * coefficientGcd P := by
  induction P with
  | nil => simp [coefficientGcd, scale]
  | cons c P ih =>
    simp only [scale, coefficientGcd, Int.natAbs_mul, ih, Nat.gcd_mul_left]

/-- The positive content, with an explicit factor-one convention for zero. -/
def contentCandidate (P : Poly) : Int :=
  if coefficientGcd P = 0 then 1 else (coefficientGcd P : Int)

theorem contentCandidate_positive (P : Poly) : 0 < contentCandidate P := by
  unfold contentCandidate
  split <;> omega

theorem contentCandidate_nonzero (P : Poly) : contentCandidate P ≠ 0 := by
  have h := contentCandidate_positive P
  omega

theorem contentCandidate_dvd (P : Poly) (c : Int) (member : c ∈ P) :
    contentCandidate P ∣ c := by
  unfold contentCandidate
  split
  · exact Int.one_dvd c
  · exact Int.ofNat_dvd_left.mpr (coefficientGcd_dvd P c member)

theorem contentCandidate_zero (P : Poly) (zero : zeroCheck P = true) :
    contentCandidate P = 1 := by
  have h := (coefficientGcd_eq_zero_iff P).mpr
    ((zeroCheck_eq_true_iff P).mp zero)
  simp [contentCandidate, h]

/-- Every common signed divisor divides the chosen content when the input has
a nonzero coefficient. The zero case intentionally uses the factor 1 instead. -/
theorem contentCandidate_greatest (P : Poly) (nonzero : coefficientGcd P ≠ 0)
    (d : Int) (divides : ∀ c, c ∈ P → d ∣ c) : d ∣ contentCandidate P := by
  simp only [contentCandidate, nonzero, ite_false]
  apply Int.ofNat_dvd_right.mpr
  exact dvd_coefficientGcd P d.natAbs
    (fun c hc => Int.natAbs_dvd_natAbs.mpr (divides c hc))

/-- Automatic content proposal followed by the same finite reconstruction check. -/
def autoNormalize (P : Poly) : Option Poly := normalizeBy P (contentCandidate P)

theorem autoNormalize_success (P : Poly) :
    autoNormalize P = some (divideCoefficients P (contentCandidate P)) :=
  normalizeBy_complete P (contentCandidate P) (contentCandidate_nonzero P)
    (contentCandidate_dvd P)

theorem autoNormalize_checked (P : Poly) :
    factorCheck P (divideCoefficients P (contentCandidate P)) (contentCandidate P) = true :=
  normalizeBy_sound P _ (contentCandidate P) (autoNormalize_success P)

theorem autoNormalize_eval (P : Poly) (x : Int) :
    eval P x = contentCandidate P * eval (divideCoefficients P (contentCandidate P)) x :=
  factorCheck_eval P _ _ (autoNormalize_checked P) x

theorem autoNormalize_roots (P : Poly) (x : Int) :
    eval P x = 0 ↔ eval (divideCoefficients P (contentCandidate P)) x = 0 :=
  factorCheck_roots P _ _ (autoNormalize_checked P) x

/-- The automatically divided nonzero polynomial has gcd-one coefficients. -/
theorem automatic_quotient_primitive (P : Poly) (nonzero : coefficientGcd P ≠ 0) :
    coefficientGcd (divideCoefficients P (contentCandidate P)) = 1 := by
  have reconstruction := reconstruct_of_divides P (contentCandidate P) (contentCandidate_dvd P)
  have hg := congrArg coefficientGcd reconstruction
  rw [coefficientGcd_scale] at hg
  have habs : (contentCandidate P).natAbs = coefficientGcd P := by
    simp [contentCandidate, nonzero]
  rw [habs] at hg
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero nonzero)
  simpa only [Nat.mul_one] using hg

/-- Adapt the coefficient certificate to the existing exact-transformation API. -/
def contentCertificate (P Q : Poly) (a : Int)
    (accepted : factorCheck P Q a = true) :
    ExactTransform.ContentCertificate (eval P) (fun _ : Int => 0) where
  content := a
  nonzero := ((factorCheck_eq_true_iff P Q a).mp accepted).1
  primitiveLeft := eval Q
  primitiveRight := fun _ => 0
  left_factorization := factorCheck_eval P Q a accepted
  right_factorization := fun _ => (Int.mul_zero a).symm

/-- The necessary modular condition for being an exact integer root. -/
def rootModTest (P : Poly) (modulus x : Int) : Bool :=
  ExactTransform.equalityTest modulus (eval P) (fun _ : Int => 0) x

theorem rootModTest_eq_true_iff (P : Poly) (modulus x : Int) :
    rootModTest P modulus x = true ↔ eval P x % modulus = 0 := by
  simp only [rootModTest, ExactTransform.equalityTest, Int.zero_emod]
  constructor
  · intro h
    exact of_decide_eq_true h
  · intro h
    exact decide_eq_true h

theorem normalized_test_sound (P Q : Poly) (a : Int)
    (accepted : factorCheck P Q a = true) (modulus x : Int)
    (root : eval P x = 0) : rootModTest Q modulus x = true := by
  exact ExactTransform.primitive_test_sound (contentCertificate P Q a accepted)
    modulus x root

theorem normalized_refines_original (P Q : Poly) (a : Int)
    (accepted : factorCheck P Q a = true) (modulus x : Int)
    (normalized : rootModTest Q modulus x = true) :
    rootModTest P modulus x = true := by
  exact ExactTransform.normalized_refines_original (contentCertificate P Q a accepted)
    modulus x normalized

theorem lifted_modulus_equivalent (P Q : Poly) (a : Int)
    (accepted : factorCheck P Q a = true) (modulus x : Int) :
    rootModTest P (a * modulus) x = true ↔ rootModTest Q modulus x = true := by
  exact ExactTransform.lifted_modulus_equivalent_normalized
    (contentCertificate P Q a accepted) modulus x

theorem autoNormalize_refines_original (P : Poly) (modulus x : Int)
    (normalized : rootModTest (divideCoefficients P (contentCandidate P)) modulus x = true) :
    rootModTest P modulus x = true :=
  normalized_refines_original P _ _ (autoNormalize_checked P) modulus x normalized

theorem autoNormalize_lifted_modulus (P : Poly) (modulus x : Int) :
    rootModTest P (contentCandidate P * modulus) x = true ↔
      rootModTest (divideCoefficients P (contentCandidate P)) modulus x = true :=
  lifted_modulus_equivalent P _ _ (autoNormalize_checked P) modulus x

/-- A transparent result retaining both the original and normalized lists. -/
structure NormalizationResult where
  original : Poly
  factor : Int
  normalized : Poly
  deriving Repr, DecidableEq

def normalizeRecord (P : Poly) (a : Int) : Option NormalizationResult :=
  (normalizeBy P a).map (fun Q => ⟨P, a, Q⟩)

def automaticRecord (P : Poly) : NormalizationResult :=
  ⟨P, contentCandidate P, divideCoefficients P (contentCandidate P)⟩

theorem normalizeRecord_preserves_input (P : Poly) (a : Int)
    (result : NormalizationResult) (returned : normalizeRecord P a = some result) :
    result.original = P ∧ result.factor = a ∧
      factorCheck result.original result.normalized result.factor = true := by
  unfold normalizeRecord at returned
  cases h : normalizeBy P a with
  | none => simp [h] at returned
  | some Q =>
    have hr : (⟨P, a, Q⟩ : NormalizationResult) = result := by simpa [h] using returned
    subst result
    exact ⟨rfl, rfl, normalizeBy_sound P Q a h⟩

theorem automaticRecord_preserves_input (P : Poly) :
    (automaticRecord P).original = P := rfl

theorem automaticRecord_checked (P : Poly) :
    factorCheck (automaticRecord P).original (automaticRecord P).normalized
      (automaticRecord P).factor = true := autoNormalize_checked P

/- Kernel-evaluated examples include signed input, negative supplied factors,
zero-polynomial conventions, and rejection of inexact division. -/
theorem signed_automatic_example :
    contentCandidate [-6, 0, 12, -18, 0] = 6 ∧
      autoNormalize [-6, 0, 12, -18, 0] = some [-1, 0, 2, -3, 0] := by
  decide

theorem zero_automatic_example :
    contentCandidate [] = 1 ∧ autoNormalize [] = some [] ∧
      contentCandidate [0, 0, 0] = 1 ∧ autoNormalize [0, 0, 0] = some [0, 0, 0] := by
  decide

theorem negative_factor_example :
    normalizeBy [-6, 0, 12] (-6) = some [1, 0, -2] := by
  decide

theorem inexact_factor_rejected : normalizeBy [5, 10] 2 = none := by
  decide

theorem normalization_strictly_refines_example :
    rootModTest [2, 2] 2 0 = true ∧
      rootModTest (divideCoefficients [2, 2] (contentCandidate [2, 2])) 2 0 = false ∧
      rootModTest [2, 2] (contentCandidate [2, 2] * 2) 0 = false := by
  decide

end CertifiedSieve.Normalization

#print axioms CertifiedSieve.Normalization.factorCheck_eq_true_iff
#print axioms CertifiedSieve.Normalization.factorCheck_eval
#print axioms CertifiedSieve.Normalization.factorCheck_roots
#print axioms CertifiedSieve.Normalization.divideCoefficients_length
#print axioms CertifiedSieve.Normalization.reconstruct_of_divides
#print axioms CertifiedSieve.Normalization.normalizeBy_eq_some_iff
#print axioms CertifiedSieve.Normalization.normalizeBy_sound
#print axioms CertifiedSieve.Normalization.normalizeBy_complete
#print axioms CertifiedSieve.Normalization.normalizeBy_zero
#print axioms CertifiedSieve.Normalization.coefficientGcd_dvd
#print axioms CertifiedSieve.Normalization.dvd_coefficientGcd
#print axioms CertifiedSieve.Normalization.coefficientGcd_eq_zero_iff
#print axioms CertifiedSieve.Normalization.coefficientGcd_scale
#print axioms CertifiedSieve.Normalization.contentCandidate_positive
#print axioms CertifiedSieve.Normalization.contentCandidate_nonzero
#print axioms CertifiedSieve.Normalization.contentCandidate_dvd
#print axioms CertifiedSieve.Normalization.contentCandidate_zero
#print axioms CertifiedSieve.Normalization.contentCandidate_greatest
#print axioms CertifiedSieve.Normalization.autoNormalize_success
#print axioms CertifiedSieve.Normalization.autoNormalize_checked
#print axioms CertifiedSieve.Normalization.autoNormalize_eval
#print axioms CertifiedSieve.Normalization.autoNormalize_roots
#print axioms CertifiedSieve.Normalization.automatic_quotient_primitive
#print axioms CertifiedSieve.Normalization.rootModTest_eq_true_iff
#print axioms CertifiedSieve.Normalization.normalized_test_sound
#print axioms CertifiedSieve.Normalization.normalized_refines_original
#print axioms CertifiedSieve.Normalization.lifted_modulus_equivalent
#print axioms CertifiedSieve.Normalization.autoNormalize_refines_original
#print axioms CertifiedSieve.Normalization.autoNormalize_lifted_modulus
#print axioms CertifiedSieve.Normalization.normalizeRecord_preserves_input
#print axioms CertifiedSieve.Normalization.automaticRecord_preserves_input
#print axioms CertifiedSieve.Normalization.automaticRecord_checked
#print axioms CertifiedSieve.Normalization.signed_automatic_example
#print axioms CertifiedSieve.Normalization.zero_automatic_example
#print axioms CertifiedSieve.Normalization.negative_factor_example
#print axioms CertifiedSieve.Normalization.inexact_factor_rejected
#print axioms CertifiedSieve.Normalization.normalization_strictly_refines_example


/-! ## Source module: Sieve/CertifiedPeriod.lean -/

/-!
# Finite certificates for modular polynomial periods

`periodCheck p D m` checks that every coefficient of `p(x+m)-p(x)` is
zero modulo `D`. Acceptance therefore proves a period for every integer input,
including negative inputs. The checker does not sample values and does not
assert that the supplied period is minimal.

Coefficient divisibility is sufficient but not necessary for polynomial
functions to vanish modulo an integer modulus. The final counterexample
exhibits the failure of necessity already modulo two.
-/

namespace CertifiedSieve.CertifiedPeriod

open IntegerPolynomial

/-- A finite coefficientwise divisibility check; trailing zeros are allowed. -/
def coefficientsDivisible : Poly → Int → Bool
  | [], _ => true
  | c :: p, D => decide (c % D = 0) && coefficientsDivisible p D

/-- A sufficient certificate that two polynomial evaluations agree modulo D. -/
def congruenceCheck (p q : Poly) (D : Int) : Bool :=
  coefficientsDivisible (sub p q) D

/-- Certify a supplied period through the exact shifted coefficient residual. -/
def periodCheck (p : Poly) (D : Int) (m : Nat) : Bool :=
  congruenceCheck (shiftBy p (m : Int)) p D

theorem coefficientsDivisible_eq_true_iff (p : Poly) (D : Int) :
    coefficientsDivisible p D = true ↔ ∀ c, c ∈ p → D ∣ c := by
  induction p with
  | nil => simp [coefficientsDivisible]
  | cons c p ih =>
    simp [coefficientsDivisible, ih, Int.dvd_iff_emod_eq_zero]

/-- Soundness uses no sign or nonzero assumption on the modulus. -/
theorem coefficientsDivisible_sound (p : Poly) (D : Int)
    (accepted : coefficientsDivisible p D = true) (x : Int) :
    eval p x % D = 0 := by
  induction p with
  | nil => simp [eval]
  | cons c p ih =>
    have ha : c % D = 0 ∧ coefficientsDivisible p D = true := by
      simpa [coefficientsDivisible] using accepted
    simp only [eval, Int.add_emod, Int.mul_emod, ha.1, ih ha.2,
      Int.mul_zero, Int.zero_add, Int.zero_emod]

theorem congruenceCheck_sound (p q : Poly) (D : Int)
    (accepted : congruenceCheck p q D = true) (x : Int) :
    eval p x % D = eval q x % D := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have hz := coefficientsDivisible_sound (sub p q) D accepted x
  simpa only [eval_sub] using hz

theorem periodCheck_sound (p : Poly) (D : Int) (m : Nat)
    (accepted : periodCheck p D m = true) (x : Int) :
    eval p (x + (m : Int)) % D = eval p x % D := by
  have h := congruenceCheck_sound (shiftBy p (m : Int)) p D accepted x
  simpa only [eval_shiftBy] using h

/-- The two polynomial period certificates imply the correction sequence's
period. No period is inferred from a finite sample of sequence values. -/
theorem correction_period_of_checks (P E : Poly) (D m : Nat)
    (hP : periodCheck P (D : Int) m = true)
    (hE : periodCheck E (D : Int) m = true) :
    Periodic.HasPeriod (BulkPolynomial.remainderCorrection P E D) m := by
  intro n
  have hp := periodCheck_sound P (D : Int) m hP (n : Int)
  have he := periodCheck_sound E (D : Int) m hE (n : Int)
  unfold BulkPolynomial.remainderCorrection Periodic.correction BulkPolynomial.sequence
  simp only [Int.natCast_add]
  rw [Int.add_emod (eval P ((n : Int) + (m : Int)))
    (eval E ((n : Int) + (m : Int))) (D : Int),
    Int.add_emod (eval P (n : Int)) (eval E (n : Int)) (D : Int), hp, he]

/-- For an affine polynomial the check reduces to divisibility of slope times
period. This characterization holds for arbitrary signed coefficients/moduli. -/
theorem periodCheck_affine_iff (c b D : Int) (m : Nat) :
    periodCheck [c, b] D m = true ↔ (b * (m : Int)) % D = 0 := by
  have hc : c + ((m : Int) * b + -c) = b * (m : Int) := by
    rw [Int.mul_comm (m : Int) b]
    omega
  have hb : b + -b = 0 := by omega
  simp [periodCheck, congruenceCheck, shiftBy, add, shiftDegree,
    scale, sub, neg, coefficientsDivisible, Int.add_assoc, hc, hb]

/-- A universal accepted family: c+k*b*x has period m modulo k*m. -/
theorem affine_scaled_periodCheck (c b k : Int) (m : Nat) :
    periodCheck [c, k * b] (k * (m : Int)) m = true := by
  rw [periodCheck_affine_iff]
  have h : k * b * (m : Int) = (k * (m : Int)) * b := by ac_rfl
  rw [h]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_right _ _)

/-- Two such affine polynomials share the certified correction period m.
Applications using a positive period/modulus impose those conditions separately. -/
theorem affine_scaled_correction_period (c d b e : Int) (k m : Nat) :
    Periodic.HasPeriod
      (BulkPolynomial.remainderCorrection [c, (k : Int) * b]
        [d, (k : Int) * e] (k * m)) m := by
  apply correction_period_of_checks
  · simpa only [Int.natCast_mul] using affine_scaled_periodCheck c b (k : Int) m
  · simpa only [Int.natCast_mul] using affine_scaled_periodCheck d e (k : Int) m

/-- A closed certificate supplies period 2 for both polynomials modulo 12. -/
theorem shorter_period_certificates :
    periodCheck [1, 6, 3] 12 2 = true ∧
    periodCheck [-3, 6] 12 2 = true ∧ (2 : Nat) < 12 := by
  decide

theorem shorter_correction_period :
    Periodic.HasPeriod (BulkPolynomial.remainderCorrection [1, 6, 3] [-3, 6] 12) 2 :=
  correction_period_of_checks [1, 6, 3] [-3, 6] 12 2
    shorter_period_certificates.1 shorter_period_certificates.2.1

/-- This correction has period two but does not have period one. -/
theorem shorter_correction_not_period_one :
    ¬ Periodic.HasPeriod (BulkPolynomial.remainderCorrection [1, 6, 3] [-3, 6] 12) 1 := by
  intro h
  have hbad : BulkPolynomial.remainderCorrection [1, 6, 3] [-3, 6] 12 1 ≠
      BulkPolynomial.remainderCorrection [1, 6, 3] [-3, 6] 12 0 := by decide
  exact hbad (h 0)

/-- x(x-1) vanishes modulo two at every integer, while its coefficient check
fails. Consequently this finite certificate format is sufficient, not complete. -/
theorem coefficient_divisibility_not_necessary :
    (∀ x : Int, eval [0, -1, 1] x % 2 = 0) ∧
      coefficientsDivisible [0, -1, 1] 2 = false := by
  constructor
  · intro x
    have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have h := eval_congruent [0, -1, 1] 2 x (x % 2) (by simp)
    rcases hmod with hzero | hone
    · simpa [hzero, eval] using h
    · simpa [hone, eval] using h
  · decide

/-- The cubic x³-x is zero modulo two at every integer input. -/
theorem cubic_vanishes_mod_two (x : Int) : eval [0, -1, 0, 1] x % 2 = 0 := by
  have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have h := eval_congruent [0, -1, 0, 1] 2 x (x % 2) (by simp)
  rcases hmod with hzero | hone
  · simpa [hzero, eval] using h
  · simpa [hone, eval] using h

/-- A true period can be rejected: the difference polynomial 3x²+3x has odd
coefficients even though every one of its integer evaluations is even. -/
theorem period_certificate_not_complete :
    (∀ x : Int, eval [0, -1, 0, 1] (x + 1) % 2 = eval [0, -1, 0, 1] x % 2) ∧
      periodCheck [0, -1, 0, 1] 2 1 = false := by
  constructor
  · intro x
    rw [cubic_vanishes_mod_two (x + 1), cubic_vanishes_mod_two x]
  · decide

end CertifiedSieve.CertifiedPeriod

#print axioms CertifiedSieve.CertifiedPeriod.coefficientsDivisible_eq_true_iff
#print axioms CertifiedSieve.CertifiedPeriod.coefficientsDivisible_sound
#print axioms CertifiedSieve.CertifiedPeriod.congruenceCheck_sound
#print axioms CertifiedSieve.CertifiedPeriod.periodCheck_sound
#print axioms CertifiedSieve.CertifiedPeriod.correction_period_of_checks
#print axioms CertifiedSieve.CertifiedPeriod.periodCheck_affine_iff
#print axioms CertifiedSieve.CertifiedPeriod.affine_scaled_periodCheck
#print axioms CertifiedSieve.CertifiedPeriod.affine_scaled_correction_period
#print axioms CertifiedSieve.CertifiedPeriod.shorter_period_certificates
#print axioms CertifiedSieve.CertifiedPeriod.shorter_correction_period
#print axioms CertifiedSieve.CertifiedPeriod.shorter_correction_not_period_one
#print axioms CertifiedSieve.CertifiedPeriod.coefficient_divisibility_not_necessary
#print axioms CertifiedSieve.CertifiedPeriod.cubic_vanishes_mod_two
#print axioms CertifiedSieve.CertifiedPeriod.period_certificate_not_complete


/-! ## Source module: Sieve/ReducedBulk.lean -/

/-!
# Prepared bulk evaluation with a separately certified period

A plan retains the denominator `D` and a positive correction period `m` as
separate data. Its executable constructor checks the antiderivative identity
and two polynomial period certificates, then prepares only `m` correction
terms. The period certificates imply an identity at every integer input;
checking the finite cache recurrence is a separate obligation.

There is no period discovery procedure here. A supplied period need not be
minimal or divide `D`. Queries reuse the table for every natural prefix length
and obtain arbitrary natural intervals from two prefix queries. The table
certificate counts source evaluations made by its constructor, not coefficient
checking, validation, allocation, arithmetic bit operations, or elapsed time.
-/

namespace CertifiedSieve.ReducedBulk

open IntegerPolynomial
open BulkPolynomial (sequence remainderCorrection)

/-- The correction table has one entry for every prefix of the supplied
period, including the empty prefix and the full-period sum. -/
def prepare (P E : Poly) (D m : Nat) : Array Int :=
  Periodic.prefixCache (remainderCorrection P E D) m

theorem prepare_size (P E : Poly) (D m : Nat) :
    (prepare P E D m).size = m + 1 :=
  Periodic.prefixCache_size (remainderCorrection P E D) m

theorem prepare_check (P E : Poly) (D m : Nat) :
    Periodic.cacheCheck (remainderCorrection P E D) m (prepare P E D m) = true :=
  Periodic.prefixCache_check (remainderCorrection P E D) m

/-- This is the counter returned by the same builder used by `prepare`.
It counts evaluations of the correction sequence during construction only. -/
def prepareSourceEvaluations (P E : Poly) (D m : Nat) : Nat :=
  (Periodic.buildPrefixAux (remainderCorrection P E D) 0 0 m).2

theorem prepare_source_evaluations (P E : Poly) (D m : Nat) :
    prepareSourceEvaluations P E D m = m :=
  Periodic.buildPrefixAux_calls (remainderCorrection P E D) 0 0 m

def evaluatePrepared (cache : Array Int) (A : Poly) (a : Int)
    (D m n : Nat) : Int :=
  Periodic.cachedBulkEvaluate cache (sequence A) a (D : Int) m n

/-- Exactness uses the certified period `m`, even when `m` differs from `D`. -/
theorem evaluatePrepared_checked (P E A : Poly) (a : Int) (D m n : Nat)
    (cache : Array Int) (ha : 0 < a) (hD : 0 < D) (hm : 0 < m)
    (hcert : antiderivativeCheck A E a = true)
    (hP : CertifiedPeriod.periodCheck P (D : Int) m = true)
    (hE : CertifiedPeriod.periodCheck E (D : Int) m = true)
    (hcache : Periodic.cacheCheck (remainderCorrection P E D) m cache = true) :
    evaluatePrepared cache A a D m n =
      Periodic.prefix (fun i =>
        Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n := by
  apply Periodic.checked_cachedBulkEvaluate_pos
    (sequence P) (sequence E) (sequence A) a (D : Int) m n cache hm
    (CertifiedPeriod.correction_period_of_checks P E D m hP hE)
    (BulkPolynomial.certificate_sequence A E a hcert) ha
  · omega
  · exact hcache

theorem evaluatePrepared_correct (P E A : Poly) (a : Int) (D m n : Nat)
    (ha : 0 < a) (hD : 0 < D) (hm : 0 < m)
    (hcert : antiderivativeCheck A E a = true)
    (hP : CertifiedPeriod.periodCheck P (D : Int) m = true)
    (hE : CertifiedPeriod.periodCheck E (D : Int) m = true) :
    evaluatePrepared (prepare P E D m) A a D m n =
      Periodic.prefix (fun i =>
        Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n :=
  evaluatePrepared_checked P E A a D m n (prepare P E D m)
    ha hD hm hcert hP hE (prepare_check P E D m)

structure Plan where
  P : Poly
  E : Poly
  A : Poly
  a : Int
  D : Nat
  m : Nat
  positiveScale : 0 < a
  positiveModulus : 0 < D
  positivePeriod : 0 < m
  certificate : antiderivativeCheck A E a = true
  periodP : CertifiedPeriod.periodCheck P (D : Int) m = true
  periodE : CertifiedPeriod.periodCheck E (D : Int) m = true
  cache : Array Int
  cacheCorrect : Periodic.cacheCheck (remainderCorrection P E D) m cache = true

/-- Every successful return carries all assumptions needed by the evaluator.
The input period is checked algebraically before its table is constructed. -/
def build (P E A : Poly) (a : Int) (D m : Nat) : Option Plan :=
  if valid : 0 < a ∧ 0 < D ∧ 0 < m ∧ antiderivativeCheck A E a = true ∧
      CertifiedPeriod.periodCheck P (D : Int) m = true ∧
      CertifiedPeriod.periodCheck E (D : Int) m = true then
    some (Plan.mk P E A a D m valid.1 valid.2.1 valid.2.2.1
      valid.2.2.2.1 valid.2.2.2.2.1 valid.2.2.2.2.2
      (prepare P E D m) (prepare_check P E D m))
  else none

def query (plan : Plan) (n : Nat) : Int :=
  evaluatePrepared plan.cache plan.A plan.a plan.D plan.m n

theorem query_correct (plan : Plan) (n : Nat) :
    query plan n = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence plan.P i) (sequence plan.E i) (plan.D : Int)) n :=
  evaluatePrepared_checked plan.P plan.E plan.A plan.a plan.D plan.m n plan.cache
    plan.positiveScale plan.positiveModulus plan.positivePeriod plan.certificate
    plan.periodP plan.periodE plan.cacheCorrect

theorem query_zero (plan : Plan) : query plan 0 = 0 := by
  rw [query_correct]
  rfl

theorem build_accepts_iff (P E A : Poly) (a : Int) (D m : Nat) :
    (build P E A a D m).isSome = true ↔
      0 < a ∧ 0 < D ∧ 0 < m ∧ antiderivativeCheck A E a = true ∧
        CertifiedPeriod.periodCheck P (D : Int) m = true ∧
        CertifiedPeriod.periodCheck E (D : Int) m = true := by
  unfold build
  split <;> simp_all

theorem build_rejects_scale (P E A : Poly) (a : Int) (D m : Nat) (ha : a ≤ 0) :
    build P E A a D m = none := by
  simp [build, show ¬ 0 < a by omega]

theorem build_rejects_zero_modulus (P E A : Poly) (a : Int) (m : Nat) :
    build P E A a 0 m = none := by
  simp [build]

theorem build_rejects_zero_period (P E A : Poly) (a : Int) (D : Nat) :
    build P E A a D 0 = none := by
  simp [build]

theorem build_rejects_bad_certificate (P E A : Poly) (a : Int) (D m : Nat)
    (hcert : antiderivativeCheck A E a = false) :
    build P E A a D m = none := by
  simp [build, hcert]

theorem build_rejects_bad_periodP (P E A : Poly) (a : Int) (D m : Nat)
    (hP : CertifiedPeriod.periodCheck P (D : Int) m = false) :
    build P E A a D m = none := by
  simp [build, hP]

theorem build_rejects_bad_periodE (P E A : Poly) (a : Int) (D m : Nat)
    (hE : CertifiedPeriod.periodCheck E (D : Int) m = false) :
    build P E A a D m = none := by
  simp [build, hE]

theorem build_returns_requested (P E A : Poly) (a : Int) (D m : Nat) (plan : Plan)
    (hbuild : build P E A a D m = some plan) :
    plan.P = P ∧ plan.E = E ∧ plan.A = A ∧ plan.a = a ∧ plan.D = D ∧
      plan.m = m ∧ plan.cache = prepare P E D m := by
  unfold build at hbuild
  split at hbuild
  · cases hbuild
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases hbuild

theorem build_query_correct (P E A : Poly) (a : Int) (D m : Nat) (plan : Plan)
    (hbuild : build P E A a D m = some plan) (n : Nat) :
    query plan n = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n := by
  obtain ⟨hp, he, _, _, hd, _, _⟩ := build_returns_requested P E A a D m plan hbuild
  simpa [hp, he, hd] using query_correct plan n

/-- Exact sum on `[start, start + count)`, using two cached prefix queries. -/
def queryInterval (plan : Plan) (start count : Nat) : Int :=
  query plan (start + count) - query plan start

theorem queryInterval_correct (plan : Plan) (start count : Nat) :
    queryInterval plan start count = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence plan.P (start + i))
        (sequence plan.E (start + i)) (plan.D : Int)) count := by
  unfold queryInterval
  rw [query_correct, query_correct, Periodic.prefix_split]
  omega

theorem build_queryInterval_correct (P E A : Poly) (a : Int) (D m : Nat)
    (plan : Plan) (hbuild : build P E A a D m = some plan) (start count : Nat) :
    queryInterval plan start count = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence P (start + i))
        (sequence E (start + i)) (D : Int)) count := by
  obtain ⟨hp, he, _, _, hd, _, _⟩ := build_returns_requested P E A a D m plan hbuild
  simpa [hp, he, hd] using queryInterval_correct plan start count

/-- Externally supplied caches must satisfy every recurrence for the certified
period. A valid prefix table alone does not replace the polynomial checks. -/
def buildWithCache (P E A : Poly) (a : Int) (D m : Nat)
    (cache : Array Int) : Option Plan :=
  if valid : 0 < a ∧ 0 < D ∧ 0 < m ∧ antiderivativeCheck A E a = true ∧
      CertifiedPeriod.periodCheck P (D : Int) m = true ∧
      CertifiedPeriod.periodCheck E (D : Int) m = true ∧
      Periodic.cacheCheck (remainderCorrection P E D) m cache = true then
    some (Plan.mk P E A a D m valid.1 valid.2.1 valid.2.2.1
      valid.2.2.2.1 valid.2.2.2.2.1 valid.2.2.2.2.2.1 cache valid.2.2.2.2.2.2)
  else none

theorem buildWithCache_accepts_iff (P E A : Poly) (a : Int) (D m : Nat)
    (cache : Array Int) :
    (buildWithCache P E A a D m cache).isSome = true ↔
      0 < a ∧ 0 < D ∧ 0 < m ∧ antiderivativeCheck A E a = true ∧
        CertifiedPeriod.periodCheck P (D : Int) m = true ∧
        CertifiedPeriod.periodCheck E (D : Int) m = true ∧
        Periodic.cacheCheck (remainderCorrection P E D) m cache = true := by
  unfold buildWithCache
  split <;> simp_all

theorem buildWithCache_rejects_invalid (P E A : Poly) (a : Int) (D m : Nat)
    (cache : Array Int)
    (hcache : Periodic.cacheCheck (remainderCorrection P E D) m cache = false) :
    buildWithCache P E A a D m cache = none := by
  simp [buildWithCache, hcache]

theorem buildWithCache_returns_requested (P E A : Poly) (a : Int) (D m : Nat)
    (cache : Array Int) (plan : Plan)
    (hbuild : buildWithCache P E A a D m cache = some plan) :
    plan.P = P ∧ plan.E = E ∧ plan.A = A ∧ plan.a = a ∧ plan.D = D ∧
      plan.m = m ∧ plan.cache = cache := by
  unfold buildWithCache at hbuild
  split at hbuild
  · cases hbuild
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases hbuild

theorem buildWithCache_query_correct (P E A : Poly) (a : Int) (D m : Nat)
    (cache : Array Int) (plan : Plan)
    (hbuild : buildWithCache P E A a D m cache = some plan) (n : Nat) :
    query plan n = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n := by
  obtain ⟨hp, he, _, _, hd, _, _⟩ :=
    buildWithCache_returns_requested P E A a D m cache plan hbuild
  simpa [hp, he, hd] using query_correct plan n

/-- Validation fixes the table size for every plan, including imported tables. -/
theorem cache_size (plan : Plan) : plan.cache.size = plan.m + 1 :=
  ((Periodic.cacheCheck_spec (remainderCorrection plan.P plan.E plan.D)
    plan.m plan.cache).mp plan.cacheCorrect).1

theorem cache_entry (plan : Plan) (j : Nat) (within : j ≤ plan.m) :
    Periodic.cacheRead plan.cache j =
      Periodic.prefix (remainderCorrection plan.P plan.E plan.D) j :=
  Periodic.checked_cache_entry (remainderCorrection plan.P plan.E plan.D)
    plan.m plan.cache plan.cacheCorrect j within

/-- A sharper bound is available for each individual prefix length. -/
theorem cache_entry_bounded_by_index (plan : Plan) (j : Nat) (within : j ≤ plan.m) :
    -((j : Int) * ((plan.D : Int) - 1)) ≤ Periodic.cacheRead plan.cache j ∧
      Periodic.cacheRead plan.cache j ≤ (j : Int) * ((plan.D : Int) - 1) := by
  rw [cache_entry plan j within]
  apply BulkBounds.correction_prefix_bounded
  have positive := plan.positiveModulus
  omega

/-- Every stored integer has magnitude at most `m * (D - 1)`. The period and
denominator remain separate in this bound. -/
theorem cache_entry_bounded (plan : Plan) (j : Nat) (within : j ≤ plan.m) :
    -((plan.m : Int) * ((plan.D : Int) - 1)) ≤ Periodic.cacheRead plan.cache j ∧
      Periodic.cacheRead plan.cache j ≤ (plan.m : Int) * ((plan.D : Int) - 1) := by
  rw [cache_entry plan j within]
  have positive : 0 < (plan.D : Int) := by
    have h := plan.positiveModulus
    omega
  apply BulkBounds.prefix_bounded_by_cap _ ((plan.D : Int) - 1) (by omega)
    j plan.m within
  intro i _
  exact BulkBounds.correction_bound (sequence plan.P) (sequence plan.E)
    (plan.D : Int) positive i

/-- A representation certificate for any accepted plan. The source count
describes construction by `prepare`, even if this plan imported its cache. -/
theorem cache_certificate (plan : Plan) :
    plan.cache.size = plan.m + 1 ∧
    prepareSourceEvaluations plan.P plan.E plan.D plan.m = plan.m ∧
    (∀ j, j ≤ plan.m →
      -((plan.m : Int) * ((plan.D : Int) - 1)) ≤ Periodic.cacheRead plan.cache j ∧
        Periodic.cacheRead plan.cache j ≤ (plan.m : Int) * ((plan.D : Int) - 1)) :=
  ⟨cache_size plan, prepare_source_evaluations plan.P plan.E plan.D plan.m,
    cache_entry_bounded plan⟩

/-- Floor increments at integer arguments, for the exclusion interface. -/
def floorIncrement (plan : Plan) (x : Int) : Int :=
  Cancellation.floorDiff (eval plan.P x) (eval plan.E x) (plan.D : Int)

def PositiveCrossing (plan : Plan) (x : Int) : Prop :=
  0 < floorIncrement plan x

def NonnegativeOffsets (plan : Plan) (start count : Nat) : Prop :=
  ∀ i, i < count → 0 ≤ sequence plan.E (start + i)

theorem increment_nonnegative (plan : Plan) (start count : Nat)
    (offsets : NonnegativeOffsets plan start count) (i : Nat) (within : i < count) :
    0 ≤ floorIncrement plan ((start + i : Nat) : Int) := by
  apply Cancellation.floorDiff_nonnegative
  · have positive := plan.positiveModulus
    omega
  · exact offsets i within

/-- Reuse the generic nonnegative-prefix lemma; signed cancellation alone is
not an emptiness certificate. -/
theorem queryInterval_zero_iff_all_zero (plan : Plan) (start count : Nat)
    (offsets : NonnegativeOffsets plan start count) :
    queryInterval plan start count = 0 ↔
      ∀ i, i < count → floorIncrement plan ((start + i : Nat) : Int) = 0 := by
  rw [queryInterval_correct]
  apply BulkExclusion.prefix_zero_iff_all_zero
  intro i hi
  exact increment_nonnegative plan start count offsets i hi

theorem queryInterval_zero_iff_empty (plan : Plan) (start count : Nat)
    (offsets : NonnegativeOffsets plan start count) :
    queryInterval plan start count = 0 ↔
      Atlas.EmptyFor (PositiveCrossing plan) (BulkExclusion.indexInterval start count) := by
  rw [queryInterval_zero_iff_all_zero plan start count offsets]
  constructor
  · intro zeros x hx
    obtain ⟨i, hi, rfl⟩ := (BulkExclusion.contains_indexInterval start count x).mp hx
    have hz := zeros i hi
    unfold PositiveCrossing
    omega
  · intro empty i hi
    have hx : Atlas.Contains (BulkExclusion.indexInterval start count)
        ((start + i : Nat) : Int) :=
      (BulkExclusion.contains_indexInterval start count _).mpr ⟨i, hi, rfl⟩
    have no_positive := empty _ hx
    have nonnegative := increment_nonnegative plan start count offsets i hi
    unfold PositiveCrossing at no_positive
    omega

theorem queryInterval_zero_excludes (plan : Plan) (start count : Nat)
    (offsets : NonnegativeOffsets plan start count)
    (zero_query : queryInterval plan start count = 0) :
    Atlas.EmptyFor (PositiveCrossing plan) (BulkExclusion.indexInterval start count) :=
  (queryInterval_zero_iff_empty plan start count offsets).mp zero_query

/-- Excluding an application-specific property still needs its supplied
detection implication on the whole requested interval. -/
theorem queryInterval_zero_excludes_good (Good : Int → Prop)
    (plan : Plan) (start count : Nat)
    (offsets : NonnegativeOffsets plan start count)
    (zero_query : queryInterval plan start count = 0)
    (detects : ∀ x, Atlas.Contains (BulkExclusion.indexInterval start count) x →
      Good x → PositiveCrossing plan x) :
    Atlas.EmptyFor Good (BulkExclusion.indexInterval start count) := by
  have empty := queryInterval_zero_excludes plan start count offsets zero_query
  intro x hx hg
  exact empty x hx (detects x hx hg)

end CertifiedSieve.ReducedBulk

#print axioms CertifiedSieve.ReducedBulk.prepare_size
#print axioms CertifiedSieve.ReducedBulk.prepare_check
#print axioms CertifiedSieve.ReducedBulk.prepare_source_evaluations
#print axioms CertifiedSieve.ReducedBulk.evaluatePrepared_checked
#print axioms CertifiedSieve.ReducedBulk.evaluatePrepared_correct
#print axioms CertifiedSieve.ReducedBulk.query_correct
#print axioms CertifiedSieve.ReducedBulk.query_zero
#print axioms CertifiedSieve.ReducedBulk.build_accepts_iff
#print axioms CertifiedSieve.ReducedBulk.build_rejects_scale
#print axioms CertifiedSieve.ReducedBulk.build_rejects_zero_modulus
#print axioms CertifiedSieve.ReducedBulk.build_rejects_zero_period
#print axioms CertifiedSieve.ReducedBulk.build_rejects_bad_certificate
#print axioms CertifiedSieve.ReducedBulk.build_rejects_bad_periodP
#print axioms CertifiedSieve.ReducedBulk.build_rejects_bad_periodE
#print axioms CertifiedSieve.ReducedBulk.build_returns_requested
#print axioms CertifiedSieve.ReducedBulk.build_query_correct
#print axioms CertifiedSieve.ReducedBulk.queryInterval_correct
#print axioms CertifiedSieve.ReducedBulk.build_queryInterval_correct
#print axioms CertifiedSieve.ReducedBulk.buildWithCache_accepts_iff
#print axioms CertifiedSieve.ReducedBulk.buildWithCache_rejects_invalid
#print axioms CertifiedSieve.ReducedBulk.buildWithCache_returns_requested
#print axioms CertifiedSieve.ReducedBulk.buildWithCache_query_correct
#print axioms CertifiedSieve.ReducedBulk.cache_size
#print axioms CertifiedSieve.ReducedBulk.cache_entry
#print axioms CertifiedSieve.ReducedBulk.cache_entry_bounded_by_index
#print axioms CertifiedSieve.ReducedBulk.cache_entry_bounded
#print axioms CertifiedSieve.ReducedBulk.cache_certificate
#print axioms CertifiedSieve.ReducedBulk.increment_nonnegative
#print axioms CertifiedSieve.ReducedBulk.queryInterval_zero_iff_all_zero
#print axioms CertifiedSieve.ReducedBulk.queryInterval_zero_iff_empty
#print axioms CertifiedSieve.ReducedBulk.queryInterval_zero_excludes
#print axioms CertifiedSieve.ReducedBulk.queryInterval_zero_excludes_good


/-! ## Source module: Sieve/PeriodObstruction.lean -/

/-!
# Obstructions to shortening polynomial residue periods

These are necessary conditions for genuine polynomial-function periods at all
integer inputs, not only for acceptance by a coefficient checker. For an affine
polynomial an invertible slope forces every period to be a multiple of D. For a
quadratic polynomial the same conclusion follows when twice the leading
coefficient has a supplied modular inverse.

The positive-period lower bounds apply to the current evaluator's separate
polynomial-period requirements. They do not assert a lower bound for every
possible correction-only period or every possible floor-sum representation.
-/

namespace CertifiedSieve.PeriodObstruction

open IntegerPolynomial

/-- A genuine period of the polynomial's remainder function on all integers. -/
def HasModularPeriod (p : Poly) (D m : Int) : Prop :=
  ∀ x : Int, eval p (x + m) % D = eval p x % D

/-- Pointwise congruence implies divisibility of the corresponding difference. -/
theorem period_difference_divisible (p : Poly) (D m : Int)
    (period : HasModularPeriod p D m) (x : Int) :
    D ∣ eval p (x + m) - eval p x :=
  Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (period x))

/-- Cancellation uses an explicit modular inverse, without a coprimality API.
The identity remains valid for zero or negative moduli with Lean's remainder. -/
theorem dvd_of_modular_inverse (s inverse D m : Int)
    (unit : (inverse * s) % D = 1 % D) (divisible : D ∣ s * m) : D ∣ m := by
  have hz : (s * m) % D = 0 := Int.emod_eq_zero_of_dvd divisible
  have hproduct : ((inverse * s) * m) % D = 0 := by
    rw [Int.mul_assoc, Int.mul_emod inverse (s * m) D, hz,
      Int.mul_zero, Int.zero_emod]
  have hequal : ((inverse * s) * m) % D = m % D := by
    calc
      ((inverse * s) * m) % D = (1 % D * (m % D)) % D := by
        rw [Int.mul_emod, unit]
      _ = (1 * m) % D := (Int.mul_emod 1 m D).symm
      _ = m % D := by rw [Int.one_mul]
  exact Int.dvd_of_emod_eq_zero (hequal.symm.trans hproduct)

/-- Necessity for the actual affine function follows already by evaluating at
zero. Coefficients are listed in increasing degree order. -/
theorem affine_period_requires_divisibility (a c D m : Int)
    (period : HasModularPeriod [c, a] D m) : D ∣ a * m := by
  have h := period_difference_divisible [c, a] D m period 0
  have identity : eval [c, a] (0 + m) - eval [c, a] 0 = a * m := by
    simp only [eval, Int.mul_zero, Int.add_zero, Int.zero_mul, Int.zero_add]
    rw [Int.mul_comm m a]
    omega
  rwa [identity] at h

/-- An invertible affine slope prevents a positive period shorter than D. -/
theorem affine_period_multiple_of_modulus (a c D m inverse : Int)
    (unit : (inverse * a) % D = 1 % D)
    (period : HasModularPeriod [c, a] D m) : D ∣ m :=
  dvd_of_modular_inverse a inverse D m unit
    (affine_period_requires_divisibility a c D m period)

/-- Subtracting the two shift differences at inputs one and zero eliminates
both the linear coefficient and the constant, leaving 2*a*m. -/
theorem quadratic_difference_step (a b c m : Int) :
    (eval [c, b, a] (1 + m) - eval [c, b, a] 1) -
      (eval [c, b, a] (0 + m) - eval [c, b, a] 0) = 2 * a * m := by
  simp only [eval, Int.mul_zero, Int.add_zero, Int.zero_mul, Int.zero_add,
    Int.one_mul, Int.add_mul, Int.mul_add]
  rw [Int.mul_assoc, Int.mul_comm a m]
  omega

/-- A necessary condition for a true quadratic function period, independent
of whether any coefficient-based period checker accepts it. -/
theorem quadratic_period_requires_divisibility (a b c D m : Int)
    (period : HasModularPeriod [c, b, a] D m) : D ∣ 2 * a * m := by
  have first := period_difference_divisible [c, b, a] D m period 1
  have zeroth := period_difference_divisible [c, b, a] D m period 0
  have difference := Int.dvd_sub first zeroth
  rwa [quadratic_difference_step] at difference

/-- If 2*a has a supplied inverse modulo D, every genuine quadratic period
is a multiple of D. No primality assumption is needed. -/
theorem quadratic_period_multiple_of_modulus (a b c D m inverse : Int)
    (unit : (inverse * (2 * a)) % D = 1 % D)
    (period : HasModularPeriod [c, b, a] D m) : D ∣ m :=
  dvd_of_modular_inverse (2 * a) inverse D m unit
    (quadratic_period_requires_divisibility a b c D m period)

/-- The existing coefficient checker supplies a genuine function period. -/
theorem periodCheck_hasModularPeriod (p : Poly) (D : Int) (m : Nat)
    (accepted : CertifiedPeriod.periodCheck p D m = true) :
    HasModularPeriod p D (m : Int) :=
  CertifiedPeriod.periodCheck_sound p D m accepted

/-- The affine checker inherits the true-function obstruction as well. -/
theorem periodCheck_affine_multiple_of_modulus (a c D inverse : Int) (m : Nat)
    (unit : (inverse * a) % D = 1 % D)
    (accepted : CertifiedPeriod.periodCheck [c, a] D m = true) : D ∣ (m : Int) :=
  affine_period_multiple_of_modulus a c D (m : Int) inverse unit
    (periodCheck_hasModularPeriod [c, a] D m accepted)

/-- The obstruction therefore applies to the current checker as a corollary
of its soundness, rather than by analyzing a failed coefficient comparison. -/
theorem periodCheck_quadratic_multiple_of_modulus (a b c D inverse : Int) (m : Nat)
    (unit : (inverse * (2 * a)) % D = 1 % D)
    (accepted : CertifiedPeriod.periodCheck [c, b, a] D m = true) : D ∣ (m : Int) :=
  quadratic_period_multiple_of_modulus a b c D (m : Int) inverse unit
    (periodCheck_hasModularPeriod [c, b, a] D m accepted)

/-- A positive natural period of an affine function with invertible slope
cannot be shorter than its natural modulus. -/
theorem affine_period_lower_bound (a c inverse : Int) (D m : Nat)
    (unit : (inverse * a) % (D : Int) = 1 % (D : Int))
    (positive : 0 < m) (period : HasModularPeriod [c, a] (D : Int) (m : Int)) :
    D ≤ m :=
  Nat.le_of_dvd positive (Int.ofNat_dvd.mp
    (affine_period_multiple_of_modulus a c (D : Int) (m : Int) inverse unit period))

/-- This lower bound concerns genuine quadratic function periods, without
assuming that the supplied period is accepted by the checker. -/
theorem quadratic_period_lower_bound (a b c inverse : Int) (D m : Nat)
    (unit : (inverse * (2 * a)) % (D : Int) = 1 % (D : Int))
    (positive : 0 < m) (period : HasModularPeriod [c, b, a] (D : Int) (m : Int)) :
    D ≤ m :=
  Nat.le_of_dvd positive (Int.ofNat_dvd.mp
    (quadratic_period_multiple_of_modulus a b c (D : Int) (m : Int) inverse unit period))

theorem periodCheck_affine_lower_bound (a c inverse : Int) (D m : Nat)
    (unit : (inverse * a) % (D : Int) = 1 % (D : Int)) (positive : 0 < m)
    (accepted : CertifiedPeriod.periodCheck [c, a] (D : Int) m = true) : D ≤ m :=
  affine_period_lower_bound a c inverse D m unit positive
    (periodCheck_hasModularPeriod [c, a] (D : Int) m accepted)

/-- In the current evaluator, a positive certified period for this polynomial
therefore requires at least D correction positions, despite period reduction. -/
theorem periodCheck_quadratic_lower_bound (a b c inverse : Int) (D m : Nat)
    (unit : (inverse * (2 * a)) % (D : Int) = 1 % (D : Int)) (positive : 0 < m)
    (accepted : CertifiedPeriod.periodCheck [c, b, a] (D : Int) m = true) : D ≤ m :=
  quadratic_period_lower_bound a b c inverse D m unit positive
    (periodCheck_hasModularPeriod [c, b, a] (D : Int) m accepted)

/-- A concrete infinite family needs no inverse search: k+1 is an inverse of
two modulo 2*k+1. Every monic quadratic has no shorter positive function period
at any odd modulus, including odd composite moduli. -/
theorem monic_quadratic_odd_modulus_lower_bound (b c : Int) (k m : Nat)
    (positive : 0 < m)
    (period : HasModularPeriod [c, b, 1] ((2 * k + 1 : Nat) : Int) (m : Int)) :
    2 * k + 1 ≤ m := by
  apply quadratic_period_lower_bound 1 b c ((k : Int) + 1) (2 * k + 1) m
    ?_ positive period
  have identity : ((k : Int) + 1) * (2 * (1 : Int)) =
      1 + ((2 * k + 1 : Nat) : Int) := by omega
  rw [identity]
  simp

/-- The obstruction is sharp for this family: D itself is a period and every
positive natural period is at least D. -/
theorem monic_quadratic_odd_modulus_least_period (b c : Int) (k : Nat) :
    HasModularPeriod [c, b, 1] ((2 * k + 1 : Nat) : Int) ((2 * k + 1 : Nat) : Int) ∧
      ∀ m : Nat, 0 < m →
        HasModularPeriod [c, b, 1] ((2 * k + 1 : Nat) : Int) (m : Int) →
          2 * k + 1 ≤ m := by
  constructor
  · intro x
    exact eval_periodic_mod [c, b, 1] ((2 * k + 1 : Nat) : Int) x
  · intro m positive period
    exact monic_quadratic_odd_modulus_lower_bound b c k m positive period

end CertifiedSieve.PeriodObstruction

#print axioms CertifiedSieve.PeriodObstruction.period_difference_divisible
#print axioms CertifiedSieve.PeriodObstruction.dvd_of_modular_inverse
#print axioms CertifiedSieve.PeriodObstruction.affine_period_requires_divisibility
#print axioms CertifiedSieve.PeriodObstruction.affine_period_multiple_of_modulus
#print axioms CertifiedSieve.PeriodObstruction.quadratic_difference_step
#print axioms CertifiedSieve.PeriodObstruction.quadratic_period_requires_divisibility
#print axioms CertifiedSieve.PeriodObstruction.quadratic_period_multiple_of_modulus
#print axioms CertifiedSieve.PeriodObstruction.periodCheck_hasModularPeriod
#print axioms CertifiedSieve.PeriodObstruction.periodCheck_affine_multiple_of_modulus
#print axioms CertifiedSieve.PeriodObstruction.periodCheck_quadratic_multiple_of_modulus
#print axioms CertifiedSieve.PeriodObstruction.affine_period_lower_bound
#print axioms CertifiedSieve.PeriodObstruction.quadratic_period_lower_bound
#print axioms CertifiedSieve.PeriodObstruction.periodCheck_affine_lower_bound
#print axioms CertifiedSieve.PeriodObstruction.periodCheck_quadratic_lower_bound
#print axioms CertifiedSieve.PeriodObstruction.monic_quadratic_odd_modulus_lower_bound
#print axioms CertifiedSieve.PeriodObstruction.monic_quadratic_odd_modulus_least_period


/-! ## Source module: Sieve/RootPeriod.lean -/

/-!
# True periods of the quadratic root indicator and its correction sequence

For a positive odd modulus `D`, every period of the indicator of `D | x^2-1`
is a multiple of `D`. This is a statement about actual sequence periodicity,
not about acceptance by a sufficient coefficient checker.

The two roots `+1` and `-1` suffice. In the natural-index API, `D-1` represents
the second root. Shifting both roots by a period gives divisibility of
`(m+1)^2-1` and `(m-1)^2-1`; subtracting gives `D | 4*m`. A supplied inverse
of four cancels the multiplier. For odd `D`, such a witness follows directly
from the two possible residues modulo four.

The floor increment for `P(x)=x^2-2` and `E(x)=1` is exactly this indicator.
The exact cancellation identity transfers true correction periods to and from
indicator periods. Thus allowing correction-only certificates cannot shorten
the period on this fixed quadratic row. No root search, factoring algorithm,
or computational complexity improvement is asserted.
-/

namespace CertifiedSieve.RootPeriod

/-- The natural-index indicator of the integer congruence `x^2 = 1 (mod D)`. -/
def rootIndicator (D n : Nat) : Int :=
  if ((n : Int) * (n : Int) - 1) % (D : Int) = 0 then 1 else 0

theorem rootIndicator_eq_one_iff (D n : Nat) :
    rootIndicator D n = 1 ↔ (D : Int) ∣ (n : Int) * (n : Int) - 1 := by
  simp [rootIndicator, Int.dvd_iff_emod_eq_zero]

theorem rootIndicator_one (D : Nat) : rootIndicator D 1 = 1 := by
  simp [rootIndicator]

/-- Congruent signed representatives have the same quadratic root condition. -/
theorem square_root_of_congruent (D x y : Int)
    (same : x % D = y % D) (root : D ∣ x * x - 1) : D ∣ y * y - 1 := by
  rw [Int.dvd_iff_emod_eq_zero] at root ⊢
  rw [Int.sub_emod, Int.mul_emod, same] at root
  rw [Int.sub_emod, Int.mul_emod]
  exact root

/-- No oddness assumption is needed before cancelling the factor four. -/
theorem rootIndicator_period_four_multiple (D m : Nat) (positive : 0 < D)
    (period : Periodic.HasPeriod (rootIndicator D) m) :
    (D : Int) ∣ 4 * (m : Int) := by
  have plus_value : rootIndicator D (1 + m) = 1 :=
    (period 1).trans (rootIndicator_one D)
  have plus : (D : Int) ∣ ((m : Int) + 1) * ((m : Int) + 1) - 1 := by
    have h := (rootIndicator_eq_one_iff D (1 + m)).mp plus_value
    have cast : ((1 + m : Nat) : Int) = (m : Int) + 1 := by omega
    simpa only [cast] using h
  have minus_residue : (D : Int) ∣
      ((D - 1 : Nat) : Int) * ((D - 1 : Nat) : Int) - 1 := by
    apply square_root_of_congruent (D : Int) (-1)
    · have cast : ((D - 1 : Nat) : Int) = -1 + (D : Int) := by omega
      rw [cast, Int.add_emod_right]
    · simp
  have minus_value : rootIndicator D (D - 1 + m) = 1 :=
    (period (D - 1)).trans ((rootIndicator_eq_one_iff D (D - 1)).mpr minus_residue)
  have minus : (D : Int) ∣ ((m : Int) - 1) * ((m : Int) - 1) - 1 := by
    apply square_root_of_congruent (D : Int) ((D - 1 + m : Nat) : Int)
    · have cast : ((D - 1 + m : Nat) : Int) = (m : Int) - 1 + (D : Int) := by omega
      rw [cast, Int.add_emod_right]
    · exact (rootIndicator_eq_one_iff D (D - 1 + m)).mp minus_value
  have difference := Int.dvd_sub plus minus
  have identity :
      (((m : Int) + 1) * ((m : Int) + 1) - 1) -
        (((m : Int) - 1) * ((m : Int) - 1) - 1) = 4 * (m : Int) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.one_mul, Int.mul_one]
    omega
  simpa only [identity] using difference

/-- Cancellation uses a finite inverse certificate and no primality premise. -/
theorem four_multiple_cancel (D n inverse : Int)
    (inverse_certificate : D ∣ inverse * 4 - 1)
    (multiple : D ∣ 4 * n) : D ∣ n := by
  have scaled : D ∣ inverse * (4 * n) :=
    Int.dvd_trans multiple (Int.dvd_mul_left inverse (4 * n))
  have error : D ∣ (inverse * 4 - 1) * n :=
    Int.dvd_trans inverse_certificate (Int.dvd_mul_right (inverse * 4 - 1) n)
  have difference := Int.dvd_sub scaled error
  have identity : inverse * (4 * n) - (inverse * 4 - 1) * n = n := by
    rw [Int.sub_mul, Int.one_mul, ← Int.mul_assoc]
    omega
  simpa only [identity] using difference

theorem rootIndicator_period_divides_of_inverse (D m : Nat) (positive : 0 < D)
    (inverse : Int) (inverse_certificate : (D : Int) ∣ inverse * 4 - 1)
    (period : Periodic.HasPeriod (rootIndicator D) m) : D ∣ m := by
  exact Int.ofNat_dvd.mp (four_multiple_cancel (D : Int) (m : Int) inverse
    inverse_certificate (rootIndicator_period_four_multiple D m positive period))

/-- Oddness supplies an inverse of four without a coprimality library.
The witnesses come from `D = 4*q+1` or `D = 4*q+3`. -/
theorem odd_supplies_four_inverse (D : Nat) (odd : D % 2 = 1) :
    ∃ inverse : Int, (D : Int) ∣ inverse * 4 - 1 := by
  have residue : (D : Int) % 4 = 1 ∨ (D : Int) % 4 = 3 := by omega
  rcases residue with one | three
  · refine ⟨-((D : Int) / 4), -1, ?_⟩
    omega
  · refine ⟨(D : Int) / 4 + 1, 1, ?_⟩
    omega

theorem rootIndicator_period_divides_odd (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) (period : Periodic.HasPeriod (rootIndicator D) m) :
    D ∣ m := by
  obtain ⟨inverse, certificate⟩ := odd_supplies_four_inverse D odd
  exact rootIndicator_period_divides_of_inverse D m positive inverse certificate period

/-- The concrete floor increment is precisely the quadratic root indicator. -/
theorem quadratic_floorDiff_eq_indicator (D : Nat) (positive : 0 < D) (n : Nat) :
    Cancellation.floorDiff (BulkPolynomial.sequence [-2, 0, 1] n)
      (BulkPolynomial.sequence [1] n) (D : Int) = rootIndicator D n := by
  have numerator : BulkPolynomial.sequence [-2, 0, 1] n =
      (n : Int) * (n : Int) - 2 := by
    simp only [BulkPolynomial.sequence, IntegerPolynomial.eval, Int.mul_zero,
      Int.add_zero, Int.mul_one, Int.zero_add]
    omega
  have offset : BulkPolynomial.sequence [1] n = 1 := by
    simp [BulkPolynomial.sequence, IntegerPolynomial.eval]
  rw [numerator, offset, Cancellation.single_step _ _ (by omega)]
  have identity : (n : Int) * (n : Int) - 2 + 1 = (n : Int) * (n : Int) - 1 := by omega
  rw [identity]
  rfl

theorem scaled_indicator_correction (D : Nat) (positive : 0 < D) (n : Nat) :
    (D : Int) * rootIndicator D n =
      1 + BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D n := by
  have identity := Periodic.floorDiff_correction
    (BulkPolynomial.sequence [-2, 0, 1] n) (BulkPolynomial.sequence [1] n) (D : Int)
  rw [quadratic_floorDiff_eq_indicator D positive n] at identity
  simpa [BulkPolynomial.remainderCorrection, Periodic.correction,
    BulkPolynomial.sequence, IntegerPolynomial.eval] using identity

/-- True correction periods and true root-indicator periods are equivalent.
The forward direction cancels the positive denominator in the exact identity. -/
theorem correction_hasPeriod_iff_indicator (D m : Nat) (positive : 0 < D) :
    Periodic.HasPeriod (BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D) m ↔
      Periodic.HasPeriod (rootIndicator D) m := by
  constructor
  · intro period n
    apply (Int.mul_eq_mul_left_iff (show (D : Int) ≠ 0 by omega)).mp
    rw [scaled_indicator_correction D positive (n + m),
      scaled_indicator_correction D positive n, period n]
  · intro period n
    have next := scaled_indicator_correction D positive (n + m)
    have previous := scaled_indicator_correction D positive n
    rw [period n] at next
    omega

theorem correction_period_divides_of_inverse (D m : Nat) (positive : 0 < D)
    (inverse : Int) (inverse_certificate : (D : Int) ∣ inverse * 4 - 1)
    (period : Periodic.HasPeriod
      (BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D) m) : D ∣ m :=
  rootIndicator_period_divides_of_inverse D m positive inverse inverse_certificate
    ((correction_hasPeriod_iff_indicator D m positive).mp period)

theorem correction_period_divides_odd (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1)
    (period : Periodic.HasPeriod
      (BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D) m) : D ∣ m :=
  rootIndicator_period_divides_odd D m positive odd
    ((correction_hasPeriod_iff_indicator D m positive).mp period)

/-- The obstruction is exact: for odd positive `D`, the true correction
periods are precisely multiples of `D`, including the vacuous zero period. -/
theorem correction_period_iff_divides (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) :
    Periodic.HasPeriod (BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D) m ↔
      D ∣ m := by
  constructor
  · exact correction_period_divides_odd D m positive odd
  · rintro ⟨k, rfl⟩ n
    simpa only [Nat.mul_comm] using Periodic.periodic_add_mul
      (BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D) D
      (BulkPolynomial.correction_period [-2, 0, 1] [1] D) k n

theorem rootIndicator_period_iff_divides (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) : Periodic.HasPeriod (rootIndicator D) m ↔ D ∣ m :=
  (correction_hasPeriod_iff_indicator D m positive).symm.trans
    (correction_period_iff_divides D m positive odd)

/-- No positive correction period shorter than the odd denominator exists. -/
theorem correction_period_lower_bound (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) (positive_period : 0 < m)
    (period : Periodic.HasPeriod
      (BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D) m) : D ≤ m :=
  Nat.le_of_dvd positive_period (correction_period_divides_odd D m positive odd period)

end CertifiedSieve.RootPeriod

#print axioms CertifiedSieve.RootPeriod.rootIndicator_eq_one_iff
#print axioms CertifiedSieve.RootPeriod.rootIndicator_one
#print axioms CertifiedSieve.RootPeriod.square_root_of_congruent
#print axioms CertifiedSieve.RootPeriod.rootIndicator_period_four_multiple
#print axioms CertifiedSieve.RootPeriod.four_multiple_cancel
#print axioms CertifiedSieve.RootPeriod.rootIndicator_period_divides_of_inverse
#print axioms CertifiedSieve.RootPeriod.odd_supplies_four_inverse
#print axioms CertifiedSieve.RootPeriod.rootIndicator_period_divides_odd
#print axioms CertifiedSieve.RootPeriod.quadratic_floorDiff_eq_indicator
#print axioms CertifiedSieve.RootPeriod.scaled_indicator_correction
#print axioms CertifiedSieve.RootPeriod.correction_hasPeriod_iff_indicator
#print axioms CertifiedSieve.RootPeriod.correction_period_divides_of_inverse
#print axioms CertifiedSieve.RootPeriod.correction_period_divides_odd
#print axioms CertifiedSieve.RootPeriod.correction_period_iff_divides
#print axioms CertifiedSieve.RootPeriod.rootIndicator_period_iff_divides
#print axioms CertifiedSieve.RootPeriod.correction_period_lower_bound


/-! ## Source module: Sieve/CollisionAccounting.lean -/

/-!
# Accounting for the shifted quadratic collision expression

This module connects the exact floor-sum representation to the quadratic
congruence it counts. It does not provide a faster way to evaluate the count.
The complete correction total is an affine rescaling of the same unknown
count, so a claimed speedup must account for obtaining that total.

A separate telescoping example has a full correction period and a closed
prefix formula. It prevents a period obstruction from being mistaken for a
lower bound against every possible summation algorithm.
-/

namespace CertifiedSieve.CollisionAccounting

open IntegerPolynomial

def rowPolynomial (y : Int) : Poly := [-(y * y) - 2, 0, 1]

def rowValue (y : Int) (x : Nat) : Int :=
  (x : Int) * (x : Int) - y * y - 1

def rowIndicator (D y : Int) (x : Nat) : Int :=
  if rowValue y x % D = 0 then 1 else 0

def rowFloor (D y : Int) (x : Nat) : Int :=
  Cancellation.floorDiff (rowValue y x - 1) 1 D

def rowCorrection (D y : Int) : Nat → Int :=
  Periodic.correction (fun x => rowValue y x - 1) (fun _ => 1) D

theorem rowPolynomial_eval (y : Int) (x : Nat) :
    eval (rowPolynomial y) (x : Int) = rowValue y x - 1 := by
  simp only [rowPolynomial, eval, rowValue, Int.mul_zero, Int.add_zero,
    Int.mul_one, Int.zero_add]
  omega

theorem rowPolynomial_content_one (y : Int) :
    Normalization.coefficientGcd (rowPolynomial y) = 1 := by
  simp [rowPolynomial, Normalization.coefficientGcd]

/-- Even value-only fixed content is trivial: the values at 1 and 0 differ by 1. -/
theorem rowPolynomial_fixed_divisor (y d : Int)
    (divides : ∀ x : Int, d ∣ eval (rowPolynomial y) x) : d ∣ 1 := by
  have h := Int.dvd_sub (divides 1) (divides 0)
  have heq : eval (rowPolynomial y) 1 - eval (rowPolynomial y) 0 = 1 := by
    simp [rowPolynomial, eval]
    omega
  rwa [heq] at h

theorem rowFloor_eq_indicator (D y : Int) (positive : 0 < D) (x : Nat) :
    rowFloor D y x = rowIndicator D y x := by
  unfold rowFloor rowIndicator
  rw [Cancellation.single_step _ D positive]
  have h : rowValue y x - 1 + 1 = rowValue y x := by omega
  rw [h]

theorem prefix_constant (c : Int) (n : Nat) :
    Periodic.prefix (fun _ => c) n = (n : Int) * c := by
  induction n with
  | zero => simp [Periodic.prefix]
  | succ n ih => simp [Periodic.prefix, ih, Int.add_mul]

theorem prefix_subtract (f g : Nat → Int) (n : Nat) :
    Periodic.prefix (fun x => f x - g x) n =
      Periodic.prefix f n - Periodic.prefix g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Periodic.prefix_succ, ih]; omega

/-- Exact complete-period accounting; this equality is not an evaluation method. -/
theorem row_correction_total (D : Nat) (y : Int) (positive : 0 < D) :
    Periodic.prefix (rowCorrection (D : Int) y) D =
      (D : Int) * (Periodic.prefix (rowIndicator (D : Int) y) D - 1) := by
  have h := Periodic.prefix_floorDiff_correction
    (fun x => rowValue y x - 1) (fun _ => 1) (D : Int) D
  have hrow : Periodic.prefix
      (fun i => Cancellation.floorDiff (rowValue y i - 1) 1 (D : Int)) D =
      Periodic.prefix (rowIndicator (D : Int) y) D := by
    apply Periodic.prefix_congr
    intro i _
    exact rowFloor_eq_indicator (D : Int) y (by omega) i
  rw [hrow, prefix_constant] at h
  change (D : Int) * Periodic.prefix (rowIndicator (D : Int) y) D =
    (D : Int) * 1 + Periodic.prefix (rowCorrection (D : Int) y) D at h
  rw [Int.mul_sub, Int.mul_one]
  omega

def collisionCount (D : Nat) : Int :=
  Periodic.prefix (fun y =>
    Periodic.prefix (rowIndicator (D : Int) (y : Int)) D) D

def completeCorrection (D : Nat) : Int :=
  Periodic.prefix (fun y =>
    Periodic.prefix (rowCorrection (D : Int) (y : Int)) D) D

/-- The two-dimensional correction total retains exactly the original count. -/
theorem complete_correction_total (D : Nat) (positive : 0 < D) :
    completeCorrection D = (D : Int) * (collisionCount D - (D : Int)) := by
  unfold completeCorrection collisionCount
  calc
    Periodic.prefix (fun y =>
        Periodic.prefix (rowCorrection (D : Int) (y : Int)) D) D =
      Periodic.prefix (fun y => (D : Int) *
        (Periodic.prefix (rowIndicator (D : Int) (y : Int)) D - 1)) D := by
          apply Periodic.prefix_congr
          intro y _
          exact row_correction_total D (y : Int) positive
    _ = (D : Int) * Periodic.prefix (fun y =>
        Periodic.prefix (rowIndicator (D : Int) (y : Int)) D - 1) D :=
          Periodic.prefix_scale _ _ _
    _ = _ := by rw [prefix_subtract, prefix_constant, Int.mul_one]

theorem collision_count_from_correction (D : Nat) (positive : 0 < D) :
    collisionCount D = (D : Int) + completeCorrection D / (D : Int) := by
  rw [complete_correction_total D positive,
    Int.mul_ediv_cancel_left _ (show (D : Int) ≠ 0 by omega)]
  omega

def unitCarry (D : Int) (i : Nat) : Int :=
  Cancellation.floorDiff (i : Int) 1 D

def unitCorrection (D : Int) : Nat → Int :=
  Periodic.correction (fun i => (i : Int)) (fun _ => 1) D

/-- One division evaluates a prefix of arbitrary length, without a period table. -/
theorem unitCarry_prefix (D : Int) (n : Nat) :
    Periodic.prefix (unitCarry D) n = (n : Int) / D := by
  have h := Periodic.telescoping (fun i => (i : Int) / D) n
  change Periodic.prefix (fun i => ((i : Int) + 1) / D - (i : Int) / D) n = (n : Int) / D
  simpa using h

theorem unitCarry_period_requires_divisibility (D m : Nat) (positive : 0 < D)
    (period : Periodic.HasPeriod (unitCarry (D : Int)) m) :
    (D : Int) ∣ (m : Int) := by
  have h := period (D - 1)
  unfold unitCarry at h
  rw [Cancellation.single_step _ _ (by omega),
    Cancellation.single_step _ _ (by omega)] at h
  have hstart : ((D - 1 : Nat) : Int) + 1 = (D : Int) := by omega
  have hshift : ((D - 1 + m : Nat) : Int) + 1 = (D : Int) + (m : Int) := by omega
  rw [hstart, hshift] at h
  simp only [Int.add_emod, Int.emod_self, Int.zero_add, Int.emod_emod] at h

  by_cases hz : (m : Int) % (D : Int) = 0
  · exact Int.dvd_iff_emod_eq_zero.mpr hz
  · simp [hz] at h

theorem unitCorrection_period_requires_divisibility (D m : Nat) (positive : 0 < D)
    (period : Periodic.HasPeriod (unitCorrection (D : Int)) m) :
    (D : Int) ∣ (m : Int) := by
  apply unitCarry_period_requires_divisibility D m positive
  intro i
  have hleft := Periodic.floorDiff_correction ((i + m : Nat) : Int) 1 (D : Int)
  have hright := Periodic.floorDiff_correction (i : Int) 1 (D : Int)
  have hp := period i
  change (((i + m : Nat) : Int) % (D : Int) -
    (((i + m : Nat) : Int) + 1) % (D : Int)) =
      (i : Int) % (D : Int) - ((i : Int) + 1) % (D : Int) at hp
  have heq : (D : Int) * unitCarry (D : Int) (i + m) =
      (D : Int) * unitCarry (D : Int) i := by
    unfold unitCarry
    omega
  exact (Int.mul_eq_mul_left_iff (show (D : Int) ≠ 0 by omega)).mp heq

end CertifiedSieve.CollisionAccounting

#print axioms CertifiedSieve.CollisionAccounting.rowPolynomial_eval
#print axioms CertifiedSieve.CollisionAccounting.rowPolynomial_content_one
#print axioms CertifiedSieve.CollisionAccounting.rowPolynomial_fixed_divisor
#print axioms CertifiedSieve.CollisionAccounting.rowFloor_eq_indicator
#print axioms CertifiedSieve.CollisionAccounting.prefix_constant
#print axioms CertifiedSieve.CollisionAccounting.prefix_subtract
#print axioms CertifiedSieve.CollisionAccounting.row_correction_total
#print axioms CertifiedSieve.CollisionAccounting.complete_correction_total
#print axioms CertifiedSieve.CollisionAccounting.collision_count_from_correction
#print axioms CertifiedSieve.CollisionAccounting.unitCarry_prefix
#print axioms CertifiedSieve.CollisionAccounting.unitCarry_period_requires_divisibility
#print axioms CertifiedSieve.CollisionAccounting.unitCorrection_period_requires_divisibility

/-! ## Additional aggregate-period extension -/

/-!
# Aggregation preserves the full odd collision period

`aggregateCount D x` counts residues y in [0,D) for which
x²-y² = 1 modulo D. It sums the collision rows at a fixed x.

For odd D, pair each nonzero residue y with D-y. The two indicators agree,
and every pair contributes an even number. The remaining residue y=0
contributes exactly the indicator of x²=1 modulo D. This proves the aggregate
parity identity directly from a finite prefix-pairing formula.

Consequently every actual aggregate period is an actual period of the root
indicator. For positive odd D, the exact periods are the multiples of D.
The actual prefix over row corrections is proved equal to D times this
aggregate count minus D, so it has precisely the same genuine periods.
No squarefreeness, primality, semiprime, or Chinese remainder hypothesis is
used. This is a period obstruction, not a lower bound for arbitrary algorithms
that evaluate or sum the aggregate by another representation.
-/

namespace CertifiedSieve.AggregatePeriod

/-- Reversing the first n terms preserves their prefix sum. The truncated
subtractions are only read at indices strictly below n. -/
theorem prefix_reverse (f : Nat → Int) (n : Nat) :
    Periodic.prefix (fun i => f (n - 1 - i)) n = Periodic.prefix f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Periodic.prefix (fun i => f (n - i)) (n + 1) = Periodic.prefix f (n + 1)
    have first := Periodic.prefix_shift_first (fun i => f (n - i)) 0 n
    simp only [Nat.zero_add, Nat.sub_zero] at first
    rw [first, Periodic.prefix_succ]
    have tail : Periodic.prefix (fun i => f (n - (1 + i))) n =
        Periodic.prefix (fun i => f (n - 1 - i)) n := by
      apply Periodic.prefix_congr
      intro i _
      congr 1
      omega
    rw [tail, ih]
    omega

/-- Pair an odd prefix around its unpaired zero term. No nonnegativity or
indicator-valued assumption is needed for this integer sum identity. -/
theorem prefix_symmetric_odd (f : Nat → Int) (k : Nat)
    (symmetric : ∀ y, 1 ≤ y → y ≤ 2 * k → f (2 * k + 1 - y) = f y) :
    Periodic.prefix f (2 * k + 1) =
      f 0 + 2 * Periodic.prefix (fun i => f (1 + i)) k := by
  have first := Periodic.prefix_shift_first f 0 (2 * k)
  simp only [Nat.zero_add] at first
  rw [first]
  have double : 2 * k = k + k := by omega
  rw [double, Periodic.prefix_split]
  have last_half : Periodic.prefix (fun i => f (1 + (k + i))) k =
      Periodic.prefix (fun i => f (1 + (k - 1 - i))) k := by
    apply Periodic.prefix_congr
    intro i hi
    have h := symmetric (1 + (k + i)) (by omega) (by omega)
    have index : 2 * k + 1 - (1 + (k + i)) = 1 + (k - 1 - i) := by omega
    rw [index] at h
    exact h.symm
  rw [last_half, prefix_reverse (fun i => f (1 + i)) k]
  omega


/-- Congruent x and y representatives preserve the shifted collision condition. -/
theorem rowIndicator_congruent (D y z : Int) (x w : Nat)
    (x_congruent : (x : Int) % D = (w : Int) % D)
    (y_congruent : y % D = z % D) :
    CollisionAccounting.rowIndicator D y x = CollisionAccounting.rowIndicator D z w := by
  have xsquare : ((x : Int) * (x : Int)) % D = ((w : Int) * (w : Int)) % D := by
    rw [Int.mul_emod (x : Int) (x : Int) D,
      Int.mul_emod (w : Int) (w : Int) D, x_congruent]
  have ysquare : (y * y) % D = (z * z) % D := by
    rw [Int.mul_emod y y D, Int.mul_emod z z D, y_congruent]
  have values : CollisionAccounting.rowValue y x % D =
      CollisionAccounting.rowValue z w % D := by
    unfold CollisionAccounting.rowValue
    rw [Int.sub_emod ((x : Int) * (x : Int) - y * y) 1 D,
      Int.sub_emod ((w : Int) * (w : Int) - z * z) 1 D,
      Int.sub_emod ((x : Int) * (x : Int)) (y * y) D,
      Int.sub_emod ((w : Int) * (w : Int)) (z * z) D, xsquare, ysquare]
  unfold CollisionAccounting.rowIndicator
  rw [values]

/-- Residues y and D-y contribute the same collision indicator at fixed x. -/
theorem rowIndicator_reflection (D y x : Nat) (within : y ≤ D) :
    CollisionAccounting.rowIndicator (D : Int) ((D - y : Nat) : Int) x =
      CollisionAccounting.rowIndicator (D : Int) (y : Int) x := by
  calc
    CollisionAccounting.rowIndicator (D : Int) ((D - y : Nat) : Int) x =
        CollisionAccounting.rowIndicator (D : Int) (-(y : Int)) x := by
      apply rowIndicator_congruent
      · rfl
      · have cast : ((D - y : Nat) : Int) = -(y : Int) + (D : Int) := by omega
        rw [cast, Int.add_emod_right]
    _ = CollisionAccounting.rowIndicator (D : Int) (y : Int) x := by
      simp only [CollisionAccounting.rowIndicator, CollisionAccounting.rowValue,
        Int.neg_mul_neg]
      rfl

/-- The unpaired y=0 term is the quadratic root indicator. -/
theorem rowIndicator_zero_eq_rootIndicator (D x : Nat) :
    CollisionAccounting.rowIndicator (D : Int) 0 x = RootPeriod.rootIndicator D x := by
  simp [CollisionAccounting.rowIndicator, CollisionAccounting.rowValue,
    RootPeriod.rootIndicator]

theorem rootIndicator_mod_two (D x : Nat) :
    RootPeriod.rootIndicator D x % 2 = RootPeriod.rootIndicator D x := by
  unfold RootPeriod.rootIndicator
  split <;> decide

/-- Sum in y while retaining x as the argument of the aggregate sequence. -/
def aggregateCount (D x : Nat) : Int :=
  Periodic.prefix (fun y =>
    CollisionAccounting.rowIndicator (D : Int) (y : Int) x) D

/-- The actual sum of row correction values at fixed x, using all residues y. -/
def aggregateCorrection (D x : Nat) : Int :=
  Periodic.prefix (fun y =>
    CollisionAccounting.rowCorrection (D : Int) (y : Int) x) D

/-- Summing the pointwise cancellation identity gives this affine relation.
The aggregate correction is defined independently as the prefix over rows. -/
theorem aggregate_correction_identity (D x : Nat) (positive : 0 < D) :
    aggregateCorrection D x = (D : Int) * aggregateCount D x - (D : Int) := by
  have row_identity (y : Nat) :
      CollisionAccounting.rowCorrection (D : Int) (y : Int) x =
        (D : Int) * CollisionAccounting.rowIndicator (D : Int) (y : Int) x - 1 := by
    have identity := Periodic.floorDiff_correction
      (CollisionAccounting.rowValue (y : Int) x - 1) 1 (D : Int)
    change (D : Int) * CollisionAccounting.rowFloor (D : Int) (y : Int) x =
      1 + CollisionAccounting.rowCorrection (D : Int) (y : Int) x at identity
    rw [CollisionAccounting.rowFloor_eq_indicator (D : Int) (y : Int) (by omega) x]
      at identity
    omega
  unfold aggregateCorrection aggregateCount
  calc
    Periodic.prefix (fun y =>
        CollisionAccounting.rowCorrection (D : Int) (y : Int) x) D =
      Periodic.prefix (fun y =>
        (D : Int) * CollisionAccounting.rowIndicator (D : Int) (y : Int) x - 1) D := by
          apply Periodic.prefix_congr
          intro y _
          exact row_identity y
    _ = _ := by
      rw [CollisionAccounting.prefix_subtract, Periodic.prefix_scale,
        CollisionAccounting.prefix_constant, Int.mul_one]

/-- Actual aggregate parity follows by pairing all nonzero residues. -/
theorem aggregate_parity (D x : Nat) (odd : D % 2 = 1) :
    aggregateCount D x % 2 = RootPeriod.rootIndicator D x := by
  let k := D / 2
  let f := fun y : Nat => CollisionAccounting.rowIndicator (D : Int) (y : Int) x
  have odd_length : D = 2 * k + 1 := by
    dsimp [k]
    omega
  have symmetric : ∀ y, 1 ≤ y → y ≤ 2 * k → f (2 * k + 1 - y) = f y := by
    intro y _ upper
    dsimp [f]
    rw [← odd_length]
    exact rowIndicator_reflection D y x (by omega)
  have paired : aggregateCount D x =
      f 0 + 2 * Periodic.prefix (fun i => f (1 + i)) k := by
    change Periodic.prefix f D = _
    rw [odd_length]
    exact prefix_symmetric_odd f k symmetric
  have zero : f 0 = RootPeriod.rootIndicator D x :=
    rowIndicator_zero_eq_rootIndicator D x
  rw [paired, Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod,
    zero, rootIndicator_mod_two]

/-- Each row is D-periodic as a function of x, without an oddness assumption. -/
theorem rowIndicator_period (D : Nat) (y : Int) :
    Periodic.HasPeriod (CollisionAccounting.rowIndicator (D : Int) y) D := by
  intro x
  apply rowIndicator_congruent
  · simp only [Int.natCast_add]
    exact Int.add_emod_right _ _
  · rfl

theorem aggregate_period (D : Nat) : Periodic.HasPeriod (aggregateCount D) D := by
  intro x
  unfold aggregateCount
  apply Periodic.prefix_congr
  intro y _
  exact rowIndicator_period D (y : Int) x

/-- Every genuine aggregate period preserves parity, hence the root indicator. -/
theorem aggregate_period_implies_root_period (D m : Nat) (odd : D % 2 = 1)
    (period : Periodic.HasPeriod (aggregateCount D) m) :
    Periodic.HasPeriod (RootPeriod.rootIndicator D) m := by
  intro x
  rw [← aggregate_parity D (x + m) odd, ← aggregate_parity D x odd, period x]

theorem aggregate_period_divides (D m : Nat) (positive : 0 < D) (odd : D % 2 = 1)
    (period : Periodic.HasPeriod (aggregateCount D) m) : D ∣ m :=
  RootPeriod.rootIndicator_period_divides_odd D m positive odd
    (aggregate_period_implies_root_period D m odd period)

/-- Aggregation cannot shorten the true odd-modulus period. Zero is included
as a period; positive-period minimality is stated separately below. -/
theorem aggregate_period_iff_divides (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) : Periodic.HasPeriod (aggregateCount D) m ↔ D ∣ m := by
  constructor
  · exact aggregate_period_divides D m positive odd
  · rintro ⟨k, rfl⟩ x
    simpa only [Nat.mul_comm] using Periodic.periodic_add_mul
      (aggregateCount D) D (aggregate_period D) k x

theorem aggregate_period_lower_bound (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) (positive_period : 0 < m)
    (period : Periodic.HasPeriod (aggregateCount D) m) : D ≤ m :=
  Nat.le_of_dvd positive_period (aggregate_period_divides D m positive odd period)

/-- D itself is a period and no positive natural period is smaller. -/
theorem aggregate_least_positive_period (D : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) :
    Periodic.HasPeriod (aggregateCount D) D ∧
      ∀ m, 0 < m → Periodic.HasPeriod (aggregateCount D) m → D ≤ m :=
  ⟨aggregate_period D, fun m positive_period period =>
    aggregate_period_lower_bound D m positive odd positive_period period⟩

/-- For positive D, actual correction periods and actual count periods agree.
This cancels a nonzero integer scale in an equality, without a modular inverse. -/
theorem aggregate_correction_hasPeriod_iff (D m : Nat) (positive : 0 < D) :
    Periodic.HasPeriod (aggregateCorrection D) m ↔
      Periodic.HasPeriod (aggregateCount D) m := by
  constructor
  · intro period x
    have equality := period x
    rw [aggregate_correction_identity D (x + m) positive,
      aggregate_correction_identity D x positive] at equality
    have scaled : (D : Int) * aggregateCount D (x + m) =
        (D : Int) * aggregateCount D x := by omega
    exact (Int.mul_eq_mul_left_iff (show (D : Int) ≠ 0 by omega)).mp scaled
  · intro period x
    rw [aggregate_correction_identity D (x + m) positive,
      aggregate_correction_identity D x positive, period x]

/-- The genuine periods of the summed row corrections are precisely the
multiples of D for every positive odd modulus. -/
theorem aggregate_correction_period_iff_divides (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) :
    Periodic.HasPeriod (aggregateCorrection D) m ↔ D ∣ m :=
  (aggregate_correction_hasPeriod_iff D m positive).trans
    (aggregate_period_iff_divides D m positive odd)

end CertifiedSieve.AggregatePeriod

#print axioms CertifiedSieve.AggregatePeriod.prefix_reverse
#print axioms CertifiedSieve.AggregatePeriod.prefix_symmetric_odd
#print axioms CertifiedSieve.AggregatePeriod.rowIndicator_congruent
#print axioms CertifiedSieve.AggregatePeriod.rowIndicator_reflection
#print axioms CertifiedSieve.AggregatePeriod.rowIndicator_zero_eq_rootIndicator
#print axioms CertifiedSieve.AggregatePeriod.rootIndicator_mod_two
#print axioms CertifiedSieve.AggregatePeriod.aggregate_correction_identity
#print axioms CertifiedSieve.AggregatePeriod.aggregate_parity
#print axioms CertifiedSieve.AggregatePeriod.rowIndicator_period
#print axioms CertifiedSieve.AggregatePeriod.aggregate_period
#print axioms CertifiedSieve.AggregatePeriod.aggregate_period_implies_root_period
#print axioms CertifiedSieve.AggregatePeriod.aggregate_period_divides
#print axioms CertifiedSieve.AggregatePeriod.aggregate_period_iff_divides
#print axioms CertifiedSieve.AggregatePeriod.aggregate_period_lower_bound
#print axioms CertifiedSieve.AggregatePeriod.aggregate_least_positive_period
#print axioms CertifiedSieve.AggregatePeriod.aggregate_correction_hasPeriod_iff
#print axioms CertifiedSieve.AggregatePeriod.aggregate_correction_period_iff_divides

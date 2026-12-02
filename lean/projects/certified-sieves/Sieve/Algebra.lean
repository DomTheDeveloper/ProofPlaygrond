import Std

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
  simp [accept_cons, and_assoc]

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

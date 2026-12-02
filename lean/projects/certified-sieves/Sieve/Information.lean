import Std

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

import Sieve.Information
import Sieve.Cost

/-!
# Executable finite observation indices and their information limits

The index enumerates an explicit finite domain and evaluates `good` on every
entry. It is an executable reference implementation of observation saturation,
not an efficient evaluator for an implicitly enormous domain.

The counted lookup measures equality invocations only. The absence-certificate
result concerns arbitrary Boolean oracles observed through a fixed finite
query transcript; it is not a lower bound for structured arithmetic algorithms.
-/

namespace CertifiedSieve.Observation

def observedIndex {α β : Type} (domain : List α) (good : α → Bool)
    (obs : α → β) : List β :=
  (domain.filter good).map obs

def acceptsKey {α β : Type} [DecidableEq β] (domain : List α)
    (good : α → Bool) (obs : α → β) (key : β) : Bool :=
  decide (key ∈ observedIndex domain good obs)

def observedKeep {α β : Type} [DecidableEq β] (domain : List α)
    (good : α → Bool) (obs : α → β) (x : α) : Bool :=
  acceptsKey domain good obs (obs x)

theorem mem_observedIndex {α β : Type} (domain : List α)
    (good : α → Bool) (obs : α → β) (key : β) :
    key ∈ observedIndex domain good obs ↔
      ∃ y, y ∈ domain ∧ good y = true ∧ obs y = key := by
  simp [observedIndex, List.mem_map, and_assoc]

theorem acceptsKey_spec {α β : Type} [DecidableEq β] (domain : List α)
    (good : α → Bool) (obs : α → β) (key : β) :
    acceptsKey domain good obs key = true ↔
      ∃ y, y ∈ domain ∧ good y = true ∧ obs y = key := by
  simp [acceptsKey, mem_observedIndex]

theorem observedKeep_spec {α β : Type} [DecidableEq β] (domain : List α)
    (good : α → Bool) (obs : α → β) (x : α) :
    observedKeep domain good obs x = true ↔
      ∃ y, y ∈ domain ∧ good y = true ∧ obs y = obs x := by
  exact acceptsKey_spec domain good obs (obs x)

theorem observedKeep_realizes_bestObserved {α β : Type} [DecidableEq β]
    (domain : List α) (good : α → Bool) (obs : α → β) (x : α) :
    observedKeep domain good obs x = true ↔
      Information.bestObserved obs (fun y => y ∈ domain ∧ good y = true) x := by
  rw [observedKeep_spec]
  simp only [Information.bestObserved, and_assoc]

theorem observedKeep_preserves {α β : Type} [DecidableEq β]
    (domain : List α) (good : α → Bool) (obs : α → β)
    (x : α) (hx : x ∈ domain) (hg : good x = true) :
    observedKeep domain good obs x = true := by
  exact (observedKeep_spec domain good obs x).mpr ⟨x, hx, hg, rfl⟩

theorem observedKeep_strongest {α β : Type} [DecidableEq β]
    (domain : List α) (good : α → Bool) (obs : α → β) (test : β → Prop)
    (sound : ∀ y, y ∈ domain → good y = true → test (obs y)) :
    ∀ x, observedKeep domain good obs x = true → test (obs x) := by
  intro x hx
  rcases (observedKeep_spec domain good obs x).mp hx with ⟨y, hy, hg, heq⟩
  exact heq ▸ sound y hy hg

def FiberConstantOn {α β : Type} (domain : List α) (good : α → Bool)
    (obs : α → β) : Prop :=
  ∀ x, x ∈ domain → ∀ y, y ∈ domain → obs x = obs y →
    (good x = true ↔ good y = true)

theorem observedKeep_exact_iff_fiber_constant {α β : Type} [DecidableEq β]
    (domain : List α) (good : α → Bool) (obs : α → β) :
    (∀ x, x ∈ domain → (observedKeep domain good obs x = true ↔ good x = true)) ↔
      FiberConstantOn domain good obs := by
  constructor
  · intro exactness x hx y hy hobs
    constructor
    · intro hg
      apply (exactness y hy).mp
      exact (observedKeep_spec domain good obs y).mpr ⟨x, hx, hg, hobs⟩
    · intro hg
      apply (exactness x hx).mp
      exact (observedKeep_spec domain good obs x).mpr ⟨y, hy, hg, hobs.symm⟩
  · intro constant x hx
    constructor
    · intro hkeep
      rcases (observedKeep_spec domain good obs x).mp hkeep with ⟨y, hy, hg, hobs⟩
      exact (constant y hy x hx hobs).mp hg
    · exact observedKeep_preserves domain good obs x hx

def buildIndexCounted {α β : Type} (domain : List α) (good : α → Bool)
    (obs : α → β) : List β × Nat :=
  let filtered := Cost.countedFilter good domain
  (filtered.1.map obs, filtered.2)

theorem buildIndexCounted_spec {α β : Type} (domain : List α)
    (good : α → Bool) (obs : α → β) :
    buildIndexCounted domain good obs =
      (observedIndex domain good obs, domain.length) := by
  simp [buildIndexCounted, Cost.countedFilter_spec, observedIndex]

theorem observedIndex_length_bound {α β : Type} (domain : List α)
    (good : α → Bool) (obs : α → β) :
    (observedIndex domain good obs).length ≤ domain.length := by
  simpa [observedIndex] using List.length_filter_le good domain

def lookupCounted {β : Type} [DecidableEq β] (key : β) : List β → Bool × Nat
  | [] => (false, 0)
  | y :: ys =>
      if key = y then (true, 1)
      else let r := lookupCounted key ys
           (r.1, r.2 + 1)

theorem lookupCounted_result {β : Type} [DecidableEq β] (key : β) (index : List β) :
    (lookupCounted key index).1 = decide (key ∈ index) := by
  induction index with
  | nil => simp [lookupCounted]
  | cons y ys ih =>
    by_cases h : key = y
    · simp [lookupCounted, h]
    · simp [lookupCounted, h, ih]

theorem lookupCounted_work_bound {β : Type} [DecidableEq β]
    (key : β) (index : List β) :
    (lookupCounted key index).2 ≤ index.length := by
  induction index with
  | nil => simp [lookupCounted]
  | cons y ys ih =>
    by_cases h : key = y
    · simp [lookupCounted, h]
    · simpa [lookupCounted, h] using Nat.succ_le_succ ih

theorem indexed_lookup_correct {α β : Type} [DecidableEq β]
    (domain : List α) (good : α → Bool) (obs : α → β) (key : β) :
    (lookupCounted key (observedIndex domain good obs)).1 =
      acceptsKey domain good obs key := by
  exact lookupCounted_result key (observedIndex domain good obs)

theorem indexed_lookup_work_bound {α β : Type} [DecidableEq β]
    (domain : List α) (good : α → Bool) (obs : α → β) (key : β) :
    (lookupCounted key (observedIndex domain good obs)).2 ≤ domain.length := by
  exact Nat.le_trans (lookupCounted_work_bound key (observedIndex domain good obs))
    (observedIndex_length_bound domain good obs)

/- `Rectangular` means every independently valid left and right observation
   pair has a single compatible valid witness. It is exactly the condition
   under which two marginal indices lose no information versus their joint. -/
def Rectangular {α β γ : Type} (domain : List α) (good : α → Bool)
    (left : α → β) (right : α → γ) : Prop :=
  ∀ y, y ∈ domain → good y = true →
    ∀ z, z ∈ domain → good z = true →
      ∃ w, w ∈ domain ∧ good w = true ∧ left w = left y ∧ right w = right z

theorem joint_key_implies_separate {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (domain : List α) (good : α → Bool) (left : α → β) (right : α → γ)
    (u : β) (v : γ) :
    acceptsKey domain good (fun x => (left x, right x)) (u, v) = true →
      acceptsKey domain good left u = true ∧ acceptsKey domain good right v = true := by
  intro h
  rcases (acceptsKey_spec domain good _ (u, v)).mp h with ⟨w, hw, hg, heq⟩
  exact ⟨(acceptsKey_spec domain good left u).mpr
    ⟨w, hw, hg, congrArg Prod.fst heq⟩,
    (acceptsKey_spec domain good right v).mpr
    ⟨w, hw, hg, congrArg Prod.snd heq⟩⟩

theorem separate_eq_joint_iff_rectangular {α β γ : Type}
    [DecidableEq β] [DecidableEq γ] (domain : List α) (good : α → Bool)
    (left : α → β) (right : α → γ) :
    (∀ u v, acceptsKey domain good (fun x => (left x, right x)) (u, v) = true ↔
      acceptsKey domain good left u = true ∧ acceptsKey domain good right v = true) ↔
      Rectangular domain good left right := by
  constructor
  · intro exactness y hy hgy z hz hgz
    have hl := (acceptsKey_spec domain good left (left y)).mpr ⟨y, hy, hgy, rfl⟩
    have hr := (acceptsKey_spec domain good right (right z)).mpr ⟨z, hz, hgz, rfl⟩
    have hj := (exactness (left y) (right z)).mpr ⟨hl, hr⟩
    rcases (acceptsKey_spec domain good _ _).mp hj with ⟨w, hw, hgw, heq⟩
    exact ⟨w, hw, hgw, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · intro rectangle u v
    constructor
    · exact joint_key_implies_separate domain good left right u v
    · rintro ⟨hl, hr⟩
      rcases (acceptsKey_spec domain good left u).mp hl with ⟨y, hy, hgy, hyl⟩
      rcases (acceptsKey_spec domain good right v).mp hr with ⟨z, hz, hgz, hzr⟩
      rcases rectangle y hy hgy z hz hgz with ⟨w, hw, hgw, hwl, hwr⟩
      apply (acceptsKey_spec domain good _ (u, v)).mpr
      exact ⟨w, hw, hgw, Prod.ext (hwl.trans hyl) (hwr.trans hzr)⟩

theorem finite_separate_joint_counterexample :
    let domain : List (Bool × Bool) := [(false, true), (true, false)]
    acceptsKey domain (fun _ => true) Prod.fst false = true ∧
    acceptsKey domain (fun _ => true) Prod.snd false = true ∧
    acceptsKey domain (fun _ => true) (fun x => (x.1, x.2)) (false, false) = false := by
  decide

def transcript {α : Type} (queries : List α) (oracle : α → Bool) : List Bool :=
  queries.map oracle

def pointOracle {α : Type} [DecidableEq α] (hidden : α) (x : α) : Bool :=
  decide (x = hidden)

theorem unqueried_point_same_transcript {α : Type} [DecidableEq α]
    (queries : List α) (hidden : α) (unqueried : hidden ∉ queries) :
    transcript queries (pointOracle hidden) = transcript queries (fun _ => false) := by
  apply List.map_congr_left
  intro x hx
  have hne : x ≠ hidden := by
    intro h
    exact unqueried (h ▸ hx)
  simp [pointOracle, hne]

def SoundAbsence {α : Type} (domain queries : List α)
    (certify : List Bool → Bool) : Prop :=
  ∀ oracle : α → Bool, certify (transcript queries oracle) = true →
    ∀ x, x ∈ domain → oracle x = false

theorem unqueried_point_prevents_absence_certificate {α : Type} [DecidableEq α]
    (domain queries : List α) (certify : List Bool → Bool)
    (sound : SoundAbsence domain queries certify) (hidden : α)
    (inside : hidden ∈ domain) (unqueried : hidden ∉ queries) :
    certify (transcript queries (fun _ => false)) ≠ true := by
  intro accepted
  have same := unqueried_point_same_transcript queries hidden unqueried
  have acceptedPoint : certify (transcript queries (pointOracle hidden)) = true := by
    rw [same]
    exact accepted
  have impossible := sound (pointOracle hidden) acceptedPoint hidden inside
  simp [pointOracle] at impossible

theorem sound_absence_requires_query_coverage {α : Type} [DecidableEq α]
    (domain queries : List α) (certify : List Bool → Bool)
    (sound : SoundAbsence domain queries certify)
    (accepted : certify (transcript queries (fun _ => false)) = true) :
    ∀ x, x ∈ domain → x ∈ queries := by
  intro x hx
  by_cases queried : x ∈ queries
  · exact queried
  · exact False.elim (unqueried_point_prevents_absence_certificate
      domain queries certify sound x hx queried accepted)

def noTrueAnswers (answers : List Bool) : Bool :=
  answers.all (fun answer => !answer)

theorem noTrueAnswers_spec {α : Type} (queries : List α) (oracle : α → Bool) :
    noTrueAnswers (transcript queries oracle) = true ↔
      ∀ x, x ∈ queries → oracle x = false := by
  simp [noTrueAnswers, transcript]

theorem covering_queries_certify_absence {α : Type} (domain queries : List α)
    (covers : ∀ x, x ∈ domain → x ∈ queries) :
    SoundAbsence domain queries noTrueAnswers := by
  intro oracle accepted x hx
  exact (noTrueAnswers_spec queries oracle).mp accepted x (covers x hx)

theorem absence_certificate_exists_iff_query_coverage {α : Type} [DecidableEq α]
    (domain queries : List α) :
    (∃ certify : List Bool → Bool, SoundAbsence domain queries certify ∧
      certify (transcript queries (fun _ => false)) = true) ↔
      (∀ x, x ∈ domain → x ∈ queries) := by
  constructor
  · rintro ⟨certify, sound, accepted⟩
    exact sound_absence_requires_query_coverage domain queries certify sound accepted
  · intro covers
    exact ⟨noTrueAnswers, covering_queries_certify_absence domain queries covers,
      (noTrueAnswers_spec queries (fun _ => false)).mpr (by intro x hx; rfl)⟩

end CertifiedSieve.Observation

#print axioms CertifiedSieve.Observation.mem_observedIndex
#print axioms CertifiedSieve.Observation.acceptsKey_spec
#print axioms CertifiedSieve.Observation.observedKeep_spec
#print axioms CertifiedSieve.Observation.observedKeep_realizes_bestObserved
#print axioms CertifiedSieve.Observation.observedKeep_preserves
#print axioms CertifiedSieve.Observation.observedKeep_strongest
#print axioms CertifiedSieve.Observation.observedKeep_exact_iff_fiber_constant
#print axioms CertifiedSieve.Observation.buildIndexCounted_spec
#print axioms CertifiedSieve.Observation.observedIndex_length_bound
#print axioms CertifiedSieve.Observation.lookupCounted_result
#print axioms CertifiedSieve.Observation.lookupCounted_work_bound
#print axioms CertifiedSieve.Observation.indexed_lookup_correct
#print axioms CertifiedSieve.Observation.indexed_lookup_work_bound
#print axioms CertifiedSieve.Observation.joint_key_implies_separate
#print axioms CertifiedSieve.Observation.separate_eq_joint_iff_rectangular
#print axioms CertifiedSieve.Observation.finite_separate_joint_counterexample
#print axioms CertifiedSieve.Observation.unqueried_point_same_transcript
#print axioms CertifiedSieve.Observation.unqueried_point_prevents_absence_certificate
#print axioms CertifiedSieve.Observation.sound_absence_requires_query_coverage
#print axioms CertifiedSieve.Observation.noTrueAnswers_spec
#print axioms CertifiedSieve.Observation.covering_queries_certify_absence
#print axioms CertifiedSieve.Observation.absence_certificate_exists_iff_query_coverage

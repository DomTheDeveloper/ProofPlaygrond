import Sieve.Observation

/-!
# A tight adaptive query bound for exact absence

This is a finite deterministic decision-tree model for arbitrary Boolean
oracles. A query costs one invocation; arithmetic, tree construction, and
memory are not counted. The result does not impose an arithmetic lower bound.
-/

namespace CertifiedSieve.DecisionTree

inductive Tree (α : Type) where
  | answer : Bool → Tree α
  | query : α → Tree α → Tree α → Tree α

def execute {α : Type} : Tree α → (α → Bool) → Bool × List α
  | .answer answer, _ => (answer, [])
  | .query x onFalse onTrue, oracle =>
      let rest := if oracle x then execute onTrue oracle else execute onFalse oracle
      (rest.1, x :: rest.2)

def depth {α : Type} : Tree α → Nat
  | .answer _ => 0
  | .query _ onFalse onTrue => 1 + max (depth onFalse) (depth onTrue)

theorem trace_length_le_depth {α : Type} (tree : Tree α) (oracle : α → Bool) :
    (execute tree oracle).2.length ≤ depth tree := by
  induction tree with
  | answer answer => simp [execute, depth]
  | query x onFalse onTrue ihFalse ihTrue =>
    have hf := Nat.le_max_left (depth onFalse) (depth onTrue)
    have ht := Nat.le_max_right (depth onFalse) (depth onTrue)
    cases h : oracle x <;> simp [execute, depth, h] <;> omega

/-- Agreement on the actual adaptive trace determines the entire execution. -/
theorem execute_eq_of_agree_on_trace {α : Type} (tree : Tree α)
    (left right : α → Bool)
    (agree : ∀ x, x ∈ (execute tree left).2 → left x = right x) :
    execute tree left = execute tree right := by
  induction tree with
  | answer answer => rfl
  | query x onFalse onTrue ihFalse ihTrue =>
    have head : left x = right x := agree x (by cases h : left x <;> simp [execute, h])
    cases hl : left x with
    | false =>
      have hr : right x = false := head.symm.trans hl
      have tail : ∀ y, y ∈ (execute onFalse left).2 → left y = right y := by
        intro y hy
        exact agree y (by simp [execute, hl, hy])
      simp [execute, hl, hr, ihFalse tail]
    | true =>
      have hr : right x = true := head.symm.trans hl
      have tail : ∀ y, y ∈ (execute onTrue left).2 → left y = right y := by
        intro y hy
        exact agree y (by simp [execute, hl, hy])
      simp [execute, hl, hr, ihTrue tail]

theorem unqueried_point_same_execution {α : Type} [DecidableEq α]
    (tree : Tree α) (hidden : α)
    (unqueried : hidden ∉ (execute tree (fun _ => false)).2) :
    execute tree (fun _ => false) = execute tree (Observation.pointOracle hidden) := by
  apply execute_eq_of_agree_on_trace
  intro x hx
  have different : x ≠ hidden := by
    intro same
    exact unqueried (same ▸ hx)
  simp [Observation.pointOracle, different]

def SoundAbsence {α : Type} (domain : List α) (tree : Tree α) : Prop :=
  ∀ oracle : α → Bool, (execute tree oracle).1 = true →
    ∀ x, x ∈ domain → oracle x = false

theorem sound_absence_covers_zero_trace {α : Type} [DecidableEq α]
    (domain : List α) (tree : Tree α) (sound : SoundAbsence domain tree)
    (acceptsZero : (execute tree (fun _ => false)).1 = true) :
    ∀ x, x ∈ domain → x ∈ (execute tree (fun _ => false)).2 := by
  intro x hx
  by_cases queried : x ∈ (execute tree (fun _ => false)).2
  · exact queried
  · have same := unqueried_point_same_execution tree x queried
    have acceptsPoint : (execute tree (Observation.pointOracle x)).1 = true := by
      rw [← same]
      exact acceptsZero
    have impossible := sound (Observation.pointOracle x) acceptsPoint x hx
    simp [Observation.pointOracle] at impossible

theorem nodup_coverage_length {α : Type} [DecidableEq α]
    (domain queries : List α) (distinct : domain.Nodup)
    (covers : ∀ x, x ∈ domain → x ∈ queries) : domain.length ≤ queries.length := by
  induction domain generalizing queries with
  | nil => simp
  | cons x xs ih =>
    have nd := List.nodup_cons.mp distinct
    have member : x ∈ queries := covers x (by simp)
    have tail : ∀ y, y ∈ xs → y ∈ queries.erase x := by
      intro y hy
      have different : y ≠ x := by
        intro same
        exact nd.1 (same ▸ hy)
      exact (List.mem_erase_of_ne different).mpr (covers y (by simp [hy]))
    have shorter := ih (queries.erase x) nd.2 tail
    have erased := List.length_erase_of_mem member
    have positive : 0 < queries.length := by
      rcases List.mem_iff_append.mp member with ⟨before, after, rfl⟩
      simp only [List.length_append, List.length_cons]
      omega
    simp only [List.length_cons]
    omega

theorem adaptive_absence_query_lower_bound {α : Type} [DecidableEq α]
    (domain : List α) (distinct : domain.Nodup) (tree : Tree α)
    (sound : SoundAbsence domain tree)
    (acceptsZero : (execute tree (fun _ => false)).1 = true) :
    domain.length ≤ (execute tree (fun _ => false)).2.length := by
  exact nodup_coverage_length domain _ distinct
    (sound_absence_covers_zero_trace domain tree sound acceptsZero)

theorem adaptive_absence_depth_lower_bound {α : Type} [DecidableEq α]
    (domain : List α) (distinct : domain.Nodup) (tree : Tree α)
    (sound : SoundAbsence domain tree)
    (acceptsZero : (execute tree (fun _ => false)).1 = true) :
    domain.length ≤ depth tree := by
  exact Nat.le_trans (adaptive_absence_query_lower_bound domain distinct tree sound acceptsZero)
    (trace_length_le_depth tree (fun _ => false))

def scanAbsence {α : Type} : List α → Tree α
  | [] => .answer true
  | x :: xs => .query x (scanAbsence xs) (.answer false)

theorem scanAbsence_spec {α : Type} (domain : List α) (oracle : α → Bool) :
    (execute (scanAbsence domain) oracle).1 = true ↔
      ∀ x, x ∈ domain → oracle x = false := by
  induction domain with
  | nil => simp [scanAbsence, execute]
  | cons x xs ih =>
    cases hx : oracle x <;> simp [scanAbsence, execute, hx, ih]

theorem scanAbsence_sound {α : Type} (domain : List α) :
    SoundAbsence domain (scanAbsence domain) := by
  intro oracle accepted
  exact (scanAbsence_spec domain oracle).mp accepted

theorem scanAbsence_zero_execution {α : Type} (domain : List α) :
    execute (scanAbsence domain) (fun _ => false) = (true, domain) := by
  induction domain with
  | nil => rfl
  | cons x xs ih => simp [scanAbsence, execute, ih]

theorem scanAbsence_depth {α : Type} (domain : List α) :
    depth (scanAbsence domain) = domain.length := by
  induction domain with
  | nil => rfl
  | cons x xs ih => simp [scanAbsence, depth, ih, Nat.add_comm]

theorem scanAbsence_query_bound {α : Type} (domain : List α) (oracle : α → Bool) :
    (execute (scanAbsence domain) oracle).2.length ≤ domain.length := by
  rw [← scanAbsence_depth domain]
  exact trace_length_le_depth (scanAbsence domain) oracle

theorem scanAbsence_worst_case_optimal {α : Type} [DecidableEq α]
    (domain : List α) (distinct : domain.Nodup) (tree : Tree α)
    (sound : SoundAbsence domain tree)
    (acceptsZero : (execute tree (fun _ => false)).1 = true) :
    (execute (scanAbsence domain) (fun _ => false)).2.length ≤
      (execute tree (fun _ => false)).2.length := by
  rw [scanAbsence_zero_execution]
  exact adaptive_absence_query_lower_bound domain distinct tree sound acceptsZero

end CertifiedSieve.DecisionTree

#print axioms CertifiedSieve.DecisionTree.trace_length_le_depth
#print axioms CertifiedSieve.DecisionTree.execute_eq_of_agree_on_trace
#print axioms CertifiedSieve.DecisionTree.unqueried_point_same_execution
#print axioms CertifiedSieve.DecisionTree.sound_absence_covers_zero_trace
#print axioms CertifiedSieve.DecisionTree.nodup_coverage_length
#print axioms CertifiedSieve.DecisionTree.adaptive_absence_query_lower_bound
#print axioms CertifiedSieve.DecisionTree.adaptive_absence_depth_lower_bound
#print axioms CertifiedSieve.DecisionTree.scanAbsence_spec
#print axioms CertifiedSieve.DecisionTree.scanAbsence_sound
#print axioms CertifiedSieve.DecisionTree.scanAbsence_zero_execution
#print axioms CertifiedSieve.DecisionTree.scanAbsence_depth
#print axioms CertifiedSieve.DecisionTree.scanAbsence_query_bound
#print axioms CertifiedSieve.DecisionTree.scanAbsence_worst_case_optimal

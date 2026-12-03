import Sieve.Order
import Sieve.Bridge

/-!
# Globally optimal finite scheduling by exhaustive enumeration

This is an executable reference scheduler, not an efficient universal scheduler.
It enumerates n! positional permutations (including repeats for equal labels),
scores every one, and keeps a minimum. Its certificate quantifies over every
permutation, with enumeration completeness proved here. Declared weighted
predicate calls spent on scoring are counted separately from score-call count;
enumeration, comparisons, allocation, and machine bit time remain uncharged.
-/

namespace CertifiedSieve.Schedule

def insertEvery {ι : Type} (a : ι) : List ι → List (List ι)
  | [] => [[a]]
  | b :: bs => (a :: b :: bs) :: (insertEvery a bs).map (List.cons b)

def permutations {ι : Type} : List ι → List (List ι)
  | [] => [[]]
  | a :: rest => (permutations rest).flatMap (insertEvery a)

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem insertEvery_length {ι : Type} (a : ι) (xs : List ι) :
    (insertEvery a xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [insertEvery, ih]

theorem mem_insertEvery_perm {ι : Type} (a : ι) (xs ys : List ι)
    (h : ys ∈ insertEvery a xs) : ys.Perm (a :: xs) := by
  induction xs generalizing ys with
  | nil => simpa [insertEvery] using h
  | cons b bs ih =>
    simp only [insertEvery, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨zs, hz, rfl⟩
    · exact List.Perm.refl _
    · exact ((ih zs hz).cons b).trans (List.Perm.swap a b bs)

theorem self_mem_insertEvery_erase {ι : Type} [DecidableEq ι]
    (a : ι) (xs : List ι) (h : a ∈ xs) : xs ∈ insertEvery a (xs.erase a) := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    by_cases hab : b = a
    · subst b
      cases bs <;> simp [insertEvery]
    · have ht : a ∈ bs := by simpa [List.mem_cons, Ne.symm hab] using h
      have he : (b :: bs).erase a = b :: bs.erase a := by simp [List.erase_cons, hab]
      rw [he]
      simp only [insertEvery, List.mem_cons, List.mem_map]
      exact Or.inr ⟨bs, ih ht, rfl⟩

theorem mem_permutations_iff {ι : Type} (xs ys : List ι) :
    ys ∈ permutations xs ↔ ys.Perm xs := by
  classical
  induction xs generalizing ys with
  | nil => simp [permutations]
  | cons a rest ih =>
    constructor
    · intro h
      obtain ⟨zs, hz, hy⟩ := List.mem_flatMap.mp h
      exact (mem_insertEvery_perm a zs ys hy).trans (((ih zs).mp hz).cons a)
    · intro h
      have hp := List.cons_perm_iff_perm_erase.mp h.symm
      apply List.mem_flatMap.mpr
      exact ⟨ys.erase a, (ih _).mpr hp.2.symm, self_mem_insertEvery_erase a ys hp.1⟩

theorem permutations_contains_self {ι : Type} (xs : List ι) :
    xs ∈ permutations xs := (mem_permutations_iff xs xs).mpr (List.Perm.refl _)

theorem flatMap_length_constant {α β : Type} (f : α → List β)
    (xs : List α) (n : Nat) (h : ∀ x, x ∈ xs → (f x).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y, y ∈ xs → (f y).length = n := by
      intro y hy
      exact h y (by simp [hy])
    simp [List.flatMap_cons, hx, ih ht, Nat.add_mul, Nat.add_comm]

theorem permutations_length {ι : Type} (xs : List ι) :
    (permutations xs).length = factorial xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have lengths : ∀ ys, ys ∈ permutations rest →
        (insertEvery a ys).length = rest.length + 1 := by
      intro ys hy
      rw [insertEvery_length, ((mem_permutations_iff rest ys).mp hy).length_eq]
    rw [permutations, flatMap_length_constant (insertEvery a) _ _ lengths, ih]
    simp [factorial, Nat.mul_comm]

structure Result (ι : Type) where
  order : List ι
  cost : Nat
  scoreCalls : Nat
  scoringWork : Nat
  deriving Repr

/-- A cached minimum scan, charging one score invocation per new candidate. -/
def scanMin {ι : Type} (score : List ι → Nat)
    (best : List ι × Nat) : List (List ι) → Result ι
  | [] => ⟨best.1, best.2, 0, 0⟩
  | order :: rest =>
      let value := score order
      let next := if value < best.2 then (order, value) else best
      let r := scanMin score next rest
      ⟨r.order, r.cost, r.scoreCalls + 1, r.scoringWork + value⟩

theorem scanMin_spec {ι : Type} (score : List ι → Nat)
    (best : List ι × Nat) (orders : List (List ι))
    (faithful : best.2 = score best.1) :
    let r := scanMin score best orders
    (r.order = best.1 ∨ r.order ∈ orders) ∧
    r.cost = score r.order ∧ r.cost ≤ best.2 ∧
    (∀ order, order ∈ orders → r.cost ≤ score order) ∧
    r.scoreCalls = orders.length ∧ r.scoringWork = (orders.map score).sum := by
  induction orders generalizing best with
  | nil => simp [scanMin, faithful]
  | cons order rest ih =>
    by_cases better : score order < best.2
    · have h := ih (order, score order) rfl
      simp only [scanMin, better, ↓reduceIte]
      refine ⟨?_, h.2.1, ?_, ?_, ?_, ?_⟩
      · rcases h.1 with heq | hmem
        · exact Or.inr (by simp [heq])
        · exact Or.inr (by simp [hmem])
      · exact Nat.le_trans h.2.2.1 (Nat.le_of_lt better)
      · intro other hother
        rcases List.mem_cons.mp hother with rfl | hr
        · exact h.2.2.1
        · exact h.2.2.2.1 other hr
      · simp [h.2.2.2.2.1]
      · simp [h.2.2.2.2.2, Nat.add_comm]
    · have h := ih best faithful
      simp only [scanMin, better, ↓reduceIte]
      refine ⟨?_, h.2.1, h.2.2.1, ?_, ?_, ?_⟩
      · rcases h.1 with heq | hmem
        · exact Or.inl heq
        · exact Or.inr (by simp [hmem])
      · intro other hother
        rcases List.mem_cons.mp hother with rfl | hr
        · exact Nat.le_trans h.2.2.1 (Nat.le_of_not_gt better)
        · exact h.2.2.2.1 other hr
      · simp [h.2.2.2.2.1]
      · simp [h.2.2.2.2.2, Nat.add_comm]

/-- Score the original order once, then every enumerated positional permutation. -/
def chooseScore {ι : Type} (score : List ι → Nat) (tests : List ι) : Result ι :=
  let initial := score tests
  let r := scanMin score (tests, initial) (permutations tests)
  ⟨r.order, r.cost, r.scoreCalls + 1, r.scoringWork + initial⟩

theorem chooseScore_certificate {ι : Type} (score : List ι → Nat) (tests : List ι) :
    let r := chooseScore score tests
    r.order.Perm tests ∧ r.cost = score r.order ∧
    (∀ other, other.Perm tests → r.cost ≤ score other) ∧
    r.scoreCalls = factorial tests.length + 1 ∧
    r.scoringWork = score tests + ((permutations tests).map score).sum := by
  have h := scanMin_spec score (tests, score tests) (permutations tests) rfl
  simp only [chooseScore]
  refine ⟨?_, h.2.1, ?_, ?_, ?_⟩
  · rcases h.1 with heq | hmem
    · rw [heq]
    · exact (mem_permutations_iff tests _).mp hmem
  · intro other hp
    exact h.2.2.2.1 other ((mem_permutations_iff tests other).mpr hp)
  · rw [h.2.2.2.2.1, permutations_length]
  · rw [h.2.2.2.2.2, Nat.add_comm]

theorem chooseScore_never_worse {ι : Type} (score : List ι → Nat) (tests : List ι) :
    (chooseScore score tests).cost ≤ score tests :=
  (chooseScore_certificate score tests).2.2.1 tests (List.Perm.refl _)

def weightedTests {α ι : Type} (eval : ι → α → Bool)
    (weight : ι → Nat) (labels : List ι) : List (Order.WeightedTest α) :=
  labels.map (fun label => (eval label, weight label))

def runLabels {α ι : Type} (eval : ι → α → Bool)
    (weight : ι → Nat) (labels : List ι) (xs : List α) : List α × Nat :=
  Order.weightedPipeline (weightedTests eval weight labels) xs

def choose {α ι : Type} (eval : ι → α → Bool)
    (weight : ι → Nat) (labels : List ι) (xs : List α) : Result ι :=
  chooseScore (fun order => (runLabels eval weight order xs).2) labels

theorem weighted_output_eq_pipeline {α : Type}
    (tests : List (Order.WeightedTest α)) (xs : List α) :
    (Order.weightedPipeline tests xs).1 =
      (Cost.pipeline (tests.map Prod.fst) xs).1 := by
  induction tests generalizing xs with
  | nil => rfl
  | cons test rest ih =>
    rcases test with ⟨p, w⟩
    simp [Order.weightedPipeline, Cost.pipeline_cons, ih]

theorem runLabels_result {α ι : Type} (eval : ι → α → Bool)
    (weight : ι → Nat) (labels : List ι) (xs : List α) :
    (runLabels eval weight labels xs).1 = CertifiedSieve.run (labels.map eval) xs := by
  rw [runLabels, weighted_output_eq_pipeline, Bridge.pipeline_result_eq_run]
  simp only [weightedTests, List.map_map]
  rfl

theorem choose_permutation {α ι : Type} (eval : ι → α → Bool)
    (weight : ι → Nat) (labels : List ι) (xs : List α) :
    (choose eval weight labels xs).order.Perm labels :=
  (chooseScore_certificate _ labels).1

theorem choose_cost_faithful {α ι : Type} (eval : ι → α → Bool)
    (weight : ι → Nat) (labels : List ι) (xs : List α) :
    (choose eval weight labels xs).cost =
      (runLabels eval weight (choose eval weight labels xs).order xs).2 :=
  (chooseScore_certificate _ labels).2.1

theorem choose_globally_optimal {α ι : Type} (eval : ι → α → Bool)
    (weight : ι → Nat) (labels : List ι) (xs : List α)
    (other : List ι) (permuted : other.Perm labels) :
    (choose eval weight labels xs).cost ≤ (runLabels eval weight other xs).2 :=
  (chooseScore_certificate _ labels).2.2.1 other permuted

theorem choose_same_survivors {α ι : Type} (eval : ι → α → Bool)
    (weight : ι → Nat) (labels : List ι) (xs : List α) :
    (runLabels eval weight (choose eval weight labels xs).order xs).1 =
      (runLabels eval weight labels xs).1 := by
  rw [runLabels_result, runLabels_result]
  exact permutation_invariant ((choose_permutation eval weight labels xs).map eval) xs

theorem choose_score_calls {α ι : Type} (eval : ι → α → Bool)
    (weight : ι → Nat) (labels : List ι) (xs : List α) :
    (choose eval weight labels xs).scoreCalls = factorial labels.length + 1 :=
  (chooseScore_certificate _ labels).2.2.2.1

theorem choose_scoring_work {α ι : Type} (eval : ι → α → Bool)
    (weight : ι → Nat) (labels : List ι) (xs : List α) :
    (choose eval weight labels xs).scoringWork =
      (runLabels eval weight labels xs).2 +
      ((permutations labels).map (fun order => (runLabels eval weight order xs).2)).sum :=
  (chooseScore_certificate _ labels).2.2.2.2

theorem choose_planning_includes_baseline {α ι : Type} (eval : ι → α → Bool)
    (weight : ι → Nat) (labels : List ι) (xs : List α) :
    (runLabels eval weight labels xs).2 ≤ (choose eval weight labels xs).scoringWork := by
  rw [choose_scoring_work]
  exact Nat.le_add_right _ _

def exampleEval (label x : Nat) : Bool :=
  if label = 0 then Order.commonA x
  else if label = 1 then Order.commonB x
  else Order.commonC x

theorem exhaustive_schedule_improves_greedy :
    let r := choose exampleEval (fun _ => 1) [0, 1, 2] (List.range 11)
    r.order = [1, 2, 0] ∧ r.cost = 18 ∧ r.scoreCalls = 7 ∧ r.scoringWork = 133 ∧
    runLabels exampleEval (fun _ => 1) r.order (List.range 11) = ([10], 18) ∧
    runLabels exampleEval (fun _ => 1) [0, 1, 2] (List.range 11) = ([10], 19) := by
  decide

theorem repeated_labels_are_counted_positionally :
    permutations [0, 0] = [[0, 0], [0, 0]] ∧
    (choose exampleEval (fun _ => 1) [] []).scoreCalls = 2 := by
  decide

end CertifiedSieve.Schedule

#print axioms CertifiedSieve.Schedule.insertEvery_length
#print axioms CertifiedSieve.Schedule.mem_insertEvery_perm
#print axioms CertifiedSieve.Schedule.self_mem_insertEvery_erase
#print axioms CertifiedSieve.Schedule.mem_permutations_iff
#print axioms CertifiedSieve.Schedule.permutations_contains_self
#print axioms CertifiedSieve.Schedule.flatMap_length_constant
#print axioms CertifiedSieve.Schedule.permutations_length
#print axioms CertifiedSieve.Schedule.scanMin_spec
#print axioms CertifiedSieve.Schedule.chooseScore_certificate
#print axioms CertifiedSieve.Schedule.chooseScore_never_worse
#print axioms CertifiedSieve.Schedule.weighted_output_eq_pipeline
#print axioms CertifiedSieve.Schedule.runLabels_result
#print axioms CertifiedSieve.Schedule.choose_permutation
#print axioms CertifiedSieve.Schedule.choose_cost_faithful
#print axioms CertifiedSieve.Schedule.choose_globally_optimal
#print axioms CertifiedSieve.Schedule.choose_same_survivors
#print axioms CertifiedSieve.Schedule.choose_score_calls
#print axioms CertifiedSieve.Schedule.choose_scoring_work
#print axioms CertifiedSieve.Schedule.choose_planning_includes_baseline
#print axioms CertifiedSieve.Schedule.exhaustive_schedule_improves_greedy
#print axioms CertifiedSieve.Schedule.repeated_labels_are_counted_positionally

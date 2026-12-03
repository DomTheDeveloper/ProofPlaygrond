import Sieve.Cost

/-!
# Certified order comparisons for finite filters

The weighted model charges a fixed declared natural-number weight for each
predicate invocation. No assertion identifies these weights with bit time.
The exchange criterion is exact on the current candidate list and allows an
arbitrary suffix. Correlations prevent a locally most-rejecting choice from
being a globally optimal ordering, as the finite counterexample demonstrates.
-/

namespace CertifiedSieve.Order

abbrev WeightedTest (α : Type) := (α → Bool) × Nat

def weightedPipeline {α : Type} : List (WeightedTest α) → List α → List α × Nat
  | [], xs => (xs, 0)
  | (p, c) :: ps, xs =>
      let rest := weightedPipeline ps (xs.filter p)
      (rest.1, c * xs.length + rest.2)

theorem filter_commute {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter p).filter q = (xs.filter q).filter p := by
  simp only [List.filter_filter]
  congr 1
  funext x
  exact Bool.and_comm _ _

theorem filter_length_partition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, List.filter_cons] at * <;> omega

theorem weighted_unit_eq_pipeline {α : Type}
    (ps : List (α → Bool)) (xs : List α) :
    weightedPipeline (ps.map (fun p => (p, 1))) xs = Cost.pipeline ps xs := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, weightedPipeline, Cost.pipeline_cons, ih,
      Nat.one_mul]

theorem weighted_append {α : Type}
    (left right : List (WeightedTest α)) (xs : List α) :
    weightedPipeline (left ++ right) xs =
      ((weightedPipeline right (weightedPipeline left xs).1).1,
       (weightedPipeline left xs).2 +
         (weightedPipeline right (weightedPipeline left xs).1).2) := by
  induction left generalizing xs with
  | nil => simp [weightedPipeline]
  | cons pc left ih =>
    rcases pc with ⟨p, c⟩
    simp [weightedPipeline, ih, Nat.add_assoc]

theorem weighted_swap_same_survivors {α : Type}
    (p q : α → Bool) (cp cq : Nat)
    (rest : List (WeightedTest α)) (xs : List α) :
    (weightedPipeline ((p, cp) :: (q, cq) :: rest) xs).1 =
      (weightedPipeline ((q, cq) :: (p, cp) :: rest) xs).1 := by
  simp only [weightedPipeline]
  rw [filter_commute p q xs]

theorem weighted_swap_work_le_iff {α : Type}
    (p q : α → Bool) (cp cq : Nat)
    (rest : List (WeightedTest α)) (xs : List α) :
    (weightedPipeline ((p, cp) :: (q, cq) :: rest) xs).2 ≤
      (weightedPipeline ((q, cq) :: (p, cp) :: rest) xs).2 ↔
    cp * xs.length + cq * (xs.filter p).length ≤
      cq * xs.length + cp * (xs.filter q).length := by
  simp only [weightedPipeline]
  rw [filter_commute p q xs]
  omega

theorem weighted_swap_rejections_iff {α : Type}
    (p q : α → Bool) (cp cq : Nat)
    (rest : List (WeightedTest α)) (xs : List α) :
    (weightedPipeline ((p, cp) :: (q, cq) :: rest) xs).2 ≤
      (weightedPipeline ((q, cq) :: (p, cp) :: rest) xs).2 ↔
    cp * (xs.filter (fun x => !(q x))).length ≤
      cq * (xs.filter (fun x => !(p x))).length := by
  rw [weighted_swap_work_le_iff]
  have hp := filter_length_partition p xs
  have hq := filter_length_partition q xs
  have ep : cq * xs.length = cq * (xs.filter p).length +
      cq * (xs.filter (fun x => !(p x))).length := by
    rw [← hp, Nat.mul_add]
  have eq : cp * xs.length = cp * (xs.filter q).length +
      cp * (xs.filter (fun x => !(q x))).length := by
    rw [← hq, Nat.mul_add]
  rw [ep, eq]
  omega

theorem weighted_context_swap_same_survivors {α : Type}
    (before after : List (WeightedTest α))
    (p q : α → Bool) (cp cq : Nat) (xs : List α) :
    (weightedPipeline (before ++ (p, cp) :: (q, cq) :: after) xs).1 =
      (weightedPipeline (before ++ (q, cq) :: (p, cp) :: after) xs).1 := by
  simp only [weighted_append]
  exact weighted_swap_same_survivors p q cp cq after _

theorem weighted_context_swap_work_le_iff {α : Type}
    (before after : List (WeightedTest α))
    (p q : α → Bool) (cp cq : Nat) (xs : List α) :
    (weightedPipeline (before ++ (p, cp) :: (q, cq) :: after) xs).2 ≤
      (weightedPipeline (before ++ (q, cq) :: (p, cp) :: after) xs).2 ↔
    cp * (((weightedPipeline before xs).1).filter (fun x => !(q x))).length ≤
      cq * (((weightedPipeline before xs).1).filter (fun x => !(p x))).length := by
  simp only [weighted_append, Prod.snd, Nat.add_le_add_iff_left]
  exact weighted_swap_rejections_iff p q cp cq after _

theorem unit_swap_same_survivors {α : Type}
    (p q : α → Bool) (rest : List (α → Bool)) (xs : List α) :
    (Cost.pipeline (p :: q :: rest) xs).1 =
      (Cost.pipeline (q :: p :: rest) xs).1 := by
  simp only [Cost.pipeline_cons]
  rw [filter_commute p q xs]

theorem unit_swap_work_le_iff {α : Type}
    (p q : α → Bool) (rest : List (α → Bool)) (xs : List α) :
    (Cost.pipeline (p :: q :: rest) xs).2 ≤
      (Cost.pipeline (q :: p :: rest) xs).2 ↔
    (xs.filter p).length ≤ (xs.filter q).length := by
  simp only [Cost.pipeline_cons]
  rw [filter_commute p q xs]
  omega

def greedyCandidates : List Nat := List.range 10

def greedyA (x : Nat) : Bool := x == 0 || x == 1 || x == 5 || x == 6

def greedyB (x : Nat) : Bool := x < 5

def greedyC (x : Nat) : Bool := 5 ≤ x

theorem greedy_unique_best_first :
    (greedyCandidates.filter greedyA).length = 4 ∧
    (greedyCandidates.filter greedyB).length = 5 ∧
    (greedyCandidates.filter greedyC).length = 5 := by
  decide

theorem greedy_first_is_suboptimal :
    (Cost.pipeline [greedyA, greedyB, greedyC] greedyCandidates).2 = 16 ∧
    (Cost.pipeline [greedyA, greedyC, greedyB] greedyCandidates).2 = 16 ∧
    (Cost.pipeline [greedyB, greedyC, greedyA] greedyCandidates).2 = 15 ∧
    (Cost.pipeline [greedyA, greedyB, greedyC] greedyCandidates).1 = [] ∧
    (Cost.pipeline [greedyA, greedyC, greedyB] greedyCandidates).1 = [] ∧
    (Cost.pipeline [greedyB, greedyC, greedyA] greedyCandidates).1 = [] := by
  decide

theorem greedy_has_no_improving_adjacent_swap :
    (Cost.pipeline [greedyA, greedyB, greedyC] greedyCandidates).2 = 16 ∧
    (Cost.pipeline [greedyB, greedyA, greedyC] greedyCandidates).2 = 17 ∧
    (Cost.pipeline [greedyA, greedyC, greedyB] greedyCandidates).2 = 16 ∧
    (Cost.pipeline [greedyB, greedyC, greedyA] greedyCandidates).2 = 15 := by
  decide

/-! The same obstruction can retain a genuine common survivor. -/

def commonCandidates : List Nat := List.range 11

def commonA (x : Nat) : Bool := greedyA x || x == 10

def commonB (x : Nat) : Bool := greedyB x || x == 10

def commonC (x : Nat) : Bool := greedyC x

theorem common_greedy_unique_best_first :
    (commonCandidates.filter commonA).length = 5 ∧
    (commonCandidates.filter commonB).length = 6 ∧
    (commonCandidates.filter commonC).length = 6 := by
  decide

theorem common_greedy_is_suboptimal :
    (Cost.pipeline [commonA, commonB, commonC] commonCandidates).2 = 19 ∧
    (Cost.pipeline [commonA, commonC, commonB] commonCandidates).2 = 19 ∧
    (Cost.pipeline [commonB, commonC, commonA] commonCandidates).2 = 18 ∧
    (Cost.pipeline [commonA, commonB, commonC] commonCandidates).1 = [10] ∧
    (Cost.pipeline [commonA, commonC, commonB] commonCandidates).1 = [10] ∧
    (Cost.pipeline [commonB, commonC, commonA] commonCandidates).1 = [10] := by
  decide

end CertifiedSieve.Order

#print axioms CertifiedSieve.Order.filter_commute
#print axioms CertifiedSieve.Order.filter_length_partition
#print axioms CertifiedSieve.Order.weighted_unit_eq_pipeline
#print axioms CertifiedSieve.Order.weighted_append
#print axioms CertifiedSieve.Order.weighted_swap_same_survivors
#print axioms CertifiedSieve.Order.weighted_swap_work_le_iff
#print axioms CertifiedSieve.Order.weighted_swap_rejections_iff
#print axioms CertifiedSieve.Order.weighted_context_swap_same_survivors
#print axioms CertifiedSieve.Order.weighted_context_swap_work_le_iff
#print axioms CertifiedSieve.Order.unit_swap_same_survivors
#print axioms CertifiedSieve.Order.unit_swap_work_le_iff
#print axioms CertifiedSieve.Order.greedy_unique_best_first
#print axioms CertifiedSieve.Order.greedy_first_is_suboptimal
#print axioms CertifiedSieve.Order.greedy_has_no_improving_adjacent_swap
#print axioms CertifiedSieve.Order.common_greedy_unique_best_first
#print axioms CertifiedSieve.Order.common_greedy_is_suboptimal

import Std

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
    simp only [List.length_cons, Prod.snd]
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
  simp [pipeline_cons, filter_idempotent]

theorem duplicate_extra_work {α : Type} (p : α → Bool)
    (ps : List (α → Bool)) (xs : List α) :
    (pipeline (p :: p :: ps) xs).2 =
      (pipeline (p :: ps) xs).2 + (xs.filter p).length := by
  simp [pipeline_cons, filter_idempotent, Nat.add_assoc,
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
    | false => simp [hs]
    | true => simp [hs, implied x hs]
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
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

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

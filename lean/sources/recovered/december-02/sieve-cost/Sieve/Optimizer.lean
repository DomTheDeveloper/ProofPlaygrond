import Sieve.Algebra
import Sieve.Cost
import Sieve.Bridge

/-!
# A certified whole-pipeline redundancy compiler

Tests have executable labels. A Boolean checker may report that the tests
already retained imply the next test; only checker soundness is required.
The compiler never tries to decide implication of arbitrary functions.

The exact savings theorem counts predicate invocations of the downstream
pipeline, not compiler work. A separate compiler statistics implementation
counts one checker query per original test. Costs inside a checker and predicate,
list construction, and arithmetic are not machine-time bounds here.
-/

namespace CertifiedSieve.Optimizer

abbrev Satisfies {α ι : Type} (eval : ι → α → Bool)
    (known : List ι) (x : α) : Prop :=
  ∀ label, label ∈ known → eval label x = true

def CheckerSound {α ι : Type} (eval : ι → α → Bool)
    (check : List ι → ι → Bool) : Prop :=
  ∀ known label, check known label = true →
    ∀ x, Satisfies eval known x → eval label x = true

/-- The retained prefix is the only logical context used to remove a test. -/
def optimizeFrom {ι : Type} (check : List ι → ι → Bool)
    (known : List ι) : List ι → List ι
  | [] => []
  | label :: rest =>
      if check known label then optimizeFrom check known rest
      else label :: optimizeFrom check (label :: known) rest

def optimize {ι : Type} (check : List ι → ι → Bool) (tests : List ι) : List ι :=
  optimizeFrom check [] tests

/-- Count calls skipped, evaluated along the retained execution. -/
def savedCalls {α ι : Type} (eval : ι → α → Bool)
    (check : List ι → ι → Bool) (known : List ι) : List ι → List α → Nat
  | [], _ => 0
  | label :: rest, xs =>
      if check known label then
        xs.length + savedCalls eval check known rest xs
      else savedCalls eval check (label :: known) rest (xs.filter (eval label))

theorem filter_eq_self_of_all {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x, x ∈ xs → p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y, y ∈ xs → p y = true := by
      intro y hy
      exact h y (by simp [hy])
    simp [hx, ih ht]

theorem satisfies_after_filter {α ι : Type} (eval : ι → α → Bool)
    (known : List ι) (label : ι) (xs : List α)
    (h : ∀ x, x ∈ xs → Satisfies eval known x) :
    ∀ x, x ∈ xs.filter (eval label) → Satisfies eval (label :: known) x := by
  intro x hx k hk
  have hx' := List.mem_filter.mp hx
  simp only [List.mem_cons] at hk
  rcases hk with rfl | hk
  · exact hx'.2
  · exact h x hx'.1 k hk

/-- Simultaneous semantic preservation and exact call savings for any context. -/
theorem optimizeFrom_certificate {α ι : Type} (eval : ι → α → Bool)
    (check : List ι → ι → Bool) (sound : CheckerSound eval check)
    (known tests : List ι) (xs : List α)
    (valid : ∀ x, x ∈ xs → Satisfies eval known x) :
    (Cost.pipeline ((optimizeFrom check known tests).map eval) xs).1 =
      (Cost.pipeline (tests.map eval) xs).1 ∧
    (Cost.pipeline (tests.map eval) xs).2 =
      (Cost.pipeline ((optimizeFrom check known tests).map eval) xs).2 +
        savedCalls eval check known tests xs := by
  induction tests generalizing known xs with
  | nil => simp [optimizeFrom, savedCalls, Cost.pipeline]
  | cons label rest ih =>
    cases hc : check known label with
    | false =>
      have ht := ih (label :: known) (xs.filter (eval label))
        (satisfies_after_filter eval known label xs valid)
      simpa [optimizeFrom, savedCalls, hc, Cost.pipeline_cons, Nat.add_assoc]
        using And.intro ht.1 (congrArg (fun n => xs.length + n) ht.2)
    | true =>
      have hall : ∀ x, x ∈ xs → eval label x = true := by
        intro x hx
        exact sound known label hc x (valid x hx)
      have hf := filter_eq_self_of_all (eval label) xs hall
      have ht := ih known xs valid
      simp only [optimizeFrom, hc, Bool.true_eq, ↓reduceIte, List.map_cons,
        Cost.pipeline_cons, Prod.fst, Prod.snd, hf, savedCalls]
      constructor
      · exact ht.1
      · rw [ht.2]
        simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem optimize_certificate {α ι : Type} (eval : ι → α → Bool)
    (check : List ι → ι → Bool) (sound : CheckerSound eval check)
    (tests : List ι) (xs : List α) :
    (Cost.pipeline ((optimize check tests).map eval) xs).1 =
      (Cost.pipeline (tests.map eval) xs).1 ∧
    (Cost.pipeline (tests.map eval) xs).2 =
      (Cost.pipeline ((optimize check tests).map eval) xs).2 +
        savedCalls eval check [] tests xs := by
  exact optimizeFrom_certificate eval check sound [] tests xs (by simp [Satisfies])

theorem optimize_same_survivors {α ι : Type} (eval : ι → α → Bool)
    (check : List ι → ι → Bool) (sound : CheckerSound eval check)
    (tests : List ι) (xs : List α) :
    (Cost.pipeline ((optimize check tests).map eval) xs).1 =
      (Cost.pipeline (tests.map eval) xs).1 :=
  (optimize_certificate eval check sound tests xs).1

theorem optimize_exact_savings {α ι : Type} (eval : ι → α → Bool)
    (check : List ι → ι → Bool) (sound : CheckerSound eval check)
    (tests : List ι) (xs : List α) :
    (Cost.pipeline (tests.map eval) xs).2 =
      (Cost.pipeline ((optimize check tests).map eval) xs).2 +
        savedCalls eval check [] tests xs :=
  (optimize_certificate eval check sound tests xs).2

theorem optimize_never_more_calls {α ι : Type} (eval : ι → α → Bool)
    (check : List ι → ι → Bool) (sound : CheckerSound eval check)
    (tests : List ι) (xs : List α) :
    (Cost.pipeline ((optimize check tests).map eval) xs).2 ≤
      (Cost.pipeline (tests.map eval) xs).2 := by
  rw [optimize_exact_savings eval check sound tests xs]
  exact Nat.le_add_right _ _

theorem optimizeFrom_length_le {ι : Type} (check : List ι → ι → Bool)
    (known tests : List ι) : (optimizeFrom check known tests).length ≤ tests.length := by
  induction tests generalizing known with
  | nil => simp [optimizeFrom]
  | cons label rest ih =>
    cases hc : check known label with
    | false => simpa [optimizeFrom, hc] using Nat.add_le_add_right (ih (label :: known)) 1
    | true => simpa [optimizeFrom, hc] using Nat.le_trans (ih known) (Nat.le_succ rest.length)

/-- Rerunning the same compiler cannot discover additional removals. -/
theorem optimizeFrom_idempotent {ι : Type} (check : List ι → ι → Bool)
    (known tests : List ι) :
    optimizeFrom check known (optimizeFrom check known tests) =
      optimizeFrom check known tests := by
  induction tests generalizing known with
  | nil => rfl
  | cons label rest ih =>
    cases hc : check known label <;> simp [optimizeFrom, hc, ih]

theorem optimize_idempotent {ι : Type} (check : List ι → ι → Bool)
    (tests : List ι) : optimize check (optimize check tests) = optimize check tests :=
  optimizeFrom_idempotent check [] tests

/-- The instrumented compiler charges exactly one query for each original label. -/
def compile {ι : Type} (check : List ι → ι → Bool)
    (known : List ι) : List ι → List ι × Nat
  | [] => ([], 0)
  | label :: rest =>
      if check known label then
        let r := compile check known rest
        (r.1, r.2 + 1)
      else
        let r := compile check (label :: known) rest
        (label :: r.1, r.2 + 1)

theorem compile_spec {ι : Type} (check : List ι → ι → Bool)
    (known tests : List ι) :
    compile check known tests = (optimizeFrom check known tests, tests.length) := by
  induction tests generalizing known with
  | nil => rfl
  | cons label rest ih =>
    cases hc : check known label <;> simp [compile, optimizeFrom, hc, ih]

/-- A concrete, executable checker: a retained label is already sufficient. -/
def seenChecker {ι : Type} [DecidableEq ι] (known : List ι) (label : ι) : Bool :=
  decide (label ∈ known)

theorem seenChecker_sound {α ι : Type} [DecidableEq ι] (eval : ι → α → Bool) :
    CheckerSound eval seenChecker := by
  intro known label hc x hx
  have hm : label ∈ known := of_decide_eq_true hc
  exact hx label hm

/-- A sound binary implication checker supplies another executable context checker. -/
def anyImplies {ι : Type} (implies : ι → ι → Bool)
    (known : List ι) (label : ι) : Bool :=
  known.any (fun earlier => implies earlier label)

theorem anyImplies_sound {α ι : Type} (eval : ι → α → Bool)
    (implies : ι → ι → Bool)
    (sound : ∀ earlier label, implies earlier label = true →
      ∀ x, eval earlier x = true → eval label x = true) :
    CheckerSound eval (anyImplies implies) := by
  intro known label hc x hx
  obtain ⟨earlier, he, hi⟩ := List.any_eq_true.mp hc
  exact sound earlier label hi x (hx earlier he)

def toyEval (label x : Nat) : Bool :=
  if label = 0 then x % 2 == 0 else 0 < x

theorem nonadjacent_duplicate_example :
    optimize seenChecker [0, 1, 0, 1] = [0, 1] ∧
    Cost.pipeline ([0, 1, 0, 1].map toyEval) [0, 1, 2, 3] = ([2], 8) ∧
    Cost.pipeline ((optimize seenChecker [0, 1, 0, 1]).map toyEval) [0, 1, 2, 3] =
      ([2], 6) ∧
    savedCalls toyEval seenChecker [] [0, 1, 0, 1] [0, 1, 2, 3] = 2 := by
  decide


/-- An executable arithmetic implication checker for the same expression pair. -/
def modulusImplies (earlier later : Nat) : Bool := decide (later ∣ earlier)

theorem modulusChecker_sound {α : Type} (left right : α → Nat) :
    CheckerSound (fun modulus => Instances.modularEqualityTest modulus left right)
      (anyImplies modulusImplies) := by
  apply anyImplies_sound
  intro earlier later hc x hx
  have hd : later ∣ earlier := of_decide_eq_true hc
  exact Bridge.modular_divisor_test_implied later earlier hd left right x hx

theorem modular_pipeline_certificate {α : Type} (left right : α → Nat)
    (moduli : List Nat) (xs : List α) :
    let eval := fun modulus => Instances.modularEqualityTest modulus left right
    let check := anyImplies modulusImplies
    (Cost.pipeline ((optimize check moduli).map eval) xs).1 =
      (Cost.pipeline (moduli.map eval) xs).1 ∧
    (Cost.pipeline (moduli.map eval) xs).2 =
      (Cost.pipeline ((optimize check moduli).map eval) xs).2 +
        savedCalls eval check [] moduli xs :=
  optimize_certificate _ _ (modulusChecker_sound left right) moduli xs

theorem nonadjacent_modulus_example :
    optimize (anyImplies modulusImplies) [12, 5, 3, 4, 1, 5, 2] = [12, 5] ∧
    (compile (anyImplies modulusImplies) [] [12, 5, 3, 4, 1, 5, 2]).2 = 7 ∧
    Cost.pipeline
      ([12, 5, 3, 4, 1, 5, 2].map
        (fun m => Instances.modularEqualityTest m id (fun _ => 1))) (List.range 24) =
      ([1], 31) ∧
    Cost.pipeline
      ([12, 5].map (fun m => Instances.modularEqualityTest m id (fun _ => 1)))
      (List.range 24) = ([1], 26) := by
  decide

end CertifiedSieve.Optimizer

#print axioms CertifiedSieve.Optimizer.filter_eq_self_of_all
#print axioms CertifiedSieve.Optimizer.satisfies_after_filter
#print axioms CertifiedSieve.Optimizer.optimizeFrom_certificate
#print axioms CertifiedSieve.Optimizer.optimize_certificate
#print axioms CertifiedSieve.Optimizer.optimize_same_survivors
#print axioms CertifiedSieve.Optimizer.optimize_exact_savings
#print axioms CertifiedSieve.Optimizer.optimize_never_more_calls
#print axioms CertifiedSieve.Optimizer.optimizeFrom_length_le
#print axioms CertifiedSieve.Optimizer.compile_spec
#print axioms CertifiedSieve.Optimizer.seenChecker_sound
#print axioms CertifiedSieve.Optimizer.anyImplies_sound
#print axioms CertifiedSieve.Optimizer.nonadjacent_duplicate_example
#print axioms CertifiedSieve.Optimizer.modulusChecker_sound
#print axioms CertifiedSieve.Optimizer.modular_pipeline_certificate
#print axioms CertifiedSieve.Optimizer.nonadjacent_modulus_example
#print axioms CertifiedSieve.Optimizer.optimizeFrom_idempotent
#print axioms CertifiedSieve.Optimizer.optimize_idempotent

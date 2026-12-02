import Sieve.Algebra
import Sieve.Cost
import Sieve.Instances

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

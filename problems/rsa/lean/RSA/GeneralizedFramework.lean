import RSA.GeneralizedSieve
import RSA.EquationFamilies
import RSA.SharedSignature
import RSA.ArithmeticCertificates
import RSA.FloorCrossing
import RSA.PredicateCost
import RSA.FiniteCoverage

/-!
# Generalized finite sieve: integrated correctness and predicate-call bounds

The terminal results connect signature sharing to the instrumented evaluator.
They separate exact output equality, a bound on Boolean predicate applications,
and the additional coverage/existence assumptions required for a singleton.

The call bound does not include signature construction, duplicate removal,
predicate internals, certificate generation, domain construction, or decoding.
It is not a bit-complexity bound. No assertion is made here that the actual
running time decreases merely because its proved upper bound is smaller.
-/

namespace RSA.GeneralizedFramework

open RSA.GeneralizedSieve RSA.SharedSignature RSA.PredicateCost

universe u v w

variable {ι : Type u} {κ : Type v} {α : Type w} {Good : α → Prop}

/-- Sharing changes the list of tests and preserves the exact output list. -/
theorem shared_pipeline_output_eq [BEq κ] [LawfulBEq κ]
    (key : ι → κ) (test : κ → α → Bool) (indices : List ι)
    (preserve : ∀ k x, Good x → test k x = true) (candidates : List α) :
    (pipeline (indices.map (fun i => keyFilter test preserve (key i)))
        candidates).output =
      (pipeline ((distinctKeys key indices).map (keyFilter test preserve))
        candidates).output := by
  rw [pipeline_output, pipeline_output]
  exact run_allFilters_eq_shared key test indices preserve candidates

/-- One explicit pass per represented key gives this unit-call upper bound. -/
theorem shared_pipeline_calls_le [BEq κ]
    (key : ι → κ) (test : κ → α → Bool) (indices : List ι)
    (preserve : ∀ k x, Good x → test k x = true) (candidates : List α) :
    (pipeline ((distinctKeys key indices).map (keyFilter test preserve))
        candidates).calls ≤
      (distinctKeys key indices).length * candidates.length := by
  simpa using pipeline_calls_le
    ((distinctKeys key indices).map (keyFilter test preserve)) candidates

theorem shared_pipeline_calls_le_index_bound [BEq κ]
    (key : ι → κ) (test : κ → α → Bool) (indices : List ι)
    (preserve : ∀ k x, Good x → test k x = true) (candidates : List α) :
    (pipeline ((distinctKeys key indices).map (keyFilter test preserve))
        candidates).calls ≤ indices.length * candidates.length := by
  exact Nat.le_trans (shared_pipeline_calls_le key test indices preserve candidates)
    (Nat.mul_le_mul_right candidates.length (distinctKeys_length_le key indices))

/-- A final singleton is genuine only after existence and domain coverage have
been supplied. Distinct-key evaluation alone does not provide either premise. -/
theorem shared_pipeline_singleton_correct [BEq κ]
    (key : ι → κ) (test : κ → α → Bool) (indices : List ι)
    (preserve : ∀ k x, Good x → test k x = true) (candidates : List α)
    (complete : Complete Good candidates) (existsGood : ∃ x, Good x)
    (witness : α)
    (singleton :
      (pipeline ((distinctKeys key indices).map (keyFilter test preserve))
        candidates).output = [witness]) : Good witness := by
  rw [pipeline_output] at singleton
  exact singleton_correct _ candidates complete existsGood witness singleton

end RSA.GeneralizedFramework

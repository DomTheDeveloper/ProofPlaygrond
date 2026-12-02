import RSA.GeneralizedSieve
import RSA.EquationFamilies
import RSA.SharedSignature
import RSA.ArithmeticCertificates
import RSA.FloorCrossing
import RSA.PredicateCost
import RSA.FiniteCoverage
import RSA.SymmetricNormalForm
import RSA.VariableFloorCrossing
import RSA.RedundantFilters
import RSA.ObservationFibres

/-!
# Generalized finite sieve: integrated correctness and predicate-call bounds

The terminal results connect signature sharing to the instrumented evaluator.
They separate exact output equality, a bound on Boolean predicate applications,
and the additional coverage/existence assumptions required for a singleton.

The call bound does not include signature construction, duplicate removal,
predicate internals, certificate generation, domain construction, or decoding.
It is not a bit-complexity bound. Stable first-occurrence sharing additionally
has a proved nonincrease of the actual predicate counter, which still does not
assert a decrease in total running time after preparation is included.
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

/-- Stable sharing improves on the earlier upper-bound comparison: the actual
instrumented predicate counter cannot increase. Preparation remains uncharged. -/
theorem shared_pipeline_calls_le_original [BEq κ] [LawfulBEq κ]
    (key : ι → κ) (test : κ → α → Bool) (indices : List ι)
    (preserve : ∀ k x, Good x → test k x = true) (candidates : List α) :
    (pipeline ((distinctKeys key indices).map (keyFilter test preserve))
        candidates).calls ≤
      (pipeline (indices.map (fun i => keyFilter test preserve (key i)))
        candidates).calls :=
  (RSA.RedundantFilters.pipeline_shared_keys key (keyFilter test preserve)
    indices candidates).2

/-- Removing a first occurrence and retaining a later one can delay a selective
test. All outputs here are identical, but the call counts are five, four, six. -/
theorem keeping_last_duplicate_can_cost_more :
    (pipeline [zeroOnly, acceptAll, zeroOnly] [0, 1, 2]).calls = 5 ∧
    (pipeline [zeroOnly, acceptAll] [0, 1, 2]).calls = 4 ∧
    (pipeline [acceptAll, zeroOnly] [0, 1, 2]).calls = 6 ∧
    (pipeline [zeroOnly, acceptAll, zeroOnly] [0, 1, 2]).output = [0] ∧
    (pipeline [zeroOnly, acceptAll] [0, 1, 2]).output = [0] ∧
    (pipeline [acceptAll, zeroOnly] [0, 1, 2]).output = [0] := by
  decide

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

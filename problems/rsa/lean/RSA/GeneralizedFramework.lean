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
import RSA.FiniteCompression
import RSA.PeriodicAggregate
import RSA.WeightedPredicateCost
import RSA.WeightedCompression
import RSA.ReuseAccounting
import RSA.QuadraticPeriods
import RSA.DiscriminantSupport
import RSA.SharedCoordinateInjectivity

/-!
# Generalized finite sieve: correctness, compression, and explicit costs

The imported modules connect signature sharing, representative reconstruction,
and supplied-period aggregation to instrumented evaluators. Terminal examples
separate predicate counts from declared work and account for extra preparation.
Coverage and existence remain explicit when recovering a genuine singleton.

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

/-- Fewer predicate calls can cost more with unequal declared call charges. -/
theorem fewer_calls_can_have_more_declared_work :
    let selective : RSA.WeightedPredicateCost.WeightedFilter (fun n : Nat => n = 0) :=
      ⟨zeroOnly, fun _ => 100⟩
    let cheap : RSA.WeightedPredicateCost.WeightedFilter (fun n : Nat => n = 0) :=
      ⟨atMostOne, fun _ => 1⟩
    let first := RSA.WeightedPredicateCost.pipeline [selective, cheap] [0, 1, 2]
    let second := RSA.WeightedPredicateCost.pipeline [cheap, selective] [0, 1, 2]
    first.output = [0] ∧ second.output = [0] ∧
    first.calls = 4 ∧ second.calls = 5 ∧ first.work = 301 ∧ second.work = 203 := by
  decide

/-- Preparation is profitable exactly when it costs less than the removed work.
Charges are supplied; their validity as machine costs is a separate obligation. -/
theorem redundant_declared_total_improves_iff
    (pre suffix : List (RSA.WeightedPredicateCost.WeightedFilter Good))
    (extra : RSA.WeightedPredicateCost.WeightedFilter Good)
    (candidates : List α) (preparation : Nat)
    (redundant : RSA.WeightedPredicateCost.RedundantAfter pre extra candidates) :
    preparation + (RSA.WeightedPredicateCost.pipeline (pre ++ suffix) candidates).work <
        (RSA.WeightedPredicateCost.pipeline (pre ++ extra :: suffix) candidates).work ↔
      preparation < RSA.WeightedPredicateCost.weightSum extra
        (RSA.WeightedPredicateCost.pipeline pre candidates).output := by
  rw [RSA.WeightedPredicateCost.redundant_work pre suffix extra candidates redundant]
  omega

/-- Exact integer squareness cannot supply the global positive-period premise
of the cached aggregate evaluator when the discriminant product is positive.
Finite windows and modular necessary conditions remain separate possibilities. -/
theorem exact_discriminant_not_periodic (N multiplier : Int)
    (positive : 0 < multiplier * N) (test : Nat → Bool)
    (correct : ∀ s : Nat, test s = true ↔
      RSA.EquationFamilies.IsSquare (RSA.EquationFamilies.discriminant N multiplier s))
    (period : Nat) (periodPositive : 0 < period) :
    ¬ RSA.PeriodicAggregate.Periodic test period := by
  apply RSA.DiscriminantSupport.no_exact_boolean_period (multiplier * N) period
    positive periodPositive test
  intro s
  exact (correct s).trans (RSA.DiscriminantSupport.discriminant_acceptance_iff N multiplier s)

end RSA.GeneralizedFramework

import Std

/-!
# Positive uniform bounds for complete declared ledgers

This module proves upper bounds for a supplied list of nonnegative stage costs.
The ledger explicitly includes construction, setup, selection, and verification.
Every component uses the same chosen integral unit. No machine-runtime or
bit-operation refinement is assumed implicitly, and storage is not added to time.

The common-threshold theorems require one bound valid simultaneously for every
stage included at each input. They do not infer it from separate eventual
bounds for fixed stages. No factoring algorithm or recovery search is present.
-/

namespace UniformBudget

structure Ledger where
  build : Nat
  setup : Nat
  selection : Nat
  stages : List Nat
  verification : Nat

def Ledger.overhead (cost : Ledger) : Nat :=
  cost.build + cost.setup + cost.selection + cost.verification

def Ledger.total (cost : Ledger) : Nat := cost.overhead + cost.stages.sum

/-- A cap must apply to every occurrence in the supplied stage list. -/
theorem stage_sum_le_uniform_cap (stages : List Nat) (cap : Nat)
    (uniform : ∀ stage ∈ stages, stage ≤ cap) :
    stages.sum ≤ stages.length * cap := by
  induction stages with
  | nil => simp
  | cons stage rest ih =>
      have head : stage ≤ cap := uniform stage List.mem_cons_self
      have tail : ∀ x ∈ rest, x ≤ cap := by
        intro x member
        exact uniform x (List.mem_cons_of_mem stage member)
      simp only [List.sum_cons, List.length_cons]
      calc
        stage + rest.sum ≤ cap + rest.length * cap := Nat.add_le_add head (ih tail)
        _ = (rest.length + 1) * cap := by simp [Nat.add_mul, Nat.add_comm]

/-- Complete finite-budget composition, including all declared overhead. -/
theorem finite_uniform_budget (cost : Ledger) (overheadBound countBound cap : Nat)
    (overhead : cost.overhead ≤ overheadBound)
    (count : cost.stages.length ≤ countBound)
    (uniform : ∀ stage ∈ cost.stages, stage ≤ cap) :
    cost.total ≤ overheadBound + countBound * cap := by
  have stageSum := stage_sum_le_uniform_cap cost.stages cap uniform
  have stageBound := Nat.le_trans stageSum (Nat.mul_le_mul_right cap count)
  exact Nat.add_le_add overhead stageBound

/-- One common, explicit threshold suffices for a whole input-dependent family. -/
theorem common_threshold_budget
    (cost : Nat → Ledger) (overheadBound countBound cap : Nat → Nat)
    (threshold : Nat)
    (uniform : ∀ n, threshold ≤ n →
      (cost n).overhead ≤ overheadBound n ∧
      (cost n).stages.length ≤ countBound n ∧
      (∀ stage ∈ (cost n).stages, stage ≤ cap n)) :
    ∀ n, threshold ≤ n →
      (cost n).total ≤ overheadBound n + countBound n * cap n := by
  intro n above
  rcases uniform n above with ⟨overhead, count, stages⟩
  exact finite_uniform_budget (cost n) (overheadBound n) (countBound n)
    (cap n) overhead count stages

/-- Adding two powers of two costs at most one additional binary exponent. -/
theorem two_power_sum_bound (left right : Nat) :
    2 ^ left + 2 ^ right ≤ 2 ^ (max left right + 1) := by
  have hleft : 2 ^ left ≤ 2 ^ max left right :=
    Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
  have hright : 2 ^ right ≤ 2 ^ max left right :=
    Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
  calc
    2 ^ left + 2 ^ right ≤ 2 ^ max left right + 2 ^ max left right :=
      Nat.add_le_add hleft hright
    _ = 2 ^ (max left right + 1) := by
      rw [Nat.pow_add_one]
      omega

/--
An exact exponent budget: count and per-stage exponents add, and the overhead
exponent is retained. These are bounds on declared integral costs only.
-/
theorem exponential_composition_bound (cost : Ledger)
    (countBound cap countExponent stageExponent overheadExponent : Nat)
    (overhead : cost.overhead ≤ 2 ^ overheadExponent)
    (count : cost.stages.length ≤ countBound)
    (uniform : ∀ stage ∈ cost.stages, stage ≤ cap)
    (countPower : countBound ≤ 2 ^ countExponent)
    (stagePower : cap ≤ 2 ^ stageExponent) :
    cost.total ≤ 2 ^ (max overheadExponent (countExponent + stageExponent) + 1) := by
  have finite := finite_uniform_budget cost (2 ^ overheadExponent)
    countBound cap overhead count uniform
  have product : countBound * cap ≤ 2 ^ (countExponent + stageExponent) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul countPower stagePower
  exact Nat.le_trans finite
    (Nat.le_trans (Nat.add_le_add_left product (2 ^ overheadExponent))
      (two_power_sum_bound overheadExponent (countExponent + stageExponent)))

/-- Exponent functions can vary with input when the assumptions remain uniform. -/
theorem common_threshold_exponential_bound
    (cost : Nat → Ledger) (countExponent stageExponent overheadExponent : Nat → Nat)
    (threshold : Nat)
    (uniform : ∀ n, threshold ≤ n →
      (cost n).overhead ≤ 2 ^ overheadExponent n ∧
      (cost n).stages.length ≤ 2 ^ countExponent n ∧
      (∀ stage ∈ (cost n).stages, stage ≤ 2 ^ stageExponent n)) :
    ∀ n, threshold ≤ n →
      (cost n).total ≤
        2 ^ (max (overheadExponent n) (countExponent n + stageExponent n) + 1) := by
  intro n above
  rcases uniform n above with ⟨overhead, count, stages⟩
  exact exponential_composition_bound (cost n)
    (2 ^ countExponent n) (2 ^ stageExponent n)
    (countExponent n) (stageExponent n) (overheadExponent n)
    overhead count stages (Nat.le_refl _) (Nat.le_refl _)

/-- A concrete target exponent is achieved when both contributions fit its margin. -/
theorem target_exponent_bound (cost : Ledger)
    (countExponent stageExponent overheadExponent target : Nat)
    (overhead : cost.overhead ≤ 2 ^ overheadExponent)
    (count : cost.stages.length ≤ 2 ^ countExponent)
    (uniform : ∀ stage ∈ cost.stages, stage ≤ 2 ^ stageExponent)
    (overheadMargin : overheadExponent + 1 ≤ target)
    (stageMargin : countExponent + stageExponent + 1 ≤ target) :
    cost.total ≤ 2 ^ target := by
  have composed := exponential_composition_bound cost
    (2 ^ countExponent) (2 ^ stageExponent)
    countExponent stageExponent overheadExponent overhead count uniform
    (Nat.le_refl _) (Nat.le_refl _)
  have exponentBound : max overheadExponent (countExponent + stageExponent) + 1 ≤ target := by
    omega
  exact Nat.le_trans composed (Nat.pow_le_pow_right (by decide) exponentBound)

end UniformBudget

#print axioms UniformBudget.stage_sum_le_uniform_cap
#print axioms UniformBudget.finite_uniform_budget
#print axioms UniformBudget.common_threshold_budget
#print axioms UniformBudget.two_power_sum_bound
#print axioms UniformBudget.exponential_composition_bound
#print axioms UniformBudget.common_threshold_exponential_bound
#print axioms UniformBudget.target_exponent_bound

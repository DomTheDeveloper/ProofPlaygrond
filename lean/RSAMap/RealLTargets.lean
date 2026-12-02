import RSAMap.StrongerTarget
import RSAMap.ExecutionComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Literal real L-notation questions

Author: Dom the Developer

Literal real targets are separate from the discrete cube conditions. Time is
still an actual machine trace. `L alpha c N` is the fixed-c envelope
exp(c (log N)^alpha (log log N)^(1-alpha)). Total real operations give a harmless
small-input extension; rate bounds here are eventual. A strict margin below a
reference constant absorbs lower-order terms.

The algorithm-existence targets remain OPEN. This module supplies the bridge
contracts; Research.DiscreteToReal and Research.RealToDiscrete prove them for
the same machine and actual executions. No factoring machine is supplied.
-/

namespace Better.RealTargets

open RSAMap.MachineModel RSAMap.Rates RSAMap.ExecutionComparison

noncomputable def L (alpha c : ℝ) (N : Nat) : ℝ :=
  Real.exp (c * (Real.log (N : ℝ)) ^ alpha *
    (Real.log (Real.log (N : ℝ))) ^ (1 - alpha))

noncomputable def L13 (c : ℝ) (N : Nat) : ℝ := L (1 / 3) c N

/-- A literal real envelope bounds exact traces; smaller inputs still halt. -/
def FactorsWithinRealL (M : Machine) (alpha c : ℝ) : Prop :=
  Correct M ∧ ∃ C : ℝ, 0 < C ∧ ∃ threshold : Nat,
    ∀ input : List Bool, Admissible input → threshold ≤ input.length →
      ∃ steps : Nat,
        FactorExecution M input steps ∧ (steps : ℝ) ≤ C * L alpha c (decode input)

/-- OPEN: improve the conventional GNFS leading constant at alpha = 1/3. -/
def BetterThanConventionalL13 : Prop :=
  ∃ M : Machine, ∃ c : ℝ,
    0 < c ∧ c ^ (3 : Nat) < (64 : ℝ) / 9 ∧ FactorsWithinRealL M (1 / 3) c

/-- OPEN and distinct: improve the exponent rather than only the constant. -/
def SmallerLExponent : Prop :=
  ∃ M : Machine, ∃ alpha c : ℝ,
    0 ≤ alpha ∧ alpha < 1 / 3 ∧ 0 < c ∧ FactorsWithinRealL M alpha c

/-- OPEN: the same fixed machine meets every positive L[1/3] constant. -/
def EveryPositiveL13Constant : Prop :=
  ∃ M : Machine, ∀ c : ℝ, 0 < c → FactorsWithinRealL M (1 / 3) c

def NoBetterThanConventionalL13 : Prop := ¬ BetterThanConventionalL13
def NoSmallerLExponent : Prop := ¬ SmallerLExponent

/-- Bridge contract, proved in Research.DiscreteToReal: a discrete envelope
implies a literal real envelope for the same machine. -/
def DiscreteToRealBridge : Prop :=
  ∀ (M : Machine) (T : Nat → Nat),
    FactorsWithin M T → FasterThanConventionalGNFS T →
      ∃ c : ℝ, 0 < c ∧ c ^ (3 : Nat) < (64 : ℝ) / 9 ∧
        FactorsWithinRealL M (1 / 3) c

/-- Converse bridge contract, proved in Research.RealToDiscrete, preserving
the same machine. -/
def RealToDiscreteBridge : Prop :=
  ∀ (M : Machine) (c : ℝ),
    0 < c → c ^ (3 : Nat) < (64 : ℝ) / 9 →
    FactorsWithinRealL M (1 / 3) c →
      ∃ T : Nat → Nat, FactorsWithin M T ∧ FasterThanConventionalGNFS T

theorem real_rate_contains_correctness {M : Machine} {alpha c : ℝ}
    (h : FactorsWithinRealL M alpha c) : Correct M := h.1

theorem L_positive (alpha c : ℝ) (N : Nat) : 0 < L alpha c N :=
  Real.exp_pos _

/-- A direct real-rate implication requiring no discrete bridge. -/
theorem everyPositive_implies_conventional (h : EveryPositiveL13Constant) :
    BetterThanConventionalL13 := by
  obtain ⟨M, bound⟩ := h
  exact ⟨M, 1, by norm_num, by norm_num, bound 1 (by norm_num)⟩

theorem discrete_bridge_transports_root (bridge : DiscreteToRealBridge)
    (h : RSAMap.Goals.RootConjecture) : BetterThanConventionalL13 := by
  obtain ⟨M, T, correct, rate⟩ := h
  obtain ⟨c, positive, smaller, bound⟩ := bridge M T correct rate
  exact ⟨M, c, positive, smaller, bound⟩

theorem real_bridge_transports_root (bridge : RealToDiscreteBridge)
    (h : BetterThanConventionalL13) : RSAMap.Goals.RootConjecture := by
  obtain ⟨M, c, positive, smaller, bound⟩ := h
  obtain ⟨T, correct, rate⟩ := bridge M c positive smaller bound
  exact ⟨M, T, correct, rate⟩

theorem goals_equivalent_given_bridges
    (forward : DiscreteToRealBridge) (backward : RealToDiscreteBridge) :
    RSAMap.Goals.RootConjecture ↔ BetterThanConventionalL13 :=
  ⟨discrete_bridge_transports_root forward, real_bridge_transports_root backward⟩

end Better.RealTargets

#print axioms Better.RealTargets.real_rate_contains_correctness
#print axioms Better.RealTargets.L_positive
#print axioms Better.RealTargets.everyPositive_implies_conventional
#print axioms Better.RealTargets.discrete_bridge_transports_root
#print axioms Better.RealTargets.real_bridge_transports_root
#print axioms Better.RealTargets.goals_equivalent_given_bridges

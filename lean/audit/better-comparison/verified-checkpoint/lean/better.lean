import RSAMap.StrongerTarget
import RSAMap.ExecutionComparison
import RSAMap.RealLTargets
import RSAMap.PatternQuestions
import Research.PolynomialLBridge
import Research.CompressionLBarrier
import Research.BetterReference

/-!
# Better: the master efficiency questions

Author: Dom the Developer

Every conjecture is a `def ... : Prop`, not an additional premise of the proof
system. A positive result must give one fixed finite-control bit-machine, prove
it halts correctly on every canonical distinct-semiprime input, and bound its
actual trace. The machine is chosen BEFORE the input, which contains only N.

`BetterThanCurrent` compares exact halting runs with a named correct baseline.
`BetterWorstCaseThanCurrent` separately compares exact worst-case times, with an
attaining execution. Neither compares unrelated loose upper bounds.
`NoBetterInFamily` is restricted; a global negative additionally requires that
the family covers every correct candidate machine.

`MainConjecture` uses literal real L[1/3] with a strictly smaller conventional
leading constant. The discrete leading-cube goals remain separately named.
Their general equivalence with real L-notation remains an open analytic bridge.
The polynomial subclass is now transported to every positive real-L constant
without that bridge hypothesis, preserving the same machine and exact traces.

The current fixed-positive-power compression budget is proved not to fit any
literal L[1/3,c] envelope. This is a model-cost barrier, not a global factoring
lower bound. The stricter MNFS reference is separately named; neither reference
goal is a proved factoring-machine construction.

The reference cube 64/9 is fixed and conventional, not a claim to certify the
latest state of the art. This is deterministic classical worst-case time in the
declared finite-control bit model. Randomized, quantum, average-case and oracle
claims need distinct contracts. Linear bounds are likewise model-specific.
-/

namespace Better

open RSAMap.MachineModel RSAMap.Rates RSAMap.ExecutionComparison
open RSAMap.Goals RSAMap.StrongerTarget
open Filter Asymptotics

/-- A comparison names its baseline and supplies semantic correctness. -/
structure Baseline where
  machine : Machine
  correct : Correct machine

/-- OPEN: a correct candidate is eventually faster on every admitted input. -/
def BetterThanCurrent (baseline : Baseline) : Prop :=
  ∃ candidate : Machine, Correct candidate ∧
    EventuallyStrictlyFaster candidate baseline.machine

/-- OPEN, stronger: uniformly little-o exact time on admitted inputs. -/
def AsymptoticallyBetterThanCurrent (baseline : Baseline) : Prop :=
  ∃ candidate : Machine, Correct candidate ∧ LittleOSpeedup candidate baseline.machine

/-- OPEN: compare exact worst-case times, separately from every-input speed. -/
def BetterWorstCaseThanCurrent (baseline : Baseline) : Prop :=
  ∃ candidate : Machine, Correct candidate ∧ WorstCaseFaster candidate baseline.machine

def NoBetterWorstCaseThanCurrent (baseline : Baseline) : Prop :=
  ¬ BetterWorstCaseThanCurrent baseline

/-- OPEN negative answer for a named baseline in the declared model. -/
def NoBetterThanCurrent (baseline : Baseline) : Prop := ¬ BetterThanCurrent baseline

/-- A barrier for a particular representation or search family. -/
def NoBetterInFamily (family : Machine → Prop) (baseline : Baseline) : Prop :=
  ∀ candidate : Machine, family candidate → Correct candidate →
    ¬ EventuallyStrictlyFaster candidate baseline.machine

/-- Required to turn a representation-specific barrier into a global one. -/
def FamilyCoversEveryCorrectMachine (family : Machine → Prop) : Prop :=
  ∀ candidate : Machine, Correct candidate → family candidate

/-- OPEN: strict improvement of the conventional discrete leading cube. -/
def BetterDiscreteL13 : Prop := RootConjecture

/-- OPEN: one machine and envelope satisfy every positive discrete reference. -/
def ZeroLeadingDiscreteL13 : Prop := StrongerConjecture

/-- OPEN: polynomial time in the input bit length. -/
def PolynomialFactoring : Prop := PolynomialConjecture

/-- OPEN: linear time in input bit length, including explicit factor outputs. -/
def LinearFactoring : Prop := LinearConjecture

/-- Main OPEN question: literal L[1/3,c], with 0 < c and c^3 < 64/9. -/
def MainConjecture : Prop := RealTargets.BetterThanConventionalL13

/-- OPEN: same machine contract, with the stricter named MNFS coefficient. -/
def BelowMNFSReference : Prop := Reference.MNFSReferenceTarget

/-- A question about the current model budget, separate from machine time. -/
def CurrentModelFitsL13 (c : ℝ) : Prop :=
  (fun N : Nat => (Research.CompressionInteger.ceilSixthRoot N : ℝ)) =O[atTop]
    RealTargets.L13 c

def FixedFrontierFitsL13 (theta c : ℝ) : Prop :=
  (fun N : Nat => (N : ℝ) ^ Research.CompressionFrontier.optimum theta) =O[atTop]
    RealTargets.L13 c

/-- OPEN and distinct: improve the exponent itself to alpha < 1/3. -/
def SmallerLExponent : Prop := RealTargets.SmallerLExponent

/-- OPEN: one fixed machine meets every positive real L[1/3] constant. -/
def EveryPositiveRealL13Constant : Prop := RealTargets.EveryPositiveL13Constant

/-- The opposite answer is a proposition, not an assumed impossibility. -/
def MainNegative : Prop := ¬ MainConjecture

def NoPolynomialFactoring : Prop := ¬ PolynomialFactoring
def NoLinearFactoring : Prop := ¬ LinearFactoring

/-- Instantiate these with each exact encoded domain and output specification. -/
abbrev BetterForPattern := RSAMap.PatternQuestions.FasterImplementationExists
abbrev PolynomialForPattern := RSAMap.PatternQuestions.HasPolynomialMethod
abbrev LinearForPattern := RSAMap.PatternQuestions.HasLinearMethod

def NoRateInFamily (family : Machine → Prop) (rate : (Nat → Nat) → Prop) : Prop :=
  ∀ M T, family M → FactorsWithin M T → ¬ rate T

/-- One failed candidate does not refute other machines. -/
def CandidateCannotMeet (M : Machine) (rate : (Nat → Nat) → Prop) : Prop :=
  ∀ T, FactorsWithin M T → ¬ rate T

theorem asymptoticallyBetter_implies_better {baseline : Baseline}
    (h : AsymptoticallyBetterThanCurrent baseline) : BetterThanCurrent baseline := by
  obtain ⟨candidate, correct, faster⟩ := h
  exact ⟨candidate, correct, littleO_implies_strictlyFaster faster⟩

theorem global_negative_implies_family_negative {baseline : Baseline}
    (family : Machine → Prop) (h : NoBetterThanCurrent baseline) :
    NoBetterInFamily family baseline := by
  intro candidate _ correct faster
  exact h ⟨candidate, correct, faster⟩

/-- Family barriers reach all algorithms only with this coverage proof. -/
theorem complete_family_negative_implies_global {family : Machine → Prop}
    {baseline : Baseline} (coverage : FamilyCoversEveryCorrectMachine family)
    (barrier : NoBetterInFamily family baseline) : NoBetterThanCurrent baseline := by
  rintro ⟨candidate, correct, faster⟩
  exact barrier candidate (coverage candidate correct) correct faster

theorem empty_family_barrier (baseline : Baseline) :
    NoBetterInFamily (fun _ => False) baseline := by
  intro candidate impossible
  exact False.elim impossible

theorem rate_barrier_global_of_complete {family : Machine → Prop}
    {rate : (Nat → Nat) → Prop}
    (coverage : FamilyCoversEveryCorrectMachine family)
    (barrier : NoRateInFamily family rate) : ¬ FactorsWithRate rate := by
  rintro ⟨M, T, correct, rateProof⟩
  exact barrier M T (coverage M (factorsWithin_correct correct)) correct rateProof

theorem linear_implies_polynomial : LinearFactoring → PolynomialFactoring :=
  RSAMap.Goals.linear_implies_polynomial

theorem polynomial_implies_zeroLeading : PolynomialFactoring → ZeroLeadingDiscreteL13 :=
  RSAMap.StrongerTarget.polynomial_implies_stronger

theorem zeroLeading_implies_betterL13 : ZeroLeadingDiscreteL13 → BetterDiscreteL13 :=
  RSAMap.StrongerTarget.stronger_implies_root

theorem everyPositiveReal_implies_main : EveryPositiveRealL13Constant → MainConjecture :=
  RealTargets.everyPositive_implies_conventional

theorem main_negative_excludes_everyPositive :
    MainNegative → ¬ EveryPositiveRealL13Constant :=
  fun noBetter h => noBetter (everyPositiveReal_implies_main h)

/-- The analytic transport is proved for polynomial time, with the same machine. -/
theorem polynomial_implies_main :
    PolynomialFactoring → MainConjecture :=
  Research.PolynomialLBridge.polynomial_implies_real_main

theorem linear_implies_main :
    LinearFactoring → MainConjecture :=
  fun h => polynomial_implies_main (linear_implies_polynomial h)

theorem main_negative_implies_no_polynomial :
    MainNegative → NoPolynomialFactoring :=
  fun noFast poly => noFast (polynomial_implies_main poly)

theorem polynomial_implies_everyPositiveReal :
    PolynomialFactoring → EveryPositiveRealL13Constant :=
  Research.PolynomialLBridge.polynomial_implies_everyPositive_realL13

theorem polynomial_implies_smallerLExponent :
    PolynomialFactoring → SmallerLExponent :=
  Research.PolynomialLBridge.polynomial_implies_smaller_real_exponent

theorem belowMNFS_implies_main : BelowMNFSReference → MainConjecture :=
  Reference.mnfs_target_implies_conventional

theorem polynomial_implies_belowMNFS : PolynomialFactoring → BelowMNFSReference :=
  fun h => Reference.every_positive_implies_mnfs_target
    (polynomial_implies_everyPositiveReal h)

/-- Negative answer for the existing model budget only. MainNegative stays open. -/
theorem current_model_does_not_fit_L13 (c : ℝ) : ¬ CurrentModelFitsL13 c :=
  Research.CompressionLBarrier.ceilSixthRoot_not_isBigO_literalL13 c

theorem fixed_frontier_does_not_fit_L13 {theta : ℝ} (htheta : 0 < theta) (c : ℝ) :
    ¬ FixedFrontierFitsL13 theta c :=
  Research.CompressionLBarrier.fixed_frontier_not_isBigO_literalL13 htheta c

theorem no_polynomial_implies_no_linear : NoPolynomialFactoring → NoLinearFactoring :=
  fun noPoly linear => noPoly (linear_implies_polynomial linear)

/-- Charge the complete first answer; the real transport still needs its bridge. -/
theorem charged_phases_suffice_for_main (M : Machine) (T : Nat → Nat)
    (bridge : RealTargets.DiscreteToRealBridge)
    (certificates : ∀ input, Admissible input →
      ∃ c : PhasedFactorExecution M input, c.firstAnswer ≤ T input.length)
    (rate : FasterThanConventionalGNFS T) : MainConjecture :=
  RealTargets.discrete_bridge_transports_root bridge
    ⟨M, T, phased_uniform_bound certificates, rate⟩

theorem accepted_bound_has_output_floor {M : Machine} {T : Nat → Nat}
    (correct : FactorsWithin M T) {input : List Bool} (inputOK : Admissible input) :
    input.length ≤ 2 * T input.length :=
  bound_has_linear_floor correct inputOK.1 inputOK.2

/-- A failing input refutes the proposed bound, not factoring in general. -/
theorem reject_bound_below_output_floor {M : Machine} {T : Nat → Nat}
    {input : List Bool} (inputOK : Admissible input)
    (tooSmall : 2 * T input.length < input.length) : ¬ FactorsWithin M T := by
  intro correct
  have lower := accepted_bound_has_output_floor correct inputOK
  omega

theorem no_eventual_self_speedup (M : Machine)
    (unbounded : UnboundedSemiprimeInputLengths) :
    ¬ EventuallyStrictlyFaster M M := by
  rintro ⟨threshold, faster⟩
  obtain ⟨input, canonical, semiprime, large⟩ := unbounded threshold
  obtain ⟨a, b, first, second, smaller⟩ :=
    faster input ⟨canonical, semiprime⟩ large
  have same := factor_execution_time_unique first second
  omega

end Better

#print axioms Better.asymptoticallyBetter_implies_better
#print axioms Better.global_negative_implies_family_negative
#print axioms Better.complete_family_negative_implies_global
#print axioms Better.empty_family_barrier
#print axioms Better.rate_barrier_global_of_complete
#print axioms Better.linear_implies_polynomial
#print axioms Better.polynomial_implies_zeroLeading
#print axioms Better.zeroLeading_implies_betterL13
#print axioms Better.everyPositiveReal_implies_main
#print axioms Better.main_negative_excludes_everyPositive
#print axioms Better.polynomial_implies_main
#print axioms Better.linear_implies_main
#print axioms Better.main_negative_implies_no_polynomial
#print axioms Better.polynomial_implies_everyPositiveReal
#print axioms Better.polynomial_implies_smallerLExponent
#print axioms Better.belowMNFS_implies_main
#print axioms Better.polynomial_implies_belowMNFS
#print axioms Better.current_model_does_not_fit_L13
#print axioms Better.fixed_frontier_does_not_fit_L13
#print axioms Better.no_polynomial_implies_no_linear
#print axioms Better.charged_phases_suffice_for_main
#print axioms Better.accepted_bound_has_output_floor
#print axioms Better.reject_bound_below_output_floor
#print axioms Better.no_eventual_self_speedup

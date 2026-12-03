import RSAMap.StrongerTarget
import RSAMap.ExecutionComparison
import RSAMap.RealLTargets
import RSAMap.PatternQuestions
import Research.PolynomialLBridge
import Research.UnboundedInputs
import Research.ExactWorstCase
import Research.RealRateHierarchy
import Research.ZeroExponent
import Research.DiscreteToReal
import Research.RealToDiscrete
import Research.ClockedFrontier
import Research.ExactInputLengths

/-!
# Better: the master efficiency questions

Author: Dom the Developer

DRAFT INTEGRATION: the new ClockedFrontier and ExactInputLengths imports and
five wrappers below still require kernel verification. The bounded interpreter,
its regression proofs and PolynomialAccounting passed their separate checks.
See CLOCKED-FRONTIER.md and audit/clocked-frontier/verification.json for status.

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
Their equivalence with real L-notation is now proved in both directions, with
the same machine and actual executions. Research.PolynomialLBridge proves the
rate comparison conditional on an already supplied polynomial-time factorer.
It does not prove that such a factorer exists. The explicit-clock formulation
below makes that missing machine witness visible.
The real exponent hierarchy, exponent-zero/polynomial equivalence, existence
of exact worst times, and unboundedness of admitted inputs are now proved too.

The reference cube 64/9 is fixed and conventional, not a claim to certify the
latest state of the art. This is deterministic classical worst-case time in the
declared finite-control bit model. Randomized, quantum, average-case and oracle
claims need distinct contracts. Linear bounds are likewise model-specific.

Dynamic preprocessing is charged in actual traces. As in the usual fixed-
program asymptotic model, program description size and offline program synthesis
are not charged. A finite-range performance claim additionally needs explicit
program-size and construction-cost accounting.
-/

namespace Better

open RSAMap.MachineModel RSAMap.Rates RSAMap.ExecutionComparison
open RSAMap.Goals RSAMap.StrongerTarget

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

/-- OPEN: uniform little-o improvement of exact worst-case times. -/
def AsymptoticallyBetterWorstCaseThanCurrent (baseline : Baseline) : Prop :=
  ∃ candidate : Machine, Correct candidate ∧
    Research.ExactWorstCase.WorstCaseLittleOSpeedup candidate baseline.machine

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

/-- OPEN: the equivalent polynomial question stated using an executable clock. -/
def ClockedPolynomialFactoring : Prop := Research.ClockedFrontier.PolynomialClockedFactoring

/-- OPEN, implied by polynomial factoring: a fixed quasipolynomial clock. -/
def ClockedQuasipolynomialFactoring : Prop :=
  Research.ClockedFrontier.QuasipolynomialClockedFactoring

/-- OPEN, implies polynomial factoring: the same machine also uses linear space. -/
def LinearSpacePolynomialFactoring : Prop :=
  Research.ClockedFrontier.LinearSpacePolynomialClockedFactoring

/-- OPEN: linear time in input bit length, including explicit factor outputs. -/
def LinearFactoring : Prop := LinearConjecture

/-- This stronger-than-linear target is disproved below in the explicit-output model. -/
def SublinearFactoring : Prop := FactorsWithRate Research.UnboundedInputs.SublinearTime

/-- An equivalent literal-L formulation of the polynomial-time question. -/
def ExponentZeroFactoring : Prop :=
  ∃ (M : Machine) (c : ℝ), 0 < c ∧ RealTargets.FactorsWithinRealL M 0 c

/-- Main OPEN question: literal L[1/3,c], with 0 < c and c^3 < 64/9. -/
def MainConjecture : Prop := RealTargets.BetterThanConventionalL13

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

/-- The attained maximum now exists, so pointwise improvement transports. -/
theorem better_implies_betterWorstCase {baseline : Baseline}
    (h : BetterThanCurrent baseline) : BetterWorstCaseThanCurrent baseline := by
  obtain ⟨candidate, correct, faster⟩ := h
  exact ⟨candidate, correct,
    Research.ExactWorstCase.pointwise_implies_worstCase correct baseline.correct faster⟩

theorem asymptoticallyBetter_implies_asymptoticallyBetterWorstCase {baseline : Baseline}
    (h : AsymptoticallyBetterThanCurrent baseline) :
    AsymptoticallyBetterWorstCaseThanCurrent baseline := by
  obtain ⟨candidate, correct, faster⟩ := h
  exact ⟨candidate, correct,
    Research.ExactWorstCase.pointwise_littleO_implies_worstCase_littleO
      correct baseline.correct faster⟩

theorem asymptoticallyBetterWorstCase_implies_betterWorstCase {baseline : Baseline}
    (h : AsymptoticallyBetterWorstCaseThanCurrent baseline) :
    BetterWorstCaseThanCurrent baseline := by
  obtain ⟨candidate, correct, faster⟩ := h
  exact ⟨candidate, correct, Research.ExactWorstCase.worstCase_littleO_implies_strict faster⟩

theorem no_worstCase_improvement_implies_no_pointwise {baseline : Baseline}
    (h : NoBetterWorstCaseThanCurrent baseline) : NoBetterThanCurrent baseline :=
  fun faster => h (better_implies_betterWorstCase faster)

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

theorem polynomial_iff_exponentZero : PolynomialFactoring ↔ ExponentZeroFactoring :=
  RealTargets.polynomial_iff_exists_realL_zero

theorem polynomial_implies_smallerExponent : PolynomialFactoring → SmallerLExponent :=
  RealTargets.polynomial_implies_smallerExponent

theorem smallerExponent_implies_everyPositive :
    SmallerLExponent → EveryPositiveRealL13Constant :=
  RealTargets.smallerExponent_implies_everyPositiveL13

theorem smallerExponent_implies_main : SmallerLExponent → MainConjecture :=
  RealTargets.smallerExponent_implies_conventional

/-- Both general analytic bridges are discharged, with unchanged goal definitions. -/
theorem discreteL13_iff_main : BetterDiscreteL13 ↔ MainConjecture :=
  RealTargets.goals_equivalent_given_bridges
    Research.DiscreteToReal.discrete_to_real_bridge
    Research.RealToDiscrete.real_to_discrete_bridge

/-- One fixed machine and one common exact envelope witness the stronger goals. -/
theorem zeroLeading_iff_everyPositiveReal :
    ZeroLeadingDiscreteL13 ↔ EveryPositiveRealL13Constant :=
  Research.RealToDiscrete.zeroLeading_iff_everyPositiveReal

theorem polynomial_implies_zeroLeading : PolynomialFactoring → ZeroLeadingDiscreteL13 :=
  RSAMap.StrongerTarget.polynomial_implies_stronger

theorem zeroLeading_implies_betterL13 : ZeroLeadingDiscreteL13 → BetterDiscreteL13 :=
  RSAMap.StrongerTarget.stronger_implies_root

theorem everyPositiveReal_implies_main : EveryPositiveRealL13Constant → MainConjecture :=
  RealTargets.everyPositive_implies_conventional

theorem main_negative_excludes_everyPositive :
    MainNegative → ¬ EveryPositiveRealL13Constant :=
  fun noBetter h => noBetter (everyPositiveReal_implies_main h)

/-- The polynomial special case has a direct, proved real-rate bridge. -/
theorem polynomial_implies_main :
    PolynomialFactoring → MainConjecture :=
  RealTargets.polynomial_implies_conventional_realL13

theorem linear_implies_main :
    LinearFactoring → MainConjecture :=
  fun h => polynomial_implies_main (linear_implies_polynomial h)

theorem main_negative_implies_no_polynomial :
    MainNegative → NoPolynomialFactoring :=
  fun noFast poly => noFast (polynomial_implies_main poly)

theorem main_negative_implies_no_smallerExponent : MainNegative → ¬ SmallerLExponent :=
  fun noFast smaller => noFast (smallerExponent_implies_main smaller)

theorem no_polynomial_implies_no_linear : NoPolynomialFactoring → NoLinearFactoring :=
  fun noPoly linear => noPoly (linear_implies_polynomial linear)

/-- Charge the complete first answer. The general analytic bridge is proved. -/
theorem charged_phases_suffice_for_main (M : Machine) (T : Nat → Nat)
    (certificates : ∀ input, Admissible input →
      ∃ c : PhasedFactorExecution M input, c.firstAnswer ≤ T input.length)
    (rate : FasterThanConventionalGNFS T) : MainConjecture :=
  discreteL13_iff_main.mp ⟨M, T, phased_uniform_bound certificates, rate⟩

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

/-- The previously supplied unbounded-input premise has been discharged. -/
theorem no_eventual_self_speedup (M : Machine) :
    ¬ EventuallyStrictlyFaster M M :=
  Research.UnboundedInputs.no_eventual_self_speedup M

theorem no_worstCase_self_speedup (M : Machine) : ¬ WorstCaseFaster M M := by
  rintro ⟨threshold, faster⟩
  obtain ⟨input, admitted, large⟩ := Research.UnboundedInputs.exists_large_admissible threshold
  obtain ⟨a, b, first, second, smaller⟩ := faster input.length large ⟨input, admitted, rfl⟩
  have same := worstTime_unique first second
  omega

theorem no_sublinear_factoring : ¬ SublinearFactoring :=
  Research.UnboundedInputs.no_sublinear_factoring

theorem no_logDigits_factoring : ¬ LogDigitsConjecture :=
  Research.UnboundedInputs.no_log_digits_factoring

/-- Conditional optimality: a linear baseline permits no uniform little-o speedup.
Constant-factor improvements are not excluded by this statement. -/
theorem linear_baseline_has_no_asymptotic_improvement {baseline : Baseline}
    {T : Nat → Nat} (correct : FactorsWithin baseline.machine T) (linear : LinearTime T) :
    ¬ AsymptoticallyBetterThanCurrent baseline := by
  rintro ⟨candidate, _, faster⟩
  exact Research.UnboundedInputs.linear_reference_has_no_littleO_speedup correct linear faster

/-- Finite exceptional sizes do not change the polynomial algorithm question. -/
theorem polynomial_iff_clocked : PolynomialFactoring ↔ ClockedPolynomialFactoring :=
  Research.ClockedFrontier.polynomialClocked_iff_polynomial.symm

theorem polynomial_implies_clockedQuasipolynomial :
    PolynomialFactoring → ClockedQuasipolynomialFactoring :=
  fun h => Research.ClockedFrontier.polynomialClocked_implies_quasipolynomial
    (polynomial_iff_clocked.mp h)

theorem linearSpacePolynomial_implies_polynomial :
    LinearSpacePolynomialFactoring → PolynomialFactoring :=
  Research.ClockedFrontier.linearSpacePolynomial_implies_polynomial

theorem admitted_lengths_exact (bits : Nat) : NonemptySize bits ↔ 3 ≤ bits :=
  Research.ExactInputLengths.nonemptySize_iff bits

/-- A doubled-prime input forces its larger factor's n-1 output bits. -/
theorem accepted_bound_has_strong_floor {M : Machine} {T : Nat → Nat}
    (correct : FactorsWithin M T) (bits : Nat) (large : 3 ≤ bits) :
    bits - 1 ≤ T bits :=
  Research.ExactInputLengths.factorsWithin_strong_output_floor_every_length correct bits large

end Better

#print axioms Better.polynomial_iff_clocked
#print axioms Better.polynomial_implies_clockedQuasipolynomial
#print axioms Better.linearSpacePolynomial_implies_polynomial
#print axioms Better.admitted_lengths_exact
#print axioms Better.accepted_bound_has_strong_floor

#print axioms Better.asymptoticallyBetter_implies_better
#print axioms Better.better_implies_betterWorstCase
#print axioms Better.asymptoticallyBetter_implies_asymptoticallyBetterWorstCase
#print axioms Better.asymptoticallyBetterWorstCase_implies_betterWorstCase
#print axioms Better.no_worstCase_improvement_implies_no_pointwise
#print axioms Better.global_negative_implies_family_negative
#print axioms Better.complete_family_negative_implies_global
#print axioms Better.empty_family_barrier
#print axioms Better.rate_barrier_global_of_complete
#print axioms Better.linear_implies_polynomial
#print axioms Better.polynomial_iff_exponentZero
#print axioms Better.polynomial_implies_smallerExponent
#print axioms Better.smallerExponent_implies_everyPositive
#print axioms Better.smallerExponent_implies_main
#print axioms Better.discreteL13_iff_main
#print axioms Better.zeroLeading_iff_everyPositiveReal
#print axioms Better.polynomial_implies_zeroLeading
#print axioms Better.zeroLeading_implies_betterL13
#print axioms Better.everyPositiveReal_implies_main
#print axioms Better.main_negative_excludes_everyPositive
#print axioms Better.polynomial_implies_main
#print axioms Better.linear_implies_main
#print axioms Better.main_negative_implies_no_polynomial
#print axioms Better.main_negative_implies_no_smallerExponent
#print axioms Better.no_polynomial_implies_no_linear
#print axioms Better.charged_phases_suffice_for_main
#print axioms Better.accepted_bound_has_output_floor
#print axioms Better.reject_bound_below_output_floor
#print axioms Better.no_eventual_self_speedup
#print axioms Better.no_worstCase_self_speedup
#print axioms Better.no_sublinear_factoring
#print axioms Better.no_logDigits_factoring
#print axioms Better.linear_baseline_has_no_asymptotic_improvement

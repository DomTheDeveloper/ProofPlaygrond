import RSAMap.PatternQuestions
import Research.PnScaling
import Research.AtlasRecurrences
import Research.PrimeBridge

/-!
# Concrete efficiency questions for the recovered patterns

Author: Dom the Developer

These are exact bit-string specifications. A machine receives only encoded N.
Primes in an output specification describe correctness; they are not inputs.
-/

namespace Research.PatternAgenda

open RSAMap.MachineModel RSAMap.ExecutionComparison RSAMap.PatternQuestions

def endpointSpec : Specification := fun input left right =>
  decode left = PnScaling.orbit (decode input) (Nat.sqrt (decode input)) ∧ right = []

def gapSpec : Specification := fun input left right =>
  decode left = PnScaling.orbit (decode input) (Nat.sqrt (decode input)) -
    Nat.sqrt (decode input) ∧ right = []

def factorSumSpec : Specification := fun input left right =>
  (∃ p q, OrderedFactors (decode input) p q ∧ decode left = p+q) ∧ right = []

/-- Components are fixed before N; the factor-dependent moment is the output. -/
def atlasFirstMomentSpec (components : List Nat) : Specification := fun input left right =>
  (∃ p q, OrderedFactors (decode input) p q ∧
    decode left = Research.AtlasRecurrences.Z components 1 * (p+q)) ∧ right = []

def PolynomialEndpointEvaluation : Prop := HasPolynomialMethod Admissible endpointSpec
def LinearEndpointEvaluation : Prop := HasLinearMethod Admissible endpointSpec
def PolynomialGapEvaluation : Prop := HasPolynomialMethod Admissible gapSpec
def PolynomialFactorSumEvaluation : Prop := HasPolynomialMethod Admissible factorSumSpec
def PolynomialAtlasFirstMoment (components : List Nat) : Prop :=
  HasPolynomialMethod Admissible (atlasFirstMomentSpec components)

def BetterEndpointEvaluator (baseline : Machine) : Prop :=
  FasterImplementationExists Admissible endpointSpec baseline

def NoBetterEndpointInFamily (family : Machine → Prop) (baseline : Machine) : Prop :=
  Solves Admissible endpointSpec baseline ∧
    NoFasterInFamily Admissible endpointSpec family baseline

theorem linear_endpoint_implies_polynomial :
    LinearEndpointEvaluation → PolynomialEndpointEvaluation :=
  RSAMap.PatternQuestions.linear_implies_polynomial

theorem endpoint_spec_on_prime_product {p q : Nat} (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) (input left : List Bool) (hN : decode input = p*q) :
    endpointSpec input left [] ↔ decode left = Nat.sqrt (p*q) + (p-q) := by
  simp [endpointSpec, hN, PnScaling.sqrt_endpoint hp hq hqp]

theorem gap_spec_on_prime_product {p q : Nat} (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) (input left : List Bool) (hN : decode input = p*q) :
    gapSpec input left [] ↔ decode left = p-q := by
  simp [gapSpec, hN, PnScaling.recovered_gap hp hq hqp]

/-- A semantic characterization using the exact factor predicate of the machine. -/
theorem endpoint_spec_on_machine_factors {p q : Nat} (input left : List Bool)
    (factors : OrderedFactors (decode input) p q) :
    endpointSpec input left [] ↔
      decode left = Nat.sqrt (decode input) + (p - q) := by
  obtain ⟨hp, hq, hqp, product⟩ :=
    (Research.PrimeBridge.orderedFactors_iff _ _ _).mp factors
  simpa only [product] using
    endpoint_spec_on_prime_product hp hq hqp input left product.symm

/-- This transports correctness only, without an algorithm or runtime claim. -/
theorem gap_spec_on_machine_factors {p q : Nat} (input left : List Bool)
    (factors : OrderedFactors (decode input) p q) :
    gapSpec input left [] ↔ decode left = p - q := by
  obtain ⟨hp, hq, hqp, product⟩ :=
    (Research.PrimeBridge.orderedFactors_iff _ _ _).mp factors
  exact gap_spec_on_prime_product hp hq hqp input left product.symm

end Research.PatternAgenda

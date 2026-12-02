import RSAMap.ExecutionComparison
import RSAMap.RateLemmas

/-!
# Efficiency questions for any explicitly specified pattern

Author: Dom the Developer

Instantiate the domain and output relation with the exact recurrence, sieve
query, graph transform or constant-extraction task. Inputs and outputs are bit
strings. Existence questions require actual finite-control machines and actual
traces: an arbitrary function and an unrelated low assigned cost cannot suffice.
-/

namespace RSAMap.PatternQuestions

open MachineModel Rates ExecutionComparison

abbrev Domain := List Bool → Prop
abbrev Specification := List Bool → List Bool → List Bool → Prop

/-- An asymptotic comparison has arbitrarily long admitted inputs. -/
def DomainUnbounded (domain : Domain) : Prop :=
  ∀ bound : Nat, ∃ input : List Bool, domain input ∧ bound ≤ input.length

def Executes (spec : Specification) (M : Machine) (input : List Bool)
    (steps : Nat) : Prop :=
  ∃ finish : Config M,
    Runs M steps (initial M input) finish ∧ Halted M finish ∧
    spec input finish.left finish.right

def Solves (domain : Domain) (spec : Specification) (M : Machine) : Prop :=
  ∀ input, domain input → ∃ steps, Executes spec M input steps

def SolvesWithin (domain : Domain) (spec : Specification)
    (M : Machine) (T : Nat → Nat) : Prop :=
  ∀ input, domain input →
    ∃ steps, Executes spec M input steps ∧ steps ≤ T input.length

/-- OPEN for each supplied exact domain/specification. -/
def HasPolynomialMethod (domain : Domain) (spec : Specification) : Prop :=
  ∃ M : Machine, ∃ T : Nat → Nat, SolvesWithin domain spec M T ∧ PolynomialTime T

/-- OPEN for each supplied exact domain/specification. -/
def HasLinearMethod (domain : Domain) (spec : Specification) : Prop :=
  ∃ M : Machine, ∃ T : Nat → Nat, SolvesWithin domain spec M T ∧ LinearTime T

def EventuallyFaster (domain : Domain) (spec : Specification)
    (candidate reference : Machine) : Prop :=
  ∃ threshold, ∀ input, domain input → threshold ≤ input.length →
    ∃ candidateSteps referenceSteps,
      Executes spec candidate input candidateSteps ∧
      Executes spec reference input referenceSteps ∧ candidateSteps < referenceSteps

/-- OPEN: improve a named correct implementation of the same exact task. -/
def FasterImplementationExists (domain : Domain) (spec : Specification)
    (reference : Machine) : Prop :=
  DomainUnbounded domain ∧ Solves domain spec reference ∧ ∃ candidate : Machine,
    Solves domain spec candidate ∧ EventuallyFaster domain spec candidate reference

def NoPolynomialMethod (domain : Domain) (spec : Specification) : Prop :=
  ¬ HasPolynomialMethod domain spec

def NoFasterInFamily (domain : Domain) (spec : Specification)
    (family : Machine → Prop) (reference : Machine) : Prop :=
  ∀ candidate, family candidate → Solves domain spec candidate →
    ¬ EventuallyFaster domain spec candidate reference

theorem linear_implies_polynomial {domain : Domain} {spec : Specification}
    (h : HasLinearMethod domain spec) : HasPolynomialMethod domain spec := by
  obtain ⟨M, T, correct, rate⟩ := h
  exact ⟨M, T, correct, Rates.linear_implies_polynomial rate⟩

theorem no_polynomial_excludes_linear {domain : Domain} {spec : Specification}
    (h : NoPolynomialMethod domain spec) : ¬ HasLinearMethod domain spec :=
  fun linear => h (linear_implies_polynomial linear)

theorem execution_time_unique {spec : Specification} {M : Machine}
    {input : List Bool} {a b : Nat}
    (first : Executes spec M input a) (second : Executes spec M input b) : a = b := by
  obtain ⟨x, rx, hx, _⟩ := first
  obtain ⟨y, ry, hy, _⟩ := second
  exact (halting_runs_unique rx hx ry hy).1

/-- A family barrier covers the task only after all correct machines are covered. -/
theorem complete_family_excludes_improvement {domain : Domain} {spec : Specification}
    {family : Machine → Prop} {reference : Machine}
    (covers : ∀ candidate, Solves domain spec candidate → family candidate)
    (barrier : NoFasterInFamily domain spec family reference) :
    ¬ FasterImplementationExists domain spec reference := by
  rintro ⟨_, _, candidate, correct, faster⟩
  exact barrier candidate (covers candidate correct) correct faster

def factorSpec : Specification :=
  fun input left right => OrderedFactors (decode input) (decode left) (decode right)

theorem factor_execution_specializes (M : Machine) (input : List Bool) (steps : Nat) :
    Executes factorSpec M input steps ↔ FactorExecution M input steps := Iff.rfl

theorem factor_time_specializes (M : Machine) (T : Nat → Nat) :
    SolvesWithin Admissible factorSpec M T ↔ FactorsWithin M T := by
  constructor
  · intro h input canonical semiprime
    obtain ⟨steps, ⟨finish, run, halt, factors⟩, time⟩ := h input ⟨canonical, semiprime⟩
    exact ⟨steps, finish, run, halt, factors, time⟩
  · intro h input inputOK
    obtain ⟨steps, finish, run, halt, factors, time⟩ := h input inputOK.1 inputOK.2
    exact ⟨steps, ⟨finish, run, halt, factors⟩, time⟩

end RSAMap.PatternQuestions

#print axioms RSAMap.PatternQuestions.linear_implies_polynomial
#print axioms RSAMap.PatternQuestions.no_polynomial_excludes_linear
#print axioms RSAMap.PatternQuestions.execution_time_unique
#print axioms RSAMap.PatternQuestions.complete_family_excludes_improvement
#print axioms RSAMap.PatternQuestions.factor_execution_specializes
#print axioms RSAMap.PatternQuestions.factor_time_specializes

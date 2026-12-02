import RSAMap.MachineModel
import RSAMap.RateLemmas

/-!
# Machine-connected factoring goals

Author: Dom the Developer

Every existence claim below is a definition of a proposition. No existence claim
is introduced as an axiom or as an admitted theorem. The single deterministic
finite-control machine is fixed before all inputs are quantified. Its time is
the length of an actual execution trace in `MachineModel`, not an assigned cost
field on a mathematical factor-selection function.

The root is a strict discrete leading-rate improvement over a fixed conventional
GNFS reference. Continuous L-notation equivalence and comparisons with every
claimed current algorithm are separate obligations. These definitions do not
cover quantum, randomized expected-time, or promise-distribution variants.
-/

namespace RSAMap.Goals

open MachineModel Rates

/-- One fixed machine, correct on all admitted inputs, with the stated rate. -/
def FactorsWithRate (rate : (Nat → Nat) → Prop) : Prop :=
  ∃ M : Machine, ∃ T : Nat → Nat, FactorsWithin M T ∧ rate T

/-- OPEN: a genuine factoring machine with a strictly smaller conventional cube. -/
def RootConjecture : Prop := FactorsWithRate FasterThanConventionalGNFS

/-- OPEN: polynomial time in input bit length, for one fixed classical machine. -/
def PolynomialConjecture : Prop := FactorsWithRate PolynomialTime

/-- OPEN: linear time in input bit length, for explicit factor output. -/
def LinearConjecture : Prop := FactorsWithRate LinearTime

/-- The O(log N) spelling of the same target as O(d), where d is bit length. -/
def LogNumericConjecture : Prop := FactorsWithRate LogNumericTime

/-- Separate stronger target, incompatible with unbounded explicit-output inputs. -/
def LogDigitsConjecture : Prop := FactorsWithRate LogDigitsTime

/-- The root can be parameterized without pretending a fixed constant is timeless. -/
def BelowReferenceConjecture (numerator denominator : Nat) : Prop :=
  FactorsWithRate (LeadingRateBelow numerator denominator)

theorem canonical_length_eq_bitLength {input : List Bool}
    (canonical : Canonical input) : input.length = bitLength (decode input) := by
  have hupper := bitLength_le_of_lt_pow (decode input) input.length
    (decode_lt_pow_length input)
  have hlower := canonical_lower_bound canonical
  have hfit := bitLength_upper (decode input)
  have hpower : 2 ^ (input.length - 1) < 2 ^ bitLength (decode input) :=
    Nat.lt_of_le_of_lt hlower hfit
  have hlog := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpower
  have hpos := canonical_length_pos canonical
  omega

theorem canonical_length_eq_log2_add_one {input : List Bool}
    (canonical : Canonical input) : input.length = (decode input).log2 + 1 := by
  have hpos : decode input ≠ 0 := by
    have hlo := canonical_lower_bound canonical
    have hp := Nat.two_pow_pos (input.length - 1)
    omega
  simpa only [bitLength, ite_eq_right hpos] using canonical_length_eq_bitLength canonical

/-- General transport preserves the same fixed machine and its actual trace bound. -/
theorem transport_rate {P Q : (Nat → Nat) → Prop}
    (implication : ∀ T, P T → Q T) : FactorsWithRate P → FactorsWithRate Q := by
  rintro ⟨M, T, correct, rate⟩
  exact ⟨M, T, correct, implication T rate⟩

/-- The direct route is an AND: semantic correctness AND the strict rate bound. -/
theorem certify_root_candidate (M : Machine) (T : Nat → Nat)
    (correct : FactorsWithin M T) (rate : FasterThanConventionalGNFS T) :
    RootConjecture := ⟨M, T, correct, rate⟩

theorem polynomial_implies_root : PolynomialConjecture → RootConjecture :=
  transport_rate (fun _ h => polynomial_implies_fasterThanConventionalGNFS h)

theorem linear_implies_polynomial : LinearConjecture → PolynomialConjecture :=
  transport_rate (fun _ h => Rates.linear_implies_polynomial h)

theorem linear_implies_root : LinearConjecture → RootConjecture :=
  fun h => polynomial_implies_root (linear_implies_polynomial h)

theorem logNumeric_iff_linear : LogNumericConjecture ↔ LinearConjecture := Iff.rfl

theorem logDigits_implies_linear : LogDigitsConjecture → LinearConjecture :=
  transport_rate (fun _ h => Rates.logDigits_implies_linear h)

/-- The OR branches are sufficient routes, not independent established algorithms. -/
theorem named_routes_imply_root
    (route : PolynomialConjecture ∨ LogNumericConjecture ∨ LinearConjecture) :
    RootConjecture := by
  rcases route with hpoly | hlog | hlinear
  · exact polynomial_implies_root hpoly
  · exact linear_implies_root (logNumeric_iff_linear.mp hlog)
  · exact linear_implies_root hlinear

/-- Pointwise output-bandwidth floor; it is explicitly model-dependent. -/
def ExplicitOutputFloor : Prop :=
  ∀ (M : Machine) (T : Nat → Nat), FactorsWithin M T →
    ∀ input : List Bool, Canonical input → Semiprime (decode input) →
      input.length ≤ 2 * T input.length

theorem explicitOutputFloor_proved : ExplicitOutputFloor := by
  intro M T correct input canonical semiprime
  exact bound_has_linear_floor correct canonical semiprime

/-- The upper bound is still open, although the corresponding output floor is proved. -/
def LinearWithOutputFloorConjecture : Prop :=
  LinearConjecture ∧ ExplicitOutputFloor

theorem linearWithOutputFloor_iff_linear :
    LinearWithOutputFloorConjecture ↔ LinearConjecture := by
  constructor
  · exact And.left
  · intro h
    exact ⟨h, explicitOutputFloor_proved⟩

/-- The infinitude premise needed to turn the pointwise floor into a refutation. -/
def UnboundedSemiprimeInputLengths : Prop :=
  ∀ B : Nat, ∃ input : List Bool,
    Canonical input ∧ Semiprime (decode input) ∧ B ≤ input.length

/-- Conditional refutation: O(log d) cannot emit the factors of unbounded inputs. -/
theorem unbounded_inputs_exclude_logDigits
    (unbounded : UnboundedSemiprimeInputLengths) : ¬ LogDigitsConjecture := by
  rintro ⟨M, T, correct, rate⟩
  obtain ⟨d₀, hsmall⟩ := logDigits_incompatible_with_linear_floor rate
  obtain ⟨input, canonical, semiprime, hlength⟩ := unbounded d₀
  exact hsmall input.length hlength (bound_has_linear_floor correct canonical semiprime)

end RSAMap.Goals

#print axioms RSAMap.Goals.canonical_length_eq_bitLength
#print axioms RSAMap.Goals.canonical_length_eq_log2_add_one
#print axioms RSAMap.Goals.transport_rate
#print axioms RSAMap.Goals.certify_root_candidate
#print axioms RSAMap.Goals.polynomial_implies_root
#print axioms RSAMap.Goals.linear_implies_polynomial
#print axioms RSAMap.Goals.linear_implies_root
#print axioms RSAMap.Goals.logNumeric_iff_linear
#print axioms RSAMap.Goals.logDigits_implies_linear
#print axioms RSAMap.Goals.named_routes_imply_root
#print axioms RSAMap.Goals.explicitOutputFloor_proved
#print axioms RSAMap.Goals.linearWithOutputFloor_iff_linear
#print axioms RSAMap.Goals.unbounded_inputs_exclude_logDigits

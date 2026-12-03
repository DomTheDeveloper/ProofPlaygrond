import RSAMap.BoundedExecution
import RSAMap.RateGoals
import Research.ExactWorstCase
import Research.UnboundedInputs

/-!
# Explicit clocks for the factoring frontier

Author: Dom the Developer

We absorb finite exceptional sizes into an explicit polynomial clock for the
same fixed machine. The clock counts simulated machine transitions, not the
host runtime of the Lean interpreter. All algorithm-existence questions below
remain open; implications and equivalences do not supply a factoring machine.
-/

namespace Research.ClockedFrontier

open RSAMap.MachineModel RSAMap.ExecutionComparison RSAMap.Rates RSAMap.Goals
open RSAMap.BoundedExecution Research.ExactWorstCase

/-- A coefficient and degree fixed before the binary input length. -/
def polynomialClock (coefficient degree bits : Nat) : Nat :=
  coefficient * (bits + 1) ^ degree

/-- Absorb a finite exceptional prefix; this does not efficiently evaluate T. -/
theorem polynomialTime_global_bound {T : Nat → Nat} (rate : PolynomialTime T) :
    ∃ C k, 0 < C ∧ ∀ bits, T bits ≤ polynomialClock C k bits := by
  obtain ⟨C, k, positive, threshold, bound⟩ := rate
  let prefixBound := maximumCost T (List.range threshold)
  refine ⟨C + prefixBound, k, by omega, ?_⟩
  intro bits
  change T bits ≤ (C + prefixBound) * (bits + 1) ^ k
  by_cases large : threshold ≤ bits
  · exact (bound bits large).trans
      (Nat.mul_le_mul_right _ (by omega : C ≤ C + prefixBound))
  · have member : bits ∈ List.range threshold := List.mem_range.mpr (by omega)
    have small : T bits ≤ prefixBound := cost_le_maximumCost T _ member
    have positivePower : 0 < (bits + 1) ^ k := Nat.pow_pos (by omega)
    exact (show T bits ≤ C + prefixBound by omega).trans
      (Nat.le_mul_of_pos_right _ positivePower)

theorem polynomialTime_iff_global_bound (T : Nat → Nat) :
    PolynomialTime T ↔ ∃ C k, 0 < C ∧ ∀ bits, T bits ≤ polynomialClock C k bits := by
  constructor
  · exact polynomialTime_global_bound
  · rintro ⟨C, k, positive, bound⟩
    exact ⟨C, k, positive, 0, fun bits _ => bound bits⟩

theorem polynomialClock_polynomial {C : Nat} (positive : 0 < C) (k : Nat) :
    PolynomialTime (polynomialClock C k) :=
  ⟨C, k, positive, 0, fun _ _ => Nat.le_refl _⟩

theorem factorsWithin_mono {M : Machine} {T U : Nat → Nat}
    (runs : FactorsWithin M T) (bounds : ∀ bits, T bits ≤ U bits) :
    FactorsWithin M U := by
  intro input canonical semiprime
  obtain ⟨steps, finish, trace, halt, factors, within⟩ := runs input canonical semiprime
  exact ⟨steps, finish, trace, halt, factors, within.trans (bounds input.length)⟩

/-- OPEN: a fixed machine returns factors within a fixed polynomial clock. -/
def PolynomialClockedFactoring : Prop :=
  ∃ M : Machine, ∃ C k : Nat, 0 < C ∧
    ∀ input, Admissible input → FactorsInFuel M input (polynomialClock C k input.length)

/-- Equivalent questions; neither side is asserted to hold. -/
theorem polynomialClocked_iff_polynomial :
    PolynomialClockedFactoring ↔ PolynomialConjecture := by
  constructor
  · rintro ⟨M, C, k, positive, runs⟩
    exact ⟨M, polynomialClock C k,
      (factorsWithin_iff_runFor).mpr runs, polynomialClock_polynomial positive k⟩
  · rintro ⟨M, T, runs, rate⟩
    obtain ⟨C, k, positive, global⟩ := polynomialTime_global_bound rate
    exact ⟨M, C, k, positive,
      (factorsWithin_iff_runFor).mp (factorsWithin_mono runs global)⟩

/-- Universal explicit-output clocks cannot have degree zero. -/
theorem universal_polynomial_clock_degree_positive {M : Machine} {C k : Nat}
    (runs : ∀ input, Admissible input →
      FactorsInFuel M input (polynomialClock C k input.length)) : 0 < k := by
  by_contra notPositive
  have zero : k = 0 := by omega
  have bounded : FactorsWithin M (polynomialClock C k) :=
    (factorsWithin_iff_runFor).mpr runs
  obtain ⟨input, valid, large⟩ :=
    Research.UnboundedInputs.exists_large_admissible (2 * C + 1)
  have floor := bound_has_linear_floor bounded valid.1 valid.2
  simp only [polynomialClock, zero, Nat.pow_zero, Nat.mul_one] at floor
  omega

/-- Fixed-parameter quasipolynomial clocks in input bit length. -/
def quasipolynomialClock (coefficient degree level bits : Nat) : Nat :=
  coefficient * (bits + 1) ^ (degree * (bitLength (bits + 1) + 1) ^ level)

theorem quasipolynomialClock_zero_level (C k bits : Nat) :
    quasipolynomialClock C k 0 bits = polynomialClock C k bits := by
  simp [quasipolynomialClock, polynomialClock]

/-- OPEN: one fixed machine meets a fixed quasipolynomial clock from N alone. -/
def QuasipolynomialClockedFactoring : Prop :=
  ∃ M : Machine, ∃ C k level : Nat, 0 < C ∧
    ∀ input, Admissible input →
      FactorsInFuel M input (quasipolynomialClock C k level input.length)

theorem polynomialClocked_implies_quasipolynomial :
    PolynomialClockedFactoring → QuasipolynomialClockedFactoring := by
  rintro ⟨M, C, k, positive, runs⟩
  refine ⟨M, C, k, 0, positive, ?_⟩
  simpa only [quasipolynomialClock_zero_level] using runs

/-- Bound every reachable prefix, including input/work stacks and output. -/
def SpaceWithinFuel (M : Machine) (input : List Bool) (fuel space : Nat) : Prop :=
  ∀ elapsed finish, elapsed ≤ fuel → Runs M elapsed (initial M input) finish →
    storageCells finish ≤ space

theorem clock_gives_space_bound (M : Machine) (input : List Bool) (fuel : Nat) :
    SpaceWithinFuel M input fuel (input.length + 5 * fuel) :=
  peak_space_bound

/-- OPEN, stronger: polynomial time and linear total storage for one machine.
All coefficients and degrees precede every input. -/
def LinearSpacePolynomialClockedFactoring : Prop :=
  ∃ M : Machine, ∃ C k S : Nat, 0 < C ∧ 0 < S ∧
    ∀ input, Admissible input →
      FactorsInFuel M input (polynomialClock C k input.length) ∧
      SpaceWithinFuel M input (polynomialClock C k input.length) (S * (input.length + 1))

theorem linearSpacePolynomial_implies_polynomialClocked :
    LinearSpacePolynomialClockedFactoring → PolynomialClockedFactoring := by
  rintro ⟨M, C, k, S, positive, _spacePositive, runs⟩
  exact ⟨M, C, k, positive, fun input valid => (runs input valid).1⟩

theorem linearSpacePolynomial_implies_polynomial :
    LinearSpacePolynomialClockedFactoring → PolynomialConjecture :=
  fun h => polynomialClocked_iff_polynomial.mp
    (linearSpacePolynomial_implies_polynomialClocked h)

theorem no_quasipolynomial_excludes_polynomial
    (negative : ¬ QuasipolynomialClockedFactoring) : ¬ PolynomialConjecture :=
  fun h => negative (polynomialClocked_implies_quasipolynomial
    (polynomialClocked_iff_polynomial.mpr h))

end Research.ClockedFrontier

#print axioms Research.ClockedFrontier.polynomialTime_global_bound
#print axioms Research.ClockedFrontier.polynomialTime_iff_global_bound
#print axioms Research.ClockedFrontier.polynomialClock_polynomial
#print axioms Research.ClockedFrontier.factorsWithin_mono
#print axioms Research.ClockedFrontier.polynomialClocked_iff_polynomial
#print axioms Research.ClockedFrontier.universal_polynomial_clock_degree_positive
#print axioms Research.ClockedFrontier.quasipolynomialClock_zero_level
#print axioms Research.ClockedFrontier.polynomialClocked_implies_quasipolynomial
#print axioms Research.ClockedFrontier.clock_gives_space_bound
#print axioms Research.ClockedFrontier.linearSpacePolynomial_implies_polynomialClocked
#print axioms Research.ClockedFrontier.linearSpacePolynomial_implies_polynomial
#print axioms Research.ClockedFrontier.no_quasipolynomial_excludes_polynomial

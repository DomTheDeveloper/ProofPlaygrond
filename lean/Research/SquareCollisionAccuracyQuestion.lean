import Research.SquareCollisionQuestion
import Research.SquareCollisionIntervalDecode

/-!
# Polynomial additive accuracy for square-collision counting

One deterministic machine and one pair of accuracy constants work on every
canonical input in the odd semiprime promise. A valid estimated count gives a
verified arithmetic search containing polynomially many candidates.
-/

namespace Research.SquareCollisionQuestion

open RSAMap.MachineModel RSAMap.PatternQuestions SquareCollisionCount

def errorBudget (A k : ℕ) (input : List Bool) : ℕ := A*(input.length+1)^k

/-- The two inequalities express an absolute additive error at most the budget. -/
def additiveOutput (A k : ℕ) : Specification := fun input left right =>
  Canonical left ∧ right = [] ∧ ∃ h : decode input ≠ 0,
    let C := @count (decode input) ⟨h⟩
    decode left ≤ C + errorBudget A k input ∧ C ≤ decode left + errorBudget A k input

/-- Open uniform classical bit-machine question. -/
def PolynomialAdditiveSquareCollisionCounting : Prop :=
  ∃ A k : ℕ, HasPolynomialMethod inputs (additiveOutput A k)

theorem exact_implies_zero_error (h : PolynomialSquareCollisionCounting) :
    HasPolynomialMethod inputs (additiveOutput 0 0) := by
  obtain ⟨M, T, solves, cost⟩ := h
  refine ⟨M, T, ?_, cost⟩
  intro input admitted
  obtain ⟨steps, ⟨finish, run, halt, canonical, right, nz, value⟩, time⟩ :=
    solves input admitted
  refine ⟨steps, ⟨finish, run, halt, canonical, right, nz, ?_⟩, time⟩
  simp [errorBudget, value]

theorem exact_implies_additive (h : PolynomialSquareCollisionCounting) :
    PolynomialAdditiveSquareCollisionCounting :=
  ⟨0, 0, exact_implies_zero_error h⟩

private theorem restore_product {n p q m E : ℕ} (nz : n ≠ 0)
    (hn : n = p*q) (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q)
    (hpq : p < q) (hlo : m ≤ @count n ⟨nz⟩ + E) (hhi : @count n ⟨nz⟩ ≤ m + E) :
    intervalCount n (m-E) (m+E) = some (@count n ⟨nz⟩) ∧
    intervalLength n (m-E) (m+E) ≤ E/4+1 := by
  subst n
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  exact intervalCount_of_estimate hp hq hop hoq hpq hlo hhi

/-- Arithmetic recovery from any valid estimator output, including a bound
on the number of candidates inspected. -/
theorem restore_additive_output {A k : ℕ} {input left right : List Bool}
    (hi : inputs input) (ho : additiveOutput A k input left right) :
    let n := decode input
    let m := decode left
    let E := errorBudget A k input
    ∃ nz : n ≠ 0, intervalCount n (m-E) (m+E) = some (@count n ⟨nz⟩) ∧
      intervalLength n (m-E) (m+E) ≤ E/4+1 := by
  obtain ⟨_, p, q, hp, hq, hq₂, hqp, hn⟩ := hi
  obtain ⟨_, _, nz, hlo, hhi⟩ := ho
  refine ⟨nz, restore_product nz (hn.trans (Nat.mul_comm p q)) hq hp
    (hq.odd_of_ne_two (by omega)) (hp.odd_of_ne_two (by omega)) hqp hlo hhi⟩

end Research.SquareCollisionQuestion

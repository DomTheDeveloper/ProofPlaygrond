import RSAMap.RateGoals
import RSAMap.ExecutionComparison

/-!
# Polynomial costs, complete phases, and the amortization bottleneck

Author: Dom the Developer

All rates below are functions of the binary input length. The numeric closure
lemmas are separate from the final theorems that require actual contiguous
machine traces. In particular, polynomial amortized query cost can only imply a
polynomial preprocessing cost when the number of queries is also polynomial.
No factoring machine is constructed or assumed to exist unconditionally.
-/

namespace Research.PolynomialAccounting

open RSAMap.MachineModel RSAMap.ExecutionComparison RSAMap.Rates

/-- Eventual domination preserves a polynomial upper bound. -/
theorem polynomial_of_eventually_le {f g : Nat → Nat}
    (dominated : EventuallyLE f g) (polynomial : PolynomialTime g) :
    PolynomialTime f := by
  obtain ⟨first, compare⟩ := dominated
  obtain ⟨C, k, positive, second, bound⟩ := polynomial
  refine ⟨C, k, positive, max first second, ?_⟩
  intro n large
  exact Nat.le_trans
    (compare n (Nat.le_trans (Nat.le_max_left _ _) large))
    (bound n (Nat.le_trans (Nat.le_max_right _ _) large))

/-- Pointwise domination is a useful special case. -/
theorem polynomial_of_le {f g : Nat → Nat}
    (dominated : ∀ n, f n ≤ g n) (polynomial : PolynomialTime g) :
    PolynomialTime f :=
  polynomial_of_eventually_le ⟨0, fun n _ => dominated n⟩ polynomial

theorem polynomial_constant (value : Nat) : PolynomialTime (fun _ => value) := by
  refine ⟨value + 1, 0, by omega, 0, ?_⟩
  intro n _
  simp

theorem polynomial_identity : PolynomialTime (fun n => n) := by
  refine ⟨1, 1, by decide, 0, ?_⟩
  intro n _
  simp

/-- A sum has one common threshold and a fixed exponent independent of n. -/
theorem polynomial_add {f g : Nat → Nat}
    (left : PolynomialTime f) (right : PolynomialTime g) :
    PolynomialTime (fun n => f n + g n) := by
  obtain ⟨C, k, hC, first, boundF⟩ := left
  obtain ⟨D, l, hD, second, boundG⟩ := right
  refine ⟨C + D, k + l, by omega, max first second, ?_⟩
  intro n large
  have fBound := boundF n (Nat.le_trans (Nat.le_max_left _ _) large)
  have gBound := boundG n (Nat.le_trans (Nat.le_max_right _ _) large)
  have fk : (n + 1) ^ k ≤ (n + 1) ^ (k + l) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have gl : (n + 1) ^ l ≤ (n + 1) ^ (k + l) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc
    f n + g n ≤ C * (n + 1) ^ k + D * (n + 1) ^ l :=
      Nat.add_le_add fBound gBound
    _ ≤ C * (n + 1) ^ (k + l) + D * (n + 1) ^ (k + l) :=
      Nat.add_le_add (Nat.mul_le_mul_left C fk) (Nat.mul_le_mul_left D gl)
    _ = (C + D) * (n + 1) ^ (k + l) := (Nat.add_mul _ _ _).symm

/-- Multiplying polynomial query counts by polynomial query costs stays polynomial. -/
theorem polynomial_mul {f g : Nat → Nat}
    (left : PolynomialTime f) (right : PolynomialTime g) :
    PolynomialTime (fun n => f n * g n) := by
  obtain ⟨C, k, hC, first, boundF⟩ := left
  obtain ⟨D, l, hD, second, boundG⟩ := right
  refine ⟨C * D, k + l, Nat.mul_pos hC hD, max first second, ?_⟩
  intro n large
  calc
    f n * g n ≤ (C * (n + 1) ^ k) * (D * (n + 1) ^ l) :=
      Nat.mul_le_mul
        (boundF n (Nat.le_trans (Nat.le_max_left _ _) large))
        (boundG n (Nat.le_trans (Nat.le_max_right _ _) large))
    _ = (C * D) * (n + 1) ^ (k + l) := by
      simp [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm]

theorem polynomial_max {f g : Nat → Nat}
    (left : PolynomialTime f) (right : PolynomialTime g) :
    PolynomialTime (fun n => max (f n) (g n)) :=
  polynomial_of_le (fun n => by omega) (polynomial_add left right)

/-- Nonnegative costs cannot cancel each other inside a polynomial total. -/
theorem polynomial_add_iff (f g : Nat → Nat) :
    PolynomialTime (fun n => f n + g n) ↔ PolynomialTime f ∧ PolynomialTime g := by
  constructor
  · intro total
    exact ⟨polynomial_of_le (fun n => by omega) total,
      polynomial_of_le (fun n => by omega) total⟩
  · rintro ⟨left, right⟩
    exact polynomial_add left right

theorem polynomial_max_iff (f g : Nat → Nat) :
    PolynomialTime (fun n => max (f n) (g n)) ↔
      PolynomialTime f ∧ PolynomialTime g := by
  constructor
  · intro total
    exact ⟨polynomial_of_le (fun n => Nat.le_max_left _ _) total,
      polynomial_of_le (fun n => Nat.le_max_right _ _) total⟩
  · rintro ⟨left, right⟩
    exact polynomial_max left right

/-- The complete first-answer envelope retains all four charged phases. -/
def phaseTotal (build setup online verify : Nat → Nat) (n : Nat) : Nat :=
  build n + setup n + online n + verify n

/-- The sum of four nonnegative phase envelopes is polynomial exactly when
each envelope is polynomial. No tightness of the chosen envelopes is asserted. -/
theorem polynomial_phaseTotal_iff (build setup online verify : Nat → Nat) :
    PolynomialTime (phaseTotal build setup online verify) ↔
      PolynomialTime build ∧ PolynomialTime setup ∧
      PolynomialTime online ∧ PolynomialTime verify := by
  constructor
  · intro total
    refine ⟨polynomial_of_le (fun n => ?_) total,
      polynomial_of_le (fun n => ?_) total,
      polynomial_of_le (fun n => ?_) total,
      polynomial_of_le (fun n => ?_) total⟩ <;>
      simp only [phaseTotal] <;> omega
  · rintro ⟨hb, hs, ho, hv⟩
    exact polynomial_add (polynomial_add (polynomial_add hb hs) ho) hv

/-- This is the numerical bottleneck before any asymptotic specialization. -/
theorem amortized_total_le {build perQuery queryBound : Nat} {times : List Nat}
    (budget : AmortizedBudget build times perQuery)
    (count : times.length ≤ queryBound) :
    build + times.sum ≤ queryBound * perQuery :=
  Nat.le_trans budget (Nat.mul_le_mul_right perQuery count)

/-- Polynomial count and polynomial amortized cost bound the complete batch. -/
theorem polynomial_amortized_total
    (build count perQuery : Nat → Nat) (times : Nat → List Nat)
    (countPolynomial : PolynomialTime count)
    (costPolynomial : PolynomialTime perQuery)
    (budgets : ∀ n, AmortizedBudget (build n) (times n) (perQuery n))
    (counts : ∀ n, (times n).length ≤ count n) :
    PolynomialTime (fun n => build n + (times n).sum) :=
  polynomial_of_le
    (fun n => amortized_total_le (budgets n) (counts n))
    (polynomial_mul countPolynomial costPolynomial)

/-- In particular, amortization over polynomially many queries cannot hide an
expensive setup behind a small per-query number. -/
theorem polynomial_preprocessing_of_amortized
    (build count perQuery : Nat → Nat) (times : Nat → List Nat)
    (countPolynomial : PolynomialTime count)
    (costPolynomial : PolynomialTime perQuery)
    (budgets : ∀ n, AmortizedBudget (build n) (times n) (perQuery n))
    (counts : ∀ n, (times n).length ≤ count n) : PolynomialTime build :=
  polynomial_of_le (fun n => by omega)
    (polynomial_amortized_total build count perQuery times
      countPolynomial costPolynomial budgets counts)

/-- A nonpolynomial build and polynomial amortized cost force a nonpolynomial
query count in this exact accounting model. -/
theorem nonpolynomial_build_forces_nonpolynomial_count
    (build perQuery : Nat → Nat) (times : Nat → List Nat)
    (buildNotPolynomial : ¬ PolynomialTime build)
    (costPolynomial : PolynomialTime perQuery)
    (budgets : ∀ n, AmortizedBudget (build n) (times n) (perQuery n)) :
    ¬ PolynomialTime (fun n => (times n).length) := by
  intro countPolynomial
  exact buildNotPolynomial
    (polynomial_preprocessing_of_amortized build (fun n => (times n).length)
      perQuery times countPolynomial costPolynomial budgets (fun _ => Nat.le_refl _))

/-- The query-count condition is substantive: an exponential-size batch can
amortize its equally large build to a constant numerical budget per query. -/
theorem exponential_batch_constant_amortization (n : Nat) :
    AmortizedBudget (2 ^ n) (List.replicate (2 ^ n) 1) 2 := by
  simp [AmortizedBudget, Nat.mul_two]

/-- Phase envelopes imply a trace envelope only when real phase certificates
start from the actual input and continue contiguously on the same machine. -/
theorem phase_bounds_certify_execution
    (M : Machine) (build setup online verify : Nat → Nat)
    (certificates : ∀ input, Admissible input →
      ∃ c : PhasedFactorExecution M input,
        c.buildSteps ≤ build input.length ∧ c.setupSteps ≤ setup input.length ∧
        c.onlineSteps ≤ online input.length ∧ c.verifySteps ≤ verify input.length) :
    FactorsWithin M (phaseTotal build setup online verify) := by
  apply phased_uniform_bound
  intro input valid
  obtain ⟨c, hb, hs, ho, hv⟩ := certificates input valid
  refine ⟨c, ?_⟩
  simp only [PhasedFactorExecution.firstAnswer, phaseTotal]
  omega

/-- Conditional machine-connected conclusion: every charged phase must have a
polynomial bound, in addition to the supplied correctness/trace certificates. -/
theorem polynomial_phases_certify_factoring
    (M : Machine) (build setup online verify : Nat → Nat)
    (buildPolynomial : PolynomialTime build) (setupPolynomial : PolynomialTime setup)
    (onlinePolynomial : PolynomialTime online) (verifyPolynomial : PolynomialTime verify)
    (certificates : ∀ input, Admissible input →
      ∃ c : PhasedFactorExecution M input,
        c.buildSteps ≤ build input.length ∧ c.setupSteps ≤ setup input.length ∧
        c.onlineSteps ≤ online input.length ∧ c.verifySteps ≤ verify input.length) :
    RSAMap.Goals.PolynomialConjecture :=
  ⟨M, phaseTotal build setup online verify,
    phase_bounds_certify_execution M build setup online verify certificates,
    (polynomial_phaseTotal_iff build setup online verify).mpr
      ⟨buildPolynomial, setupPolynomial, onlinePolynomial, verifyPolynomial⟩⟩

/-- This theorem connects amortized accounting to actual contiguous execution.
Query encodings and application-specific outputs are separate obligations. -/
theorem polynomial_charged_batch_execution
    (M : Machine) (build count perQuery : Nat → Nat) (times : Nat → List Nat)
    (start prepared finish : Nat → Config M)
    (countPolynomial : PolynomialTime count) (costPolynomial : PolynomialTime perQuery)
    (budgets : ∀ n, AmortizedBudget (build n) (times n) (perQuery n))
    (counts : ∀ n, (times n).length ≤ count n)
    (setup : ∀ n, Runs M (build n) (start n) (prepared n))
    (batch : ∀ n, RunBatch M (times n) (prepared n) (finish n)) :
    ∃ total : Nat → Nat, PolynomialTime total ∧
      ∀ n, Runs M (total n) (start n) (finish n) := by
  exact ⟨fun n => build n + (times n).sum,
    polynomial_amortized_total build count perQuery times
      countPolynomial costPolynomial budgets counts,
    fun n => charged_reusable_prefix (setup n) (batch n)⟩

/-- A polynomial transition budget also supplies a polynomial storage envelope
for every prefix of the same bounded-bandwidth computation. -/
theorem polynomial_peak_storage_envelope {time : Nat → Nat}
    (polynomial : PolynomialTime time) :
    PolynomialTime (fun n => n + 5 * time n) ∧
      ∀ (M : Machine) (input : List Bool) (elapsed : Nat) (finish : Config M),
        elapsed ≤ time input.length → Runs M elapsed (initial M input) finish →
          storageCells finish ≤ input.length + 5 * time input.length := by
  refine ⟨polynomial_add polynomial_identity
    (polynomial_mul (polynomial_constant 5) polynomial), ?_⟩
  intro M input elapsed finish within trace
  exact peak_space_bound elapsed finish within trace

end Research.PolynomialAccounting

#print axioms Research.PolynomialAccounting.polynomial_of_eventually_le
#print axioms Research.PolynomialAccounting.polynomial_of_le
#print axioms Research.PolynomialAccounting.polynomial_constant
#print axioms Research.PolynomialAccounting.polynomial_identity
#print axioms Research.PolynomialAccounting.polynomial_add
#print axioms Research.PolynomialAccounting.polynomial_mul
#print axioms Research.PolynomialAccounting.polynomial_max
#print axioms Research.PolynomialAccounting.polynomial_add_iff
#print axioms Research.PolynomialAccounting.polynomial_max_iff
#print axioms Research.PolynomialAccounting.polynomial_phaseTotal_iff
#print axioms Research.PolynomialAccounting.amortized_total_le
#print axioms Research.PolynomialAccounting.polynomial_amortized_total
#print axioms Research.PolynomialAccounting.polynomial_preprocessing_of_amortized
#print axioms Research.PolynomialAccounting.nonpolynomial_build_forces_nonpolynomial_count
#print axioms Research.PolynomialAccounting.exponential_batch_constant_amortization
#print axioms Research.PolynomialAccounting.phase_bounds_certify_execution
#print axioms Research.PolynomialAccounting.polynomial_phases_certify_factoring
#print axioms Research.PolynomialAccounting.polynomial_charged_batch_execution
#print axioms Research.PolynomialAccounting.polynomial_peak_storage_envelope

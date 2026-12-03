import Research.Hilo
import RSAMap.MachineModel

/-!
# Recovering an ordered semiprime pair from smaller-factor thresholds

Author: Dom the Developer

The exact query budget is half the input's bit length, rounded up. The
threshold function is explicit in the interface. The theorem charges queries
separately from the work of implementing the threshold or doing arithmetic.
-/

namespace Research.FactorThreshold

open RSAMap.MachineModel

/-- The maximum bit width of the smaller factor of a distinct semiprime. -/
def queryCount (input : List Bool) : Nat := (input.length + 1) / 2

/-- The two returned coordinates are the ordered pair and the query trace. -/
def recover (threshold : Nat → Nat → Bool) (input : List Bool) :
    (Nat × Nat) × List Nat :=
  let N := decode input
  let (q, trace) := Hilo.search (threshold N) (queryCount input) 0
  ((N / q, q), trace)

theorem smaller_lt_pow_queryCount {input : List Bool} {p q : Nat}
    (factors : OrderedFactors (decode input) p q) :
    q < 2 ^ queryCount input := by
  obtain ⟨_, qPrime, ordered, product⟩ := factors
  have qPos : 0 < q := by have := qPrime.1; omega
  have square : q * q < decode input := by
    rw [← product]
    exact Nat.mul_lt_mul_of_pos_right ordered qPos
  have power : 2 ^ input.length ≤ 2 ^ (queryCount input + queryCount input) := by
    apply Nat.pow_le_pow_right (by decide)
    unfold queryCount
    omega
  have upper := Nat.lt_of_lt_of_le (Nat.lt_trans square (decode_lt_pow_length input)) power
  rw [Nat.pow_add] at upper
  apply Nat.lt_of_not_ge
  intro tooLarge
  have lower : 2 ^ queryCount input * 2 ^ queryCount input ≤ q * q :=
    Nat.mul_le_mul tooLarge tooLarge
  omega

/-- Thresholds for the smaller prime suffice to recover both factors. -/
theorem recover_correct {input : List Bool} {p q : Nat}
    (threshold : Nat → Nat → Bool) (factors : OrderedFactors (decode input) p q)
    (spec : ∀ t, threshold (decode input) t = true ↔ t ≤ q) :
    (recover threshold input).1 = (p, q) := by
  have small := smaller_lt_pow_queryCount factors
  have found : (Hilo.search (threshold (decode input)) (queryCount input) 0).1 = q :=
    Hilo.search_correct _ q spec _ 0 (Nat.zero_le _) (by simpa only [Nat.zero_add] using small)
  have quotient : decode input / q = p := by
    rw [← factors.2.2.2]
    exact Nat.mul_div_cancel p (by have := factors.2.1.1; omega)
  change (decode input / (Hilo.search (threshold (decode input)) (queryCount input) 0).1,
    (Hilo.search (threshold (decode input)) (queryCount input) 0).1) = (p, q)
  rw [found, quotient]

theorem recover_query_count (threshold : Nat → Nat → Bool) (input : List Bool) :
    (recover threshold input).2.length = queryCount input := by
  exact Hilo.exact_queries _ _ _

/-- A per-query cost bound gives the charged total for all threshold calls. -/
theorem recover_query_charge (threshold : Nat → Nat → Bool) (input : List Bool)
    (cost : Nat → Nat) (C : Nat) (bound : ∀ t, cost t ≤ C) :
    Hilo.queryCharge cost (recover threshold input).2 ≤ queryCount input * C :=
  Hilo.search_query_charge_bound _ _ _ _ _ bound

end Research.FactorThreshold

#print axioms Research.FactorThreshold.smaller_lt_pow_queryCount
#print axioms Research.FactorThreshold.recover_correct
#print axioms Research.FactorThreshold.recover_query_count
#print axioms Research.FactorThreshold.recover_query_charge

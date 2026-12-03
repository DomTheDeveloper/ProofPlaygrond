import Std

/-!
# Materialized candidate counts and a total-cost lower bound

These are arithmetic and accounting theorems, not a factor-recovery algorithm.
No large list is evaluated. `candidates` names the existing explicit-list
representation only so that its length can be related to an input-size band.

The operational assumption is explicit: a ledger's `build` field must charge
at least one unit per materialized candidate. This file does not prove a
compiler/runtime refinement or assign seconds to a unit. All ledger fields
share one chosen nonnegative integral cost unit; storage is not added to time.
-/

namespace LargeCostBounds

/-- The usual positive binary-size band, expressed without a logarithm. -/
def BitBand (bits n : Nat) : Prop :=
  2 ^ (bits - 1) ≤ n ∧ n < 2 ^ bits

/-- A supplied certificate that `bound` is the integer square root of `n`. -/
structure RootCertificate (n bound : Nat) : Prop where
  lower : bound * bound ≤ n
  upper : n < (bound + 1) * (bound + 1)

/-- The explicit list under audit; this definition is never evaluated at large sizes. -/
def candidates (bound : Nat) : List Nat := List.range' 2 (bound - 1)

structure Ledger where
  build : Nat
  setup : Nat
  online : Nat
  verification : Nat

def Ledger.total (cost : Ledger) : Nat :=
  cost.build + cost.setup + cost.online + cost.verification

/-- The charged-build premise is a model assumption, not an implementation theorem. -/
def ChargesMaterialization (cost : Ledger) (bound : Nat) : Prop :=
  (candidates bound).length ≤ cost.build

theorem candidate_length (bound : Nat) :
    (candidates bound).length = bound - 1 := by
  simp [candidates]

/-- A square-root coverage bound for a `2*k`-bit input must have exponential size. -/
theorem root_lower_of_even_bit_lower (n bound k : Nat)
    (positive : 1 ≤ k) (lower : 2 ^ (2 * k - 1) ≤ n)
    (rootUpper : n < (bound + 1) * (bound + 1)) :
    2 ^ (k - 1) ≤ bound := by
  have powerBound : 2 ^ (k - 1) * 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_not_gt
  intro tooSmall
  have step : bound + 1 ≤ 2 ^ (k - 1) := tooSmall
  have squareBound := Nat.mul_le_mul step step
  have contradiction := Nat.le_trans squareBound (Nat.le_trans powerBound lower)
  exact Nat.not_le_of_gt rootUpper contradiction

/-- The matching upper bound uses the lower half of the root certificate. -/
theorem root_upper_of_even_bit_upper (n bound k : Nat)
    (upper : n < 2 ^ (2 * k)) (rootLower : bound * bound ≤ n) :
    bound < 2 ^ k := by
  apply Nat.lt_of_not_ge
  intro tooLarge
  have squareBound := Nat.mul_le_mul tooLarge tooLarge
  have powerEq : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [powerEq] at squareBound
  exact Nat.not_le_of_gt upper (Nat.le_trans squareBound rootLower)

/-- A factor-of-two bracket suffices to establish exponential candidate growth. -/
theorem even_bit_candidate_bracket (n bound k : Nat)
    (positive : 1 ≤ k) (band : BitBand (2 * k) n)
    (root : RootCertificate n bound) :
    2 ^ (k - 1) - 1 ≤ (candidates bound).length ∧
      (candidates bound).length ≤ 2 ^ k - 2 := by
  rw [candidate_length]
  have lower := root_lower_of_even_bit_lower n bound k positive band.1 root.upper
  have upper := root_upper_of_even_bit_upper n bound k band.2 root.lower
  constructor
  · exact Nat.sub_le_sub_right lower 1
  · omega

theorem build_le_total (cost : Ledger) : cost.build ≤ cost.total := by
  unfold Ledger.total
  omega

/-- Later nonnegative cost components cannot cancel a charged construction cost. -/
theorem materialization_le_total (cost : Ledger) (bound : Nat)
    (charged : ChargesMaterialization cost bound) :
    (candidates bound).length ≤ cost.total := by
  exact Nat.le_trans charged (build_le_total cost)

theorem even_bit_total_lower (n bound k : Nat) (cost : Ledger)
    (positive : 1 ≤ k) (band : BitBand (2 * k) n)
    (root : RootCertificate n bound)
    (charged : ChargesMaterialization cost bound) :
    2 ^ (k - 1) - 1 ≤ cost.total := by
  exact Nat.le_trans (even_bit_candidate_bracket n bound k positive band root).1
    (materialization_le_total cost bound charged)

/-- An advertised budget below the proved lower bound is inconsistent with the model. -/
theorem even_bit_small_budget_impossible (n bound k budget : Nat) (cost : Ledger)
    (positive : 1 ≤ k) (band : BitBand (2 * k) n)
    (root : RootCertificate n bound)
    (charged : ChargesMaterialization cost bound)
    (small : budget < 2 ^ (k - 1) - 1) :
    ¬ cost.total ≤ budget := by
  have lower := even_bit_total_lower n bound k cost positive band root charged
  omega

/-- A symbolic consequence for every 1024-bit input under the stated model. -/
theorem total_lower_1024 (n bound : Nat) (cost : Ledger)
    (band : BitBand 1024 n) (root : RootCertificate n bound)
    (charged : ChargesMaterialization cost bound) :
    2 ^ 511 - 1 ≤ cost.total := by
  have lower := even_bit_total_lower n bound 512 cost (by decide) band root charged
  simpa only [show 512 - 1 = 511 from rfl] using lower

/-- A symbolic consequence for every 2048-bit input under the stated model. -/
theorem total_lower_2048 (n bound : Nat) (cost : Ledger)
    (band : BitBand 2048 n) (root : RootCertificate n bound)
    (charged : ChargesMaterialization cost bound) :
    2 ^ 1023 - 1 ≤ cost.total := by
  have lower := even_bit_total_lower n bound 1024 cost (by decide) band root charged
  simpa only [show 1024 - 1 = 1023 from rfl] using lower

end LargeCostBounds

#print axioms LargeCostBounds.candidate_length
#print axioms LargeCostBounds.root_lower_of_even_bit_lower
#print axioms LargeCostBounds.root_upper_of_even_bit_upper
#print axioms LargeCostBounds.even_bit_candidate_bracket
#print axioms LargeCostBounds.build_le_total
#print axioms LargeCostBounds.materialization_le_total
#print axioms LargeCostBounds.even_bit_total_lower
#print axioms LargeCostBounds.even_bit_small_budget_impossible
#print axioms LargeCostBounds.total_lower_1024
#print axioms LargeCostBounds.total_lower_2048

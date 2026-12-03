import Sieve.Synthesis

/-!
# Conditional cost accounting for the finite synthesizer

This companion leaves the release-4 implementation unchanged. It connects its
proved DP-row count to cost claims only when an explicit accounting premise is
provided. A row count is not by itself a machine-runtime or bit-operation bound.

`commonPlanning` is a caller-supplied number in the existing implementation. The
last theorem exhibits zero declared charge together with three counted rows.
Thus a cost-refinement premise cannot be obtained merely from optimality of the
declared objective.

All inequalities use natural-number charges in one consistent unit. No theorem
here asserts an asymptotic L bound, a factoring algorithm, or cryptographic-size
factor recovery.
-/

namespace CertifiedSieve.CostAccounting

section SynthesisBounds

variable {α : Type}
  (eval : Nat → α → Bool) (weight : Nat → Nat) (good : α → Bool)
  (domain : List α) (labels : List Nat) (build setup : List Nat → Nat)
  (uses verifyWeight commonPlanning : Nat)

local notation "result" =>
  Synthesis.synthesize eval weight good domain labels build setup uses verifyWeight commonPlanning

local notation "safeCount" =>
  List.length (Generator.safeLabels eval good domain labels)

/-- This is a lower bound on the proved event counter, with no runtime claim. -/
theorem row_counter_floor : 3 ^ safeCount ≤ (result).dpRows := by
  have rows := Synthesis.synthesize_dp_rows eval weight good domain labels build setup
    uses verifyWeight commonPlanning
  dsimp only at rows
  rw [rows]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- A declared charge becomes a lower bound on a supplied work value only through
the explicit refinement premise. A zero row tariff gives only a zero bound. -/
theorem work_floor_of_row_refinement (rowTariff work : Nat)
    (refinement : rowTariff * (result).dpRows ≤ work) :
    rowTariff * 3 ^ safeCount ≤ work := by
  exact Nat.le_trans
    (Nat.mul_le_mul_left rowTariff
      (row_counter_floor eval weight good domain labels build setup uses verifyWeight commonPlanning))
    refinement

/-- A proposed work budget is impossible when it lies below the row floor and
the event-to-work refinement premise holds. -/
theorem budget_excluded_of_row_refinement (rowTariff work budget : Nat)
    (refinement : rowTariff * (result).dpRows ≤ work)
    (tooSmall : budget < rowTariff * 3 ^ safeCount) :
    budget < work := by
  exact Nat.lt_of_lt_of_le tooSmall
    (work_floor_of_row_refinement eval weight good domain labels build setup uses
      verifyWeight commonPlanning rowTariff work refinement)

/-- Charging the proved rows to the common planning field transfers the floor
to the declared total. This proves neither the premise nor machine cost. -/
theorem declared_charge_floor_of_planning_accounting (rowTariff : Nat)
    (planningAccounts : rowTariff * (result).dpRows ≤ commonPlanning) :
    rowTariff * (result).dpRows ≤ (result).charge ∧
      rowTariff * 3 ^ safeCount ≤ (result).charge := by
  have ledger := Synthesis.synthesize_charge_ledger eval weight good domain labels
    build setup uses verifyWeight commonPlanning
  dsimp only at ledger
  have covers : rowTariff * (result).dpRows ≤ (result).charge := by omega
  exact ⟨covers,
    work_floor_of_row_refinement eval weight good domain labels build setup uses
      verifyWeight commonPlanning rowTariff (result).charge covers⟩

end SynthesisBounds

/-- Concrete evidence that the existing declared objective does not
automatically charge its own planner, even for a one-use request. -/
theorem unpriced_rows_example :
    let r := Synthesis.synthesize (fun (_ : Nat) (_ : Nat) => true)
      (fun _ => 0) (fun _ => true) [] [] (fun _ => 0) (fun _ => 0) 1 0 0
    r.charge = 0 ∧ r.dpRows = 3 := by
  decide

end CertifiedSieve.CostAccounting

#print axioms CertifiedSieve.CostAccounting.row_counter_floor
#print axioms CertifiedSieve.CostAccounting.work_floor_of_row_refinement
#print axioms CertifiedSieve.CostAccounting.budget_excluded_of_row_refinement
#print axioms CertifiedSieve.CostAccounting.declared_charge_floor_of_planning_accounting
#print axioms CertifiedSieve.CostAccounting.unpriced_rows_example

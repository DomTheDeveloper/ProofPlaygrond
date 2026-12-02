import PrimeGraph.Equivalence

/-! Actual trace accounting. By Dom the Developer. -/
namespace PrimeGraph.CostAccounting
open PrimeGraph.MachineModel PrimeGraph.Equivalence

theorem runs_append {M : Machine} {a b : Nat} {start middle finish : Config M}
    (left : Runs M a start middle) (right : Runs M b middle finish) :
    Runs M (a + b) start finish := by
  induction left with
  | zero => simpa using right
  | succ first _ ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Runs.succ first (ih right)

structure PhasedFactorExecution (M : Machine) (input : List Bool) where
  buildSteps : Nat
  setupSteps : Nat
  onlineSteps : Nat
  verifySteps : Nat
  afterBuild : Config M
  afterSetup : Config M
  afterOnline : Config M
  finish : Config M
  build : Runs M buildSteps (initial M input) afterBuild
  setup : Runs M setupSteps afterBuild afterSetup
  online : Runs M onlineSteps afterSetup afterOnline
  verify : Runs M verifySteps afterOnline finish
  halt : Halted M finish
  factors : OrderedFactors (decode input) (decode finish.left) (decode finish.right)

def PhasedFactorExecution.firstAnswer {M : Machine} {input : List Bool}
    (c : PhasedFactorExecution M input) : Nat :=
  c.buildSteps + c.setupSteps + c.onlineSteps + c.verifySteps

theorem phases_certify_firstAnswer {M : Machine} {input : List Bool}
    (c : PhasedFactorExecution M input) : FactorExecution M input c.firstAnswer := by
  exact ⟨c.finish,
    runs_append (runs_append (runs_append c.build c.setup) c.online) c.verify,
    c.halt, c.factors⟩

theorem firstAnswer_includes_build {M : Machine} {input : List Bool}
    (c : PhasedFactorExecution M input) : c.buildSteps ≤ c.firstAnswer := by
  simp only [PhasedFactorExecution.firstAnswer]
  omega

theorem firstAnswer_includes_online {M : Machine} {input : List Bool}
    (c : PhasedFactorExecution M input) : c.onlineSteps ≤ c.firstAnswer := by
  simp only [PhasedFactorExecution.firstAnswer]
  omega

theorem firstAnswer_time_unique {M : Machine} {input : List Bool}
    (c : PhasedFactorExecution M input) {t : Nat}
    (h : FactorExecution M input t) : c.firstAnswer = t := by
  obtain ⟨finish, run, halt, _⟩ := h
  have hrun := runs_append (runs_append (runs_append c.build c.setup) c.online) c.verify
  exact (halting_runs_unique hrun c.halt run halt).1

/-- A formal counterexample to inferring faster execution from fewer states alone. -/
theorem fewer_states_does_not_imply_faster :
    ¬(∀ oldStates newStates oldCost newCost : Nat,
      newStates < oldStates → newStates * newCost < oldStates * oldCost) := by
  intro h
  have bad := h 2 1 1 3 (by decide)
  omega

/-- Polynomially many calls still have to pay for each oracle evaluation. -/
theorem calls_charge_oracle (n cost : Nat) (hn : 1 ≤ n) : cost ≤ n * cost := by
  calc
    cost = 1 * cost := (Nat.one_mul cost).symm
    _ ≤ n * cost := Nat.mul_le_mul_right cost hn

end PrimeGraph.CostAccounting

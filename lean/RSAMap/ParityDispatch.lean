import RSAMap.ExecutionComparison

/-!
# Parity dispatch in the finite-control machine model

Author: Dom the Developer

A single transition reads the low input bit, enters a tagged copy of the
appropriate machine, and leaves the stacks and outputs untouched. The branch
then executes with its original transition count.
-/

namespace RSAMap.ParityDispatch

open MachineModel ExecutionComparison

private def select (even odd : Machine) : Bool → Machine
  | false => even
  | true => odd

private def combinedStates (even odd : Machine) : Nat :=
  (even.states + 1) + (odd.states + 1)

private def tag (even odd : Machine) (isOdd : Bool) :
    Fin ((select even odd isOdd).states + 1) → Fin (combinedStates even odd + 1) :=
  match isOdd with
  | false => fun state => (state.castAdd (odd.states + 1)).succ
  | true => fun state => (state.natAdd (even.states + 1)).succ

private def tagInstruction (even odd : Machine) (isOdd : Bool) :
    Instruction (select even odd isOdd).states → Instruction (combinedStates even odd)
  | .halt => .halt
  | .proceed state first second third left right =>
      .proceed (tag even odd isOdd state) first second third left right

/-- Read just the low bit and enter the selected program without changing its input. -/
def dispatch (even odd : Machine) : Machine where
  states := combinedStates even odd
  start := 0
  transition state first second third :=
    let isOdd := decide (first = some true)
    Fin.cases
      (.proceed (tag even odd isOdd (select even odd isOdd).start) .stay .stay .stay none none)
      (Fin.addCases
        (fun s => tagInstruction even odd false (even.transition s first second third))
        (fun s => tagInstruction even odd true (odd.transition s first second third)))
      state

private def embed (even odd : Machine) (isOdd : Bool)
    (c : Config (select even odd isOdd)) : Config (dispatch even odd) where
  state := tag even odd isOdd c.state
  first := c.first
  second := c.second
  third := c.third
  left := c.left
  right := c.right

private theorem transition_embed (even odd : Machine) (isOdd : Bool)
    (c : Config (select even odd isOdd)) :
    (dispatch even odd).transition (embed even odd isOdd c).state
      c.first.head? c.second.head? c.third.head? =
    tagInstruction even odd isOdd
      ((select even odd isOdd).transition c.state c.first.head? c.second.head? c.third.head?) := by
  cases isOdd
  · simp only [dispatch, embed, tag, select, combinedStates, Fin.cases_succ]
    exact Fin.addCases_left c.state
  · simp only [dispatch, embed, tag, select, combinedStates, Fin.cases_succ]
    exact Fin.addCases_right c.state

private theorem step_embed (even odd : Machine) (isOdd : Bool)
    (c : Config (select even odd isOdd)) :
    step (dispatch even odd) (embed even odd isOdd c) =
      (step (select even odd isOdd) c).map (embed even odd isOdd) := by
  unfold step
  rw [show (embed even odd isOdd c).first = c.first from rfl,
    show (embed even odd isOdd c).second = c.second from rfl,
    show (embed even odd isOdd c).third = c.third from rfl,
    transition_embed]
  cases (select even odd isOdd).transition c.state c.first.head? c.second.head? c.third.head? <;> rfl

private theorem runs_embed (even odd : Machine) (isOdd : Bool) {steps : Nat}
    {start finish : Config (select even odd isOdd)}
    (run : Runs (select even odd isOdd) steps start finish) :
    Runs (dispatch even odd) steps (embed even odd isOdd start) (embed even odd isOdd finish) := by
  induction run with
  | zero => exact Runs.zero _
  | succ first _ ih => exact Runs.succ (by rw [step_embed, first]; rfl) ih

private theorem step_initial (even odd : Machine) (input : List Bool) :
    let isOdd := decide (input.head? = some true)
    step (dispatch even odd) (initial (dispatch even odd) input) =
      some (embed even odd isOdd (initial (select even odd isOdd) input)) := by
  rfl

private theorem dispatch_selected (even odd : Machine) {input : List Bool} {steps : Nat}
    (h : FactorExecution (select even odd (decide (input.head? = some true))) input steps) :
    FactorExecution (dispatch even odd) input (steps + 1) := by
  let isOdd := decide (input.head? = some true)
  obtain ⟨finish, run, halt, factors⟩ := h
  refine ⟨embed even odd isOdd finish, Runs.succ (step_initial even odd input)
    (runs_embed even odd isOdd run), ?_, factors⟩
  show step (dispatch even odd) (embed even odd isOdd finish) = none
  rw [step_embed, halt]
  rfl

/-- A correct branch run lifts to an exact dispatcher run with one extra transition. -/
theorem factorExecution_dispatch_on_head (even odd : Machine) {input : List Bool} {steps : Nat}
    (h : FactorExecution (if input.head? = some true then odd else even) input steps) :
    FactorExecution (dispatch even odd) input (steps + 1) := by
  apply dispatch_selected
  by_cases head : input.head? = some true
  · simpa [head, select] using h
  · simpa [head, select] using h

end RSAMap.ParityDispatch

#print axioms RSAMap.ParityDispatch.factorExecution_dispatch_on_head

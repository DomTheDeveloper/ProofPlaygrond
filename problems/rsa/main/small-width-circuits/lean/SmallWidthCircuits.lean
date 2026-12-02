import Std

set_option autoImplicit false

/-!
# Kernel-checked bounded reversible circuits

By Dom the Developer

The width-three circuit has eight ordinary positive-control NCT gates.
This file checks its promised mappings and its full 64-word inverse.
It does not formalize the exhaustive lower-bound search or claim a Lean proof
of the eight-gate optimum.
-/

namespace SmallWidthCircuits

abbrev Gate := Nat × List Nat

def bit (word position : Nat) : Bool :=
  decide ((word / (2 ^ position)) % 2 = 1)

def applyGate (g : Gate) (word : Nat) : Nat :=
  if g.2.all (fun c => bit word c) then word ^^^ (2 ^ g.1) else word

def run (circuit : List Gate) (word : Nat) : Nat :=
  circuit.foldl (fun current gate => applyGate gate current) word

def validGate (wires : Nat) (g : Gate) : Bool :=
  decide (g.1 < wires ∧ g.2.length ≤ 2 ∧ g.2.Nodup ∧ g.1 ∉ g.2 ∧
    ∀ c ∈ g.2, c < wires)

def widthTwoCircuit : List Gate := [(3, [])]

theorem width_two_one_gate : widthTwoCircuit.length = 1 := by decide
theorem width_two_forward : run widthTwoCircuit 14 = 6 := by decide
theorem width_two_backward : run widthTwoCircuit.reverse 6 = 14 := by decide
theorem width_two_zero_gates_fail : run [] 14 ≠ 6 := by decide

def widthThreeCircuit : List Gate :=
  [(3, [1, 5]), (2, [1, 4]), (5, []), (1, [0, 4]),
   (5, [3, 4]), (3, [1]), (4, [1, 2]), (2, [0, 1])]

def widthThreePromise : List (Nat × Nat) :=
  [(26, 6), (42, 10), (58, 14), (43, 15), (59, 21), (61, 35)]

theorem width_three_eight_gates : widthThreeCircuit.length = 8 := by decide

theorem width_three_all_gates_valid :
    widthThreeCircuit.all (validGate 6) = true := by decide

theorem width_three_forward_check :
    widthThreePromise.all
      (fun row => decide (run widthThreeCircuit row.1 = row.2)) = true := by decide

theorem width_three_backward_check :
    widthThreePromise.all
      (fun row => decide (run widthThreeCircuit.reverse row.2 = row.1)) = true := by decide

theorem width_three_output_bound :
    ∀ word : Fin 64, run widthThreeCircuit word.val < 64 := by decide

theorem width_three_backward_forward :
    ∀ word : Fin 64,
      run widthThreeCircuit.reverse (run widthThreeCircuit word.val) = word.val := by decide

theorem width_three_forward_backward :
    ∀ word : Fin 64,
      run widthThreeCircuit (run widthThreeCircuit.reverse word.val) = word.val := by decide

/-- All original/final columns in the six-row all-width witness table.
This is an overapproximation: the target's own columns are included too. -/
def witnessColumns : List Nat := [0, 14, 16, 29, 31, 32, 47, 53, 56, 62, 63]

theorem required_bit_two_flip : (32 ^^^ 29) = 61 := by decide

theorem only_all_ones_covers_required_flip :
    ∀ column : Fin 64,
      column.val ∈ witnessColumns → column.val &&& 61 = 61 → column.val = 63 := by decide

theorem unconditional_flip_is_different : (63 : Nat) ≠ 61 := by decide

#print axioms width_two_forward
#print axioms width_two_zero_gates_fail
#print axioms width_three_all_gates_valid
#print axioms width_three_forward_check
#print axioms width_three_backward_check
#print axioms width_three_output_bound
#print axioms width_three_backward_forward
#print axioms width_three_forward_backward
#print axioms only_all_ones_covers_required_flip

end SmallWidthCircuits

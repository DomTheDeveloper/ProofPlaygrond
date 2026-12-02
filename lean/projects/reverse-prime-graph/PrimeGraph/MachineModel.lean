import Std

/-! Finite-control bit-machine semantics. By Dom the Developer.
Only stack heads and finite control are inspected; arithmetic is not free.
Time is the length of an actual execution trace. -/
namespace PrimeGraph.MachineModel

inductive StackAction where
  | stay | pop | push (bit : Bool)

def StackAction.apply : StackAction → List Bool → List Bool
  | .stay, bits => bits
  | .pop, bits => bits.tail
  | .push bit, bits => bit :: bits

inductive Instruction (states : Nat) where
  | halt
  | proceed (state : Fin (states + 1))
      (first second third : StackAction) (left right : Option Bool)

structure Machine where
  states : Nat
  start : Fin (states + 1)
  transition : Fin (states + 1) → Option Bool → Option Bool → Option Bool →
    Instruction states

structure Config (M : Machine) where
  state : Fin (M.states + 1)
  first : List Bool
  second : List Bool
  third : List Bool
  left : List Bool
  right : List Bool

def initial (M : Machine) (input : List Bool) : Config M where
  state := M.start
  first := input
  second := []
  third := []
  left := []
  right := []

def emit : Option Bool → List Bool → List Bool
  | none, bits => bits
  | some bit, bits => bit :: bits

def step (M : Machine) (c : Config M) : Option (Config M) :=
  match M.transition c.state c.first.head? c.second.head? c.third.head? with
  | .halt => none
  | .proceed state first second third left right =>
      some {
        state := state
        first := first.apply c.first
        second := second.apply c.second
        third := third.apply c.third
        left := emit left c.left
        right := emit right c.right
      }

def Halted (M : Machine) (c : Config M) : Prop := step M c = none

inductive Runs (M : Machine) : Nat → Config M → Config M → Prop where
  | zero (c : Config M) : Runs M 0 c c
  | succ {steps : Nat} {start middle finish : Config M}
      (first : step M start = some middle)
      (rest : Runs M steps middle finish) : Runs M (steps + 1) start finish

def decode : List Bool → Nat
  | [] => 0
  | bit :: bits => (if bit then 1 else 0) + 2 * decode bits

inductive Canonical : List Bool → Prop where
  | one : Canonical [true]
  | cons (bit : Bool) {bits : List Bool} (tail : Canonical bits) :
      Canonical (bit :: bits)

def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def OrderedFactors (value p q : Nat) : Prop :=
  Prime p ∧ Prime q ∧ q < p ∧ p * q = value

def Semiprime (value : Nat) : Prop := ∃ p q, OrderedFactors value p q

def FactorsWithin (M : Machine) (bound : Nat → Nat) : Prop :=
  ∀ input : List Bool, Canonical input → Semiprime (decode input) →
    ∃ (steps : Nat) (finish : Config M),
      Runs M steps (initial M input) finish ∧ Halted M finish ∧
      OrderedFactors (decode input) (decode finish.left) (decode finish.right) ∧
      steps ≤ bound input.length

theorem step_deterministic {M : Machine} {c x y : Config M}
    (hx : step M c = some x) (hy : step M c = some y) : x = y :=
  Option.some.inj (hx.symm.trans hy)

theorem halting_runs_unique {M : Machine} {a b : Nat}
    {start left right : Config M}
    (first : Runs M a start left) (firstHalt : Halted M left)
    (second : Runs M b start right) (secondHalt : Halted M right) :
    a = b ∧ left = right := by
  induction first generalizing b right with
  | zero c =>
      cases second with
      | zero => exact ⟨rfl, rfl⟩
      | succ h _ => cases firstHalt.symm.trans h
  | succ h _ ih =>
      cases second with
      | zero => cases secondHalt.symm.trans h
      | succ h' rest' =>
          have he := step_deterministic h h'
          subst he
          obtain ⟨ht, hc⟩ := ih firstHalt rest' secondHalt
          exact ⟨congrArg (fun t => t + 1) ht, hc⟩

theorem decode_lt_pow_length (bits : List Bool) : decode bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons bit bits ih =>
      simp only [decode, List.length_cons, Nat.pow_succ]
      cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;> omega

end PrimeGraph.MachineModel

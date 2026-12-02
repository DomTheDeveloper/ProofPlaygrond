import Std

/-!
# Uniform finite-control bit-machine contracts

Author: Dom the Developer

This module defines semantics and proves an explicit-output lower bound. It
contains no factoring program. A fixed machine has a finite control table whose
arguments are a finite state and the three top-of-stack symbols. Each transition
changes each stack by at most one symbol and emits at most one bit on each of two
output streams. Binary lists are little endian; streams prepend emitted bits.

The contract counts actual machine transitions. It is not a supplied cost label
on an arbitrary function. Input loading is free; output production is counted.
The lower bound is specific to this finite-bandwidth, explicit-output model.
-/

namespace RSAMap.MachineModel

/-- An instruction cannot inspect or modify the remainder of a stack at once. -/
inductive StackAction where
  | stay
  | pop
  | push (bit : Bool)
  deriving DecidableEq

def StackAction.apply : StackAction → List Bool → List Bool
  | .stay, bits => bits
  | .pop, bits => bits.tail
  | .push bit, bits => bit :: bits

/-- Every instruction has bounded input access and bounded output bandwidth. -/
inductive Instruction (states : Nat) where
  | halt
  | proceed (state : Fin (states + 1))
      (first second third : StackAction) (left right : Option Bool)

/--
The transition table has a finite domain and finite codomain. The same table is
used on every input. In particular, it has no access to an arbitrary input Nat,
an entire stack, output history, a factor oracle, or uncharged arithmetic.
-/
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

/-- Exactly `steps` successful transitions, without charging a final halt test. -/
inductive Runs (M : Machine) : Nat → Config M → Config M → Prop where
  | zero (c : Config M) : Runs M 0 c c
  | succ {steps : Nat} {start middle finish : Config M}
      (first : step M start = some middle)
      (rest : Runs M steps middle finish) :
      Runs M (steps + 1) start finish

def outputBits {M : Machine} (c : Config M) : Nat :=
  c.left.length + c.right.length

theorem step_deterministic {M : Machine} {c x y : Config M}
    (hx : step M c = some x) (hy : step M c = some y) : x = y := by
  exact Option.some.inj (hx.symm.trans hy)

theorem emit_length_le (bit : Option Bool) (bits : List Bool) :
    (emit bit bits).length ≤ bits.length + 1 := by
  cases bit <;> simp [emit]

theorem step_output_bound {M : Machine} {c next : Config M}
    (h : step M c = some next) : outputBits next ≤ outputBits c + 2 := by
  cases hi : M.transition c.state c.first.head? c.second.head? c.third.head? with
  | halt => simp [step, hi] at h
  | proceed state first second third left right =>
      simp only [step, hi, Option.some.injEq] at h
      subst next
      have hl := emit_length_le left c.left
      have hr := emit_length_le right c.right
      simp only [outputBits]
      omega

theorem runs_output_bound {M : Machine} {steps : Nat} {start finish : Config M}
    (h : Runs M steps start finish) :
    outputBits finish ≤ outputBits start + 2 * steps := by
  induction h with
  | zero => simp
  | succ first _ ih =>
      have hs := step_output_bound first
      omega

theorem initial_output_bound {M : Machine} {input : List Bool}
    {steps : Nat} {finish : Config M}
    (h : Runs M steps (initial M input) finish) :
    outputBits finish ≤ 2 * steps := by
  simpa [initial, outputBits] using runs_output_bound h

/-- Little-endian decoding; no unit-cost multiplication instruction is implied. -/
def decode : List Bool → Nat
  | [] => 0
  | bit :: bits => (if bit then 1 else 0) + 2 * decode bits

/-- Positive binary strings with a true most significant (last) bit. -/
inductive Canonical : List Bool → Prop where
  | one : Canonical [true]
  | cons (bit : Bool) {bits : List Bool} (tail : Canonical bits) :
      Canonical (bit :: bits)

theorem decode_lt_pow_length (bits : List Bool) : decode bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons bit bits ih =>
      simp only [decode, List.length_cons, Nat.pow_succ]
      cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;> omega

theorem canonical_length_pos {bits : List Bool} (h : Canonical bits) :
    0 < bits.length := by
  cases h <;> simp

theorem canonical_lower_bound {bits : List Bool} (h : Canonical bits) :
    2 ^ (bits.length - 1) ≤ decode bits := by
  induction h with
  | one => decide
  | @cons bit bits tail ih =>
      have hp := canonical_length_pos tail
      have he : bits.length = (bits.length - 1) + 1 := by omega
      have hpow : 2 ^ bits.length = 2 ^ (bits.length - 1) * 2 := by
        calc
          2 ^ bits.length = 2 ^ ((bits.length - 1) + 1) := congrArg (2 ^ ·) he
          _ = 2 ^ (bits.length - 1) * 2 := Nat.pow_succ _ _
      simp only [List.length_cons, Nat.add_sub_cancel, decode]
      rw [hpow]
      cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;> omega

/-- An explicit positive binary-length band, also meaningful without an encoding. -/
def BitBand (bits value : Nat) : Prop :=
  0 < bits ∧ 2 ^ (bits - 1) ≤ value ∧ value < 2 ^ bits

theorem canonical_bit_band {bits : List Bool} (h : Canonical bits) :
    BitBand bits.length (decode bits) :=
  ⟨canonical_length_pos h, canonical_lower_bound h, decode_lt_pow_length bits⟩

theorem decoded_product_lt_pow_lengths (left right : List Bool) :
    decode left * decode right < 2 ^ (left.length + right.length) := by
  have hl := decode_lt_pow_length left
  have hr := decode_lt_pow_length right
  have hp : 0 < 2 ^ left.length := Nat.pow_pos (by decide)
  calc
    decode left * decode right ≤ 2 ^ left.length * decode right :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hl)
    _ < 2 ^ left.length * 2 ^ right.length :=
      Nat.mul_lt_mul_of_pos_left hr hp
    _ = 2 ^ (left.length + right.length) := (Nat.pow_add _ _ _).symm

/-- Explicit factor outputs contain at least as many total bits as their product. -/
theorem factor_output_volume {bits value : Nat} {left right : List Bool}
    (band : BitBand bits value) (product : decode left * decode right = value) :
    bits ≤ left.length + right.length := by
  have upper := decoded_product_lt_pow_lengths left right
  rw [product] at upper
  by_cases h : bits ≤ left.length + right.length
  · exact h
  · have lengths : left.length + right.length ≤ bits - 1 := by omega
    have powers : 2 ^ (left.length + right.length) ≤ 2 ^ (bits - 1) :=
      Nat.pow_le_pow_right (by decide) lengths
    have lower := band.2.1
    omega

/-- Primality is a proposition about all divisors, not an assumed primality oracle. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Distinct prime factors are emitted in decreasing order. -/
def OrderedFactors (value p q : Nat) : Prop :=
  Prime p ∧ Prime q ∧ q < p ∧ p * q = value

def Semiprime (value : Nat) : Prop := ∃ p q, OrderedFactors value p q

/--
A single machine must halt correctly on every canonical semiprime input. The
uniform bound is on the actual trace length as a function of input bit length.
This contract makes no assertion that any particular rate is attainable.
-/
def FactorsWithin (M : Machine) (bound : Nat → Nat) : Prop :=
  ∀ input : List Bool, Canonical input → Semiprime (decode input) →
    ∃ (steps : Nat) (finish : Config M),
      Runs M steps (initial M input) finish ∧
      Halted M finish ∧
      OrderedFactors (decode input) (decode finish.left) (decode finish.right) ∧
      steps ≤ bound input.length

/-- The lower bound uses only multiplication correctness, not primality. -/
theorem explicit_output_lower_bound {M : Machine} {input : List Bool}
    {steps : Nat} {finish : Config M}
    (canonical : Canonical input)
    (run : Runs M steps (initial M input) finish)
    (product : decode finish.left * decode finish.right = decode input) :
    input.length ≤ outputBits finish ∧ outputBits finish ≤ 2 * steps := by
  exact ⟨factor_output_volume (canonical_bit_band canonical) product,
    initial_output_bound run⟩

/-- Therefore every successful explicit-output execution costs at least b/2 steps. -/
theorem bit_length_le_twice_steps {M : Machine} {input : List Bool}
    {steps : Nat} {finish : Config M}
    (canonical : Canonical input)
    (run : Runs M steps (initial M input) finish)
    (product : decode finish.left * decode finish.right = decode input) :
    input.length ≤ 2 * steps := by
  have h := explicit_output_lower_bound canonical run product
  exact Nat.le_trans h.1 h.2

/-- Every claimed uniform runtime bound inherits the finite-bandwidth lower bound. -/
theorem bound_has_linear_floor {M : Machine} {bound : Nat → Nat}
    (correct : FactorsWithin M bound) {input : List Bool}
    (canonical : Canonical input) (semiprime : Semiprime (decode input)) :
    input.length ≤ 2 * bound input.length := by
  rcases correct input canonical semiprime with
    ⟨steps, finish, run, _, factors, timeBound⟩
  have floor := bit_length_le_twice_steps canonical run factors.2.2.2
  exact Nat.le_trans floor (Nat.mul_le_mul_left 2 timeBound)

#print axioms step_deterministic
#print axioms emit_length_le
#print axioms step_output_bound
#print axioms runs_output_bound
#print axioms initial_output_bound
#print axioms decode_lt_pow_length
#print axioms canonical_length_pos
#print axioms canonical_lower_bound
#print axioms canonical_bit_band
#print axioms decoded_product_lt_pow_lengths
#print axioms factor_output_volume
#print axioms explicit_output_lower_bound
#print axioms bit_length_le_twice_steps
#print axioms bound_has_linear_floor

end RSAMap.MachineModel

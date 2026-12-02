import Mathlib.Data.Nat.Prime.Defs

/-!
# Reversible ordered-prime multiplication

By Dom the Developer.  December 2, 2026.

This file proves reversal for genuine NOT/CNOT/Toffoli circuit semantics and
derives the inverse prime-multiplication contract from a forward contract.
It does not prove the compact-circuit conjecture.

`CompactPrimeMultiplication` includes the polynomial gate bound but no
uniformity claim. `UniformCompactPrimeMultiplication` explicitly takes an
external, independently justified polynomial-time synthesis predicate. A
function from widths to circuits is not itself evidence of efficient synthesis.
-/

namespace ReversiblePrimeMultiplication

abbrev State (n : Nat) := Fin n → Bool

/-- A standard gate: all controls are distinct from the target. -/
inductive Gate (n : Nat) where
  | notGate (target : Fin n)
  | cnot (control target : Fin n) (different : control ≠ target)
  | toffoli (control₁ control₂ target : Fin n)
      (firstDifferent : control₁ ≠ target)
      (secondDifferent : control₂ ≠ target)
      (controlsDifferent : control₁ ≠ control₂)

abbrev Circuit (n : Nat) := List (Gate n)

def flipAt {n : Nat} (s : State n) (target : Fin n) (enabled : Bool) : State n :=
  fun i => if i = target then Bool.xor (s i) enabled else s i

theorem flipAt_other {n : Nat} (s : State n) (target other : Fin n)
    (enabled : Bool) (h : other ≠ target) :
    flipAt s target enabled other = s other := by
  simp [flipAt, h]

theorem flipAt_twice {n : Nat} (s : State n) (target : Fin n) (enabled : Bool) :
    flipAt (flipAt s target enabled) target enabled = s := by
  funext i
  by_cases h : i = target
  · subst i
    cases hs : s target <;> cases enabled <;> simp [flipAt, hs]
  · simp [flipAt, h]

def evalGate {n : Nat} : Gate n → State n → State n
  | .notGate target, s => flipAt s target true
  | .cnot control target _, s => flipAt s target (s control)
  | .toffoli control₁ control₂ target _ _ _, s =>
      flipAt s target (s control₁ && s control₂)

theorem gate_self_inverse {n : Nat} (g : Gate n) (s : State n) :
    evalGate g (evalGate g s) = s := by
  cases g with
  | notGate target =>
      exact flipAt_twice s target true
  | cnot control target h =>
      simp only [evalGate, flipAt_other s target control (s control) h]
      exact flipAt_twice s target (s control)
  | toffoli control₁ control₂ target h₁ h₂ _ =>
      simp only [evalGate,
        flipAt_other s target control₁ (s control₁ && s control₂) h₁,
        flipAt_other s target control₂ (s control₁ && s control₂) h₂]
      exact flipAt_twice s target (s control₁ && s control₂)

/-- Gates are executed from the head of the list toward its tail. -/
def run {n : Nat} : Circuit n → State n → State n
  | [], s => s
  | g :: rest, s => run rest (evalGate g s)

theorem run_append {n : Nat} (first second : Circuit n) (s : State n) :
    run (first ++ second) s = run second (run first s) := by
  induction first generalizing s with
  | nil => rfl
  | cons g rest ih => simp [run, ih]

/-- Reversing gate order is a left inverse on every register state. -/
theorem reverse_run_left {n : Nat} (c : Circuit n) (s : State n) :
    run c.reverse (run c s) = s := by
  induction c generalizing s with
  | nil => rfl
  | cons g rest ih =>
      simp [List.reverse_cons, run_append, run, ih, gate_self_inverse]

/-- It is also a right inverse on every register state. -/
theorem reverse_run_right {n : Nat} (c : Circuit n) (s : State n) :
    run c (run c.reverse s) = s := by
  simpa using reverse_run_left c.reverse s

theorem run_injective {n : Nat} (c : Circuit n) : Function.Injective (run c) := by
  intro s t h
  have hinv := congrArg (run c.reverse) h
  simpa [reverse_run_left] using hinv

theorem reverse_same_gate_count {n : Nat} (c : Circuit n) :
    c.reverse.length = c.length := by
  simp

/-- Low-to-high bit indexing; values outside the width are truncated. -/
def bitsOfNat (n x : Nat) : State n := fun i => x.testBit i.val

/-- The encoded pair is the same 2k-bit register as the padded product. -/
def pairState (k p q : Nat) : State (2 * k) :=
  bitsOfNat (2 * k) (2 ^ k * p + q)

def productState (k p q : Nat) : State (2 * k) :=
  bitsOfNat (2 * k) (p * q)

def CorrectAt (k : Nat) (c : Circuit (2 * k)) : Prop :=
  ∀ p q : Nat, Nat.Prime p → Nat.Prime q → q < p → p < 2 ^ k →
    run c (pairState k p q) = productState k p q

def InverseCorrectAt (k : Nat) (c : Circuit (2 * k)) : Prop :=
  ∀ p q : Nat, Nat.Prime p → Nat.Prime q → q < p → p < 2 ^ k →
    run c (productState k p q) = pairState k p q

theorem inverse_prime_contract (k : Nat) (c : Circuit (2 * k))
    (forward : CorrectAt k c) : InverseCorrectAt k c.reverse := by
  intro p q hp hq horder hwidth
  have h := congrArg (run c.reverse) (forward p q hp hq horder hwidth)
  simpa [reverse_run_left] using h.symm

/-- The four-wire base case: controls 2 and 1, target 3. -/
def twoBitCircuit : Circuit 4 :=
  [.toffoli 2 1 3 (by decide) (by decide) (by decide)]

theorem twoBit_forward :
    run twoBitCircuit (pairState 2 3 2) = productState 2 3 2 := by
  have h : ∀ i : Fin 4,
      run twoBitCircuit (pairState 2 3 2) i = productState 2 3 2 i := by decide
  exact funext h

theorem twoBit_correct : CorrectAt 2 twoBitCircuit := by
  intro p q hp hq horder hwidth
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hp3 : p = 3 := by omega
  have hq2' : q = 2 := by omega
  subst p
  subst q
  exact twoBit_forward

theorem twoBit_inverse : InverseCorrectAt 2 twoBitCircuit.reverse :=
  inverse_prime_contract 2 twoBitCircuit twoBit_correct

theorem twoBit_gate_count : twoBitCircuit.length = 1 := rfl

/-- An eight-gate circuit for all ordered prime pairs below eight. -/
def threeBitCircuit : Circuit 6 :=
  [ .toffoli 0 4 1 (by decide) (by decide) (by decide),
    .cnot 5 2 (by decide),
    .toffoli 2 4 3 (by decide) (by decide) (by decide),
    .cnot 2 5 (by decide),
    .cnot 3 2 (by decide),
    .toffoli 1 2 4 (by decide) (by decide) (by decide),
    .toffoli 1 2 3 (by decide) (by decide) (by decide),
    .toffoli 0 1 2 (by decide) (by decide) (by decide) ]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- A finite pointwise statement, checked by the kernel through `decide`. -/
theorem threeBit_finite :
    ∀ p q : Fin 8, Nat.Prime p.val → Nat.Prime q.val → q.val < p.val →
      ∀ i : Fin 6,
        run threeBitCircuit (pairState 3 p.val q.val) i =
          productState 3 p.val q.val i := by
  decide

theorem threeBit_correct : CorrectAt 3 threeBitCircuit := by
  intro p q hp hq horder hwidth
  have hp8 : p < 8 := by simpa using hwidth
  have hq8 : q < 8 := Nat.lt_trans horder hp8
  funext i
  exact threeBit_finite ⟨p, hp8⟩ ⟨q, hq8⟩ hp hq horder i

theorem threeBit_inverse : InverseCorrectAt 3 threeBitCircuit.reverse :=
  inverse_prime_contract 3 threeBitCircuit threeBit_correct

theorem threeBit_gate_count : threeBitCircuit.length = 8 := rfl

abbrev CircuitFamily := (k : Nat) → Circuit (2 * k)

def PolynomialGateBound (family : CircuitFamily) : Prop :=
  ∃ a d : Nat, ∀ k : Nat, 2 ≤ k → (family k).length ≤ a * (k + 1) ^ d

/-- Nonuniform compactness only. The uniform synthesis requirement is separate. -/
def CompactPrimeMultiplication : Prop :=
  ∃ family : CircuitFamily,
    PolynomialGateBound family ∧ ∀ k : Nat, 2 ≤ k → CorrectAt k (family k)

/--
The complete conjecture relative to an explicitly supplied formal cost model.
`PolytimeSynthesis` must mean verified deterministic polynomial-time production
of the encoded gate list. It is a parameter, not an axiom or an assumption
silently inferred from the mere existence of `family`.
-/
def UniformCompactPrimeMultiplication
    (PolytimeSynthesis : CircuitFamily → Prop) : Prop :=
  ∃ family : CircuitFamily,
    PolytimeSynthesis family ∧ PolynomialGateBound family ∧
      ∀ k : Nat, 2 ≤ k → CorrectAt k (family k)

/-- Reversal preserves the stated polynomial gate bound. -/
theorem reverse_polynomial_bound (family : CircuitFamily)
    (h : PolynomialGateBound family) :
    PolynomialGateBound (fun k => (family k).reverse) := by
  rcases h with ⟨a, d, hbound⟩
  exact ⟨a, d, by simpa using hbound⟩

/-- Conditional compact inverse family: the conjecture is not assumed globally. -/
theorem compact_forward_implies_compact_inverse
    (h : CompactPrimeMultiplication) :
    ∃ family : CircuitFamily,
      PolynomialGateBound family ∧
        ∀ k : Nat, 2 ≤ k → InverseCorrectAt k (family k) := by
  rcases h with ⟨family, hbound, hcorrect⟩
  refine ⟨(fun k => (family k).reverse), reverse_polynomial_bound family hbound, ?_⟩
  intro k hk
  exact inverse_prime_contract k (family k) (hcorrect k hk)

#print axioms gate_self_inverse
#print axioms reverse_run_left
#print axioms reverse_run_right
#print axioms inverse_prime_contract
#print axioms twoBit_correct
#print axioms twoBit_inverse
#print axioms threeBit_correct
#print axioms threeBit_inverse
#print axioms compact_forward_implies_compact_inverse

end ReversiblePrimeMultiplication

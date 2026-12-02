import Sieve.Polynomial

/-!
# Exact arithmetic-operation accounting for the polynomial interpreter

This is an instrumentation of `Polynomial.powMod`, `Polynomial.evalMod`, and
`Polynomial.equationTest`. Each natural remainder, addition, and multiplication
costs one unit; the equation predicate also charges one equality comparison.
The base remainder inside every power step is charged because the existing
interpreter actually recomputes it.

Recursive control, function calls, constructors, assignment lookup, allocation,
and the arithmetic used to maintain this instrumentation are not charged.
Arithmetic operands have unbounded natural size. Consequently these exact
counts are not bit-time or machine-time bounds. In particular an exponent is
stored as a `Nat`, and repeated multiplication uses a number of charged steps
linear in its numeric value, not its binary encoding length. No polynomial bit-time claim for
unbounded encoded exponents follows from this module.
-/

namespace CertifiedSieve.PolynomialCost

open Polynomial

/-- Charge one remainder at zero; each successor charges base remainder,
    multiplication, and final remainder. -/
def countedPowMod (modulus base : Nat) : Nat → Nat × Nat
  | 0 => (1 % modulus, 1)
  | exponent + 1 =>
      let previous := countedPowMod modulus base exponent
      ((previous.1 * (base % modulus)) % modulus, previous.2 + 3)

theorem countedPowMod_spec (modulus base exponent : Nat) :
    countedPowMod modulus base exponent =
      (powMod modulus base exponent, 3 * exponent + 1) := by
  induction exponent with
  | zero => rfl
  | succ exponent ih =>
    simp only [countedPowMod, powMod, ih, Prod.fst, Prod.snd]
    congr 1

/-- Exact count of the charged operations in one expression evaluation. -/
def work {ν : Type} : Expr ν → Nat
  | .const _ => 1
  | .var _ => 1
  | .add left right => work left + work right + 2
  | .mul left right => work left + work right + 2
  | .pow base exponent => work base + 3 * exponent + 1

def countedEvalMod {ν : Type} (modulus : Nat) (assignment : ν → Nat) :
    Expr ν → Nat × Nat
  | .const n => (n % modulus, 1)
  | .var v => (assignment v % modulus, 1)
  | .add left right =>
      let leftResult := countedEvalMod modulus assignment left
      let rightResult := countedEvalMod modulus assignment right
      ((leftResult.1 + rightResult.1) % modulus,
       leftResult.2 + rightResult.2 + 2)
  | .mul left right =>
      let leftResult := countedEvalMod modulus assignment left
      let rightResult := countedEvalMod modulus assignment right
      ((leftResult.1 * rightResult.1) % modulus,
       leftResult.2 + rightResult.2 + 2)
  | .pow base exponent =>
      let baseResult := countedEvalMod modulus assignment base
      let powerResult := countedPowMod modulus baseResult.1 exponent
      (powerResult.1, baseResult.2 + powerResult.2)

theorem countedEvalMod_spec {ν : Type} (modulus : Nat)
    (assignment : ν → Nat) (expression : Expr ν) :
    countedEvalMod modulus assignment expression =
      (evalMod modulus assignment expression, work expression) := by
  induction expression with
  | const n => rfl
  | var v => rfl
  | add left right ihl ihr =>
    simp only [countedEvalMod, evalMod, work, ihl, ihr]
  | mul left right ihl ihr =>
    simp only [countedEvalMod, evalMod, work, ihl, ihr]
  | pow base exponent ih =>
    simp only [countedEvalMod, evalMod, work, ih, countedPowMod_spec,
      Prod.fst, Prod.snd, Nat.add_assoc]

theorem countedEvalMod_value {ν : Type} (modulus : Nat)
    (assignment : ν → Nat) (expression : Expr ν) :
    (countedEvalMod modulus assignment expression).1 =
      evalMod modulus assignment expression := by
  rw [countedEvalMod_spec]

theorem countedEvalMod_work {ν : Type} (modulus : Nat)
    (assignment : ν → Nat) (expression : Expr ν) :
    (countedEvalMod modulus assignment expression).2 = work expression := by
  rw [countedEvalMod_spec]

def countedEquationTest {ν : Type} (modulus : Nat) (equation : Equation ν)
    (assignment : ν → Nat) : Bool × Nat :=
  let leftResult := countedEvalMod modulus assignment equation.left
  let rightResult := countedEvalMod modulus assignment equation.right
  (decide (leftResult.1 = rightResult.1), leftResult.2 + rightResult.2 + 1)

theorem countedEquationTest_spec {ν : Type} (modulus : Nat)
    (equation : Equation ν) (assignment : ν → Nat) :
    countedEquationTest modulus equation assignment =
      (equationTest modulus equation assignment,
       work equation.left + work equation.right + 1) := by
  simp only [countedEquationTest, countedEvalMod_spec, equationTest]

theorem countedEquationTest_value {ν : Type} (modulus : Nat)
    (equation : Equation ν) (assignment : ν → Nat) :
    (countedEquationTest modulus equation assignment).1 =
      equationTest modulus equation assignment := by
  rw [countedEquationTest_spec]

/- The numeric exponent itself is a lower bound on these charged operations;
   suppressing it in a binary-input complexity statement would be unjustified. -/
theorem exponent_le_power_work {ν : Type} (base : Expr ν) (exponent : Nat) :
    exponent ≤ work (.pow base exponent) := by
  simp only [work]
  omega

end CertifiedSieve.PolynomialCost

#print axioms CertifiedSieve.PolynomialCost.countedPowMod_spec
#print axioms CertifiedSieve.PolynomialCost.countedEvalMod_spec
#print axioms CertifiedSieve.PolynomialCost.countedEvalMod_value
#print axioms CertifiedSieve.PolynomialCost.countedEvalMod_work
#print axioms CertifiedSieve.PolynomialCost.countedEquationTest_spec
#print axioms CertifiedSieve.PolynomialCost.countedEquationTest_value
#print axioms CertifiedSieve.PolynomialCost.exponent_le_power_work

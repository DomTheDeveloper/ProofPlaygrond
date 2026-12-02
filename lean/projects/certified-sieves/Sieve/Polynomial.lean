import Sieve.Algebra
import Sieve.Instances

/-!
# A verified compiler for finite polynomial equation sieves

Arithmetic syntax has natural constants and variables, addition, multiplication,
and natural powers. An integer-coefficient polynomial equation over natural
variables can be represented after moving negative terms to the opposite side.
There is intentionally no truncated-subtraction constructor.

The modular evaluator reduces every arithmetic node. Powers use explicitly
repeated modular multiplication; no logarithmic exponentiation cost is claimed.
The compiler preserves all exact solutions of a supplied system in a supplied
finite candidate list. Neither candidate generation nor fast global solution
finding is part of the theorem.
-/

namespace CertifiedSieve.Polynomial

inductive Expr (ν : Type) where
  | const : Nat → Expr ν
  | var : ν → Expr ν
  | add : Expr ν → Expr ν → Expr ν
  | mul : Expr ν → Expr ν → Expr ν
  | pow : Expr ν → Nat → Expr ν

def eval {ν : Type} (assignment : ν → Nat) : Expr ν → Nat
  | .const n => n
  | .var v => assignment v
  | .add x y => eval assignment x + eval assignment y
  | .mul x y => eval assignment x * eval assignment y
  | .pow x n => eval assignment x ^ n

def powMod (modulus base : Nat) : Nat → Nat
  | 0 => 1 % modulus
  | n + 1 => (powMod modulus base n * (base % modulus)) % modulus

theorem powMod_eq_mod (modulus base exponent : Nat) :
    powMod modulus base exponent = base ^ exponent % modulus := by
  induction exponent with
  | zero => simp [powMod]
  | succ n ih =>
    rw [powMod, ih, Nat.pow_succ]
    exact (Nat.mul_mod _ _ _).symm

def evalMod {ν : Type} (modulus : Nat) (assignment : ν → Nat) : Expr ν → Nat
  | .const n => n % modulus
  | .var v => assignment v % modulus
  | .add x y => (evalMod modulus assignment x + evalMod modulus assignment y) % modulus
  | .mul x y => (evalMod modulus assignment x * evalMod modulus assignment y) % modulus
  | .pow x n => powMod modulus (evalMod modulus assignment x) n

theorem powMod_base_mod (modulus base exponent : Nat) :
    powMod modulus (base % modulus) exponent = powMod modulus base exponent := by
  induction exponent with
  | zero => rfl
  | succ n ih => simp [powMod, ih]

theorem evalMod_eq_mod {ν : Type} (modulus : Nat)
    (assignment : ν → Nat) (expression : Expr ν) :
    evalMod modulus assignment expression = eval assignment expression % modulus := by
  induction expression with
  | const n => rfl
  | var v => rfl
  | add x y ihx ihy =>
    simp only [evalMod, eval, ihx, ihy]
    exact (Nat.add_mod _ _ _).symm
  | mul x y ihx ihy =>
    simp only [evalMod, eval, ihx, ihy]
    exact (Nat.mul_mod _ _ _).symm
  | pow x n ih =>
    change powMod modulus (evalMod modulus assignment x) n = eval assignment x ^ n % modulus
    rw [ih, powMod_base_mod, powMod_eq_mod]

theorem evalMod_lt {ν : Type} {modulus : Nat} (positive : 0 < modulus)
    (assignment : ν → Nat) (expression : Expr ν) :
    evalMod modulus assignment expression < modulus := by
  rw [evalMod_eq_mod]
  exact Nat.mod_lt _ positive

theorem evalMod_assignment_congr {ν : Type} (modulus : Nat)
    (left right : ν → Nat)
    (same : ∀ v, left v % modulus = right v % modulus) (expression : Expr ν) :
    evalMod modulus left expression = evalMod modulus right expression := by
  induction expression with
  | const n => rfl
  | var v => exact same v
  | add x y ihx ihy => simp only [evalMod, ihx, ihy]
  | mul x y ihx ihy => simp only [evalMod, ihx, ihy]
  | pow x n ih => simp only [evalMod, ih]

theorem eval_congruent_assignments {ν : Type} (modulus : Nat)
    (left right : ν → Nat)
    (same : ∀ v, left v % modulus = right v % modulus) (expression : Expr ν) :
    eval left expression % modulus = eval right expression % modulus := by
  rw [← evalMod_eq_mod, ← evalMod_eq_mod]
  exact evalMod_assignment_congr modulus left right same expression

structure Equation (ν : Type) where
  left : Expr ν
  right : Expr ν

def Holds {ν : Type} (equation : Equation ν) (assignment : ν → Nat) : Prop :=
  eval assignment equation.left = eval assignment equation.right

def equationTest {ν : Type} (modulus : Nat) (equation : Equation ν)
    (assignment : ν → Nat) : Bool :=
  decide (evalMod modulus assignment equation.left =
    evalMod modulus assignment equation.right)

theorem equationTest_spec {ν : Type} (modulus : Nat) (equation : Equation ν)
    (assignment : ν → Nat) :
    equationTest modulus equation assignment = true ↔
      Instances.Congruent modulus (eval assignment equation.left)
        (eval assignment equation.right) := by
  simp [equationTest, evalMod_eq_mod, Instances.Congruent]

theorem exact_equation_passes {ν : Type} (modulus : Nat) (equation : Equation ν)
    (assignment : ν → Nat) (exactness : Holds equation assignment) :
    equationTest modulus equation assignment = true := by
  apply (equationTest_spec modulus equation assignment).mpr
  exact congrArg (fun n => n % modulus) exactness

theorem equationTest_refinement {ν : Type} {small large : Nat}
    (divides : small ∣ large) (equation : Equation ν) (assignment : ν → Nat) :
    equationTest large equation assignment = true →
      equationTest small equation assignment = true := by
  intro h
  apply (equationTest_spec small equation assignment).mpr
  apply Instances.modulus_refinement divides
  exact (equationTest_spec large equation assignment).mp h

theorem modulus_zero_is_exact {ν : Type} (equation : Equation ν)
    (assignment : ν → Nat) :
    equationTest 0 equation assignment = true ↔ Holds equation assignment := by
  simp [equationTest, evalMod_eq_mod, Holds]

theorem modulus_one_is_vacuous {ν : Type} (equation : Equation ν)
    (assignment : ν → Nat) : equationTest 1 equation assignment = true := by
  simp [equationTest, evalMod_eq_mod, Nat.mod_one]

def swap {ν : Type} (equation : Equation ν) : Equation ν :=
  ⟨equation.right, equation.left⟩

theorem swap_test {ν : Type} (modulus : Nat) (equation : Equation ν)
    (assignment : ν → Nat) :
    equationTest modulus (swap equation) assignment = equationTest modulus equation assignment := by
  by_cases h : evalMod modulus assignment equation.left = evalMod modulus assignment equation.right
  · simp [equationTest, swap, h]
  · simp [equationTest, swap, h, Ne.symm h]

def Satisfies {ν : Type} (system : List (Equation ν)) (assignment : ν → Nat) : Prop :=
  ∀ equation, equation ∈ system → Holds equation assignment

def systemTests {ν : Type} (modulus : Nat) (system : List (Equation ν)) :
    List ((ν → Nat) → Bool) :=
  system.map (equationTest modulus)

theorem accept_systemTests {ν : Type} (modulus : Nat) (system : List (Equation ν))
    (assignment : ν → Nat) :
    Accept (systemTests modulus system) assignment ↔
      ∀ equation, equation ∈ system → equationTest modulus equation assignment = true := by
  simp [Accept, systemTests]

theorem exact_system_passes {ν : Type} (modulus : Nat) (system : List (Equation ν))
    (assignment : ν → Nat) (exactness : Satisfies system assignment) :
    Accept (systemTests modulus system) assignment := by
  apply (accept_systemTests modulus system assignment).mpr
  intro equation member
  exact exact_equation_passes modulus equation assignment (exactness equation member)

theorem compiled_system_sound {ν : Type} (modulus : Nat) (system : List (Equation ν))
    (candidates : List (ν → Nat)) :
    SoundOn candidates (Satisfies system) (systemTests modulus system) := by
  intro assignment _ exactness
  exact exact_system_passes modulus system assignment exactness

theorem compiled_system_preserves {ν : Type} (modulus : Nat) (system : List (Equation ν))
    (candidates : List (ν → Nat)) (assignment : ν → Nat)
    (member : assignment ∈ candidates) (exactness : Satisfies system assignment) :
    assignment ∈ run (systemTests modulus system) candidates := by
  exact sound_preserves_valid (compiled_system_sound modulus system candidates)
    assignment member exactness

theorem compiled_system_refines {ν : Type} {small large : Nat}
    (divides : small ∣ large) (system : List (Equation ν)) :
    Refines (systemTests large system) (systemTests small system) := by
  intro assignment accepted
  apply (accept_systemTests small system assignment).mpr
  intro equation member
  exact equationTest_refinement divides equation assignment
    ((accept_systemTests large system assignment).mp accepted equation member)

theorem compiled_divisor_modulus_redundant {ν : Type} {small large : Nat}
    (divides : small ∣ large) (system : List (Equation ν))
    (candidates : List (ν → Nat)) :
    run (systemTests large system ++ systemTests small system) candidates =
      run (systemTests large system) candidates := by
  apply run_congr
  intro assignment
  rw [accept_append]
  constructor
  · exact And.left
  · intro accepted
    exact ⟨accepted, compiled_system_refines divides system assignment accepted⟩

/- A list of moduli supplies a collection of necessary conditions. -/
def compile {ν : Type} (moduli : List Nat) (system : List (Equation ν)) :
    List ((ν → Nat) → Bool) :=
  moduli.flatMap (fun modulus => systemTests modulus system)

theorem accept_compile {ν : Type} (moduli : List Nat) (system : List (Equation ν))
    (assignment : ν → Nat) :
    Accept (compile moduli system) assignment ↔
      ∀ modulus, modulus ∈ moduli → Accept (systemTests modulus system) assignment := by
  simp only [Accept, compile, List.mem_flatMap]
  constructor
  · intro accepted modulus member p hp
    exact accepted p ⟨modulus, member, hp⟩
  · intro accepted p hp
    rcases hp with ⟨modulus, member, hp⟩
    exact accepted modulus member p hp

theorem compiled_family_sound {ν : Type} (moduli : List Nat) (system : List (Equation ν))
    (candidates : List (ν → Nat)) :
    SoundOn candidates (Satisfies system) (compile moduli system) := by
  intro assignment _ exactness
  apply (accept_compile moduli system assignment).mpr
  intro modulus _
  exact exact_system_passes modulus system assignment exactness

theorem compiled_family_membership {ν : Type} (moduli : List Nat)
    (system : List (Equation ν)) (candidates : List (ν → Nat)) (assignment : ν → Nat) :
    assignment ∈ run (compile moduli system) candidates ↔
      assignment ∈ candidates ∧
        ∀ modulus, modulus ∈ moduli →
          ∀ equation, equation ∈ system →
            eval assignment equation.left % modulus =
              eval assignment equation.right % modulus := by
  simp [mem_run, accept_compile, accept_systemTests, equationTest_spec,
    Instances.Congruent]

/- The same residue assignments cannot be distinguished by this compiled
   observation family, even when the expression syntax has arbitrarily high degree. -/
theorem compile_residue_invariant {ν : Type} (moduli : List Nat)
    (system : List (Equation ν)) (left right : ν → Nat)
    (same : ∀ modulus, modulus ∈ moduli →
      ∀ v, left v % modulus = right v % modulus) :
    Accept (compile moduli system) left ↔ Accept (compile moduli system) right := by
  rw [accept_compile, accept_compile]
  constructor
  · intro accepted modulus member
    apply (accept_systemTests modulus system right).mpr
    intro equation eqmember
    have h := (accept_systemTests modulus system left).mp
      (accepted modulus member) equation eqmember
    simpa only [equationTest,
      evalMod_assignment_congr modulus left right (same modulus member)] using h
  · intro accepted modulus member
    apply (accept_systemTests modulus system left).mpr
    intro equation eqmember
    have h := (accept_systemTests modulus system right).mp
      (accepted modulus member) equation eqmember
    simpa only [equationTest,
      evalMod_assignment_congr modulus left right (same modulus member)] using h

/- Modular equality is exact when both nonnegative values are below the modulus.
   This is a representation bound, not a cheaply discoverable bound. -/
theorem exact_if_both_values_below_modulus {ν : Type} (modulus : Nat)
    (equation : Equation ν) (assignment : ν → Nat)
    (left_bound : eval assignment equation.left < modulus)
    (right_bound : eval assignment equation.right < modulus) :
    equationTest modulus equation assignment = true ↔ Holds equation assignment := by
  rw [equationTest_spec]
  unfold Instances.Congruent Holds
  rw [Nat.mod_eq_of_lt left_bound, Nat.mod_eq_of_lt right_bound]


/- Equations derived solely by these algebraic rules do not cut down the
   modular survivor set once all their premises have been tested. -/
def addEquations {ν : Type} (left right : Equation ν) : Equation ν :=
  ⟨.add left.left right.left, .add left.right right.right⟩

def multiplyEquations {ν : Type} (left right : Equation ν) : Equation ν :=
  ⟨.mul left.left right.left, .mul left.right right.right⟩

def powerEquation {ν : Type} (equation : Equation ν) (exponent : Nat) : Equation ν :=
  ⟨.pow equation.left exponent, .pow equation.right exponent⟩

theorem add_equations_pass {ν : Type} (modulus : Nat)
    (left right : Equation ν) (assignment : ν → Nat)
    (hl : equationTest modulus left assignment = true)
    (hr : equationTest modulus right assignment = true) :
    equationTest modulus (addEquations left right) assignment = true := by
  apply (equationTest_spec modulus _ assignment).mpr
  exact Instances.congruent_add ((equationTest_spec modulus left assignment).mp hl)
    ((equationTest_spec modulus right assignment).mp hr)

theorem multiply_equations_pass {ν : Type} (modulus : Nat)
    (left right : Equation ν) (assignment : ν → Nat)
    (hl : equationTest modulus left assignment = true)
    (hr : equationTest modulus right assignment = true) :
    equationTest modulus (multiplyEquations left right) assignment = true := by
  apply (equationTest_spec modulus _ assignment).mpr
  exact Instances.congruent_mul ((equationTest_spec modulus left assignment).mp hl)
    ((equationTest_spec modulus right assignment).mp hr)

theorem power_equation_pass {ν : Type} (modulus : Nat)
    (equation : Equation ν) (exponent : Nat) (assignment : ν → Nat)
    (h : equationTest modulus equation assignment = true) :
    equationTest modulus (powerEquation equation exponent) assignment = true := by
  have equality : evalMod modulus assignment equation.left =
      evalMod modulus assignment equation.right := by
    simpa only [equationTest, decide_eq_true_eq] using h
  simp only [equationTest, powerEquation, evalMod, equality, decide_true]

inductive Derivation {ν : Type} (system : List (Equation ν)) : Equation ν → Type where
  | premise (equation : Equation ν) (member : equation ∈ system) :
      Derivation system equation
  | refl (expression : Expr ν) : Derivation system ⟨expression, expression⟩
  | symm {equation : Equation ν} (proof : Derivation system equation) :
      Derivation system (swap equation)
  | add {left right : Equation ν}
      (left_proof : Derivation system left) (right_proof : Derivation system right) :
      Derivation system (addEquations left right)
  | mul {left right : Equation ν}
      (left_proof : Derivation system left) (right_proof : Derivation system right) :
      Derivation system (multiplyEquations left right)
  | pow {equation : Equation ν} (proof : Derivation system equation) (exponent : Nat) :
      Derivation system (powerEquation equation exponent)
  | trans (left middle right : Expr ν)
      (first : Derivation system ⟨left, middle⟩)
      (second : Derivation system ⟨middle, right⟩) :
      Derivation system ⟨left, right⟩

theorem derivation_modular_sound {ν : Type} {system : List (Equation ν)}
    {equation : Equation ν} (derivation : Derivation system equation)
    (modulus : Nat) (assignment : ν → Nat)
    (premises : Accept (systemTests modulus system) assignment) :
    equationTest modulus equation assignment = true := by
  induction derivation with
  | premise equation member =>
    exact (accept_systemTests modulus system assignment).mp premises equation member
  | refl expression => simp [equationTest]
  | symm proof ih => rw [swap_test]; exact ih
  | add left_proof right_proof ihl ihr => exact add_equations_pass modulus _ _ assignment ihl ihr
  | mul left_proof right_proof ihl ihr => exact multiply_equations_pass modulus _ _ assignment ihl ihr
  | pow proof exponent ih => exact power_equation_pass modulus _ exponent assignment ih
  | trans left middle right first second ihfirst ihsecond =>
    apply (equationTest_spec modulus _ assignment).mpr
    have hfirst := (equationTest_spec modulus _ assignment).mp ihfirst
    have hsecond := (equationTest_spec modulus _ assignment).mp ihsecond
    exact hfirst.trans hsecond

theorem derivation_exact_sound {ν : Type} {system : List (Equation ν)}
    {equation : Equation ν} (derivation : Derivation system equation)
    (assignment : ν → Nat) (premises : Satisfies system assignment) :
    Holds equation assignment := by
  apply (modulus_zero_is_exact equation assignment).mp
  exact derivation_modular_sound derivation 0 assignment
    (exact_system_passes 0 system assignment premises)

theorem derived_equation_redundant {ν : Type} {system : List (Equation ν)}
    {equation : Equation ν} (derivation : Derivation system equation)
    (modulus : Nat) (candidates : List (ν → Nat)) :
    run (equationTest modulus equation :: systemTests modulus system) candidates =
      run (systemTests modulus system) candidates := by
  apply implied_test_is_redundant
  intro assignment premises
  exact derivation_modular_sound derivation modulus assignment premises

theorem derived_equation_redundant_in_compilation {ν : Type}
    {system : List (Equation ν)} {equation : Equation ν}
    (derivation : Derivation system equation) (moduli : List Nat) (modulus : Nat)
    (member : modulus ∈ moduli) (candidates : List (ν → Nat)) :
    run (equationTest modulus equation :: compile moduli system) candidates =
      run (compile moduli system) candidates := by
  apply implied_test_is_redundant
  intro assignment premises
  exact derivation_modular_sound derivation modulus assignment
    ((accept_compile moduli system assignment).mp premises modulus member)

end CertifiedSieve.Polynomial

#print axioms CertifiedSieve.Polynomial.powMod_eq_mod
#print axioms CertifiedSieve.Polynomial.powMod_base_mod
#print axioms CertifiedSieve.Polynomial.evalMod_eq_mod
#print axioms CertifiedSieve.Polynomial.evalMod_lt
#print axioms CertifiedSieve.Polynomial.evalMod_assignment_congr
#print axioms CertifiedSieve.Polynomial.eval_congruent_assignments
#print axioms CertifiedSieve.Polynomial.equationTest_spec
#print axioms CertifiedSieve.Polynomial.exact_equation_passes
#print axioms CertifiedSieve.Polynomial.equationTest_refinement
#print axioms CertifiedSieve.Polynomial.modulus_zero_is_exact
#print axioms CertifiedSieve.Polynomial.modulus_one_is_vacuous
#print axioms CertifiedSieve.Polynomial.swap_test
#print axioms CertifiedSieve.Polynomial.accept_systemTests
#print axioms CertifiedSieve.Polynomial.exact_system_passes
#print axioms CertifiedSieve.Polynomial.compiled_system_sound
#print axioms CertifiedSieve.Polynomial.compiled_system_preserves
#print axioms CertifiedSieve.Polynomial.compiled_system_refines
#print axioms CertifiedSieve.Polynomial.compiled_divisor_modulus_redundant
#print axioms CertifiedSieve.Polynomial.accept_compile
#print axioms CertifiedSieve.Polynomial.compiled_family_sound
#print axioms CertifiedSieve.Polynomial.compiled_family_membership
#print axioms CertifiedSieve.Polynomial.compile_residue_invariant
#print axioms CertifiedSieve.Polynomial.exact_if_both_values_below_modulus
#print axioms CertifiedSieve.Polynomial.add_equations_pass
#print axioms CertifiedSieve.Polynomial.multiply_equations_pass
#print axioms CertifiedSieve.Polynomial.derivation_modular_sound
#print axioms CertifiedSieve.Polynomial.derivation_exact_sound
#print axioms CertifiedSieve.Polynomial.derived_equation_redundant
#print axioms CertifiedSieve.Polynomial.derived_equation_redundant_in_compilation

#print axioms CertifiedSieve.Polynomial.power_equation_pass

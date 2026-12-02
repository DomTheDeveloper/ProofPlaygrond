import Sieve.Polynomial

/-!
# Concrete equation families compiled by the verified sieve

There are exactly two variables, indexed by `Bool`, and both variables take
natural values. These instances are algebraic predicates and preservation
certificates for supplied exact witnesses in supplied candidate lists. They
provide no search, witness-location, decoding, or cryptographic procedure.

The weighted equation uses a nonnegative gap coordinate. The norm-conic
coefficient is a natural number, so this instance covers nonnegative `a`.
Cancellation over the integers must not be silently used as a cancellation rule
modulo a nonunit: an explicit example below separates those claims.
-/

namespace CertifiedSieve.Families

open Polynomial

def assignment (x y : Nat) : Bool → Nat
  | false => x
  | true => y

def productEquation (N : Nat) : Equation Bool :=
  ⟨.mul (.var false) (.var true), .const N⟩

def weightedQuadratic (M N : Nat) : Equation Bool :=
  ⟨.pow (.var false) 2,
   .add (.pow (.var true) 2) (.mul (.const 4) (.mul (.const M) (.const N)))⟩

def normConic (a : Nat) : Equation Bool :=
  ⟨.pow (.var false) 2,
   .add (.const 1) (.mul (.const a) (.pow (.var true) 2))⟩

def circle : Equation Bool :=
  ⟨.add (.pow (.var false) 2) (.pow (.var true) 2), .const 25⟩

theorem product_semantics (N x y : Nat) :
    Holds (productEquation N) (assignment x y) ↔ x * y = N := by
  rfl

theorem weighted_quadratic_semantics (M N S D : Nat) :
    Holds (weightedQuadratic M N) (assignment S D) ↔
      S ^ 2 = D ^ 2 + 4 * M * N := by
  simp only [Holds, weightedQuadratic, eval, assignment, Nat.mul_assoc]

theorem norm_conic_semantics (a x y : Nat) :
    Holds (normConic a) (assignment x y) ↔ x ^ 2 = 1 + a * y ^ 2 := by
  rfl

theorem circle_semantics (x y : Nat) :
    Holds circle (assignment x y) ↔ x ^ 2 + y ^ 2 = 25 := by
  rfl

/-- A supplied exact solution is preserved by every finite modulus compilation. -/
theorem singleton_equation_preserves (equation : Equation Bool) (x y : Nat)
    (moduli : List Nat) (candidates : List (Bool → Nat))
    (member : assignment x y ∈ candidates)
    (exactness : Holds equation (assignment x y)) :
    assignment x y ∈ run (compile moduli [equation]) candidates := by
  apply sound_preserves_valid (compiled_family_sound moduli [equation] candidates)
    (assignment x y) member
  intro other hother
  have heq : other = equation := List.mem_singleton.mp hother
  exact heq ▸ exactness

theorem product_witness_preserved (N x y : Nat)
    (moduli : List Nat) (candidates : List (Bool → Nat))
    (member : assignment x y ∈ candidates) (witness : x * y = N) :
    assignment x y ∈ run (compile moduli [productEquation N]) candidates := by
  exact singleton_equation_preserves (productEquation N) x y moduli candidates member
    ((product_semantics N x y).mpr witness)

theorem weighted_witness_preserved (M N S D : Nat)
    (moduli : List Nat) (candidates : List (Bool → Nat))
    (member : assignment S D ∈ candidates) (witness : S ^ 2 = D ^ 2 + 4 * M * N) :
    assignment S D ∈ run (compile moduli [weightedQuadratic M N]) candidates := by
  exact singleton_equation_preserves (weightedQuadratic M N) S D moduli candidates member
    ((weighted_quadratic_semantics M N S D).mpr witness)

theorem norm_witness_preserved (a x y : Nat)
    (moduli : List Nat) (candidates : List (Bool → Nat))
    (member : assignment x y ∈ candidates) (witness : x ^ 2 = 1 + a * y ^ 2) :
    assignment x y ∈ run (compile moduli [normConic a]) candidates := by
  exact singleton_equation_preserves (normConic a) x y moduli candidates member
    ((norm_conic_semantics a x y).mpr witness)

theorem circle_witness_preserved (x y : Nat)
    (moduli : List Nat) (candidates : List (Bool → Nat))
    (member : assignment x y ∈ candidates) (witness : x ^ 2 + y ^ 2 = 25) :
    assignment x y ∈ run (compile moduli [circle]) candidates := by
  exact singleton_equation_preserves circle x y moduli candidates member
    ((circle_semantics x y).mpr witness)

/- A concrete exact example for the circle, checked by the ordinary kernel. -/
theorem circle_three_four : Holds circle (assignment 3 4) := by
  unfold Holds
  decide

def doubledEqualsTwo : Equation Bool :=
  ⟨.mul (.const 2) (.var false), .const 2⟩

def equalsOne : Equation Bool := ⟨.var false, .const 1⟩

def squareEqualsOne : Equation Bool := ⟨.pow (.var false) 2, .const 1⟩

theorem exact_cancellation (x y : Nat)
    (h : Holds doubledEqualsTwo (assignment x y)) :
    Holds equalsOne (assignment x y) := by
  change 2 * x = 2 at h
  change x = 1
  omega

theorem nonunit_cancellation_modular_counterexample :
    equationTest 2 doubledEqualsTwo (assignment 0 0) = true ∧
      equationTest 2 equalsOne (assignment 0 0) = false := by
  decide

/-- Even though exact cancellation is valid, it is not derivable by the
    congruence-preserving algebraic rules at arbitrary moduli. -/
theorem no_nonunit_cancellation_derivation :
    ¬ Nonempty (Derivation [doubledEqualsTwo] equalsOne) := by
  rintro ⟨derivation⟩
  have premises : Accept (systemTests 2 [doubledEqualsTwo]) (assignment 0 0) := by
    apply (accept_systemTests 2 [doubledEqualsTwo] (assignment 0 0)).mpr
    intro equation member
    have heq : equation = doubledEqualsTwo := List.mem_singleton.mp member
    subst equation
    exact nonunit_cancellation_modular_counterexample.1
  have accepted := derivation_modular_sound derivation 2 (assignment 0 0) premises
  have rejected := nonunit_cancellation_modular_counterexample.2
  rw [rejected] at accepted
  cases accepted

theorem square_false_positive :
    Holds squareEqualsOne (assignment 1 0) ∧
      ¬ Holds squareEqualsOne (assignment 4 0) ∧
      equationTest 3 squareEqualsOne (assignment 4 0) = true := by
  unfold Holds
  decide

/-- Every compiled polynomial test system restricted to modulus three treats
    these assignments identically. This concerns the specified observation
    model, not unrestricted computation on the natural inputs. -/
theorem one_four_indistinguishable (system : List (Equation Bool)) :
    Accept (compile [3] system) (assignment 1 0) ↔
      Accept (compile [3] system) (assignment 4 0) := by
  apply compile_residue_invariant
  intro modulus member v
  have hmod : modulus = 3 := List.mem_singleton.mp member
  subst modulus
  cases v <;> decide

/-- Consequently every such system that preserves this exact witness also
    preserves the displayed false witness; no new polynomial degree fixes it. -/
theorem preserving_one_preserves_false_four (system : List (Equation Bool))
    (keeps_one : Accept (compile [3] system) (assignment 1 0)) :
    Accept (compile [3] system) (assignment 4 0) ∧
      ¬ Holds squareEqualsOne (assignment 4 0) := by
  exact ⟨(one_four_indistinguishable system).mp keeps_one, square_false_positive.2.1⟩

end CertifiedSieve.Families

#print axioms CertifiedSieve.Families.product_semantics
#print axioms CertifiedSieve.Families.weighted_quadratic_semantics
#print axioms CertifiedSieve.Families.norm_conic_semantics
#print axioms CertifiedSieve.Families.circle_semantics
#print axioms CertifiedSieve.Families.singleton_equation_preserves
#print axioms CertifiedSieve.Families.product_witness_preserved
#print axioms CertifiedSieve.Families.weighted_witness_preserved
#print axioms CertifiedSieve.Families.norm_witness_preserved
#print axioms CertifiedSieve.Families.circle_witness_preserved
#print axioms CertifiedSieve.Families.circle_three_four
#print axioms CertifiedSieve.Families.exact_cancellation
#print axioms CertifiedSieve.Families.nonunit_cancellation_modular_counterexample
#print axioms CertifiedSieve.Families.no_nonunit_cancellation_derivation
#print axioms CertifiedSieve.Families.square_false_positive
#print axioms CertifiedSieve.Families.one_four_indistinguishable
#print axioms CertifiedSieve.Families.preserving_one_preserves_false_four

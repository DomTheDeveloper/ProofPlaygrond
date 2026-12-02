import Std

/-!
# Concrete mathematical kernels for sieve certificates

These definitions are congruence, square, product-map, and interval predicates.
They are not implementations or runtime certificates of complete factoring
algorithms. `ExactSquare` and `ModularSquare` are mathematical propositions;
no procedure for finding their witnesses is provided. All use of intervals
preserves a target only under an explicit coverage hypothesis.
-/

namespace CertifiedSieve.Instances

def Congruent (modulus a b : Nat) : Prop := a % modulus = b % modulus

def modularEqualityTest {α : Type} (modulus : Nat)
    (left right : α → Nat) (x : α) : Bool :=
  decide (left x % modulus = right x % modulus)

theorem modularEqualityTest_spec {α : Type} (modulus : Nat)
    (left right : α → Nat) (x : α) :
    modularEqualityTest modulus left right x = true ↔
      Congruent modulus (left x) (right x) := by
  simp [modularEqualityTest, Congruent]

theorem exact_equality_passes {α : Type} (modulus : Nat)
    (left right : α → Nat) (x : α) (h : left x = right x) :
    modularEqualityTest modulus left right x = true := by
  simp [modularEqualityTest, h]

theorem modulus_refinement {small large a b : Nat}
    (hdiv : small ∣ large) (h : Congruent large a b) :
    Congruent small a b := by
  unfold Congruent at h ⊢
  calc
    a % small = (a % large) % small := (Nat.mod_mod_of_dvd a hdiv).symm
    _ = (b % large) % small := congrArg (fun n => n % small) h
    _ = b % small := Nat.mod_mod_of_dvd b hdiv

theorem congruent_add {modulus a b c d : Nat}
    (hleft : Congruent modulus a b) (hright : Congruent modulus c d) :
    Congruent modulus (a + c) (b + d) := by
  unfold Congruent at *
  calc
    (a + c) % modulus = (a % modulus + c % modulus) % modulus :=
      Nat.add_mod a c modulus
    _ = (b % modulus + d % modulus) % modulus := by rw [hleft, hright]
    _ = (b + d) % modulus := (Nat.add_mod b d modulus).symm

theorem congruent_mul {modulus a b c d : Nat}
    (hleft : Congruent modulus a b) (hright : Congruent modulus c d) :
    Congruent modulus (a * c) (b * d) := by
  unfold Congruent at *
  calc
    (a * c) % modulus = (a % modulus * (c % modulus)) % modulus :=
      Nat.mul_mod a c modulus
    _ = (b % modulus * (d % modulus)) % modulus := by rw [hleft, hright]
    _ = (b * d) % modulus := (Nat.mul_mod b d modulus).symm

theorem sum_projection (modulus a b : Nat) :
    (a + b) % modulus = ((a % modulus) + (b % modulus)) % modulus :=
  Nat.add_mod a b modulus

theorem product_projection (modulus a b : Nat) :
    (a * b) % modulus = ((a % modulus) * (b % modulus)) % modulus :=
  Nat.mul_mod a b modulus

def ExactSquare (value : Nat) : Prop := ∃ root : Nat, root * root = value

def ModularSquare (modulus value : Nat) : Prop :=
  ∃ root : Nat, Congruent modulus (root * root) value

theorem exact_square_passes_modular_square {value : Nat}
    (h : ExactSquare value) (modulus : Nat) : ModularSquare modulus value := by
  obtain ⟨root, hroot⟩ := h
  exact ⟨root, congrArg (fun n => n % modulus) hroot⟩

theorem modular_square_modulus_refinement {small large value : Nat}
    (hdiv : small ∣ large) (h : ModularSquare large value) :
    ModularSquare small value := by
  obtain ⟨root, hroot⟩ := h
  exact ⟨root, modulus_refinement hdiv hroot⟩

theorem product_relation_map {α β : Type} [Mul α] [Mul β]
    (f : α → β) (hmul : ∀ x y, f (x * y) = f x * f y)
    (a b n : α) (hproduct : a * b = n) :
    f a * f b = f n := by
  rw [← hmul, hproduct]

theorem product_relation_map_iff_of_injective {α β : Type} [Mul α] [Mul β]
    (f : α → β) (hmul : ∀ x y, f (x * y) = f x * f y)
    (hinjective : ∀ {x y}, f x = f y → x = y) (a b n : α) :
    f a * f b = f n ↔ a * b = n := by
  constructor
  · intro h
    apply hinjective
    rw [hmul]
    exact h
  · exact product_relation_map f hmul a b n

def InClosedInterval (lo hi x : Nat) : Prop := lo ≤ x ∧ x ≤ hi

def intervalTest (lo hi x : Nat) : Bool := decide (lo ≤ x ∧ x ≤ hi)

theorem intervalTest_spec (lo hi x : Nat) :
    intervalTest lo hi x = true ↔ InClosedInterval lo hi x := by
  simp [intervalTest, InClosedInterval]

theorem interval_preserves_under_coverage (valid : Nat → Prop) (lo hi : Nat)
    (coverage : ∀ x, valid x → InClosedInterval lo hi x)
    (x : Nat) (hx : valid x) : intervalTest lo hi x = true :=
  (intervalTest_spec lo hi x).2 (coverage x hx)

theorem interval_intersection (lo₁ hi₁ lo₂ hi₂ x : Nat) :
    InClosedInterval (max lo₁ lo₂) (min hi₁ hi₂) x ↔
      InClosedInterval lo₁ hi₁ x ∧ InClosedInterval lo₂ hi₂ x := by
  unfold InClosedInterval
  omega

theorem reversed_interval_empty {lo hi x : Nat} (h : hi < lo) :
    ¬ InClosedInterval lo hi x := by
  unfold InClosedInterval
  omega

/- Signed arithmetic is required for unrestricted subtraction identities. -/
theorem signed_discriminant_identity (p q : Int) :
    (p + q) * (p + q) - 4 * (p * q) = (p - q) * (p - q) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  simp only [Int.mul_comm q p]
  omega

theorem signed_shared_curve_identity (a b p q : Int) :
    (a * q + b * p) * (a * q + b * p) -
      (a * q - b * p) * (a * q - b * p) =
      4 * (a * b) * (p * q) := by
  have h : ∀ x y : Int,
      (x + y) * (x + y) - (x - y) * (x - y) = 4 * (x * y) := by
    intro x y
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    simp only [Int.mul_comm y x]
    omega
  rw [h]
  ac_rfl

/- Closed counterexamples are checked by the ordinary kernel evaluator. -/
theorem natural_subtraction_congruence_pitfall :
    (5 : Nat) ∣ (1 * 1 - 2 * 2) ∧
      (1 * 1 : Nat) % 5 ≠ (2 * 2 : Nat) % 5 := by
  decide

theorem common_gcd_factor_cannot_be_dropped :
    Nat.gcd (5 * 3) (5 * 3) ≠ 3 := by
  decide

theorem local_square_condition_not_exact :
    ModularSquare 5 21 ∧ ¬ ExactSquare 21 := by
  constructor
  · exact ⟨1, by unfold Congruent; decide⟩
  · intro ⟨root, hroot⟩
    have hsmall : root < 5 := by
      have hbound : ¬ 5 ≤ root := by
        intro hle
        have hsq : 5 * 5 ≤ root * root := Nat.mul_le_mul hle hle
        omega
      omega
    have cases : root = 0 ∨ root = 1 ∨ root = 2 ∨ root = 3 ∨ root = 4 := by omega
    rcases cases with h | h | h | h | h <;> subst root <;> simp at hroot

end CertifiedSieve.Instances

#print axioms CertifiedSieve.Instances.modularEqualityTest_spec
#print axioms CertifiedSieve.Instances.exact_equality_passes
#print axioms CertifiedSieve.Instances.modulus_refinement
#print axioms CertifiedSieve.Instances.congruent_add
#print axioms CertifiedSieve.Instances.congruent_mul
#print axioms CertifiedSieve.Instances.sum_projection
#print axioms CertifiedSieve.Instances.product_projection
#print axioms CertifiedSieve.Instances.exact_square_passes_modular_square
#print axioms CertifiedSieve.Instances.modular_square_modulus_refinement
#print axioms CertifiedSieve.Instances.product_relation_map
#print axioms CertifiedSieve.Instances.product_relation_map_iff_of_injective
#print axioms CertifiedSieve.Instances.intervalTest_spec
#print axioms CertifiedSieve.Instances.interval_preserves_under_coverage
#print axioms CertifiedSieve.Instances.interval_intersection
#print axioms CertifiedSieve.Instances.reversed_interval_empty
#print axioms CertifiedSieve.Instances.signed_discriminant_identity
#print axioms CertifiedSieve.Instances.signed_shared_curve_identity
#print axioms CertifiedSieve.Instances.natural_subtraction_congruence_pitfall
#print axioms CertifiedSieve.Instances.common_gcd_factor_cannot_be_dropped
#print axioms CertifiedSieve.Instances.local_square_condition_not_exact

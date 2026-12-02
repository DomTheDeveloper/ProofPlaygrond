import Sieve.Algebra

/-!
# Exact normalization and justified modular cancellation

A supplied nonzero common integer factor can be removed from an exact equation.
Testing the resulting equation modulo the *same* modulus can be strictly
stronger than testing the original equation. This transformation uses exact
arithmetic information, not cancellation of a nonunit inside a residue ring.

Removing a multiplier `a` while replacing modulus `a*m` by modulus `m` is always
valid for `a != 0`. Cancellation without changing the modulus instead requires
additional information; a supplied modular inverse suffices and is certified.

The content certificates and coefficient factorizations below are supplied
explicitly. There is no procedure here for discovering an unknown multiplier,
finding roots, locating witnesses, or factoring any target.
-/

namespace CertifiedSieve.ExactTransform

def Congruent (modulus left right : Int) : Prop :=
  left % modulus = right % modulus

theorem congruent_iff_divides_difference (modulus left right : Int) :
    Congruent modulus left right ↔ modulus ∣ left - right := by
  unfold Congruent
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.dvd_iff_emod_eq_zero]

theorem exact_nonzero_cancellation (a left right : Int) (nonzero : a ≠ 0) :
    a * left = a * right ↔ left = right :=
  Int.mul_eq_mul_left_iff nonzero

/-- The modulus changes together with the multiplier; positivity is not needed. -/
theorem scaled_modulus_cancellation (a modulus left right : Int)
    (nonzero : a ≠ 0) :
    Congruent (a * modulus) (a * left) (a * right) ↔
      Congruent modulus left right := by
  rw [congruent_iff_divides_difference, congruent_iff_divides_difference]
  rw [← Int.mul_sub]
  exact Int.mul_dvd_mul_iff_left nonzero

theorem multiply_preserves_congruence (a modulus left right : Int)
    (h : Congruent modulus left right) :
    Congruent modulus (a * left) (a * right) := by
  unfold Congruent at h ⊢
  calc
    (a * left) % modulus = (a % modulus * (left % modulus)) % modulus :=
      Int.mul_emod a left modulus
    _ = (a % modulus * (right % modulus)) % modulus := by rw [h]
    _ = (a * right) % modulus := (Int.mul_emod a right modulus).symm

/-- Cancellation at the same modulus is valid with an actual inverse certificate. -/
theorem inverse_modular_cancellation (a inverse modulus left right : Int)
    (inverse_certificate : Congruent modulus (inverse * a) 1) :
    Congruent modulus (a * left) (a * right) ↔
      Congruent modulus left right := by
  constructor
  · intro scaled
    have twice := multiply_preserves_congruence inverse modulus (a * left) (a * right) scaled
    have inverse_left := multiply_preserves_congruence left modulus (inverse * a) 1 inverse_certificate
    have inverse_right := multiply_preserves_congruence right modulus (inverse * a) 1 inverse_certificate
    have arrange_left : left * (inverse * a) = inverse * (a * left) := by ac_rfl
    have arrange_right : right * (inverse * a) = inverse * (a * right) := by ac_rfl
    unfold Congruent at *
    rw [arrange_left, Int.mul_one] at inverse_left
    rw [arrange_right, Int.mul_one] at inverse_right
    exact inverse_left.symm.trans (twice.trans inverse_right)
  · exact multiply_preserves_congruence a modulus left right

/-- A supplied Bezout equality is sufficient; no inverse-finding algorithm is hidden. -/
theorem bezout_supplies_inverse (a inverse modulus multiple : Int)
    (certificate : inverse * a + multiple * modulus = 1) :
    Congruent modulus (inverse * a) 1 := by
  have h := congrArg (fun z : Int => z % modulus) certificate
  simpa [Congruent, Int.add_emod] using h

/-- A transparent univariate coefficient list, in increasing degree order. -/
def horner : List Int → Int → Int
  | [], _ => 0
  | coefficient :: tail, x => coefficient + x * horner tail x

theorem horner_scaled_coefficients (a : Int) (coefficients : List Int) (x : Int) :
    horner (coefficients.map (fun coefficient => a * coefficient)) x =
      a * horner coefficients x := by
  induction coefficients with
  | nil => simp [horner]
  | cons coefficient tail ih =>
    simp only [List.map_cons, horner, ih, Int.mul_add]
    congr 1
    ac_rfl

/-- Exact root sets agree after removing the supplied nonzero coefficient content. -/
theorem horner_content_root_equivalence (a : Int) (nonzero : a ≠ 0)
    (primitive_coefficients : List Int) (x : Int) :
    horner (primitive_coefficients.map (fun coefficient => a * coefficient)) x = 0 ↔
      horner primitive_coefficients x = 0 := by
  rw [horner_scaled_coefficients]
  have h := exact_nonzero_cancellation a (horner primitive_coefficients x) 0 nonzero
  simpa only [Int.mul_zero] using h

/-- An exact factor-content certificate for arbitrary integer-valued expressions.
The name `primitiveLeft` does not assert their coefficient gcd is one; it denotes
only the explicitly supplied expressions after removing this common factor. -/
structure ContentCertificate {α : Type} (originalLeft originalRight : α → Int) where
  content : Int
  nonzero : content ≠ 0
  primitiveLeft : α → Int
  primitiveRight : α → Int
  left_factorization : ∀ x, originalLeft x = content * primitiveLeft x
  right_factorization : ∀ x, originalRight x = content * primitiveRight x

def equalityTest {α : Type} (modulus : Int) (left right : α → Int) (x : α) : Bool :=
  decide (left x % modulus = right x % modulus)

def primitiveTest {α : Type} {left right : α → Int}
    (certificate : ContentCertificate left right) (modulus : Int) : α → Bool :=
  equalityTest modulus certificate.primitiveLeft certificate.primitiveRight

theorem content_exact_equivalence {α : Type} {left right : α → Int}
    (certificate : ContentCertificate left right) (x : α) :
    left x = right x ↔ certificate.primitiveLeft x = certificate.primitiveRight x := by
  rw [certificate.left_factorization, certificate.right_factorization]
  exact exact_nonzero_cancellation _ _ _ certificate.nonzero

theorem primitive_test_sound {α : Type} {left right : α → Int}
    (certificate : ContentCertificate left right) (modulus : Int) (x : α)
    (exactness : left x = right x) :
    primitiveTest certificate modulus x = true := by
  have h := (content_exact_equivalence certificate x).mp exactness
  simp only [primitiveTest, equalityTest, h, decide_true]

/-- The normalized condition is at least as strong at the same modulus. -/
theorem normalized_refines_original {α : Type} {left right : α → Int}
    (certificate : ContentCertificate left right) (modulus : Int) (x : α)
    (normalized : primitiveTest certificate modulus x = true) :
    equalityTest modulus left right x = true := by
  have primitive : Congruent modulus (certificate.primitiveLeft x)
      (certificate.primitiveRight x) := by
    simpa only [primitiveTest, equalityTest, decide_eq_true_eq, Congruent] using normalized
  have multiplied := multiply_preserves_congruence certificate.content modulus _ _ primitive
  rw [← certificate.left_factorization, ← certificate.right_factorization] at multiplied
  simpa only [equalityTest, decide_eq_true_eq, Congruent] using multiplied

/-- The strengthening has an exact explanation: the old equation at the lifted
modulus is equivalent to the normalized equation at the original modulus. -/
theorem lifted_modulus_equivalent_normalized {α : Type} {left right : α → Int}
    (certificate : ContentCertificate left right) (modulus : Int) (x : α) :
    equalityTest (certificate.content * modulus) left right x = true ↔
      primitiveTest certificate modulus x = true := by
  simp only [equalityTest, primitiveTest, decide_eq_true_eq]
  rw [certificate.left_factorization, certificate.right_factorization]
  exact scaled_modulus_cancellation _ _ _ _ certificate.nonzero

theorem normalization_preserves_exact_candidates {α : Type} {left right : α → Int}
    (certificate : ContentCertificate left right) (modulus : Int)
    (candidates : List α) (x : α) (member : x ∈ candidates)
    (exactness : left x = right x) :
    x ∈ run [primitiveTest certificate modulus] candidates := by
  apply (mem_run [primitiveTest certificate modulus] candidates x).mpr
  refine ⟨member, ?_⟩
  apply (accept_cons _ [] x).mpr
  exact ⟨primitive_test_sound certificate modulus x exactness, accept_nil x⟩

/- Strict strengthening and the necessity of the nonzero hypothesis are
checked by Lean's ordinary kernel evaluation on explicit integer values. -/
theorem normalization_can_strictly_strengthen :
    Congruent 2 (2 * 0) (2 * 1) ∧ ¬ Congruent 2 0 1 ∧
      ¬ Congruent (2 * 2) (2 * 0) (2 * 1) := by
  unfold Congruent
  decide

theorem zero_multiplier_cannot_be_cancelled :
    (0 : Int) * 0 = 0 * 1 ∧ (0 : Int) ≠ 1 := by
  decide

end CertifiedSieve.ExactTransform

#print axioms CertifiedSieve.ExactTransform.congruent_iff_divides_difference
#print axioms CertifiedSieve.ExactTransform.exact_nonzero_cancellation
#print axioms CertifiedSieve.ExactTransform.scaled_modulus_cancellation
#print axioms CertifiedSieve.ExactTransform.multiply_preserves_congruence
#print axioms CertifiedSieve.ExactTransform.inverse_modular_cancellation
#print axioms CertifiedSieve.ExactTransform.bezout_supplies_inverse
#print axioms CertifiedSieve.ExactTransform.horner_scaled_coefficients
#print axioms CertifiedSieve.ExactTransform.horner_content_root_equivalence
#print axioms CertifiedSieve.ExactTransform.content_exact_equivalence
#print axioms CertifiedSieve.ExactTransform.primitive_test_sound
#print axioms CertifiedSieve.ExactTransform.normalized_refines_original
#print axioms CertifiedSieve.ExactTransform.lifted_modulus_equivalent_normalized
#print axioms CertifiedSieve.ExactTransform.normalization_preserves_exact_candidates
#print axioms CertifiedSieve.ExactTransform.normalization_can_strictly_strengthen
#print axioms CertifiedSieve.ExactTransform.zero_multiplier_cannot_be_cancelled

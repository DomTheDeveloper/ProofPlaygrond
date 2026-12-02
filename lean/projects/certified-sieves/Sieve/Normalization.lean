import Sieve.IntegerPolynomial
import Sieve.ExactTransform

/-!
# Checked automatic normalization of signed integer polynomials

The finite checker verifies a nonzero factor and exact reconstruction of the
original coefficient list. `normalizeBy` divides by a supplied signed factor
and returns the quotient only after this check. Coefficient order, length, and
trailing zeros are retained.

`coefficientGcd` computes the gcd of the absolute values of all coefficients.
`contentCandidate` chooses this positive gcd, with factor 1 for every all-zero
list, including the empty list. The gcd, divisibility, positivity, successful
reconstruction, and primitiveness of every nonzero automatic quotient are
proved below. `autoNormalize` therefore always succeeds. The separate result
record also retains the original input for inspection.

Exact root equivalence and modular refinement reuse `ExactTransform`.
No theorem asserts same-modulus cancellation by an arbitrary nonunit. No root
search, integer factorization, or number-theoretic witness search is performed.
-/

namespace CertifiedSieve.Normalization

open IntegerPolynomial

/-- Check a nonzero factor and exact equality of finite coefficient lists. -/
def factorCheck (P Q : Poly) (a : Int) : Bool :=
  decide (a ≠ 0 ∧ P = scale a Q)

theorem factorCheck_eq_true_iff (P Q : Poly) (a : Int) :
    factorCheck P Q a = true ↔ a ≠ 0 ∧ P = scale a Q := by
  simp only [factorCheck, decide_eq_true_eq]

theorem factorCheck_eval (P Q : Poly) (a : Int)
    (accepted : factorCheck P Q a = true) (x : Int) :
    eval P x = a * eval Q x := by
  rw [(factorCheck_eq_true_iff P Q a).mp accepted |>.2, eval_scale]

theorem factorCheck_roots (P Q : Poly) (a : Int)
    (accepted : factorCheck P Q a = true) (x : Int) :
    eval P x = 0 ↔ eval Q x = 0 := by
  rw [factorCheck_eval P Q a accepted x]
  have h := ExactTransform.exact_nonzero_cancellation a (eval Q x) 0
    ((factorCheck_eq_true_iff P Q a).mp accepted).1
  simpa only [Int.mul_zero] using h

/-- Euclidean integer division is used only to propose coefficients; the
constructor below checks exact reconstruction before returning them. -/
def divideCoefficients (P : Poly) (a : Int) : Poly :=
  P.map (fun c => c / a)

theorem divideCoefficients_length (P : Poly) (a : Int) :
    (divideCoefficients P a).length = P.length := by
  simp [divideCoefficients]

theorem reconstruct_of_divides (P : Poly) (a : Int)
    (divides : ∀ c, c ∈ P → a ∣ c) :
    scale a (divideCoefficients P a) = P := by
  induction P with
  | nil => rfl
  | cons c P ih =>
    have hc : a ∣ c := divides c (by simp)
    have hP : ∀ d, d ∈ P → a ∣ d := fun d hd => divides d (by simp [hd])
    simp only [divideCoefficients, List.map_cons, scale]
    rw [Int.mul_ediv_cancel_of_dvd hc]
    exact congrArg (List.cons c) (ih hP)

/-- Preserve the original input and reject zero or inexact supplied factors. -/
def normalizeBy (P : Poly) (a : Int) : Option Poly :=
  let Q := divideCoefficients P a
  if factorCheck P Q a then some Q else none

theorem normalizeBy_eq_some_iff (P Q : Poly) (a : Int) :
    normalizeBy P a = some Q ↔
      Q = divideCoefficients P a ∧ factorCheck P Q a = true := by
  simp only [normalizeBy]
  split
  next accepted =>
    constructor
    · intro h
      have hQ := Option.some.inj h
      exact ⟨hQ.symm, hQ ▸ accepted⟩
    · rintro ⟨hQ, _⟩
      rw [hQ]
  next rejected =>
    constructor
    · intro h
      cases h
    · rintro ⟨hQ, accepted⟩
      exact False.elim (rejected (hQ ▸ accepted))

theorem normalizeBy_sound (P Q : Poly) (a : Int)
    (returned : normalizeBy P a = some Q) :
    factorCheck P Q a = true :=
  ((normalizeBy_eq_some_iff P Q a).mp returned).2

theorem normalizeBy_complete (P : Poly) (a : Int) (nonzero : a ≠ 0)
    (divides : ∀ c, c ∈ P → a ∣ c) :
    normalizeBy P a = some (divideCoefficients P a) := by
  apply (normalizeBy_eq_some_iff P _ a).mpr
  refine ⟨rfl, (factorCheck_eq_true_iff P _ a).mpr ?_⟩
  exact ⟨nonzero, (reconstruct_of_divides P a divides).symm⟩

theorem normalizeBy_zero (P : Poly) : normalizeBy P 0 = none := by
  simp [normalizeBy, factorCheck]

/-- Gcd of all absolute coefficients; the empty/all-zero value is zero. -/
def coefficientGcd : Poly → Nat
  | [] => 0
  | c :: P => Nat.gcd c.natAbs (coefficientGcd P)

theorem coefficientGcd_dvd (P : Poly) (c : Int) (member : c ∈ P) :
    coefficientGcd P ∣ c.natAbs := by
  induction P with
  | nil => simp at member
  | cons d P ih =>
    rcases List.mem_cons.mp member with equal | tail
    · subst c
      exact Nat.gcd_dvd_left d.natAbs (coefficientGcd P)
    · exact Nat.dvd_trans (Nat.gcd_dvd_right d.natAbs (coefficientGcd P)) (ih tail)

theorem dvd_coefficientGcd (P : Poly) (d : Nat)
    (divides : ∀ c, c ∈ P → d ∣ c.natAbs) : d ∣ coefficientGcd P := by
  induction P with
  | nil => exact Nat.dvd_zero d
  | cons c P ih =>
    apply Nat.dvd_gcd
    · exact divides c (by simp)
    · exact ih (fun e he => divides e (by simp [he]))

theorem coefficientGcd_eq_zero_iff (P : Poly) :
    coefficientGcd P = 0 ↔ ∀ c, c ∈ P → c = 0 := by
  induction P with
  | nil => simp [coefficientGcd]
  | cons c P ih =>
    simp [coefficientGcd, Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero, ih]

theorem coefficientGcd_scale (P : Poly) (a : Int) :
    coefficientGcd (scale a P) = a.natAbs * coefficientGcd P := by
  induction P with
  | nil => simp [coefficientGcd, scale]
  | cons c P ih =>
    simp only [scale, coefficientGcd, Int.natAbs_mul, ih, Nat.gcd_mul_left]

/-- The positive content, with an explicit factor-one convention for zero. -/
def contentCandidate (P : Poly) : Int :=
  if coefficientGcd P = 0 then 1 else (coefficientGcd P : Int)

theorem contentCandidate_positive (P : Poly) : 0 < contentCandidate P := by
  unfold contentCandidate
  split <;> omega

theorem contentCandidate_nonzero (P : Poly) : contentCandidate P ≠ 0 := by
  have h := contentCandidate_positive P
  omega

theorem contentCandidate_dvd (P : Poly) (c : Int) (member : c ∈ P) :
    contentCandidate P ∣ c := by
  unfold contentCandidate
  split
  · exact Int.one_dvd c
  · exact Int.ofNat_dvd_left.mpr (coefficientGcd_dvd P c member)

theorem contentCandidate_zero (P : Poly) (zero : zeroCheck P = true) :
    contentCandidate P = 1 := by
  have h := (coefficientGcd_eq_zero_iff P).mpr
    ((zeroCheck_eq_true_iff P).mp zero)
  simp [contentCandidate, h]

/-- Every common signed divisor divides the chosen content when the input has
a nonzero coefficient. The zero case intentionally uses the factor 1 instead. -/
theorem contentCandidate_greatest (P : Poly) (nonzero : coefficientGcd P ≠ 0)
    (d : Int) (divides : ∀ c, c ∈ P → d ∣ c) : d ∣ contentCandidate P := by
  simp only [contentCandidate, nonzero, if_false]
  apply Int.ofNat_dvd_right.mpr
  exact dvd_coefficientGcd P d.natAbs
    (fun c hc => Int.natAbs_dvd_natAbs.mpr (divides c hc))

/-- Automatic content proposal followed by the same finite reconstruction check. -/
def autoNormalize (P : Poly) : Option Poly := normalizeBy P (contentCandidate P)

theorem autoNormalize_success (P : Poly) :
    autoNormalize P = some (divideCoefficients P (contentCandidate P)) :=
  normalizeBy_complete P (contentCandidate P) (contentCandidate_nonzero P)
    (contentCandidate_dvd P)

theorem autoNormalize_checked (P : Poly) :
    factorCheck P (divideCoefficients P (contentCandidate P)) (contentCandidate P) = true :=
  normalizeBy_sound P _ (contentCandidate P) (autoNormalize_success P)

theorem autoNormalize_eval (P : Poly) (x : Int) :
    eval P x = contentCandidate P * eval (divideCoefficients P (contentCandidate P)) x :=
  factorCheck_eval P _ _ (autoNormalize_checked P) x

theorem autoNormalize_roots (P : Poly) (x : Int) :
    eval P x = 0 ↔ eval (divideCoefficients P (contentCandidate P)) x = 0 :=
  factorCheck_roots P _ _ (autoNormalize_checked P) x

/-- The automatically divided nonzero polynomial has gcd-one coefficients. -/
theorem automatic_quotient_primitive (P : Poly) (nonzero : coefficientGcd P ≠ 0) :
    coefficientGcd (divideCoefficients P (contentCandidate P)) = 1 := by
  have reconstruction := reconstruct_of_divides P (contentCandidate P) (contentCandidate_dvd P)
  have hg := congrArg coefficientGcd reconstruction
  rw [coefficientGcd_scale] at hg
  have habs : (contentCandidate P).natAbs = coefficientGcd P := by
    simp [contentCandidate, nonzero]
  rw [habs] at hg
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero nonzero)
  simpa only [Nat.mul_one] using hg

/-- Adapt the coefficient certificate to the existing exact-transformation API. -/
def contentCertificate (P Q : Poly) (a : Int)
    (accepted : factorCheck P Q a = true) :
    ExactTransform.ContentCertificate (eval P) (fun _ : Int => 0) where
  content := a
  nonzero := ((factorCheck_eq_true_iff P Q a).mp accepted).1
  primitiveLeft := eval Q
  primitiveRight := fun _ => 0
  left_factorization := factorCheck_eval P Q a accepted
  right_factorization := fun _ => (Int.mul_zero a).symm

/-- The necessary modular condition for being an exact integer root. -/
def rootModTest (P : Poly) (modulus x : Int) : Bool :=
  ExactTransform.equalityTest modulus (eval P) (fun _ : Int => 0) x

theorem rootModTest_eq_true_iff (P : Poly) (modulus x : Int) :
    rootModTest P modulus x = true ↔ eval P x % modulus = 0 := by
  simp [rootModTest, ExactTransform.equalityTest]

theorem normalized_test_sound (P Q : Poly) (a : Int)
    (accepted : factorCheck P Q a = true) (modulus x : Int)
    (root : eval P x = 0) : rootModTest Q modulus x = true := by
  exact ExactTransform.primitive_test_sound (contentCertificate P Q a accepted)
    modulus x root

theorem normalized_refines_original (P Q : Poly) (a : Int)
    (accepted : factorCheck P Q a = true) (modulus x : Int)
    (normalized : rootModTest Q modulus x = true) :
    rootModTest P modulus x = true := by
  exact ExactTransform.normalized_refines_original (contentCertificate P Q a accepted)
    modulus x normalized

theorem lifted_modulus_equivalent (P Q : Poly) (a : Int)
    (accepted : factorCheck P Q a = true) (modulus x : Int) :
    rootModTest P (a * modulus) x = true ↔ rootModTest Q modulus x = true := by
  exact ExactTransform.lifted_modulus_equivalent_normalized
    (contentCertificate P Q a accepted) modulus x

theorem autoNormalize_refines_original (P : Poly) (modulus x : Int)
    (normalized : rootModTest (divideCoefficients P (contentCandidate P)) modulus x = true) :
    rootModTest P modulus x = true :=
  normalized_refines_original P _ _ (autoNormalize_checked P) modulus x normalized

theorem autoNormalize_lifted_modulus (P : Poly) (modulus x : Int) :
    rootModTest P (contentCandidate P * modulus) x = true ↔
      rootModTest (divideCoefficients P (contentCandidate P)) modulus x = true :=
  lifted_modulus_equivalent P _ _ (autoNormalize_checked P) modulus x

/-- A transparent result retaining both the original and normalized lists. -/
structure NormalizationResult where
  original : Poly
  factor : Int
  normalized : Poly
  deriving Repr, DecidableEq

def normalizeRecord (P : Poly) (a : Int) : Option NormalizationResult :=
  (normalizeBy P a).map (fun Q => ⟨P, a, Q⟩)

def automaticRecord (P : Poly) : NormalizationResult :=
  ⟨P, contentCandidate P, divideCoefficients P (contentCandidate P)⟩

theorem normalizeRecord_preserves_input (P : Poly) (a : Int)
    (result : NormalizationResult) (returned : normalizeRecord P a = some result) :
    result.original = P ∧ result.factor = a ∧
      factorCheck result.original result.normalized result.factor = true := by
  unfold normalizeRecord at returned
  cases h : normalizeBy P a with
  | none => simp [h] at returned
  | some Q =>
    have hr : (⟨P, a, Q⟩ : NormalizationResult) = result := by simpa [h] using returned
    subst result
    exact ⟨rfl, rfl, normalizeBy_sound P Q a h⟩

theorem automaticRecord_preserves_input (P : Poly) :
    (automaticRecord P).original = P := rfl

theorem automaticRecord_checked (P : Poly) :
    factorCheck (automaticRecord P).original (automaticRecord P).normalized
      (automaticRecord P).factor = true := autoNormalize_checked P

/- Kernel-evaluated examples include signed input, negative supplied factors,
zero-polynomial conventions, and rejection of inexact division. -/
theorem signed_automatic_example :
    contentCandidate [-6, 0, 12, -18, 0] = 6 ∧
      autoNormalize [-6, 0, 12, -18, 0] = some [-1, 0, 2, -3, 0] := by
  decide

theorem zero_automatic_example :
    contentCandidate [] = 1 ∧ autoNormalize [] = some [] ∧
      contentCandidate [0, 0, 0] = 1 ∧ autoNormalize [0, 0, 0] = some [0, 0, 0] := by
  decide

theorem negative_factor_example :
    normalizeBy [-6, 0, 12] (-6) = some [1, 0, -2] := by
  decide

theorem inexact_factor_rejected : normalizeBy [5, 10] 2 = none := by
  decide

theorem normalization_strictly_refines_example :
    rootModTest [2, 2] 2 0 = true ∧
      rootModTest (divideCoefficients [2, 2] (contentCandidate [2, 2])) 2 0 = false ∧
      rootModTest [2, 2] (contentCandidate [2, 2] * 2) 0 = false := by
  decide

end CertifiedSieve.Normalization

#print axioms CertifiedSieve.Normalization.factorCheck_eq_true_iff
#print axioms CertifiedSieve.Normalization.factorCheck_eval
#print axioms CertifiedSieve.Normalization.factorCheck_roots
#print axioms CertifiedSieve.Normalization.divideCoefficients_length
#print axioms CertifiedSieve.Normalization.reconstruct_of_divides
#print axioms CertifiedSieve.Normalization.normalizeBy_eq_some_iff
#print axioms CertifiedSieve.Normalization.normalizeBy_sound
#print axioms CertifiedSieve.Normalization.normalizeBy_complete
#print axioms CertifiedSieve.Normalization.normalizeBy_zero
#print axioms CertifiedSieve.Normalization.coefficientGcd_dvd
#print axioms CertifiedSieve.Normalization.dvd_coefficientGcd
#print axioms CertifiedSieve.Normalization.coefficientGcd_eq_zero_iff
#print axioms CertifiedSieve.Normalization.coefficientGcd_scale
#print axioms CertifiedSieve.Normalization.contentCandidate_positive
#print axioms CertifiedSieve.Normalization.contentCandidate_nonzero
#print axioms CertifiedSieve.Normalization.contentCandidate_dvd
#print axioms CertifiedSieve.Normalization.contentCandidate_zero
#print axioms CertifiedSieve.Normalization.contentCandidate_greatest
#print axioms CertifiedSieve.Normalization.autoNormalize_success
#print axioms CertifiedSieve.Normalization.autoNormalize_checked
#print axioms CertifiedSieve.Normalization.autoNormalize_eval
#print axioms CertifiedSieve.Normalization.autoNormalize_roots
#print axioms CertifiedSieve.Normalization.automatic_quotient_primitive
#print axioms CertifiedSieve.Normalization.rootModTest_eq_true_iff
#print axioms CertifiedSieve.Normalization.normalized_test_sound
#print axioms CertifiedSieve.Normalization.normalized_refines_original
#print axioms CertifiedSieve.Normalization.lifted_modulus_equivalent
#print axioms CertifiedSieve.Normalization.autoNormalize_refines_original
#print axioms CertifiedSieve.Normalization.autoNormalize_lifted_modulus
#print axioms CertifiedSieve.Normalization.normalizeRecord_preserves_input
#print axioms CertifiedSieve.Normalization.automaticRecord_preserves_input
#print axioms CertifiedSieve.Normalization.automaticRecord_checked
#print axioms CertifiedSieve.Normalization.signed_automatic_example
#print axioms CertifiedSieve.Normalization.zero_automatic_example
#print axioms CertifiedSieve.Normalization.negative_factor_example
#print axioms CertifiedSieve.Normalization.inexact_factor_rejected
#print axioms CertifiedSieve.Normalization.normalization_strictly_refines_example

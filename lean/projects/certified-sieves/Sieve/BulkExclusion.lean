import Sieve.BulkPolynomial
import Sieve.Atlas

/-!
# Prepared floor sums as discrete exclusion certificates

An exact zero sum excludes positive crossings only with an explicit
nonnegativity premise. This module supplies that premise from nonnegative
polynomial offsets on the requested interval, then connects the actual
prepared-query result to Atlas.EmptyFor. Local certificates transfer to a
covered domain only under the supplied coverage theorem.

The generic prefix lemmas concern arbitrary signed integer-valued sequences.
No real logarithmic geometry, factor-location algorithm, or runtime bound is
claimed. A closed prepared-plan counterexample records why signed offsets
cannot silently be treated as nonnegative.
-/

namespace CertifiedSieve.BulkExclusion

/-- A nonnegative finite sequence has a nonnegative prefix sum. -/
theorem prefix_nonnegative (f : Nat → Int) (n : Nat)
    (nonnegative : ∀ i, i < n → 0 ≤ f i) : 0 ≤ Periodic.«prefix» f n := by
  induction n with
  | zero => simp [Periodic.«prefix»]
  | succ n ih =>
    have previous := ih (by intro i hi; exact nonnegative i (by omega))
    have last := nonnegative n (by omega)
    rw [Periodic.prefix_succ]
    omega

/-- Zero is an exact emptiness certificate for a nonnegative finite sequence. -/
theorem prefix_zero_iff_all_zero (f : Nat → Int) (n : Nat)
    (nonnegative : ∀ i, i < n → 0 ≤ f i) :
    Periodic.«prefix» f n = 0 ↔ ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => simp [Periodic.«prefix»]
  | succ n ih =>
    have hn : ∀ i, i < n → 0 ≤ f i := by
      intro i hi
      exact nonnegative i (by omega)
    have previous_nonnegative := prefix_nonnegative f n hn
    have last_nonnegative := nonnegative n (by omega)
    rw [Periodic.prefix_succ]
    constructor
    · intro zero_sum i hi
      have previous_zero : Periodic.«prefix» f n = 0 := by omega
      have last_zero : f n = 0 := by omega
      by_cases heq : i = n
      · simpa [heq] using last_zero
      · exact (ih hn).mp previous_zero i (by omega)
    · intro all_zero
      have previous_zero := (ih hn).mpr (by
        intro i hi
        exact all_zero i (by omega))
      have last_zero := all_zero n (by omega)
      omega

/-- The integer interval corresponding to natural indices [start,start+count). -/
def indexInterval (start count : Nat) : Atlas.Interval :=
  ⟨(start : Int), ((start + count : Nat) : Int)⟩

theorem contains_indexInterval (start count : Nat) (x : Int) :
    Atlas.Contains (indexInterval start count) x ↔
      ∃ i : Nat, i < count ∧ x = ((start + i : Nat) : Int) := by
  unfold Atlas.Contains indexInterval
  simp only
  constructor
  · intro hx
    refine ⟨(x - (start : Int)).toNat, ?_, ?_⟩ <;> omega
  · rintro ⟨i, hi, hx⟩
    omega

/-- The actual floor increment at an integer argument. -/
def floorIncrement (plan : BulkPolynomial.Plan) (x : Int) : Int :=
  Cancellation.floorDiff (IntegerPolynomial.eval plan.P x)
    (IntegerPolynomial.eval plan.E x) (plan.D : Int)

def PositiveCrossing (plan : BulkPolynomial.Plan) (x : Int) : Prop :=
  0 < floorIncrement plan x

/-- Nonnegativity is required only over the queried interval, not globally. -/
def NonnegativeOffsets (plan : BulkPolynomial.Plan) (start count : Nat) : Prop :=
  ∀ i, i < count → 0 ≤ BulkPolynomial.sequence plan.E (start + i)

theorem increment_nonnegative (plan : BulkPolynomial.Plan) (start count : Nat)
    (offsets : NonnegativeOffsets plan start count) (i : Nat) (within : i < count) :
    0 ≤ floorIncrement plan ((start + i : Nat) : Int) := by
  apply Cancellation.floorDiff_nonnegative
  · have positive := plan.positiveModulus
    omega
  · exact offsets i within

/-- A zero answer from the actual prepared query makes every increment zero. -/
theorem queryInterval_zero_iff_all_zero (plan : BulkPolynomial.Plan)
    (start count : Nat) (offsets : NonnegativeOffsets plan start count) :
    BulkPolynomial.queryInterval plan start count = 0 ↔
      ∀ i, i < count → floorIncrement plan ((start + i : Nat) : Int) = 0 := by
  rw [BulkPolynomial.queryInterval_correct]
  apply prefix_zero_iff_all_zero
  intro i hi
  exact increment_nonnegative plan start count offsets i hi

/-- The evaluator-to-atlas bridge: the equivalence has an explicit positivity
premise on offsets. Neither signed cancellation nor sampled nonnegativity is
used as an exclusion certificate. -/
theorem queryInterval_zero_iff_empty (plan : BulkPolynomial.Plan)
    (start count : Nat) (offsets : NonnegativeOffsets plan start count) :
    BulkPolynomial.queryInterval plan start count = 0 ↔
      Atlas.EmptyFor (PositiveCrossing plan) (indexInterval start count) := by
  rw [queryInterval_zero_iff_all_zero plan start count offsets]
  constructor
  · intro zeros x hx
    obtain ⟨i, hi, rfl⟩ := (contains_indexInterval start count x).mp hx
    have hz := zeros i hi
    unfold PositiveCrossing
    omega
  · intro empty i hi
    have hx : Atlas.Contains (indexInterval start count) ((start + i : Nat) : Int) :=
      (contains_indexInterval start count _).mpr ⟨i, hi, rfl⟩
    have no_positive := empty _ hx
    have nonnegative := increment_nonnegative plan start count offsets i hi
    unfold PositiveCrossing at no_positive
    omega

theorem queryInterval_zero_excludes (plan : BulkPolynomial.Plan)
    (start count : Nat) (offsets : NonnegativeOffsets plan start count)
    (zero_query : BulkPolynomial.queryInterval plan start count = 0) :
    Atlas.EmptyFor (PositiveCrossing plan) (indexInterval start count) :=
  (queryInterval_zero_iff_empty plan start count offsets).mp zero_query

/-- Any other target property needs its own explicit detection implication. -/
theorem queryInterval_zero_excludes_good (Good : Int → Prop)
    (plan : BulkPolynomial.Plan) (start count : Nat)
    (offsets : NonnegativeOffsets plan start count)
    (zero_query : BulkPolynomial.queryInterval plan start count = 0)
    (detects : ∀ x, Atlas.Contains (indexInterval start count) x →
      Good x → PositiveCrossing plan x) :
    Atlas.EmptyFor Good (indexInterval start count) := by
  have empty := queryInterval_zero_excludes plan start count offsets zero_query
  intro x hx hg
  exact empty x hx (detects x hx hg)

/-- A local certificate supplies all mathematical obligations, including its
connection to Good. This structure does not find or guess those obligations. -/
structure ExclusionCertificate (Good : Int → Prop) where
  plan : BulkPolynomial.Plan
  start : Nat
  count : Nat
  nonnegative : NonnegativeOffsets plan start count
  zero_query : BulkPolynomial.queryInterval plan start count = 0
  detects : ∀ x, Atlas.Contains (indexInterval start count) x →
    Good x → PositiveCrossing plan x

def ExclusionCertificate.region {Good : Int → Prop}
    (certificate : ExclusionCertificate Good) : Atlas.Interval :=
  indexInterval certificate.start certificate.count

theorem certificate_empty {Good : Int → Prop}
    (certificate : ExclusionCertificate Good) :
    Atlas.EmptyFor Good certificate.region :=
  queryInterval_zero_excludes_good Good certificate.plan certificate.start
    certificate.count certificate.nonnegative certificate.zero_query certificate.detects

def certificateRegions {Good : Int → Prop}
    (certificates : List (ExclusionCertificate Good)) : List Atlas.Interval :=
  certificates.map ExclusionCertificate.region

theorem certificates_form_certified_union {Good : Int → Prop}
    (certificates : List (ExclusionCertificate Good)) :
    Atlas.CertifiedUnion Good (certificateRegions certificates) := by
  intro region member
  obtain ⟨certificate, _, rfl⟩ := List.mem_map.mp member
  exact certificate_empty certificate

/-- Complete domain exclusion additionally requires actual domain coverage. -/
theorem covered_certificates_exclude {Good : Int → Prop}
    (domain : Atlas.Interval) (certificates : List (ExclusionCertificate Good))
    (coverage : Atlas.Covers domain (certificateRegions certificates)) :
    Atlas.EmptyFor Good domain :=
  Atlas.covered_domain_empty Good domain (certificateRegions certificates)
    (certificates_form_certified_union certificates) coverage

/-- Tiny prepared plan: E(x)=1-2x, A(x)=2x-x², and denominator one. -/
def signedCancellationPlan : BulkPolynomial.Plan where
  P := []
  E := [1, -2]
  A := [0, 2, -1]
  a := 1
  D := 1
  positiveScale := by decide
  positiveModulus := by decide
  certificate := by decide
  cache := #[0, 0]
  cacheCorrect := by decide

/-- A signed exact query can be zero while its interval contains a positive
crossing: the two summands are 1 and -1. Nonnegativity cannot be omitted. -/
theorem signed_cancellation_counterexample :
    BulkPolynomial.queryInterval signedCancellationPlan 0 2 = 0 ∧
      PositiveCrossing signedCancellationPlan 0 ∧
      floorIncrement signedCancellationPlan 1 = -1 := by
  unfold PositiveCrossing
  decide

end CertifiedSieve.BulkExclusion

#print axioms CertifiedSieve.BulkExclusion.prefix_nonnegative
#print axioms CertifiedSieve.BulkExclusion.prefix_zero_iff_all_zero
#print axioms CertifiedSieve.BulkExclusion.contains_indexInterval
#print axioms CertifiedSieve.BulkExclusion.increment_nonnegative
#print axioms CertifiedSieve.BulkExclusion.queryInterval_zero_iff_all_zero
#print axioms CertifiedSieve.BulkExclusion.queryInterval_zero_iff_empty
#print axioms CertifiedSieve.BulkExclusion.queryInterval_zero_excludes
#print axioms CertifiedSieve.BulkExclusion.queryInterval_zero_excludes_good
#print axioms CertifiedSieve.BulkExclusion.certificate_empty
#print axioms CertifiedSieve.BulkExclusion.certificates_form_certified_union
#print axioms CertifiedSieve.BulkExclusion.covered_certificates_exclude
#print axioms CertifiedSieve.BulkExclusion.signed_cancellation_counterexample

import Sieve.CertifiedPeriod
import Sieve.BulkBounds
import Sieve.BulkExclusion

/-!
# Prepared bulk evaluation with a separately certified period

A plan retains the denominator `D` and a positive correction period `m` as
separate data. Its executable constructor checks the antiderivative identity
and two polynomial period certificates, then prepares only `m` correction
terms. The period certificates imply an identity at every integer input;
checking the finite cache recurrence is a separate obligation.

There is no period discovery procedure here. A supplied period need not be
minimal or divide `D`. Queries reuse the table for every natural prefix length
and obtain arbitrary natural intervals from two prefix queries. The table
certificate counts source evaluations made by its constructor, not coefficient
checking, validation, allocation, arithmetic bit operations, or elapsed time.
-/

namespace CertifiedSieve.ReducedBulk

open IntegerPolynomial
open BulkPolynomial (sequence remainderCorrection)

/-- The correction table has one entry for every prefix of the supplied
period, including the empty prefix and the full-period sum. -/
def prepare (P E : Poly) (D m : Nat) : Array Int :=
  Periodic.prefixCache (remainderCorrection P E D) m

theorem prepare_size (P E : Poly) (D m : Nat) :
    (prepare P E D m).size = m + 1 :=
  Periodic.prefixCache_size (remainderCorrection P E D) m

theorem prepare_check (P E : Poly) (D m : Nat) :
    Periodic.cacheCheck (remainderCorrection P E D) m (prepare P E D m) = true :=
  Periodic.prefixCache_check (remainderCorrection P E D) m

/-- This is the counter returned by the same builder used by `prepare`.
It counts evaluations of the correction sequence during construction only. -/
def prepareSourceEvaluations (P E : Poly) (D m : Nat) : Nat :=
  (Periodic.buildPrefixAux (remainderCorrection P E D) 0 0 m).2

theorem prepare_source_evaluations (P E : Poly) (D m : Nat) :
    prepareSourceEvaluations P E D m = m :=
  Periodic.buildPrefixAux_calls (remainderCorrection P E D) 0 0 m

def evaluatePrepared (cache : Array Int) (A : Poly) (a : Int)
    (D m n : Nat) : Int :=
  Periodic.cachedBulkEvaluate cache (sequence A) a (D : Int) m n

/-- Exactness uses the certified period `m`, even when `m` differs from `D`. -/
theorem evaluatePrepared_checked (P E A : Poly) (a : Int) (D m n : Nat)
    (cache : Array Int) (ha : 0 < a) (hD : 0 < D) (hm : 0 < m)
    (hcert : antiderivativeCheck A E a = true)
    (hP : CertifiedPeriod.periodCheck P (D : Int) m = true)
    (hE : CertifiedPeriod.periodCheck E (D : Int) m = true)
    (hcache : Periodic.cacheCheck (remainderCorrection P E D) m cache = true) :
    evaluatePrepared cache A a D m n =
      Periodic.prefix (fun i =>
        Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n := by
  apply Periodic.checked_cachedBulkEvaluate_pos
    (sequence P) (sequence E) (sequence A) a (D : Int) m n cache hm
    (CertifiedPeriod.correction_period_of_checks P E D m hP hE)
    (BulkPolynomial.certificate_sequence A E a hcert) ha
  · omega
  · exact hcache

theorem evaluatePrepared_correct (P E A : Poly) (a : Int) (D m n : Nat)
    (ha : 0 < a) (hD : 0 < D) (hm : 0 < m)
    (hcert : antiderivativeCheck A E a = true)
    (hP : CertifiedPeriod.periodCheck P (D : Int) m = true)
    (hE : CertifiedPeriod.periodCheck E (D : Int) m = true) :
    evaluatePrepared (prepare P E D m) A a D m n =
      Periodic.prefix (fun i =>
        Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n :=
  evaluatePrepared_checked P E A a D m n (prepare P E D m)
    ha hD hm hcert hP hE (prepare_check P E D m)

structure Plan where
  P : Poly
  E : Poly
  A : Poly
  a : Int
  D : Nat
  m : Nat
  positiveScale : 0 < a
  positiveModulus : 0 < D
  positivePeriod : 0 < m
  certificate : antiderivativeCheck A E a = true
  periodP : CertifiedPeriod.periodCheck P (D : Int) m = true
  periodE : CertifiedPeriod.periodCheck E (D : Int) m = true
  cache : Array Int
  cacheCorrect : Periodic.cacheCheck (remainderCorrection P E D) m cache = true

/-- Every successful return carries all assumptions needed by the evaluator.
The input period is checked algebraically before its table is constructed. -/
def build (P E A : Poly) (a : Int) (D m : Nat) : Option Plan :=
  if valid : 0 < a ∧ 0 < D ∧ 0 < m ∧ antiderivativeCheck A E a = true ∧
      CertifiedPeriod.periodCheck P (D : Int) m = true ∧
      CertifiedPeriod.periodCheck E (D : Int) m = true then
    some (Plan.mk P E A a D m valid.1 valid.2.1 valid.2.2.1
      valid.2.2.2.1 valid.2.2.2.2.1 valid.2.2.2.2.2
      (prepare P E D m) (prepare_check P E D m))
  else none

def query (plan : Plan) (n : Nat) : Int :=
  evaluatePrepared plan.cache plan.A plan.a plan.D plan.m n

theorem query_correct (plan : Plan) (n : Nat) :
    query plan n = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence plan.P i) (sequence plan.E i) (plan.D : Int)) n :=
  evaluatePrepared_checked plan.P plan.E plan.A plan.a plan.D plan.m n plan.cache
    plan.positiveScale plan.positiveModulus plan.positivePeriod plan.certificate
    plan.periodP plan.periodE plan.cacheCorrect

theorem query_zero (plan : Plan) : query plan 0 = 0 := by
  rw [query_correct]
  rfl

theorem build_accepts_iff (P E A : Poly) (a : Int) (D m : Nat) :
    (build P E A a D m).isSome = true ↔
      0 < a ∧ 0 < D ∧ 0 < m ∧ antiderivativeCheck A E a = true ∧
        CertifiedPeriod.periodCheck P (D : Int) m = true ∧
        CertifiedPeriod.periodCheck E (D : Int) m = true := by
  unfold build
  split <;> simp_all

theorem build_rejects_scale (P E A : Poly) (a : Int) (D m : Nat) (ha : a ≤ 0) :
    build P E A a D m = none := by
  simp [build, show ¬ 0 < a by omega]

theorem build_rejects_zero_modulus (P E A : Poly) (a : Int) (m : Nat) :
    build P E A a 0 m = none := by
  simp [build]

theorem build_rejects_zero_period (P E A : Poly) (a : Int) (D : Nat) :
    build P E A a D 0 = none := by
  simp [build]

theorem build_rejects_bad_certificate (P E A : Poly) (a : Int) (D m : Nat)
    (hcert : antiderivativeCheck A E a = false) :
    build P E A a D m = none := by
  simp [build, hcert]

theorem build_rejects_bad_periodP (P E A : Poly) (a : Int) (D m : Nat)
    (hP : CertifiedPeriod.periodCheck P (D : Int) m = false) :
    build P E A a D m = none := by
  simp [build, hP]

theorem build_rejects_bad_periodE (P E A : Poly) (a : Int) (D m : Nat)
    (hE : CertifiedPeriod.periodCheck E (D : Int) m = false) :
    build P E A a D m = none := by
  simp [build, hE]

theorem build_returns_requested (P E A : Poly) (a : Int) (D m : Nat) (plan : Plan)
    (hbuild : build P E A a D m = some plan) :
    plan.P = P ∧ plan.E = E ∧ plan.A = A ∧ plan.a = a ∧ plan.D = D ∧
      plan.m = m ∧ plan.cache = prepare P E D m := by
  unfold build at hbuild
  split at hbuild
  · cases hbuild
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases hbuild

theorem build_query_correct (P E A : Poly) (a : Int) (D m : Nat) (plan : Plan)
    (hbuild : build P E A a D m = some plan) (n : Nat) :
    query plan n = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n := by
  obtain ⟨hp, he, _, _, hd, _, _⟩ := build_returns_requested P E A a D m plan hbuild
  simpa [hp, he, hd] using query_correct plan n

/-- Exact sum on `[start, start + count)`, using two cached prefix queries. -/
def queryInterval (plan : Plan) (start count : Nat) : Int :=
  query plan (start + count) - query plan start

theorem queryInterval_correct (plan : Plan) (start count : Nat) :
    queryInterval plan start count = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence plan.P (start + i))
        (sequence plan.E (start + i)) (plan.D : Int)) count := by
  unfold queryInterval
  rw [query_correct, query_correct, Periodic.prefix_split]
  omega

theorem build_queryInterval_correct (P E A : Poly) (a : Int) (D m : Nat)
    (plan : Plan) (hbuild : build P E A a D m = some plan) (start count : Nat) :
    queryInterval plan start count = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence P (start + i))
        (sequence E (start + i)) (D : Int)) count := by
  obtain ⟨hp, he, _, _, hd, _, _⟩ := build_returns_requested P E A a D m plan hbuild
  simpa [hp, he, hd] using queryInterval_correct plan start count

/-- Externally supplied caches must satisfy every recurrence for the certified
period. A valid prefix table alone does not replace the polynomial checks. -/
def buildWithCache (P E A : Poly) (a : Int) (D m : Nat)
    (cache : Array Int) : Option Plan :=
  if valid : 0 < a ∧ 0 < D ∧ 0 < m ∧ antiderivativeCheck A E a = true ∧
      CertifiedPeriod.periodCheck P (D : Int) m = true ∧
      CertifiedPeriod.periodCheck E (D : Int) m = true ∧
      Periodic.cacheCheck (remainderCorrection P E D) m cache = true then
    some (Plan.mk P E A a D m valid.1 valid.2.1 valid.2.2.1
      valid.2.2.2.1 valid.2.2.2.2.1 valid.2.2.2.2.2.1 cache valid.2.2.2.2.2.2)
  else none

theorem buildWithCache_accepts_iff (P E A : Poly) (a : Int) (D m : Nat)
    (cache : Array Int) :
    (buildWithCache P E A a D m cache).isSome = true ↔
      0 < a ∧ 0 < D ∧ 0 < m ∧ antiderivativeCheck A E a = true ∧
        CertifiedPeriod.periodCheck P (D : Int) m = true ∧
        CertifiedPeriod.periodCheck E (D : Int) m = true ∧
        Periodic.cacheCheck (remainderCorrection P E D) m cache = true := by
  unfold buildWithCache
  split <;> simp_all

theorem buildWithCache_rejects_invalid (P E A : Poly) (a : Int) (D m : Nat)
    (cache : Array Int)
    (hcache : Periodic.cacheCheck (remainderCorrection P E D) m cache = false) :
    buildWithCache P E A a D m cache = none := by
  simp [buildWithCache, hcache]

theorem buildWithCache_returns_requested (P E A : Poly) (a : Int) (D m : Nat)
    (cache : Array Int) (plan : Plan)
    (hbuild : buildWithCache P E A a D m cache = some plan) :
    plan.P = P ∧ plan.E = E ∧ plan.A = A ∧ plan.a = a ∧ plan.D = D ∧
      plan.m = m ∧ plan.cache = cache := by
  unfold buildWithCache at hbuild
  split at hbuild
  · cases hbuild
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases hbuild

theorem buildWithCache_query_correct (P E A : Poly) (a : Int) (D m : Nat)
    (cache : Array Int) (plan : Plan)
    (hbuild : buildWithCache P E A a D m cache = some plan) (n : Nat) :
    query plan n = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n := by
  obtain ⟨hp, he, _, _, hd, _, _⟩ :=
    buildWithCache_returns_requested P E A a D m cache plan hbuild
  simpa [hp, he, hd] using query_correct plan n

/-- Validation fixes the table size for every plan, including imported tables. -/
theorem cache_size (plan : Plan) : plan.cache.size = plan.m + 1 :=
  ((Periodic.cacheCheck_spec (remainderCorrection plan.P plan.E plan.D)
    plan.m plan.cache).mp plan.cacheCorrect).1

theorem cache_entry (plan : Plan) (j : Nat) (within : j ≤ plan.m) :
    Periodic.cacheRead plan.cache j =
      Periodic.prefix (remainderCorrection plan.P plan.E plan.D) j :=
  Periodic.checked_cache_entry (remainderCorrection plan.P plan.E plan.D)
    plan.m plan.cache plan.cacheCorrect j within

/-- A sharper bound is available for each individual prefix length. -/
theorem cache_entry_bounded_by_index (plan : Plan) (j : Nat) (within : j ≤ plan.m) :
    -((j : Int) * ((plan.D : Int) - 1)) ≤ Periodic.cacheRead plan.cache j ∧
      Periodic.cacheRead plan.cache j ≤ (j : Int) * ((plan.D : Int) - 1) := by
  rw [cache_entry plan j within]
  apply BulkBounds.correction_prefix_bounded
  have positive := plan.positiveModulus
  omega

/-- Every stored integer has magnitude at most `m * (D - 1)`. The period and
denominator remain separate in this bound. -/
theorem cache_entry_bounded (plan : Plan) (j : Nat) (within : j ≤ plan.m) :
    -((plan.m : Int) * ((plan.D : Int) - 1)) ≤ Periodic.cacheRead plan.cache j ∧
      Periodic.cacheRead plan.cache j ≤ (plan.m : Int) * ((plan.D : Int) - 1) := by
  rw [cache_entry plan j within]
  have positive : 0 < (plan.D : Int) := by
    have h := plan.positiveModulus
    omega
  apply BulkBounds.prefix_bounded_by_cap _ ((plan.D : Int) - 1) (by omega)
    j plan.m within
  intro i _
  exact BulkBounds.correction_bound (sequence plan.P) (sequence plan.E)
    (plan.D : Int) positive i

/-- A representation certificate for any accepted plan. The source count
describes construction by `prepare`, even if this plan imported its cache. -/
theorem cache_certificate (plan : Plan) :
    plan.cache.size = plan.m + 1 ∧
    prepareSourceEvaluations plan.P plan.E plan.D plan.m = plan.m ∧
    (∀ j, j ≤ plan.m →
      -((plan.m : Int) * ((plan.D : Int) - 1)) ≤ Periodic.cacheRead plan.cache j ∧
        Periodic.cacheRead plan.cache j ≤ (plan.m : Int) * ((plan.D : Int) - 1)) :=
  ⟨cache_size plan, prepare_source_evaluations plan.P plan.E plan.D plan.m,
    cache_entry_bounded plan⟩

/-- Floor increments at integer arguments, for the exclusion interface. -/
def floorIncrement (plan : Plan) (x : Int) : Int :=
  Cancellation.floorDiff (eval plan.P x) (eval plan.E x) (plan.D : Int)

def PositiveCrossing (plan : Plan) (x : Int) : Prop :=
  0 < floorIncrement plan x

def NonnegativeOffsets (plan : Plan) (start count : Nat) : Prop :=
  ∀ i, i < count → 0 ≤ sequence plan.E (start + i)

theorem increment_nonnegative (plan : Plan) (start count : Nat)
    (offsets : NonnegativeOffsets plan start count) (i : Nat) (within : i < count) :
    0 ≤ floorIncrement plan ((start + i : Nat) : Int) := by
  apply Cancellation.floorDiff_nonnegative
  · have positive := plan.positiveModulus
    omega
  · exact offsets i within

/-- Reuse the generic nonnegative-prefix lemma; signed cancellation alone is
not an emptiness certificate. -/
theorem queryInterval_zero_iff_all_zero (plan : Plan) (start count : Nat)
    (offsets : NonnegativeOffsets plan start count) :
    queryInterval plan start count = 0 ↔
      ∀ i, i < count → floorIncrement plan ((start + i : Nat) : Int) = 0 := by
  rw [queryInterval_correct]
  apply BulkExclusion.prefix_zero_iff_all_zero
  intro i hi
  exact increment_nonnegative plan start count offsets i hi

theorem queryInterval_zero_iff_empty (plan : Plan) (start count : Nat)
    (offsets : NonnegativeOffsets plan start count) :
    queryInterval plan start count = 0 ↔
      Atlas.EmptyFor (PositiveCrossing plan) (BulkExclusion.indexInterval start count) := by
  rw [queryInterval_zero_iff_all_zero plan start count offsets]
  constructor
  · intro zeros x hx
    obtain ⟨i, hi, rfl⟩ := (BulkExclusion.contains_indexInterval start count x).mp hx
    have hz := zeros i hi
    unfold PositiveCrossing
    omega
  · intro empty i hi
    have hx : Atlas.Contains (BulkExclusion.indexInterval start count)
        ((start + i : Nat) : Int) :=
      (BulkExclusion.contains_indexInterval start count _).mpr ⟨i, hi, rfl⟩
    have no_positive := empty _ hx
    have nonnegative := increment_nonnegative plan start count offsets i hi
    unfold PositiveCrossing at no_positive
    omega

theorem queryInterval_zero_excludes (plan : Plan) (start count : Nat)
    (offsets : NonnegativeOffsets plan start count)
    (zero_query : queryInterval plan start count = 0) :
    Atlas.EmptyFor (PositiveCrossing plan) (BulkExclusion.indexInterval start count) :=
  (queryInterval_zero_iff_empty plan start count offsets).mp zero_query

/-- Excluding an application-specific property still needs its supplied
detection implication on the whole requested interval. -/
theorem queryInterval_zero_excludes_good (Good : Int → Prop)
    (plan : Plan) (start count : Nat)
    (offsets : NonnegativeOffsets plan start count)
    (zero_query : queryInterval plan start count = 0)
    (detects : ∀ x, Atlas.Contains (BulkExclusion.indexInterval start count) x →
      Good x → PositiveCrossing plan x) :
    Atlas.EmptyFor Good (BulkExclusion.indexInterval start count) := by
  have empty := queryInterval_zero_excludes plan start count offsets zero_query
  intro x hx hg
  exact empty x hx (detects x hx hg)

end CertifiedSieve.ReducedBulk

#print axioms CertifiedSieve.ReducedBulk.prepare_size
#print axioms CertifiedSieve.ReducedBulk.prepare_check
#print axioms CertifiedSieve.ReducedBulk.prepare_source_evaluations
#print axioms CertifiedSieve.ReducedBulk.evaluatePrepared_checked
#print axioms CertifiedSieve.ReducedBulk.evaluatePrepared_correct
#print axioms CertifiedSieve.ReducedBulk.query_correct
#print axioms CertifiedSieve.ReducedBulk.query_zero
#print axioms CertifiedSieve.ReducedBulk.build_accepts_iff
#print axioms CertifiedSieve.ReducedBulk.build_rejects_scale
#print axioms CertifiedSieve.ReducedBulk.build_rejects_zero_modulus
#print axioms CertifiedSieve.ReducedBulk.build_rejects_zero_period
#print axioms CertifiedSieve.ReducedBulk.build_rejects_bad_certificate
#print axioms CertifiedSieve.ReducedBulk.build_rejects_bad_periodP
#print axioms CertifiedSieve.ReducedBulk.build_rejects_bad_periodE
#print axioms CertifiedSieve.ReducedBulk.build_returns_requested
#print axioms CertifiedSieve.ReducedBulk.build_query_correct
#print axioms CertifiedSieve.ReducedBulk.queryInterval_correct
#print axioms CertifiedSieve.ReducedBulk.build_queryInterval_correct
#print axioms CertifiedSieve.ReducedBulk.buildWithCache_accepts_iff
#print axioms CertifiedSieve.ReducedBulk.buildWithCache_rejects_invalid
#print axioms CertifiedSieve.ReducedBulk.buildWithCache_returns_requested
#print axioms CertifiedSieve.ReducedBulk.buildWithCache_query_correct
#print axioms CertifiedSieve.ReducedBulk.cache_size
#print axioms CertifiedSieve.ReducedBulk.cache_entry
#print axioms CertifiedSieve.ReducedBulk.cache_entry_bounded_by_index
#print axioms CertifiedSieve.ReducedBulk.cache_entry_bounded
#print axioms CertifiedSieve.ReducedBulk.cache_certificate
#print axioms CertifiedSieve.ReducedBulk.increment_nonnegative
#print axioms CertifiedSieve.ReducedBulk.queryInterval_zero_iff_all_zero
#print axioms CertifiedSieve.ReducedBulk.queryInterval_zero_iff_empty
#print axioms CertifiedSieve.ReducedBulk.queryInterval_zero_excludes
#print axioms CertifiedSieve.ReducedBulk.queryInterval_zero_excludes_good

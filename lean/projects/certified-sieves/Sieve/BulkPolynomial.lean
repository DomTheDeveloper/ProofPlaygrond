import Sieve.IntegerPolynomial
import Sieve.Periodic

/-!
# Certified prepared bulk evaluation for signed integer polynomials

The constructor accepts a polynomial antiderivative certificate and positive
scale/modulus, then prepares the correction cache. Every returned Plan carries
its proof obligations. Queries use the cache; they do not traverse the long
summation prefix. Constructing the cache still requires one complete period.
-/

namespace CertifiedSieve.BulkPolynomial

open IntegerPolynomial

def sequence (p : Poly) (n : Nat) : Int := eval p (n : Int)

def remainderCorrection (P E : Poly) (D : Nat) : Nat → Int :=
  Periodic.correction (sequence P) (sequence E) (D : Int)

theorem correction_period (P E : Poly) (D : Nat) :
    Periodic.HasPeriod (remainderCorrection P E D) D := by
  intro n
  have hp := eval_periodic_mod P (D : Int) (n : Int)
  have hpe := eval_periodic_mod (add P E) (D : Int) (n : Int)
  rw [eval_add, eval_add] at hpe
  unfold remainderCorrection Periodic.correction sequence
  simp only [Int.natCast_add]
  rw [hp, hpe]

theorem certificate_sequence (A E : Poly) (a : Int)
    (hcert : antiderivativeCheck A E a = true) :
    ∀ i, a * sequence E i = sequence A (i + 1) - sequence A i := by
  intro i
  have h := antiderivativeCheck_sound A E a hcert (i : Int)
  unfold sequence
  rw [Int.natCast_succ]
  exact h.symm

def prepare (P E : Poly) (D : Nat) : Array Int :=
  Periodic.prefixCache (remainderCorrection P E D) D

theorem prepare_size (P E : Poly) (D : Nat) : (prepare P E D).size = D + 1 :=
  Periodic.prefixCache_size (remainderCorrection P E D) D

theorem prepare_check (P E : Poly) (D : Nat) :
    Periodic.cacheCheck (remainderCorrection P E D) D (prepare P E D) = true :=
  Periodic.prefixCache_check (remainderCorrection P E D) D

def evaluatePrepared (cache : Array Int) (A : Poly) (a : Int) (D n : Nat) : Int :=
  Periodic.cachedBulkEvaluate cache (sequence A) a (D : Int) D n

theorem evaluatePrepared_checked (P E A : Poly) (a : Int) (D n : Nat)
    (cache : Array Int) (ha : 0 < a) (hD : 0 < D)
    (hcert : antiderivativeCheck A E a = true)
    (hcache : Periodic.cacheCheck (remainderCorrection P E D) D cache = true) :
    evaluatePrepared cache A a D n =
      Periodic.prefix (fun i => Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n := by
  apply Periodic.checked_cachedBulkEvaluate_pos
    (sequence P) (sequence E) (sequence A) a (D : Int) D n cache hD
    (correction_period P E D) (certificate_sequence A E a hcert) ha
  · omega
  · exact hcache

theorem evaluatePrepared_correct (P E A : Poly) (a : Int) (D n : Nat)
    (ha : 0 < a) (hD : 0 < D) (hcert : antiderivativeCheck A E a = true) :
    evaluatePrepared (prepare P E D) A a D n =
      Periodic.prefix (fun i => Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n :=
  evaluatePrepared_checked P E A a D n (prepare P E D) ha hD hcert (prepare_check P E D)

structure Plan where
  P : Poly
  E : Poly
  A : Poly
  a : Int
  D : Nat
  positiveScale : 0 < a
  positiveModulus : 0 < D
  certificate : antiderivativeCheck A E a = true
  cache : Array Int
  cacheCorrect : Periodic.cacheCheck (remainderCorrection P E D) D cache = true

def build (P E A : Poly) (a : Int) (D : Nat) : Option Plan :=
  if ha : 0 < a then
    if hD : 0 < D then
      if hcert : antiderivativeCheck A E a = true then
        some (Plan.mk P E A a D ha hD hcert (prepare P E D) (prepare_check P E D))
      else none
    else none
  else none

def query (plan : Plan) (n : Nat) : Int :=
  evaluatePrepared plan.cache plan.A plan.a plan.D n

theorem query_correct (plan : Plan) (n : Nat) :
    query plan n = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence plan.P i) (sequence plan.E i) (plan.D : Int)) n :=
  evaluatePrepared_checked plan.P plan.E plan.A plan.a plan.D n plan.cache
    plan.positiveScale plan.positiveModulus plan.certificate plan.cacheCorrect

theorem query_zero (plan : Plan) : query plan 0 = 0 := by
  rw [query_correct]
  rfl

theorem build_accepts_iff (P E A : Poly) (a : Int) (D : Nat) :
    (build P E A a D).isSome = true ↔
      0 < a ∧ 0 < D ∧ antiderivativeCheck A E a = true := by
  unfold build
  split <;> rename_i ha
  · split <;> rename_i hD
    · split <;> rename_i hc <;> simp_all
    · simp_all
  · simp_all <;> omega

theorem build_rejects_scale (P E A : Poly) (a : Int) (D : Nat) (ha : a ≤ 0) :
    build P E A a D = none := by
  simp [build, show ¬ 0 < a by omega]

theorem build_rejects_zero_modulus (P E A : Poly) (a : Int) :
    build P E A a 0 = none := by
  simp [build]

theorem build_rejects_bad_certificate (P E A : Poly) (a : Int) (D : Nat)
    (hcert : antiderivativeCheck A E a = false) : build P E A a D = none := by
  simp [build, hcert]

theorem build_returns_requested (P E A : Poly) (a : Int) (D : Nat) (plan : Plan)
    (hbuild : build P E A a D = some plan) :
    plan.P = P ∧ plan.E = E ∧ plan.A = A ∧ plan.a = a ∧ plan.D = D := by
  unfold build at hbuild
  split at hbuild <;> rename_i ha
  · split at hbuild <;> rename_i hD
    · split at hbuild <;> rename_i hc
      · cases hbuild
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · cases hbuild
    · cases hbuild
  · cases hbuild

theorem build_query_correct (P E A : Poly) (a : Int) (D : Nat) (plan : Plan)
    (hbuild : build P E A a D = some plan) (n : Nat) :
    query plan n = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n := by
  obtain ⟨hp, he, _, _, hd⟩ := build_returns_requested P E A a D plan hbuild
  simpa [hp, he, hd] using query_correct plan n

/-- Exact sum on [start,start+count), obtained using two prepared queries. -/
def queryInterval (plan : Plan) (start count : Nat) : Int :=
  query plan (start + count) - query plan start

theorem queryInterval_correct (plan : Plan) (start count : Nat) :
    queryInterval plan start count = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence plan.P (start + i))
        (sequence plan.E (start + i)) (plan.D : Int)) count := by
  unfold queryInterval
  rw [query_correct, query_correct, Periodic.prefix_split]
  omega

/-- Accept an externally constructed array only after checking its complete
    prefix recurrence. This validates finite cache entries, not sampled periods. -/
def buildWithCache (P E A : Poly) (a : Int) (D : Nat) (cache : Array Int) : Option Plan :=
  if ha : 0 < a then
    if hD : 0 < D then
      if hcert : antiderivativeCheck A E a = true then
        if hcache : Periodic.cacheCheck (remainderCorrection P E D) D cache = true then
          some (Plan.mk P E A a D ha hD hcert cache hcache)
        else none
      else none
    else none
  else none

theorem buildWithCache_accepts_iff (P E A : Poly) (a : Int) (D : Nat) (cache : Array Int) :
    (buildWithCache P E A a D cache).isSome = true ↔
      0 < a ∧ 0 < D ∧ antiderivativeCheck A E a = true ∧
        Periodic.cacheCheck (remainderCorrection P E D) D cache = true := by
  unfold buildWithCache
  split <;> rename_i ha
  · split <;> rename_i hD
    · split <;> rename_i hc
      · split <;> rename_i hcache <;> simp_all
      · simp_all
    · simp_all
  · simp_all <;> omega

theorem buildWithCache_rejects_invalid (P E A : Poly) (a : Int) (D : Nat)
    (cache : Array Int)
    (hcache : Periodic.cacheCheck (remainderCorrection P E D) D cache = false) :
    buildWithCache P E A a D cache = none := by
  simp [buildWithCache, hcache]

theorem buildWithCache_returns_requested (P E A : Poly) (a : Int) (D : Nat)
    (cache : Array Int) (plan : Plan)
    (hbuild : buildWithCache P E A a D cache = some plan) :
    plan.P = P ∧ plan.E = E ∧ plan.A = A ∧ plan.a = a ∧ plan.D = D ∧ plan.cache = cache := by
  unfold buildWithCache at hbuild
  split at hbuild <;> rename_i ha
  · split at hbuild <;> rename_i hD
    · split at hbuild <;> rename_i hc
      · split at hbuild <;> rename_i hcache
        · cases hbuild
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases hbuild
      · cases hbuild
    · cases hbuild
  · cases hbuild

theorem buildWithCache_query_correct (P E A : Poly) (a : Int) (D : Nat)
    (cache : Array Int) (plan : Plan)
    (hbuild : buildWithCache P E A a D cache = some plan) (n : Nat) :
    query plan n = Periodic.prefix (fun i =>
      Cancellation.floorDiff (sequence P i) (sequence E i) (D : Int)) n := by
  obtain ⟨hp, he, _, _, hd, _⟩ := buildWithCache_returns_requested P E A a D cache plan hbuild
  simpa [hp, he, hd] using query_correct plan n

end CertifiedSieve.BulkPolynomial

#print axioms CertifiedSieve.BulkPolynomial.correction_period
#print axioms CertifiedSieve.BulkPolynomial.certificate_sequence
#print axioms CertifiedSieve.BulkPolynomial.prepare_size
#print axioms CertifiedSieve.BulkPolynomial.prepare_check
#print axioms CertifiedSieve.BulkPolynomial.evaluatePrepared_checked
#print axioms CertifiedSieve.BulkPolynomial.evaluatePrepared_correct
#print axioms CertifiedSieve.BulkPolynomial.query_correct
#print axioms CertifiedSieve.BulkPolynomial.query_zero
#print axioms CertifiedSieve.BulkPolynomial.build_accepts_iff
#print axioms CertifiedSieve.BulkPolynomial.build_rejects_scale
#print axioms CertifiedSieve.BulkPolynomial.build_rejects_zero_modulus
#print axioms CertifiedSieve.BulkPolynomial.build_rejects_bad_certificate
#print axioms CertifiedSieve.BulkPolynomial.build_returns_requested
#print axioms CertifiedSieve.BulkPolynomial.build_query_correct
#print axioms CertifiedSieve.BulkPolynomial.queryInterval_correct
#print axioms CertifiedSieve.BulkPolynomial.buildWithCache_accepts_iff
#print axioms CertifiedSieve.BulkPolynomial.buildWithCache_rejects_invalid
#print axioms CertifiedSieve.BulkPolynomial.buildWithCache_returns_requested
#print axioms CertifiedSieve.BulkPolynomial.buildWithCache_query_correct

import Research.IntervalGCD

/-!
# Compositional interval GCD compression and its construction cost

Author: Dom the Developer

The GCD with the modulus exactly summarizes a residue for subsequent
multiplications observed through GCD. For a distinct semiprime the whole
interval summary can be computed using two quotient tests once the factor
pair is available. Conversely one specific public-input summary yields that
pair. The arithmetic reductions do not certify machine trace costs.
-/

namespace Research.IntervalCompression

open RSAMap.MachineModel
open Research.IntervalGCD

/-- Exact replacement of each operand by its summary for a product GCD. -/
theorem gcd_product_summary (N x y : Nat) :
    Nat.gcd N (Nat.gcd N x * Nat.gcd N y) = Nat.gcd N (x * y) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _)
        (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.gcd_mul_right_dvd_mul_gcd N x y)

/-- Two values have the same product-GCD behavior exactly when their summaries match. -/
theorem summary_iff_same_continuations (N x y : Nat) :
    Nat.gcd N x = Nat.gcd N y ↔
      ∀ continuation, Nat.gcd N (x * continuation) = Nat.gcd N (y * continuation) := by
  constructor
  · intro same continuation
    rw [← gcd_product_summary N x continuation, ← gcd_product_summary N y continuation, same]
  · intro same
    simpa using same 1

/-- Adjacent interval summaries can be joined without reconstructing either residue. -/
theorem interval_join (N lo first second : Nat) :
    intervalGCD N lo (first + second) =
      Nat.gcd N (intervalGCD N lo first * intervalGCD N (lo + first) second) := by
  simp only [intervalGCD, (modularProduct_exact _ _ _).1, gcd_of_residue _ _ _ _ rfl]
  rw [product_append, gcd_product_summary]

/-- Test whether the last multiple on or before the right endpoint lies in the interval.
The width-zero branch covers empty intervals even if the start is zero. -/
def hasMultiple (d lo width : Nat) : Bool :=
  decide (0 < width ∧ lo ≤ d * ((lo + width - 1) / d))

theorem hasMultiple_correct {d : Nat} (positive : 0 < d) (lo width : Nat) :
    hasMultiple d lo width = true ↔ ∃ x, lo ≤ x ∧ x < lo + width ∧ d ∣ x := by
  constructor
  · intro test
    obtain ⟨nonempty, low⟩ : 0 < width ∧ lo ≤ d * ((lo + width - 1) / d) :=
      of_decide_eq_true test
    have high : d * ((lo + width - 1) / d) ≤ lo + width - 1 := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    exact ⟨d * ((lo + width - 1) / d), low, by omega, Nat.dvd_mul_right _ _⟩
  · rintro ⟨x, low, high, k, rfl⟩
    have bound : k ≤ (lo + width - 1) / d := (Nat.le_div_iff_mul_le positive).mpr (by
      rw [Nat.mul_comm]
      omega)
    exact decide_eq_true ⟨by omega, Nat.le_trans low (Nat.mul_le_mul_left _ bound)⟩

/-- An exact fixed-size arithmetic evaluator given the two prime factors. -/
def fromFactors (p q lo width : Nat) : Nat :=
  (if hasMultiple p lo width then p else 1) * (if hasMultiple q lo width then q else 1)

private theorem one_of_not_dvd {p value : Nat} (prime : Prime p) (no : ¬ p ∣ value) :
    Nat.gcd p value = 1 := by
  rcases prime.2 _ (Nat.gcd_dvd_left p value) with one | equal
  · exact one
  · exact (no (equal ▸ Nat.gcd_dvd_right p value)).elim

private theorem primes_coprime {N p q : Nat} (factors : OrderedFactors N p q) :
    Nat.gcd q p = 1 := by
  apply one_of_not_dvd factors.2.1
  intro divides
  rcases factors.1.2 q divides with one | equal
  · have := factors.2.1.1
    omega
  · have := factors.2.2.1
    omega

/-- For a distinct semiprime its GCD selects precisely the prime divisors
of the value, even when that value is zero. -/
theorem gcd_prime_mask {N p q : Nat} (factors : OrderedFactors N p q) (value : Nat) :
    (if p ∣ value then p else 1) * (if q ∣ value then q else 1) =
      Nat.gcd N value := by
  rw [← factors.2.2.2]
  by_cases pHit : p ∣ value
  · by_cases qHit : q ∣ value
    · rw [ite_eq_left pHit, ite_eq_left qHit]
      obtain ⟨k, proof⟩ := pHit
      have qDiv : q ∣ p * k := proof ▸ qHit
      have coprime := primes_coprime factors
      have qDivK := (Nat.dvd_gcd_mul_iff_dvd_mul (k := q) (n := p) (m := k)).mpr qDiv
      rw [coprime, Nat.one_mul] at qDivK
      obtain ⟨j, hj⟩ := qDivK
      apply (Nat.gcd_eq_left _).symm
      exact ⟨j, by rw [proof, hj, Nat.mul_assoc]⟩
    · have qOne := one_of_not_dvd factors.2.1 qHit
      rw [ite_eq_left pHit, ite_eq_right qHit, Nat.mul_one,
        Nat.gcd_mul_left_left_of_gcd_eq_one qOne, Nat.gcd_eq_left (pHit)]
  · have pOne := one_of_not_dvd factors.1 pHit
    rw [ite_eq_right pHit, Nat.one_mul, Nat.gcd_mul_right_left_of_gcd_eq_one pOne]
    by_cases qHit : q ∣ value
    · rw [ite_eq_left qHit, Nat.gcd_eq_left (qHit)]
    · rw [ite_eq_right qHit, one_of_not_dvd factors.2.1 qHit]

/-- Both quotient tests remain exact on intervals containing multiples of both
factors. The theorem also includes empty intervals and a zero start. -/
theorem fromFactors_exact {N p q : Nat} (factors : OrderedFactors N p q) (lo width : Nat) :
    fromFactors p q lo width = intervalGCD N lo width := by
  have pPos : 0 < p := by have := factors.1.1; omega
  have qPos : 0 < q := by have := factors.2.1.1; omega
  have hitP := (hasMultiple_correct pPos lo width).trans
    (prime_dvd_product_iff factors.1 lo width).symm
  have hitQ := (hasMultiple_correct qPos lo width).trans
    (prime_dvd_product_iff factors.2.1 lo width).symm
  rw [intervalGCD, gcd_of_residue N lo width _ (modularProduct_exact N lo width).1]
  unfold fromFactors
  simpa only [hitP, hitQ] using gcd_prime_mask factors (product lo width)

/-- All four summary values occur on singleton intervals. -/
theorem interval_summary_range {N p q value : Nat} (factors : OrderedFactors N p q) :
    (∃ lo width, intervalGCD N lo width = value) ↔
      value = 1 ∨ value = q ∨ value = p ∨ value = N := by
  constructor
  · rintro ⟨lo, width, eq⟩
    rw [← eq, ← fromFactors_exact factors]
    unfold fromFactors
    split <;> split <;> simp [factors.2.2.2]
  · intro states
    have singleton (d : Nat) : intervalGCD N d 1 = Nat.gcd N d := by
      unfold intervalGCD
      rw [gcd_of_residue N d 1 _ (modularProduct_exact N d 1).1]
      simp [product]
    rcases states with eq | eq | eq | eq
    · subst value
      exact ⟨1, 1, by rw [singleton, Nat.gcd_one_right]⟩
    · subst value
      exact ⟨q, 1, by rw [singleton, ← factors.2.2.2, Nat.gcd_mul_left_left]⟩
    · subst value
      exact ⟨p, 1, by rw [singleton, ← factors.2.2.2, Nat.gcd_mul_right_left]⟩
    · subst value
      exact ⟨N, 1, by rw [singleton, Nat.gcd_self]⟩

theorem interval_summary_values_distinct {N p q : Nat} (factors : OrderedFactors N p q) :
    1 < q ∧ q < p ∧ p < N := by
  have low : 1 < q := factors.2.1.1
  have positive : 0 < p := by have := factors.1.1; omega
  refine ⟨low, factors.2.2.1, ?_⟩
  rw [← factors.2.2.2]
  simpa using Nat.mul_lt_mul_of_pos_left low positive

/-- Only the interval GCD is needed. The exact modular product is optional. -/
def recoverFromSummary (evaluate : Nat → Nat → Nat → Nat) (N : Nat) : Nat × Nat :=
  let d := evaluate N 2 (Nat.sqrt N - 1)
  (N / d, d)

theorem recoverFromSummary_correct {N p q : Nat} (factors : OrderedFactors N p q)
    (evaluate : Nat → Nat → Nat → Nat)
    (exactAtFullRange : evaluate N 2 (Nat.sqrt N - 1) = intervalGCD N 2 (Nat.sqrt N - 1)) :
    recoverFromSummary evaluate N = (p, q) := by
  unfold recoverFromSummary
  rw [exactAtFullRange]
  exact recover_correct factors

/-- An arbitrary correct factorer supplies a compressed evaluator for every interval. -/
def summaryFromFactorer (factor : Nat → Nat × Nat) (N lo width : Nat) : Nat :=
  let (p, q) := factor N
  fromFactors p q lo width

theorem summaryFromFactorer_correct {N : Nat} (factor : Nat → Nat × Nat)
    (correct : OrderedFactors N (factor N).1 (factor N).2) (lo width : Nat) :
    summaryFromFactorer factor N lo width = intervalGCD N lo width := by
  change fromFactors (factor N).1 (factor N).2 lo width = intervalGCD N lo width
  exact fromFactors_exact correct lo width

end Research.IntervalCompression

#print axioms Research.IntervalCompression.gcd_product_summary
#print axioms Research.IntervalCompression.summary_iff_same_continuations
#print axioms Research.IntervalCompression.interval_join
#print axioms Research.IntervalCompression.hasMultiple_correct
#print axioms Research.IntervalCompression.gcd_prime_mask
#print axioms Research.IntervalCompression.fromFactors_exact
#print axioms Research.IntervalCompression.interval_summary_range
#print axioms Research.IntervalCompression.interval_summary_values_distinct
#print axioms Research.IntervalCompression.recoverFromSummary_correct
#print axioms Research.IntervalCompression.summaryFromFactorer_correct

import Sieve.Cancellation

/-!
# Certified periodic bulk summation

The «prefix» sums below are sums of integer-valued sequences at indices 0,...,n-1.
Periodicity is a supplied theorem, never inferred from samples. The block formula
replaces dependence on a long «prefix» by a whole-period sum and a shorter tail.
Computing a period still takes work proportional to its length in the direct
implementation; no bound logarithmic in the period is claimed here.
-/

namespace CertifiedSieve.Periodic

def «prefix» (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => «prefix» f n + f n

def HasPeriod (f : Nat → Int) (m : Nat) : Prop := ∀ n, f (n + m) = f n

def correction (P E : Nat → Int) (D : Int) (i : Nat) : Int :=
  P i % D - (P i + E i) % D

theorem prefix_zero (f : Nat → Int) : «prefix» f 0 = 0 := rfl

theorem prefix_succ (f : Nat → Int) (n : Nat) :
    «prefix» f (n + 1) = «prefix» f n + f n := rfl

theorem prefix_congr (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i < n → f i = g i) : «prefix» f n = «prefix» g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefix_succ, prefix_succ, h n (by omega), ih (by
      intro i hi
      exact h i (by omega))]

theorem prefix_add (f g : Nat → Int) (n : Nat) :
    «prefix» (fun i => f i + g i) n = «prefix» f n + «prefix» g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefix_succ, ih]; omega

theorem prefix_scale (a : Int) (f : Nat → Int) (n : Nat) :
    «prefix» (fun i => a * f i) n = a * «prefix» f n := by
  induction n with
  | zero => simp [«prefix»]
  | succ n ih => simp only [prefix_succ, ih, Int.mul_add]

theorem prefix_split (f : Nat → Int) (n k : Nat) :
    «prefix» f (n + k) = «prefix» f n + «prefix» (fun i => f (n + i)) k := by
  induction k with
  | zero => simp [«prefix»]
  | succ k ih =>
    rw [Nat.add_succ, prefix_succ, ih, prefix_succ]
    omega

theorem periodic_add_mul (f : Nat → Int) (m : Nat) (hp : HasPeriod f m)
    (k n : Nat) : f (n + k * m) = f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have harg : n + (k + 1) * m = (n + k * m) + m := by
      simp [Nat.add_mul, Nat.add_assoc]
    rw [harg, hp (n + k * m), ih]

theorem periodic_mod (f : Nat → Int) (m n : Nat) (hp : HasPeriod f m) :
    f n = f (n % m) := by
  have hd : n = n % m + (n / m) * m := by
    have h := Nat.mod_add_div n m
    rw [Nat.mul_comm m (n / m)] at h
    exact h.symm
  calc
    f n = f (n % m + (n / m) * m) := congrArg f hd
    _ = f (n % m) := periodic_add_mul f m hp (n / m) (n % m)

theorem periodic_prefix_shift (f : Nat → Int) (m : Nat) (hp : HasPeriod f m)
    (k n : Nat) : «prefix» (fun i => f (k * m + i)) n = «prefix» f n := by
  apply prefix_congr
  intro i _
  rw [Nat.add_comm (k * m) i]
  exact periodic_add_mul f m hp k i

theorem prefix_whole_periods (f : Nat → Int) (m : Nat) (hp : HasPeriod f m)
    (k : Nat) : «prefix» f (k * m) = (k : Int) * «prefix» f m := by
  induction k with
  | zero => simp [«prefix»]
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul, prefix_split,
      periodic_prefix_shift f m hp k m, ih]
    simp [Int.natCast_succ, Int.add_mul]

theorem prefix_periodic (f : Nat → Int) (m n : Nat)
    (_hm : 0 < m) (hp : HasPeriod f m) :
    «prefix» f n = (n / m : Nat) * «prefix» f m + «prefix» f (n % m) := by
  have hd : n = (n / m) * m + n % m := by
    have h := Nat.div_add_mod n m
    rw [Nat.mul_comm m (n / m)] at h
    exact h.symm
  calc
    «prefix» f n = «prefix» f ((n / m) * m + n % m) := congrArg («prefix» f) hd
    _ = «prefix» f ((n / m) * m) +
        «prefix» (fun i => f ((n / m) * m + i)) (n % m) := prefix_split _ _ _
    _ = (n / m : Nat) * «prefix» f m + «prefix» f (n % m) := by
      rw [prefix_whole_periods f m hp, periodic_prefix_shift f m hp]

theorem prefix_periodic_with_short_tail (f : Nat → Int) (m n : Nat)
    (hm : 0 < m) (hp : HasPeriod f m) :
    «prefix» f n = (n / m : Nat) * «prefix» f m + «prefix» f (n % m) ∧ n % m < m :=
  ⟨prefix_periodic f m n hm hp, Nat.mod_lt n hm⟩

theorem telescoping (A : Nat → Int) (n : Nat) :
    «prefix» (fun i => A (i + 1) - A i) n = A n - A 0 := by
  induction n with
  | zero => simp [«prefix»]
  | succ n ih => rw [prefix_succ, ih]; omega

theorem scaled_telescoping (a : Int) (f A : Nat → Int)
    (hA : ∀ i, a * f i = A (i + 1) - A i) (n : Nat) :
    a * «prefix» f n = A n - A 0 := by
  rw [← prefix_scale]
  calc
    «prefix» (fun i => a * f i) n =
      «prefix» (fun i => A (i + 1) - A i) n := by
        apply prefix_congr
        intro i _
        exact hA i
    _ = A n - A 0 := telescoping A n

/-- This Euclidean-division identity is valid even for signed offsets. -/
theorem floorDiff_correction (P E D : Int) :
    D * Cancellation.floorDiff P E D = E + (P % D - (P + E) % D) := by
  have hP := Int.ediv_add_emod P D
  have hPE := Int.ediv_add_emod (P + E) D
  unfold Cancellation.floorDiff
  rw [Int.mul_sub]
  omega

theorem prefix_floorDiff_correction (P E : Nat → Int) (D : Int) (n : Nat) :
    D * «prefix» (fun i => Cancellation.floorDiff (P i) (E i) D) n =
      «prefix» E n + «prefix» (correction P E D) n := by
  rw [← prefix_scale]
  calc
    «prefix» (fun i => D * Cancellation.floorDiff (P i) (E i) D) n =
      «prefix» (fun i => E i + correction P E D i) n := by
        apply prefix_congr
        intro i _
        exact floorDiff_correction (P i) (E i) D
    _ = _ := prefix_add E (correction P E D) n

/-- The exact bulk numerator. Its two explicit sums have lengths m and n % m. -/
def bulkNumerator (P E A : Nat → Int) (a D : Int) (m n : Nat) : Int :=
  A n - A 0 + a * ((n / m : Nat) * «prefix» (correction P E D) m +
    «prefix» (correction P E D) (n % m))

theorem scaled_bulk_cancellation (P E A : Nat → Int) (a D : Int) (m n : Nat)
    (hm : 0 < m) (hp : HasPeriod (correction P E D) m)
    (hA : ∀ i, a * E i = A (i + 1) - A i) :
    (a * D) * «prefix» (fun i => Cancellation.floorDiff (P i) (E i) D) n =
      A n - A 0 + a * ((n / m : Nat) * «prefix» (correction P E D) m +
        «prefix» (correction P E D) (n % m)) := by
  have h := congrArg (fun z : Int => a * z) (prefix_floorDiff_correction P E D n)
  dsimp only at h
  rw [Int.mul_add, scaled_telescoping a E A hA n,
    prefix_periodic (correction P E D) m n hm hp] at h
  simpa only [Int.mul_assoc] using h

def bulkEvaluate (P E A : Nat → Int) (a D : Int) (m n : Nat) : Int :=
  bulkNumerator P E A a D m n / (a * D)

theorem bulkEvaluate_correct (P E A : Nat → Int) (a D : Int) (m n : Nat)
    (hm : 0 < m) (hp : HasPeriod (correction P E D) m)
    (hA : ∀ i, a * E i = A (i + 1) - A i) (hnz : a * D ≠ 0) :
    bulkEvaluate P E A a D m n =
      «prefix» (fun i => Cancellation.floorDiff (P i) (E i) D) n := by
  unfold bulkEvaluate bulkNumerator
  rw [← scaled_bulk_cancellation P E A a D m n hm hp hA]
  exact Int.mul_ediv_cancel_left _ hnz

/-- Direct evaluation uses m + n % m correction terms, hence fewer than 2m.
    This counts sequence evaluations, not arithmetic bit operations. -/
theorem direct_bulk_term_bound (m n : Nat) (hm : 0 < m) : m + n % m < 2 * m := by
  have h := Nat.mod_lt n hm
  omega


/-! A reusable table contains all partial sums of one period. The builder
     advances its accumulator once per source term. Its returned counter counts
     only evaluations of f; allocation and arithmetic bit costs are separate. -/
def buildPrefixAux (f : Nat → Int) (start : Nat) (acc : Int) :
    Nat → List Int × Nat
  | 0 => ([acc], 0)
  | n + 1 =>
      let rest := buildPrefixAux f (start + 1) (acc + f start) n
      (acc :: rest.1, rest.2 + 1)

theorem buildPrefixAux_calls (f : Nat → Int) (start : Nat) (acc : Int) (n : Nat) :
    (buildPrefixAux f start acc n).2 = n := by
  induction n generalizing start acc with
  | zero => rfl
  | succ n ih => simp [buildPrefixAux, ih]

theorem buildPrefixAux_length (f : Nat → Int) (start : Nat) (acc : Int) (n : Nat) :
    (buildPrefixAux f start acc n).1.length = n + 1 := by
  induction n generalizing start acc with
  | zero => rfl
  | succ n ih => simp [buildPrefixAux, ih]

theorem prefix_shift_first (f : Nat → Int) (start n : Nat) :
    «prefix» (fun i => f (start + i)) (n + 1) =
      f start + «prefix» (fun i => f (start + 1 + i)) n := by
  induction n with
  | zero => simp [«prefix»]
  | succ n ih =>
    rw [prefix_succ, ih, prefix_succ]
    have harg : start + (n + 1) = start + 1 + n := by omega
    rw [harg]
    omega

theorem buildPrefixAux_entry (f : Nat → Int) (start : Nat) (acc : Int)
    (n j : Nat) (hj : j ≤ n) :
    (buildPrefixAux f start acc n).1[j]? =
      some (acc + «prefix» (fun i => f (start + i)) j) := by
  induction n generalizing start acc j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst j
    simp [buildPrefixAux, «prefix»]
  | succ n ih =>
    cases j with
    | zero => simp [buildPrefixAux, «prefix»]
    | succ j =>
      simp only [buildPrefixAux, Prod.fst, List.getElem?_cons_succ]
      rw [ih (start + 1) (acc + f start) j (by omega), prefix_shift_first]
      congr 1
      omega

def prefixCache (f : Nat → Int) (m : Nat) : Array Int :=
  (buildPrefixAux f 0 0 m).1.toArray

def cacheRead (cache : Array Int) (j : Nat) : Int := cache[j]?.getD 0

theorem prefixCache_size (f : Nat → Int) (m : Nat) :
    (prefixCache f m).size = m + 1 := by
  simp [prefixCache, buildPrefixAux_length]

theorem prefixCache_entry (f : Nat → Int) (m j : Nat) (hj : j ≤ m) :
    cacheRead (prefixCache f m) j = «prefix» f j := by
  unfold cacheRead prefixCache
  rw [List.getElem?_toArray, buildPrefixAux_entry f 0 0 m j hj]
  simp

/-- Reuse one table for any query length. This expression performs two table
    reads; it contains no call to f and no loop over n or m. -/
def cachedPeriodSum (cache : Array Int) (m n : Nat) : Int :=
  (n / m : Nat) * cacheRead cache m + cacheRead cache (n % m)

theorem cachedPeriodSum_correct (f : Nat → Int) (m n : Nat)
    (hm : 0 < m) (hp : HasPeriod f m) :
    cachedPeriodSum (prefixCache f m) m n = «prefix» f n := by
  unfold cachedPeriodSum
  rw [prefixCache_entry f m m (by omega),
    prefixCache_entry f m (n % m) (by have h := Nat.mod_lt n hm; omega)]
  exact (prefix_periodic f m n hm hp).symm

/-- Prepared-query interface: the caller can retain cache across queries. -/
def cachedBulkEvaluate (cache : Array Int) (A : Nat → Int)
    (a D : Int) (m n : Nat) : Int :=
  (A n - A 0 + a * cachedPeriodSum cache m n) / (a * D)

theorem cachedBulkEvaluate_correct (P E A : Nat → Int) (a D : Int) (m n : Nat)
    (hm : 0 < m) (hp : HasPeriod (correction P E D) m)
    (hA : ∀ i, a * E i = A (i + 1) - A i) (hnz : a * D ≠ 0) :
    cachedBulkEvaluate (prefixCache (correction P E D) m) A a D m n =
      «prefix» (fun i => Cancellation.floorDiff (P i) (E i) D) n := by
  unfold cachedBulkEvaluate
  rw [cachedPeriodSum_correct (correction P E D) m n hm hp,
    prefix_periodic (correction P E D) m n hm hp]
  exact bulkEvaluate_correct P E A a D m n hm hp hA hnz


/-! Supplied-cache certification. The recurrence is sufficient regardless of
     how an external implementation constructed its entries. -/
theorem prefix_of_recurrence (f entry : Nat → Int) (m : Nat)
    (hzero : entry 0 = 0)
    (hstep : ∀ i, i < m → entry (i + 1) = entry i + f i)
    (r : Nat) (hr : r ≤ m) : entry r = «prefix» f r := by
  induction r with
  | zero => simpa [«prefix»] using hzero
  | succ r ih =>
    rw [hstep r (by omega), ih (by omega), prefix_succ]

def checkRecurrences (f entry : Nat → Int) : Nat → Bool
  | 0 => true
  | n + 1 => checkRecurrences f entry n && decide (entry (n + 1) = entry n + f n)

theorem checkRecurrences_spec (f entry : Nat → Int) (m : Nat) :
    checkRecurrences f entry m = true ↔
      ∀ i, i < m → entry (i + 1) = entry i + f i := by
  induction m with
  | zero => simp [checkRecurrences]
  | succ m ih =>
    simp only [checkRecurrences, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hsmall, hlast⟩ i hi
      by_cases heq : i = m
      · simpa [heq] using hlast
      · exact hsmall i (by omega)
    · intro h
      exact ⟨(by intro i hi; exact h i (by omega)), h m (by omega)⟩

def cacheCheck (f : Nat → Int) (m : Nat) (cache : Array Int) : Bool :=
  decide (cache.size = m + 1) && decide (cacheRead cache 0 = 0) &&
    checkRecurrences f (cacheRead cache) m

theorem cacheCheck_spec (f : Nat → Int) (m : Nat) (cache : Array Int) :
    cacheCheck f m cache = true ↔
      cache.size = m + 1 ∧ cacheRead cache 0 = 0 ∧
        ∀ i, i < m → cacheRead cache (i + 1) = cacheRead cache i + f i := by
  simp [cacheCheck, checkRecurrences_spec, and_assoc]

theorem checked_cache_entry (f : Nat → Int) (m : Nat) (cache : Array Int)
    (hcheck : cacheCheck f m cache = true) (r : Nat) (hr : r ≤ m) :
    cacheRead cache r = «prefix» f r := by
  obtain ⟨_, hzero, hstep⟩ := (cacheCheck_spec f m cache).mp hcheck
  exact prefix_of_recurrence f (cacheRead cache) m hzero hstep r hr

theorem prefixCache_check (f : Nat → Int) (m : Nat) :
    cacheCheck f m (prefixCache f m) = true := by
  apply (cacheCheck_spec f m (prefixCache f m)).mpr
  refine ⟨prefixCache_size f m, ?_, ?_⟩
  · rw [prefixCache_entry f m 0 (by omega)]
    rfl
  · intro i hi
    rw [prefixCache_entry f m (i + 1) (by omega),
      prefixCache_entry f m i (by omega)]
    rfl

theorem checked_cachedPeriodSum (f : Nat → Int) (m n : Nat) (cache : Array Int)
    (hm : 0 < m) (hp : HasPeriod f m) (hcheck : cacheCheck f m cache = true) :
    cachedPeriodSum cache m n = «prefix» f n := by
  unfold cachedPeriodSum
  rw [checked_cache_entry f m cache hcheck m (by omega),
    checked_cache_entry f m cache hcheck (n % m) (by
      have h := Nat.mod_lt n hm
      omega)]
  exact (prefix_periodic f m n hm hp).symm

theorem checked_cachedBulkEvaluate (P E A : Nat → Int) (a D : Int) (m n : Nat)
    (cache : Array Int) (hm : 0 < m) (hp : HasPeriod (correction P E D) m)
    (hA : ∀ i, a * E i = A (i + 1) - A i) (hnz : a * D ≠ 0)
    (hcheck : cacheCheck (correction P E D) m cache = true) :
    cachedBulkEvaluate cache A a D m n =
      «prefix» (fun i => Cancellation.floorDiff (P i) (E i) D) n := by
  unfold cachedBulkEvaluate
  rw [checked_cachedPeriodSum (correction P E D) m n cache hm hp hcheck,
    prefix_periodic (correction P E D) m n hm hp]
  exact bulkEvaluate_correct P E A a D m n hm hp hA hnz

theorem checked_cachedBulkEvaluate_pos (P E A : Nat → Int) (a D : Int) (m n : Nat)
    (cache : Array Int) (hm : 0 < m) (hp : HasPeriod (correction P E D) m)
    (hA : ∀ i, a * E i = A (i + 1) - A i) (ha : 0 < a) (hD : 0 < D)
    (hcheck : cacheCheck (correction P E D) m cache = true) :
    cachedBulkEvaluate cache A a D m n =
      «prefix» (fun i => Cancellation.floorDiff (P i) (E i) D) n :=
  checked_cachedBulkEvaluate P E A a D m n cache hm hp hA
    (Int.ne_of_gt (Int.mul_pos ha hD)) hcheck

theorem corrupt_cache_rejected :
    cacheCheck (fun _ => 1) 2 #[0, 1, 3] = false := by decide

end CertifiedSieve.Periodic

#print axioms CertifiedSieve.Periodic.prefix_zero
#print axioms CertifiedSieve.Periodic.prefix_succ
#print axioms CertifiedSieve.Periodic.prefix_congr
#print axioms CertifiedSieve.Periodic.prefix_add
#print axioms CertifiedSieve.Periodic.prefix_scale
#print axioms CertifiedSieve.Periodic.prefix_split
#print axioms CertifiedSieve.Periodic.periodic_add_mul
#print axioms CertifiedSieve.Periodic.periodic_mod
#print axioms CertifiedSieve.Periodic.periodic_prefix_shift
#print axioms CertifiedSieve.Periodic.prefix_whole_periods
#print axioms CertifiedSieve.Periodic.prefix_periodic
#print axioms CertifiedSieve.Periodic.prefix_periodic_with_short_tail
#print axioms CertifiedSieve.Periodic.telescoping
#print axioms CertifiedSieve.Periodic.scaled_telescoping
#print axioms CertifiedSieve.Periodic.floorDiff_correction
#print axioms CertifiedSieve.Periodic.prefix_floorDiff_correction
#print axioms CertifiedSieve.Periodic.scaled_bulk_cancellation
#print axioms CertifiedSieve.Periodic.bulkEvaluate_correct
#print axioms CertifiedSieve.Periodic.direct_bulk_term_bound

#print axioms CertifiedSieve.Periodic.buildPrefixAux_calls
#print axioms CertifiedSieve.Periodic.buildPrefixAux_length
#print axioms CertifiedSieve.Periodic.prefix_shift_first
#print axioms CertifiedSieve.Periodic.buildPrefixAux_entry
#print axioms CertifiedSieve.Periodic.prefixCache_size
#print axioms CertifiedSieve.Periodic.prefixCache_entry
#print axioms CertifiedSieve.Periodic.cachedPeriodSum_correct
#print axioms CertifiedSieve.Periodic.cachedBulkEvaluate_correct

#print axioms CertifiedSieve.Periodic.prefix_of_recurrence
#print axioms CertifiedSieve.Periodic.checkRecurrences_spec
#print axioms CertifiedSieve.Periodic.cacheCheck_spec
#print axioms CertifiedSieve.Periodic.checked_cache_entry
#print axioms CertifiedSieve.Periodic.prefixCache_check
#print axioms CertifiedSieve.Periodic.checked_cachedPeriodSum
#print axioms CertifiedSieve.Periodic.checked_cachedBulkEvaluate
#print axioms CertifiedSieve.Periodic.checked_cachedBulkEvaluate_pos
#print axioms CertifiedSieve.Periodic.corrupt_cache_rejected

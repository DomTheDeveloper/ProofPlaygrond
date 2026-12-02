import CertifiedSieves

/-! The preserved aggregate-period extension originally imports two component
modules. This adapter imports their already verified standalone bundle instead;
all declarations and proof bodies below are unchanged. By Dom the Developer. -/


/-!
# Aggregation preserves the full odd collision period

`aggregateCount D x` counts residues y in [0,D) for which
x²-y² = 1 modulo D. It sums the collision rows at a fixed x.

For odd D, pair each nonzero residue y with D-y. The two indicators agree,
and every pair contributes an even number. The remaining residue y=0
contributes exactly the indicator of x²=1 modulo D. This proves the aggregate
parity identity directly from a finite prefix-pairing formula.

Consequently every actual aggregate period is an actual period of the root
indicator. For positive odd D, the exact periods are the multiples of D.
The actual prefix over row corrections is proved equal to D times this
aggregate count minus D, so it has precisely the same genuine periods.
No squarefreeness, primality, semiprime, or Chinese remainder hypothesis is
used. This is a period obstruction, not a lower bound for arbitrary algorithms
that evaluate or sum the aggregate by another representation.
-/

namespace CertifiedSieve.AggregatePeriod

/-- Reversing the first n terms preserves their prefix sum. The truncated
subtractions are only read at indices strictly below n. -/
theorem prefix_reverse (f : Nat → Int) (n : Nat) :
    Periodic.prefix (fun i => f (n - 1 - i)) n = Periodic.prefix f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Periodic.prefix (fun i => f (n - i)) (n + 1) = Periodic.prefix f (n + 1)
    have first := Periodic.prefix_shift_first (fun i => f (n - i)) 0 n
    simp only [Nat.zero_add, Nat.sub_zero] at first
    rw [first, Periodic.prefix_succ]
    have tail : Periodic.prefix (fun i => f (n - (1 + i))) n =
        Periodic.prefix (fun i => f (n - 1 - i)) n := by
      apply Periodic.prefix_congr
      intro i _
      congr 1
      omega
    rw [tail, ih]
    omega

/-- Pair an odd prefix around its unpaired zero term. No nonnegativity or
indicator-valued assumption is needed for this integer sum identity. -/
theorem prefix_symmetric_odd (f : Nat → Int) (k : Nat)
    (symmetric : ∀ y, 1 ≤ y → y ≤ 2 * k → f (2 * k + 1 - y) = f y) :
    Periodic.prefix f (2 * k + 1) =
      f 0 + 2 * Periodic.prefix (fun i => f (1 + i)) k := by
  have first := Periodic.prefix_shift_first f 0 (2 * k)
  simp only [Nat.zero_add] at first
  rw [first]
  have double : 2 * k = k + k := by omega
  rw [double, Periodic.prefix_split]
  have last_half : Periodic.prefix (fun i => f (1 + (k + i))) k =
      Periodic.prefix (fun i => f (1 + (k - 1 - i))) k := by
    apply Periodic.prefix_congr
    intro i hi
    have h := symmetric (1 + (k + i)) (by omega) (by omega)
    have index : 2 * k + 1 - (1 + (k + i)) = 1 + (k - 1 - i) := by omega
    rw [index] at h
    exact h.symm
  rw [last_half, prefix_reverse (fun i => f (1 + i)) k]
  omega


/-- Congruent x and y representatives preserve the shifted collision condition. -/
theorem rowIndicator_congruent (D y z : Int) (x w : Nat)
    (x_congruent : (x : Int) % D = (w : Int) % D)
    (y_congruent : y % D = z % D) :
    CollisionAccounting.rowIndicator D y x = CollisionAccounting.rowIndicator D z w := by
  have xsquare : ((x : Int) * (x : Int)) % D = ((w : Int) * (w : Int)) % D := by
    rw [Int.mul_emod (x : Int) (x : Int) D,
      Int.mul_emod (w : Int) (w : Int) D, x_congruent]
  have ysquare : (y * y) % D = (z * z) % D := by
    rw [Int.mul_emod y y D, Int.mul_emod z z D, y_congruent]
  have values : CollisionAccounting.rowValue y x % D =
      CollisionAccounting.rowValue z w % D := by
    unfold CollisionAccounting.rowValue
    rw [Int.sub_emod ((x : Int) * (x : Int) - y * y) 1 D,
      Int.sub_emod ((w : Int) * (w : Int) - z * z) 1 D,
      Int.sub_emod ((x : Int) * (x : Int)) (y * y) D,
      Int.sub_emod ((w : Int) * (w : Int)) (z * z) D, xsquare, ysquare]
  unfold CollisionAccounting.rowIndicator
  rw [values]

/-- Residues y and D-y contribute the same collision indicator at fixed x. -/
theorem rowIndicator_reflection (D y x : Nat) (within : y ≤ D) :
    CollisionAccounting.rowIndicator (D : Int) ((D - y : Nat) : Int) x =
      CollisionAccounting.rowIndicator (D : Int) (y : Int) x := by
  calc
    CollisionAccounting.rowIndicator (D : Int) ((D - y : Nat) : Int) x =
        CollisionAccounting.rowIndicator (D : Int) (-(y : Int)) x := by
      apply rowIndicator_congruent
      · rfl
      · have cast : ((D - y : Nat) : Int) = -(y : Int) + (D : Int) := by omega
        rw [cast, Int.add_emod_self]
    _ = CollisionAccounting.rowIndicator (D : Int) (y : Int) x := by
      simp only [CollisionAccounting.rowIndicator, CollisionAccounting.rowValue,
        Int.neg_mul_neg]

/-- The unpaired y=0 term is the quadratic root indicator. -/
theorem rowIndicator_zero_eq_rootIndicator (D x : Nat) :
    CollisionAccounting.rowIndicator (D : Int) 0 x = RootPeriod.rootIndicator D x := by
  simp [CollisionAccounting.rowIndicator, CollisionAccounting.rowValue,
    RootPeriod.rootIndicator]

theorem rootIndicator_mod_two (D x : Nat) :
    RootPeriod.rootIndicator D x % 2 = RootPeriod.rootIndicator D x := by
  unfold RootPeriod.rootIndicator
  split <;> decide

/-- Sum in y while retaining x as the argument of the aggregate sequence. -/
def aggregateCount (D x : Nat) : Int :=
  Periodic.prefix (fun y =>
    CollisionAccounting.rowIndicator (D : Int) (y : Int) x) D

/-- The actual sum of row correction values at fixed x, using all residues y. -/
def aggregateCorrection (D x : Nat) : Int :=
  Periodic.prefix (fun y =>
    CollisionAccounting.rowCorrection (D : Int) (y : Int) x) D

/-- Summing the pointwise cancellation identity gives this affine relation.
The aggregate correction is defined independently as the prefix over rows. -/
theorem aggregate_correction_identity (D x : Nat) (positive : 0 < D) :
    aggregateCorrection D x = (D : Int) * aggregateCount D x - (D : Int) := by
  have row_identity (y : Nat) :
      CollisionAccounting.rowCorrection (D : Int) (y : Int) x =
        (D : Int) * CollisionAccounting.rowIndicator (D : Int) (y : Int) x - 1 := by
    have identity := Periodic.floorDiff_correction
      (CollisionAccounting.rowValue (y : Int) x - 1) 1 (D : Int)
    change (D : Int) * CollisionAccounting.rowFloor (D : Int) (y : Int) x =
      1 + CollisionAccounting.rowCorrection (D : Int) (y : Int) x at identity
    rw [CollisionAccounting.rowFloor_eq_indicator (D : Int) (y : Int) (by omega) x]
      at identity
    omega
  unfold aggregateCorrection aggregateCount
  calc
    Periodic.prefix (fun y =>
        CollisionAccounting.rowCorrection (D : Int) (y : Int) x) D =
      Periodic.prefix (fun y =>
        (D : Int) * CollisionAccounting.rowIndicator (D : Int) (y : Int) x - 1) D := by
          apply Periodic.prefix_congr
          intro y _
          exact row_identity y
    _ = _ := by
      rw [CollisionAccounting.prefix_subtract, Periodic.prefix_scale,
        CollisionAccounting.prefix_constant, Int.mul_one]

/-- Actual aggregate parity follows by pairing all nonzero residues. -/
theorem aggregate_parity (D x : Nat) (odd : D % 2 = 1) :
    aggregateCount D x % 2 = RootPeriod.rootIndicator D x := by
  let k := D / 2
  let f := fun y : Nat => CollisionAccounting.rowIndicator (D : Int) (y : Int) x
  have odd_length : D = 2 * k + 1 := by
    dsimp [k]
    omega
  have symmetric : ∀ y, 1 ≤ y → y ≤ 2 * k → f (2 * k + 1 - y) = f y := by
    intro y _ upper
    dsimp [f]
    rw [← odd_length]
    exact rowIndicator_reflection D y x (by omega)
  have paired : aggregateCount D x =
      f 0 + 2 * Periodic.prefix (fun i => f (1 + i)) k := by
    change Periodic.prefix f D = _
    rw [odd_length]
    exact prefix_symmetric_odd f k symmetric
  have zero : f 0 = RootPeriod.rootIndicator D x :=
    rowIndicator_zero_eq_rootIndicator D x
  rw [paired, Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod,
    zero, rootIndicator_mod_two]

/-- Each row is D-periodic as a function of x, without an oddness assumption. -/
theorem rowIndicator_period (D : Nat) (y : Int) :
    Periodic.HasPeriod (CollisionAccounting.rowIndicator (D : Int) y) D := by
  intro x
  apply rowIndicator_congruent
  · simp only [Int.natCast_add]
    exact Int.add_emod_self
  · rfl

theorem aggregate_period (D : Nat) : Periodic.HasPeriod (aggregateCount D) D := by
  intro x
  unfold aggregateCount
  apply Periodic.prefix_congr
  intro y _
  exact rowIndicator_period D (y : Int) x

/-- Every genuine aggregate period preserves parity, hence the root indicator. -/
theorem aggregate_period_implies_root_period (D m : Nat) (odd : D % 2 = 1)
    (period : Periodic.HasPeriod (aggregateCount D) m) :
    Periodic.HasPeriod (RootPeriod.rootIndicator D) m := by
  intro x
  rw [← aggregate_parity D (x + m) odd, ← aggregate_parity D x odd, period x]

theorem aggregate_period_divides (D m : Nat) (positive : 0 < D) (odd : D % 2 = 1)
    (period : Periodic.HasPeriod (aggregateCount D) m) : D ∣ m :=
  RootPeriod.rootIndicator_period_divides_odd D m positive odd
    (aggregate_period_implies_root_period D m odd period)

/-- Aggregation cannot shorten the true odd-modulus period. Zero is included
as a period; positive-period minimality is stated separately below. -/
theorem aggregate_period_iff_divides (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) : Periodic.HasPeriod (aggregateCount D) m ↔ D ∣ m := by
  constructor
  · exact aggregate_period_divides D m positive odd
  · rintro ⟨k, rfl⟩ x
    simpa only [Nat.mul_comm] using Periodic.periodic_add_mul
      (aggregateCount D) D (aggregate_period D) k x

theorem aggregate_period_lower_bound (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) (positive_period : 0 < m)
    (period : Periodic.HasPeriod (aggregateCount D) m) : D ≤ m :=
  Nat.le_of_dvd positive_period (aggregate_period_divides D m positive odd period)

/-- D itself is a period and no positive natural period is smaller. -/
theorem aggregate_least_positive_period (D : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) :
    Periodic.HasPeriod (aggregateCount D) D ∧
      ∀ m, 0 < m → Periodic.HasPeriod (aggregateCount D) m → D ≤ m :=
  ⟨aggregate_period D, fun m positive_period period =>
    aggregate_period_lower_bound D m positive odd positive_period period⟩

/-- For positive D, actual correction periods and actual count periods agree.
This cancels a nonzero integer scale in an equality, without a modular inverse. -/
theorem aggregate_correction_hasPeriod_iff (D m : Nat) (positive : 0 < D) :
    Periodic.HasPeriod (aggregateCorrection D) m ↔
      Periodic.HasPeriod (aggregateCount D) m := by
  constructor
  · intro period x
    have equality := period x
    rw [aggregate_correction_identity D (x + m) positive,
      aggregate_correction_identity D x positive] at equality
    have scaled : (D : Int) * aggregateCount D (x + m) =
        (D : Int) * aggregateCount D x := by omega
    exact (Int.mul_eq_mul_left_iff (show (D : Int) ≠ 0 by omega)).mp scaled
  · intro period x
    rw [aggregate_correction_identity D (x + m) positive,
      aggregate_correction_identity D x positive, period x]

/-- The genuine periods of the summed row corrections are precisely the
multiples of D for every positive odd modulus. -/
theorem aggregate_correction_period_iff_divides (D m : Nat) (positive : 0 < D)
    (odd : D % 2 = 1) :
    Periodic.HasPeriod (aggregateCorrection D) m ↔ D ∣ m :=
  (aggregate_correction_hasPeriod_iff D m positive).trans
    (aggregate_period_iff_divides D m positive odd)

end CertifiedSieve.AggregatePeriod

#print axioms CertifiedSieve.AggregatePeriod.prefix_reverse
#print axioms CertifiedSieve.AggregatePeriod.prefix_symmetric_odd
#print axioms CertifiedSieve.AggregatePeriod.rowIndicator_congruent
#print axioms CertifiedSieve.AggregatePeriod.rowIndicator_reflection
#print axioms CertifiedSieve.AggregatePeriod.rowIndicator_zero_eq_rootIndicator
#print axioms CertifiedSieve.AggregatePeriod.rootIndicator_mod_two
#print axioms CertifiedSieve.AggregatePeriod.aggregate_correction_identity
#print axioms CertifiedSieve.AggregatePeriod.aggregate_parity
#print axioms CertifiedSieve.AggregatePeriod.rowIndicator_period
#print axioms CertifiedSieve.AggregatePeriod.aggregate_period
#print axioms CertifiedSieve.AggregatePeriod.aggregate_period_implies_root_period
#print axioms CertifiedSieve.AggregatePeriod.aggregate_period_divides
#print axioms CertifiedSieve.AggregatePeriod.aggregate_period_iff_divides
#print axioms CertifiedSieve.AggregatePeriod.aggregate_period_lower_bound
#print axioms CertifiedSieve.AggregatePeriod.aggregate_least_positive_period
#print axioms CertifiedSieve.AggregatePeriod.aggregate_correction_hasPeriod_iff
#print axioms CertifiedSieve.AggregatePeriod.aggregate_correction_period_iff_divides

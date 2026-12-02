import Std

/-!
# Exact translation periods of integer quadratic residues

The global period criterion is proved for every integer input, by evaluating
the translation difference at zero and one. It concerns equality of the raw
residue values. A subsequent square-residue acceptance test can have a smaller
period; for example every residue of x² is already a square residue.

The period bounds below are arithmetic statements about this exact sequence.
They are not bounds on arbitrary filters, algorithms, or integer factoring.
-/

namespace RSA.QuadraticPeriods

def quadratic (A B C x : Int) : Int := A * x ^ 2 + B * x + C

def quadraticResidue (A B C m x : Int) : Int := quadratic A B C x % m

/-- Equality at every integer input, including negative inputs. -/
def TranslationPeriod (f : Int → Int) (h : Int) : Prop :=
  ∀ x : Int, f (x + h) = f x

theorem quadratic_translation_difference (A B C x h : Int) :
    quadratic A B C (x + h) - quadratic A B C x =
      (2 * A * h) * x + (A * h ^ 2 + B * h) := by
  unfold quadratic
  grind

private theorem residue_eq_iff_dvd_difference (a b m : Int) :
    a % m = b % m ↔ m ∣ a - b := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]

theorem quadratic_shift_eq_iff (A B C m x h : Int) :
    quadraticResidue A B C m (x + h) = quadraticResidue A B C m x ↔
      m ∣ (2 * A * h) * x + (A * h ^ 2 + B * h) := by
  unfold quadraticResidue
  rw [residue_eq_iff_dvd_difference, quadratic_translation_difference]

/-- Exact global criterion. No sign or nonzero assumption on m or h is needed
for this equivalence under Lean's integer Euclidean remainder convention. -/
theorem quadratic_period_iff (A B C m h : Int) :
    TranslationPeriod (quadraticResidue A B C m) h ↔
      m ∣ 2 * A * h ∧ m ∣ A * h ^ 2 + B * h := by
  constructor
  · intro period
    have atZero := (quadratic_shift_eq_iff A B C m 0 h).mp (period 0)
    have atOne := (quadratic_shift_eq_iff A B C m 1 h).mp (period 1)
    simp only [Int.mul_zero, Int.zero_add] at atZero
    simp only [Int.mul_one] at atOne
    have linear := Int.dvd_sub atOne atZero
    exact ⟨by simpa only [Int.add_sub_cancel] using linear, atZero⟩
  · rintro ⟨linear, constant⟩ x
    apply (quadratic_shift_eq_iff A B C m x h).mpr
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left linear) constant

/-- Changing the constant term does not change the set of raw-value periods. -/
theorem quadratic_period_constant_independent (A B C D m h : Int) :
    TranslationPeriod (quadraticResidue A B C m) h ↔
      TranslationPeriod (quadraticResidue A B D m) h := by
  rw [quadratic_period_iff, quadratic_period_iff]

/-- The shared-discriminant family x² - 4K, reduced modulo m. -/
def discriminantResidue (K m : Int) : Int → Int :=
  quadraticResidue 1 0 (-(4 * K)) m

theorem discriminantResidue_eq (K m x : Int) :
    discriminantResidue K m x = (x ^ 2 - 4 * K) % m := by
  simp [discriminantResidue, quadraticResidue, quadratic, Int.sub_eq_add_neg]

theorem discriminant_period_iff (K m h : Int) :
    TranslationPeriod (discriminantResidue K m) h ↔
      m ∣ 2 * h ∧ m ∣ h ^ 2 := by
  simpa only [discriminantResidue, Int.mul_one, Int.one_mul, Int.zero_mul,
    Int.add_zero] using quadratic_period_iff 1 0 (-(4 * K)) m h

theorem discriminant_period_constant_independent (K L m h : Int) :
    TranslationPeriod (discriminantResidue K m) h ↔
      TranslationPeriod (discriminantResidue L m) h := by
  rw [discriminant_period_iff, discriminant_period_iff]

/-- Every multiple of the modulus is a raw-value translation period. -/
theorem discriminant_multiple_period (K m h : Int) (multiple : m ∣ h) :
    TranslationPeriod (discriminantResidue K m) h := by
  apply (discriminant_period_iff K m h).mpr
  constructor
  · exact Int.dvd_mul_of_dvd_right multiple
  · have square : h ^ 2 = h * h := by grind
    rw [square]
    exact Int.dvd_mul_of_dvd_left multiple

theorem discriminant_modulus_period (K m : Int) :
    TranslationPeriod (discriminantResidue K m) m :=
  discriminant_multiple_period K m m (Int.dvd_refl m)

/-- A positive raw-value period is at least half a positive modulus, in cleared
form. The displayed inequality remains valid even for a nonpositive modulus. -/
theorem discriminant_positive_period_bound (K m h : Int) (positive : 0 < h)
    (period : TranslationPeriod (discriminantResidue K m) h) : m ≤ 2 * h :=
  Int.le_of_dvd (by omega) ((discriminant_period_iff K m h).mp period).1

private theorem odd_dvd_of_dvd_twice (m h : Int) (odd : m % 2 = 1)
    (twice : m ∣ 2 * h) : m ∣ h := by
  have decomposition : m = 2 * (m / 2) + 1 := by omega
  have left : m ∣ m * h := Int.dvd_mul_right m h
  have right : m ∣ (2 * h) * (m / 2) := Int.dvd_mul_of_dvd_left twice
  have difference := Int.dvd_sub left right
  have identity : m * h - (2 * h) * (m / 2) = h := by grind
  rwa [identity] at difference

/-- For an odd modulus, the raw-value periods are exactly its multiples. -/
theorem discriminant_odd_period_iff (K m h : Int) (odd : m % 2 = 1) :
    TranslationPeriod (discriminantResidue K m) h ↔ m ∣ h := by
  constructor
  · intro period
    exact odd_dvd_of_dvd_twice m h odd ((discriminant_period_iff K m h).mp period).1
  · exact discriminant_multiple_period K m h

/-- In particular, m is the least positive raw-value period for positive odd m. -/
theorem discriminant_odd_least_period (K m : Int) (positive : 0 < m)
    (odd : m % 2 = 1) :
    0 < m ∧ TranslationPeriod (discriminantResidue K m) m ∧
      ∀ h : Int, 0 < h → TranslationPeriod (discriminantResidue K m) h → m ≤ h := by
  refine ⟨positive, discriminant_modulus_period K m, ?_⟩
  intro h hpositive period
  exact Int.le_of_dvd hpositive ((discriminant_odd_period_iff K m h odd).mp period)

/-- Divisibility by four makes the exact half-modulus a raw-value period. -/
theorem discriminant_half_modulus_period (K m : Int) (four : (4 : Int) ∣ m) :
    TranslationPeriod (discriminantResidue K m) (m / 2) := by
  rcases four with ⟨k, rfl⟩
  have half : (4 * k) / 2 = 2 * k := by omega
  rw [half]
  apply (discriminant_period_iff K (4 * k) (2 * k)).mpr
  exact ⟨⟨1, by grind⟩, ⟨k, by grind⟩⟩

/-- The half-modulus lower bound is attained when a positive modulus is
divisible by four, so m/2 is then the least positive raw-value period. -/
theorem discriminant_half_least_period (K m : Int) (positive : 0 < m)
    (four : (4 : Int) ∣ m) :
    0 < m / 2 ∧ TranslationPeriod (discriminantResidue K m) (m / 2) ∧
      ∀ h : Int, 0 < h → TranslationPeriod (discriminantResidue K m) h → m / 2 ≤ h := by
  have atLeastFour := Int.le_of_dvd positive four
  refine ⟨by omega, discriminant_half_modulus_period K m four, ?_⟩
  intro h hpositive period
  have lower := discriminant_positive_period_bound K m h hpositive period
  omega

/-- A modulus congruent to two modulo four also has no shorter raw-value
period: the square condition forces the missing parity in the shift. -/
theorem discriminant_twice_odd_period_iff (K m h : Int) (two : m % 4 = 2) :
    TranslationPeriod (discriminantResidue K m) h ↔ m ∣ h := by
  constructor
  · intro period
    obtain ⟨twice, square⟩ := (discriminant_period_iff K m h).mp period
    obtain ⟨k, hk⟩ := twice
    obtain ⟨l, hl⟩ := square
    have mEven : m % 2 = 0 := by omega
    have squareEven : h ^ 2 % 2 = 0 := by
      rw [hl, Int.mul_emod, mEven]
      simp
    have hEven : h % 2 = 0 := by
      rcases Int.emod_two_eq h with even | odd
      · exact even
      · have squareOdd : h ^ 2 % 2 = 1 := by
          simp [Int.pow_succ, Int.mul_emod, odd]
        omega
    have decomposition : m = 4 * (m / 4) + 2 := by omega
    have shift : h = 2 * (m / 4) * k + k := by
      rw [decomposition] at hk
      grind
    have kEven : k % 2 = 0 := by
      rw [shift] at hEven
      simpa [Int.add_emod, Int.mul_emod] using hEven
    have kDecomposition : k = 2 * (k / 2) := by omega
    refine ⟨k / 2, ?_⟩
    rw [kDecomposition] at hk
    grind
  · exact discriminant_multiple_period K m h

def leastDiscriminantPeriod (m : Int) : Int :=
  if m % 4 = 0 then m / 2 else m

/-- Complete least-positive-period classification for every positive modulus. -/
theorem discriminant_least_period (K m : Int) (positive : 0 < m) :
    0 < leastDiscriminantPeriod m ∧
    TranslationPeriod (discriminantResidue K m) (leastDiscriminantPeriod m) ∧
    ∀ h : Int, 0 < h → TranslationPeriod (discriminantResidue K m) h →
      leastDiscriminantPeriod m ≤ h := by
  by_cases four : m % 4 = 0
  · have divides : (4 : Int) ∣ m := Int.dvd_iff_emod_eq_zero.mpr four
    simpa [leastDiscriminantPeriod, four] using discriminant_half_least_period K m positive divides
  · simp only [leastDiscriminantPeriod, four, ↓reduceIte]
    refine ⟨positive, discriminant_modulus_period K m, ?_⟩
    intro h hpositive period
    by_cases odd : m % 2 = 1
    · exact Int.le_of_dvd hpositive ((discriminant_odd_period_iff K m h odd).mp period)
    · have two : m % 4 = 2 := by omega
      exact Int.le_of_dvd hpositive ((discriminant_twice_odd_period_iff K m h two).mp period)

/-- If the constant vanishes modulo m, square-residue acceptance is true at
every input, even when the raw residue values are not constant. -/
theorem constant_multiple_always_square_residue (K m x : Int)
    (constant : m ∣ 4 * K) :
    ∃ root : Int, discriminantResidue K m x = root ^ 2 % m := by
  refine ⟨x, ?_⟩
  rw [discriminantResidue_eq, residue_eq_iff_dvd_difference]
  have difference : (x ^ 2 - 4 * K) - x ^ 2 = -(4 * K) := by grind
  rw [difference]
  exact Int.dvd_neg.mpr constant

theorem zero_constant_always_square_residue (m x : Int) :
    ∃ root : Int, discriminantResidue 0 m x = root ^ 2 % m :=
  constant_multiple_always_square_residue 0 m x (by simp)

/-- Concrete separation: modulo four with K = 1, every input is accepted as
a square residue, although the raw residue function has no period one. -/
theorem raw_values_and_square_acceptance_differ :
    ¬ TranslationPeriod (discriminantResidue 1 4) 1 ∧
      ∀ x : Int, ∃ root : Int, discriminantResidue 1 4 x = root ^ 2 % 4 := by
  constructor
  · rw [discriminant_period_iff]
    decide
  · intro x
    exact constant_multiple_always_square_residue 1 4 x (by decide)

end RSA.QuadraticPeriods

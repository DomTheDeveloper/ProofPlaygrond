module

public import Mathlib.Algebra.Field.ZMod

/-!
# Translation stabilizers over a prime residue field

Every nonzero element of `ZMod p`, for prime `p`, generates its additive
group. Consequently a function invariant under a nonzero translation is
constant. This applies to Boolean tests and, through membership propositions,
to subsets. The subset conclusion explicitly excludes both the empty set and
the whole field. The prime two is included; oddness is unnecessary.

The lifted statements identify the natural and integer translation periods
of a nonconstant function on `ZMod p` with the multiples of `p`. These are
mathematical period characterizations, not search procedures, runtime bounds,
or statements about arbitrary filters unrelated to the given function.
-/

@[expose] public section

namespace QuadraticResidueStructure

universe u v

/-- Equality of function values at every input after a specified translation. -/
def TranslationPeriod {G : Type u} [Add G] {β : Type v}
    (f : G → β) (h : G) : Prop :=
  ∀ x, f (x + h) = f x

/-- The additive translation stabilizer condition expressed through membership. -/
def SetTranslationPeriod {G : Type u} [Add G] (A : Set G) (h : G) : Prop :=
  ∀ x, x + h ∈ A ↔ x ∈ A

theorem set_period_iff_membership_period {G : Type u} [Add G]
    (A : Set G) (h : G) :
    SetTranslationPeriod A h ↔ TranslationPeriod (fun x => x ∈ A) h := by
  constructor
  · intro periodic x
    exact propext (periodic x)
  · intro periodic x
    exact Iff.of_eq (periodic x)

variable {p : ℕ}

/-- Repeated addition of a nonzero field element reaches every residue class.
The multiplier is the natural representative of `x / h`; no period search is
used. Invariance therefore forces every value to equal the value at zero. -/
theorem prime_translation_constant [Fact p.Prime] {β : Type u}
    (f : ZMod p → β) (h : ZMod p) (nonzero : h ≠ 0)
    (periodic : TranslationPeriod f h) : ∀ x, f x = f 0 := by
  have multiples (n : ℕ) : f ((n : ZMod p) * h) = f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (periodic ((n : ZMod p) * h)).trans ih
  intro x
  have hx := multiples (x / h).val
  simpa only [ZMod.natCast_zmod_val, div_mul_cancel₀ _ nonzero] using hx

/-- A concrete unequal-value witness excludes every nonzero period. -/
theorem prime_translation_period_iff_zero [Fact p.Prime] {β : Type u}
    (f : ZMod p → β) (nonconstant : ∃ x y, f x ≠ f y) (h : ZMod p) :
    TranslationPeriod f h ↔ h = 0 := by
  constructor
  · intro periodic
    by_contra nonzero
    have constant := prime_translation_constant f h nonzero periodic
    rcases nonconstant with ⟨x, y, different⟩
    exact different ((constant x).trans (constant y).symm)
  · rintro rfl x
    simp

/-- Boolean invariance is genuine constancy, with the constant value supplied. -/
theorem prime_boolean_invariant_constant [Fact p.Prime]
    (test : ZMod p → Bool) (h : ZMod p) (nonzero : h ≠ 0)
    (periodic : TranslationPeriod test h) :
    ∃ value : Bool, ∀ x, test x = value :=
  ⟨test 0, prime_translation_constant test h nonzero periodic⟩

/-- The only subsets invariant under a nonzero translation are the empty set
and the whole field. Neither exceptional set may be silently excluded. -/
theorem prime_set_nonzero_period_empty_or_univ [Fact p.Prime]
    (A : Set (ZMod p)) (h : ZMod p) (nonzero : h ≠ 0)
    (periodic : SetTranslationPeriod A h) : A = ∅ ∨ A = Set.univ := by
  have constant := prime_translation_constant (fun x => x ∈ A) h nonzero
    ((set_period_iff_membership_period A h).mp periodic)
  by_cases atZero : (0 : ZMod p) ∈ A
  · right
    exact Set.eq_univ_iff_forall.mpr (fun x => Eq.mpr (constant x) atZero)
  · left
    apply Set.ext
    intro x
    change (x ∈ A ↔ False)
    exact ⟨fun member => atZero (Eq.mp (constant x) member), False.elim⟩

/-- A nonempty proper subset has exactly the zero translation stabilizer. -/
theorem prime_nonempty_proper_translation_iff_zero [Fact p.Prime]
    (A : Set (ZMod p)) (nonempty : A.Nonempty) (proper : A ≠ Set.univ)
    (h : ZMod p) : SetTranslationPeriod A h ↔ h = 0 := by
  constructor
  · intro periodic
    by_contra nonzero
    rcases prime_set_nonzero_period_empty_or_univ A h nonzero periodic with empty | full
    · rcases nonempty with ⟨x, member⟩
      simp [empty] at member
    · exact proper full
  · rintro rfl x
    simp

/-- Natural representatives transfer the period condition in both directions.
This transfer itself requires a nonzero modulus, not primality. -/
theorem natural_lift_period_iff [NeZero p] {β : Type u}
    (f : ZMod p → β) (h : ℕ) :
    (∀ n : ℕ, f ((n + h : ℕ) : ZMod p) = f (n : ZMod p)) ↔
      TranslationPeriod f (h : ZMod p) := by
  constructor
  · intro periodic x
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using periodic x.val
  · intro periodic n
    simpa only [Nat.cast_add] using periodic (n : ZMod p)

/-- The corresponding transfer for a function lifted to all integer inputs. -/
theorem integer_lift_period_iff [NeZero p] {β : Type u}
    (f : ZMod p → β) (h : ℤ) :
    (∀ n : ℤ, f ((n + h : ℤ) : ZMod p) = f (n : ZMod p)) ↔
      TranslationPeriod f (h : ZMod p) := by
  constructor
  · intro periodic x
    simpa only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
      using periodic (x.val : ℤ)
  · intro periodic n
    simpa only [Int.cast_add] using periodic (n : ZMod p)

theorem prime_natural_lift_period_iff_dvd [Fact p.Prime] {β : Type u}
    (f : ZMod p → β) (nonconstant : ∃ x y, f x ≠ f y) (h : ℕ) :
    (∀ n : ℕ, f ((n + h : ℕ) : ZMod p) = f (n : ZMod p)) ↔ p ∣ h := by
  rw [natural_lift_period_iff, prime_translation_period_iff_zero f nonconstant,
    ZMod.natCast_eq_zero_iff]

theorem prime_integer_lift_period_iff_dvd [Fact p.Prime] {β : Type u}
    (f : ZMod p → β) (nonconstant : ∃ x y, f x ≠ f y) (h : ℤ) :
    (∀ n : ℤ, f ((n + h : ℤ) : ZMod p) = f (n : ZMod p)) ↔ (p : ℤ) ∣ h := by
  rw [integer_lift_period_iff, prime_translation_period_iff_zero f nonconstant,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The least positive period of the natural lift is exactly the prime modulus.
The nonconstancy witness is essential; constant functions have every period. -/
theorem prime_natural_lift_least_period [Fact p.Prime] {β : Type u}
    (f : ZMod p → β) (nonconstant : ∃ x y, f x ≠ f y) :
    0 < p ∧
      (∀ n : ℕ, f ((n + p : ℕ) : ZMod p) = f (n : ZMod p)) ∧
      ∀ h : ℕ, 0 < h →
        (∀ n : ℕ, f ((n + h : ℕ) : ZMod p) = f (n : ZMod p)) → p ≤ h := by
  refine ⟨(Fact.out : p.Prime).pos,
    (prime_natural_lift_period_iff_dvd f nonconstant p).mpr (dvd_refl p), ?_⟩
  intro h positive periodic
  exact Nat.le_of_dvd positive ((prime_natural_lift_period_iff_dvd f nonconstant h).mp periodic)

end QuadraticResidueStructure

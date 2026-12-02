module

public import PrimeField
public import TranslationStabilizer
public import CRTCount
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Induction

/-!
# Full Boolean period for an odd squarefree modulus and a unit parameter

Prime-field nonconstancy and CRT compose to an exact global period statement.
This concerns the given modular square predicate, not all possible filters.
-/

@[expose] public section

namespace QuadraticResidueStructure

theorem prime_square_period_iff_zero (p : Nat) [Fact p.Prime]
    (oddPrime : p ≠ 2) (K : ZMod p) (nonzero : K ≠ 0) (h : ZMod p) :
    SquareTranslationPeriod p K h ↔ h = 0 := by
  classical
  have counts := prime_card_accepted_pos_lt p oddPrime K nonzero
  have inhabited : (↑(acceptedResidues K) : Set (ZMod p)).Nonempty :=
    Finset.card_pos.mp counts.1
  have proper : (↑(acceptedResidues K) : Set (ZMod p)) ≠ Set.univ := by
    intro full
    have fullFinset : acceptedResidues K = Finset.univ :=
      Finset.coe_injective (by simpa using full)
    have impossible := counts.2
    simp [fullFinset] at impossible
  simpa only [SquareTranslationPeriod, SetTranslationPeriod,
    Finset.mem_coe, mem_acceptedResidues, Accepts] using
    prime_nonempty_proper_translation_iff_zero
      (↑(acceptedResidues K)) inhabited proper h

theorem prime_square_period_iff (p : Nat) [Fact p.Prime]
    (oddPrime : p ≠ 2) (K h : ZMod p) :
    SquareTranslationPeriod p K h ↔ K = 0 ∨ h = 0 := by
  by_cases nonzero : K = 0
  · subst K
    constructor
    · intro _
      exact Or.inl rfl
    · intro _ x
      simp only [mul_zero, sub_zero]
      exact ⟨fun _ => IsSquare.sq x, fun _ => IsSquare.sq (x + h)⟩
  · simpa [nonzero] using prime_square_period_iff_zero p oddPrime K nonzero h

/-- For an odd squarefree modulus and a unit parameter, only zero translation
preserves exact modular square acceptance. The modulus one is included. -/
theorem squarefree_unit_period (m : Nat) (squarefree : Squarefree m)
    (oddModulus : Odd m) (K : ZMod m) (unit : IsUnit K) (h : ZMod m) :
    SquareTranslationPeriod m K h ↔ h = 0 := by
  let motive := fun d : Nat => Squarefree d → Odd d →
    ∀ C : ZMod d, IsUnit C → ∀ j : ZMod d,
      SquareTranslationPeriod d C j ↔ j = 0
  suffices result : ∀ d, motive d from result m squarefree oddModulus K unit h
  refine induction_on_primes (motive := motive) ?_ ?_ ?_
  · intro impossible
    exact False.elim (not_squarefree_zero impossible)
  · intro _ _ C _ j
    have zero : j = 0 := Subsingleton.elim _ _
    subst j
    exact ⟨fun _ => rfl, fun _ => square_period_zero 1 C⟩
  · intro p a prime ih sf oddPa C hu j
    let : Fact p.Prime := ⟨prime⟩
    let : NeZero a := ⟨sf.of_mul_right.ne_zero⟩
    have coprime : p.Coprime a := Nat.coprime_of_squarefree_mul sf
    have oddP : p ≠ 2 := by
      intro eqTwo
      rcases (Nat.odd_mul.mp oddPa).1 with ⟨r, hr⟩
      omega
    let e := ZMod.chineseRemainder coprime
    have unitP : IsUnit (e C).1 :=
      hu.map ((RingHom.fst (ZMod p) (ZMod a)).comp e.toRingHom)
    have unitA : IsUnit (e C).2 :=
      hu.map ((RingHom.snd (ZMod p) (ZMod a)).comp e.toRingHom)
    exact square_period_crt_iff_zero coprime C
      (prime_square_period_iff_zero p oddP (e C).1 unitP.ne_zero)
      (ih sf.of_mul_right (Nat.odd_mul.mp oddPa).2 (e C).2 unitA) j

theorem squarefree_unit_natural_period_iff_dvd
    (m : Nat) (squarefree : Squarefree m) (oddModulus : Odd m)
    (K : ZMod m) (unit : IsUnit K) (h : Nat) :
    (∀ x : Nat,
      IsSquare (((x + h : Nat) : ZMod m) ^ 2 - 4 * K) ↔
      IsSquare ((x : ZMod m) ^ 2 - 4 * K)) ↔ m ∣ h := by
  let : NeZero m := ⟨squarefree.ne_zero⟩
  constructor
  · intro periodic
    have onRing : SquareTranslationPeriod m K (h : ZMod m) := by
      intro x
      simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using periodic x.val
    exact (ZMod.natCast_eq_zero_iff h m).mp
      ((squarefree_unit_period m squarefree oddModulus K unit _).mp onRing)
  · intro divisible x
    have zero : (h : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff h m).mpr divisible
    simp only [Nat.cast_add, zero, add_zero]

theorem squarefree_unit_integer_period_iff_dvd
    (m : Nat) (squarefree : Squarefree m) (oddModulus : Odd m)
    (K : ZMod m) (unit : IsUnit K) (h : Int) :
    (∀ x : Int,
      IsSquare (((x + h : Int) : ZMod m) ^ 2 - 4 * K) ↔
      IsSquare ((x : ZMod m) ^ 2 - 4 * K)) ↔ (m : Int) ∣ h := by
  let : NeZero m := ⟨squarefree.ne_zero⟩
  constructor
  · intro periodic
    have onRing : SquareTranslationPeriod m K (h : ZMod m) := by
      intro x
      simpa only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
        using periodic (x.val : Int)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd h m).mp
      ((squarefree_unit_period m squarefree oddModulus K unit _).mp onRing)
  · intro divisible x
    have zero : (h : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd h m).mpr divisible
    simp only [Int.cast_add, zero, add_zero]

theorem squarefree_unit_least_positive_period
    (m : Nat) (squarefree : Squarefree m) (oddModulus : Odd m)
    (K : ZMod m) (unit : IsUnit K) :
    0 < m ∧
      (∀ x : Nat,
        IsSquare (((x + m : Nat) : ZMod m) ^ 2 - 4 * K) ↔
        IsSquare ((x : ZMod m) ^ 2 - 4 * K)) ∧
      ∀ h : Nat, 0 < h →
        (∀ x : Nat,
          IsSquare (((x + h : Nat) : ZMod m) ^ 2 - 4 * K) ↔
          IsSquare ((x : ZMod m) ^ 2 - 4 * K)) → m ≤ h := by
  refine ⟨Nat.pos_of_ne_zero squarefree.ne_zero,
    (squarefree_unit_natural_period_iff_dvd m squarefree oddModulus K unit m).mpr
      (dvd_refl m), ?_⟩
  intro h positive periodic
  exact Nat.le_of_dvd positive
    ((squarefree_unit_natural_period_iff_dvd m squarefree oddModulus K unit h).mp periodic)

end QuadraticResidueStructure

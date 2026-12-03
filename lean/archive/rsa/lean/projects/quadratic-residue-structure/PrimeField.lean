module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
# Exact square acceptance in an odd prime field

This module counts the residues `x` for which `x² - 4K` is a square.
Zero is included as a square. The result is a finite-field cardinality
statement; it does not specify a search algorithm or a running-time bound.
-/

namespace QuadraticResidueStructure

@[expose] public section

open scoped BigOperators
open Finset

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Exact square acceptance, including a zero discriminant. -/
def Accepts (K x : F) : Prop := IsSquare (x ^ 2 - 4 * K)

/-- All field coordinates accepted by the square predicate. -/
noncomputable def acceptedResidues (K : F) : Finset F := by
  classical
  exact univ.filter (Accepts K)

/-- The coordinates where the discriminant is zero. -/
def zeroDiscriminantResidues (K : F) : Finset F :=
  univ.filter (fun x => x ^ 2 = 4 * K)

omit [DecidableEq F] in
@[simp] theorem mem_acceptedResidues (K x : F) :
    x ∈ acceptedResidues K ↔ Accepts K x := by
  classical
  simp [acceptedResidues]

@[simp] theorem mem_zeroDiscriminantResidues (K x : F) :
    x ∈ zeroDiscriminantResidues K ↔ x ^ 2 = 4 * K := by
  simp [zeroDiscriminantResidues]

omit [Fintype F] [DecidableEq F] in
private theorem differenceSquare_sum_ne_zero {c x y : F}
    (hc : c ≠ 0) (h : y ^ 2 = x ^ 2 - c) : x + y ≠ 0 := by
  intro he
  apply hc
  linear_combination h + (x - y) * he

private def differenceSquareEquiv (c : F) (hc : c ≠ 0) (h2 : (2 : F) ≠ 0) :
    {xy : F × F // xy.2 ^ 2 = xy.1 ^ 2 - c} ≃ {u : F // u ≠ 0} where
  toFun xy := ⟨xy.val.1 + xy.val.2, differenceSquare_sum_ne_zero hc xy.property⟩
  invFun u := ⟨((u.val + c / u.val) / 2, (u.val - c / u.val) / 2), by
    dsimp
    field_simp [h2, u.property]
    ring⟩
  left_inv xy := by
    apply Subtype.ext
    apply Prod.ext
    · change ((xy.val.1 + xy.val.2) + c / (xy.val.1 + xy.val.2)) / 2 = xy.val.1
      field_simp [h2, differenceSquare_sum_ne_zero hc xy.property]
      linear_combination xy.property
    · change ((xy.val.1 + xy.val.2) - c / (xy.val.1 + xy.val.2)) / 2 = xy.val.2
      field_simp [h2, differenceSquare_sum_ne_zero hc xy.property]
      linear_combination -xy.property
  right_inv u := by
    apply Subtype.ext
    change (u.val + c / u.val) / 2 + (u.val - c / u.val) / 2 = u.val
    field_simp [h2, u.property]
    ring

private theorem card_differenceSquare (c : F) (hc : c ≠ 0) (h2 : (2 : F) ≠ 0) :
    Fintype.card {xy : F × F // xy.2 ^ 2 = xy.1 ^ 2 - c} = Fintype.card F - 1 := by
  rw [Fintype.card_congr (differenceSquareEquiv c hc h2)]
  simp

private theorem squareRoot_count_balance (hF : ringChar F ≠ 2) (a : F) :
    2 * (if IsSquare a then 1 else 0) =
      ({y : F | y ^ 2 = a} : Finset F).card + (if a = 0 then 1 else 0) := by
  classical
  have hc := quadraticChar_card_sqrts hF a
  by_cases h0 : a = 0
  · subst a
    simp only [Set.toFinset_ofPred, quadraticChar_zero, zero_add] at hc
    simp only [IsSquare.zero, ite_true, mul_one]
    omega
  by_cases hs : IsSquare a
  · have hχ := (quadraticChar_one_iff_isSquare h0).mpr hs
    simp only [Set.toFinset_ofPred, hχ] at hc
    simp only [hs, h0, ite_true, ite_false, mul_one, add_zero]
    omega
  · have hχ := quadraticChar_neg_one_iff_not_isSquare.mpr hs
    simp only [Set.toFinset_ofPred, hχ] at hc
    simp only [hs, h0, ite_false, mul_zero, add_zero]
    omega

/-- Exact double counting: nonzero discriminants contribute two roots and
zero discriminants contribute one. -/
theorem two_mul_card_accepted_eq (hF : ringChar F ≠ 2) (K : F) (hK : K ≠ 0) :
    2 * (acceptedResidues K).card =
      Fintype.card F - 1 + (zeroDiscriminantResidues K).card := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    convert mul_ne_zero h2 h2 using 1
    norm_num
  have hcurve :
      (∑ x : F, ({y : F | y ^ 2 = x ^ 2 - 4 * K} : Finset F).card) =
        Fintype.card F - 1 := by
    have hc := card_differenceSquare (4 * K) (mul_ne_zero h4 hK) h2
    rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun x y : F => y ^ 2 = x ^ 2 - 4 * K)), Fintype.card_sigma] at hc
    simpa only [Fintype.card_subtype] using hc
  calc
    2 * (acceptedResidues K).card =
        ∑ x : F, 2 * (if IsSquare (x ^ 2 - 4 * K) then 1 else 0) := by
      simp only [acceptedResidues, Accepts, card_eq_sum_ones, sum_filter, mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases hx : IsSquare (x ^ 2 - 4 * K) <;> simp [hx]
    _ = (∑ x : F, ({y : F | y ^ 2 = x ^ 2 - 4 * K} : Finset F).card) +
        ∑ x : F, (if x ^ 2 - 4 * K = 0 then 1 else 0) := by
      simp_rw [squareRoot_count_balance hF]
      rw [sum_add_distrib]
    _ = Fintype.card F - 1 + (zeroDiscriminantResidues K).card := by
      rw [hcurve]
      simp only [zeroDiscriminantResidues, card_eq_sum_ones, sum_filter, sub_eq_zero]

/-- Multiplication by four preserves the quadratic character in odd
characteristic. -/
theorem quadraticChar_four_mul (hF : ringChar F ≠ 2) (K : F) :
    quadraticChar F (4 * K) = quadraticChar F K := by
  have h4 : quadraticChar F (4 : F) = 1 := by
    convert quadraticChar_sq_one' (Ring.two_ne_zero hF) using 1
    norm_num
  rw [map_mul, h4, one_mul]

/-- The correction term for the zero discriminant is `1 + χ(K)`. -/
theorem card_zeroDiscriminant_eq (hF : ringChar F ≠ 2) (K : F) :
    ((zeroDiscriminantResidues K).card : ℤ) = quadraticChar F K + 1 := by
  simpa only [Set.toFinset_ofPred, zeroDiscriminantResidues,
    quadraticChar_four_mul hF] using quadraticChar_card_sqrts hF (4 * K)

/-- The exact doubled cardinality of the accepted set. -/
theorem two_mul_card_accepted_eq_quadraticChar
    (hF : ringChar F ≠ 2) (K : F) (hK : K ≠ 0) :
    (2 : ℤ) * (acceptedResidues K).card =
      (Fintype.card F : ℤ) + quadraticChar F K := by
  have hcount := two_mul_card_accepted_eq hF K hK
  have hzero := card_zeroDiscriminant_eq hF K
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  omega

/-- The accepted cardinality is half the field cardinality plus its quadratic
character correction. The division is exact integer division. -/
theorem card_accepted_eq_quadraticChar
    (hF : ringChar F ≠ 2) (K : F) (hK : K ≠ 0) :
    ((acceptedResidues K).card : ℤ) =
      ((Fintype.card F : ℤ) + quadraticChar F K) / 2 := by
  have hc := two_mul_card_accepted_eq_quadraticChar hF K hK
  omega

/-- For nonzero `K` in odd characteristic there is both an accepted residue
and a rejected residue. -/
theorem card_accepted_pos_lt (hF : ringChar F ≠ 2) (K : F) (hK : K ≠ 0) :
    0 < (acceptedResidues K).card ∧
      (acceptedResidues K).card < Fintype.card F := by
  have hc := two_mul_card_accepted_eq_quadraticChar hF K hK
  have hf : 1 < Fintype.card F := Fintype.one_lt_card
  rcases quadraticChar_dichotomy hK with hχ | hχ <;> rw [hχ] at hc <;> omega

omit [DecidableEq F] in
/-- At the excluded parameter `K = 0`, every coordinate is accepted. -/
@[simp] theorem acceptedResidues_zero : acceptedResidues (0 : F) = univ := by
  classical
  ext x
  simp [Accepts, IsSquare.sq]

end FiniteField

section PrimeField

variable (p : ℕ) [Fact p.Prime]

/-- Prime-field form of the exact root-fibre count. -/
theorem prime_two_mul_card_accepted_eq (hp : p ≠ 2) (K : ZMod p) (hK : K ≠ 0) :
    2 * (acceptedResidues K).card = p - 1 + (zeroDiscriminantResidues K).card := by
  have hF : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  simpa only [ZMod.card] using two_mul_card_accepted_eq hF K hK

/-- For an odd prime, the exact accepted count is `(p + χ(K)) / 2`. -/
theorem prime_card_accepted_eq_quadraticChar
    (hp : p ≠ 2) (K : ZMod p) (hK : K ≠ 0) :
    ((acceptedResidues K).card : ℤ) = ((p : ℤ) + quadraticChar (ZMod p) K) / 2 := by
  have hF : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  simpa only [ZMod.card] using card_accepted_eq_quadraticChar hF K hK

/-- Nonzero parameters at odd primes have a nonempty proper accepted set. -/
theorem prime_card_accepted_pos_lt (hp : p ≠ 2) (K : ZMod p) (hK : K ≠ 0) :
    0 < (acceptedResidues K).card ∧ (acceptedResidues K).card < p := by
  have hF : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  simpa only [ZMod.card] using card_accepted_pos_lt hF K hK

end PrimeField

end

end QuadraticResidueStructure

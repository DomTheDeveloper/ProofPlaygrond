import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Exact candidate-list bounds for a common product signature

Public byline: Dom the Developer.

Theorems concern finite sets of ordered prime pairs sharing a product residue.
They do not bound algorithms allowed to distinguish inputs using the full product.
-/

namespace KnownNReversibility

/-- A proper nontrivial gcd witness for the product of the supplied operands. -/
def ProperGcdWitness (p q x : ℕ) : Prop :=
  1 < Nat.gcd x (p * q) ∧ Nat.gcd x (p * q) < p * q

/-- In the upper half of a modulus range, the only positive multiple below
that modulus is the number itself. -/
theorem high_half_divisor_unique {M p x : ℕ}
    (hx : 0 < x) (hxM : x < M) (hhalf : M ≤ 2 * p) (hdiv : p ∣ x) : x = p := by
  obtain ⟨a, rfl⟩ := hdiv
  have ha2 : a < 2 := Nat.lt_of_mul_lt_mul_left (calc
    p * a < M := hxM
    _ ≤ p * 2 := by simpa [Nat.mul_comm] using hhalf)
  have ha0 : a ≠ 0 := by intro h; simp [h] at hx
  have ha : a = 1 := by omega
  simp [ha]

/-- Every proper gcd witness in the range is exactly one of the two prime
endpoints. No prime-factorization oracle or selected factor is assumed. -/
theorem proper_gcd_witness_is_endpoint {M p q x : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpHalf : M ≤ 2 * p) (hqHalf : M ≤ 2 * q) (hxM : x < M)
    (hw : ProperGcdWitness p q x) : x = p ∨ x = q := by
  have hx : 0 < x := by
    by_contra h
    have hz : x = 0 := by omega
    simp [ProperGcdWitness, hz] at hw
  by_cases hpx : p ∣ x
  · exact Or.inl (high_half_divisor_unique hx hxM hpHalf hpx)
  by_cases hqx : q ∣ x
  · exact Or.inr (high_half_divisor_unique hx hxM hqHalf hqx)
  have hc : Nat.Coprime x (p * q) :=
    (hp.coprime_iff_not_dvd.mpr hpx).symm.mul_right
      (hq.coprime_iff_not_dvd.mpr hqx).symm
  have hgt := hw.1
  rw [hc.gcd_eq_one] at hgt
  omega

/-- Both prime endpoints are proper witnesses. -/
theorem endpoints_are_proper_gcd_witnesses {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    ProperGcdWitness p q p ∧ ProperGcdWitness p q q := by
  constructor
  · constructor
    · simpa using hp.one_lt
    · simpa using (Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos)
  · constructor
    · simpa [Nat.mul_comm] using hq.one_lt
    · simpa [Nat.mul_comm] using (Nat.mul_lt_mul_of_pos_left hp.one_lt hq.pos)

/-- Exact characterization of allowed witnesses in a high-half prime box. -/
theorem proper_gcd_witness_iff_endpoint {M p q x : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpHalf : M ≤ 2 * p) (hqHalf : M ≤ 2 * q) (hxM : x < M) :
    ProperGcdWitness p q x ↔ x = p ∨ x = q := by
  constructor
  · exact proper_gcd_witness_is_endpoint hp hq hpHalf hqHalf hxM
  · rintro (rfl | rfl)
    · exact (endpoints_are_proper_gcd_witnesses hp hq).1
    · exact (endpoints_are_proper_gcd_witnesses hp hq).2

/-- Cancellation of a shared invertible endpoint determines its partner
uniquely among canonical representatives. -/
theorem same_residue_partner_unique {M p q r : ℕ}
    (hp : Nat.Coprime p M) (hq : q < M) (hr : r < M)
    (heq : Nat.ModEq M (p * q) (p * r)) : q = r := by
  exact (heq.cancel_left_of_coprime hp.symm.gcd_eq_one).eq_of_lt_of_lt hq hr

/-- Within one product residue, ordered pairs of distinct invertible
representatives sharing either endpoint must be the same pair. -/
theorem common_endpoint_pair_unique {M a b c d x : ℕ}
    (hab : a < b) (hcd : c < d)
    (haM : a < M) (hbM : b < M) (hcM : c < M) (hdM : d < M)
    (ha : Nat.Coprime a M) (hb : Nat.Coprime b M)
    (hsig : Nat.ModEq M (a * b) (c * d))
    (hxab : x = a ∨ x = b) (hxcd : x = c ∨ x = d) :
    (a, b) = (c, d) := by
  rcases hxab with rfl | rfl
  · rcases hxcd with hac | had
    · subst c
      have hbd := same_residue_partner_unique ha hbM hdM hsig
      simp [hbd]
    · subst d
      have hbc : b = c := same_residue_partner_unique ha hbM hcM (by
        simpa [Nat.mul_comm] using hsig)
      omega
  · rcases hxcd with hbc | hbd
    · subst c
      have had : a = d := same_residue_partner_unique hb haM hdM (by
        simpa [Nat.mul_comm] using hsig)
      omega
    · subst d
      have hac : a = c := same_residue_partner_unique hb haM hcM (by
        simpa [Nat.mul_comm] using hsig)
      simp [hac]

/-- The exact prime-pair hypotheses for a finite common-signature bucket. -/
def PrimeSignaturePair (M r : ℕ) (z : ℕ × ℕ) : Prop :=
  Nat.Prime z.1 ∧ Nat.Prime z.2 ∧ z.1 < z.2 ∧
  z.1 < M ∧ z.2 < M ∧ M ≤ 2 * z.1 ∧ M ≤ 2 * z.2 ∧
  Nat.Coprime z.1 M ∧ Nat.Coprime z.2 M ∧ (z.1 * z.2) % M = r

/-- Distinct pairs in the same high-half signature bucket require distinct
proper witnesses below the modulus. -/
theorem signature_witness_injective {M r : ℕ} {a b : ℕ × ℕ} {x : ℕ}
    (ha : PrimeSignaturePair M r a) (hb : PrimeSignaturePair M r b)
    (hx : x < M) (hwa : ProperGcdWitness a.1 a.2 x)
    (hwb : ProperGcdWitness b.1 b.2 x) : a = b := by
  rcases ha with ⟨hap, haq, hao, haM, haqM, hah, haqh, hac, haqc, har⟩
  rcases hb with ⟨hbp, hbq, hbo, hbM, hbqM, hbh, hbqh, hbc, hbqc, hbr⟩
  have hsig : Nat.ModEq M (a.1 * a.2) (b.1 * b.2) := har.trans hbr.symm
  have hxa := proper_gcd_witness_is_endpoint hap haq hah haqh hx hwa
  have hxb := proper_gcd_witness_is_endpoint hbp hbq hbh hbqh hx hwb
  exact common_endpoint_pair_unique hao hbo haM haqM hbM hbqM hac haqc hsig hxa hxb

/-- The number of distinct candidates needed to cover every pair in one
public-signature bucket is at least the number of pairs in that bucket. -/
theorem signature_candidate_card_lower_bound {M r : ℕ}
    (B : Finset (ℕ × ℕ)) (S : Finset ℕ)
    (hB : ∀ z ∈ B, PrimeSignaturePair M r z)
    (hS : ∀ x ∈ S, x < M)
    (hcover : ∀ z ∈ B, ∃ x ∈ S, ProperGcdWitness z.1 z.2 x) :
    B.card ≤ S.card := by
  classical
  have hw : ∀ z : B, ∃ x : S, ProperGcdWitness z.val.1 z.val.2 x.val := by
    intro z
    obtain ⟨x, hx, hw⟩ := hcover z.val z.property
    exact ⟨⟨x, hx⟩, hw⟩
  choose f hf using hw
  apply Finset.card_le_card_of_injective (f := f)
  intro a b hab
  apply Subtype.ext
  have hwa := hf a
  have hwb := hf b
  rw [← hab] at hwb
  exact signature_witness_injective (hB a.val a.property) (hB b.val b.property)
    (hS (f a).val (f a).property) hwa hwb

/-- Repeating candidates in a list cannot evade the same lower bound. -/
theorem signature_candidate_list_length_lower_bound {M r : ℕ}
    (B : Finset (ℕ × ℕ)) (S : List ℕ)
    (hB : ∀ z ∈ B, PrimeSignaturePair M r z)
    (hS : ∀ x ∈ S, x < M)
    (hcover : ∀ z ∈ B, ∃ x ∈ S, ProperGcdWitness z.1 z.2 x) :
    B.card ≤ S.length := by
  have hcard : B.card ≤ S.toFinset.card :=
    signature_candidate_card_lower_bound B S.toFinset hB
      (by simpa only [List.mem_toFinset] using hS)
      (by simpa only [List.mem_toFinset] using hcover)
  exact hcard.trans (List.toFinset_card_le S)

/-- Choosing the smaller prime from every pair attains the lower bound.
This is an existential optimum, not an efficient construction from a residue. -/
theorem signature_candidate_card_attained {M r : ℕ}
    (B : Finset (ℕ × ℕ)) (hB : ∀ z ∈ B, PrimeSignaturePair M r z) :
    ∃ S : Finset ℕ, S.card = B.card ∧
      (∀ x ∈ S, x < M) ∧
      (∀ z ∈ B, ∃ x ∈ S, ProperGcdWitness z.1 z.2 x) := by
  classical
  refine ⟨B.image Prod.fst, ?_, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have hAa := hB a ha
    have hBb := hB b hb
    have hwa := (endpoints_are_proper_gcd_witnesses hAa.1 hAa.2.1).1
    have hwb := (endpoints_are_proper_gcd_witnesses hBb.1 hBb.2.1).1
    exact signature_witness_injective hAa hBb hAa.2.2.2.1 hwa
      (by simpa only [hab] using hwb)
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact (hB z hz).2.2.2.1
  · intro z hz
    refine ⟨z.1, Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩
    exact (endpoints_are_proper_gcd_witnesses (hB z hz).1 (hB z hz).2.1).1

/-- Odd endpoints supply the required invertibility for every power-of-two
modulus, so the generic signature theorem applies to the dyadic graph. -/
theorem primeSignaturePair_pow_two {k r p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpo : Odd p) (hqo : Odd q)
    (hpq : p < q) (hpM : p < 2 ^ k) (hqM : q < 2 ^ k)
    (hpHalf : 2 ^ k ≤ 2 * p) (hqHalf : 2 ^ k ≤ 2 * q)
    (hsig : (p * q) % 2 ^ k = r) : PrimeSignaturePair (2 ^ k) r (p, q) := by
  exact ⟨hp, hq, hpq, hpM, hqM, hpHalf, hqHalf,
    (Nat.coprime_two_right.mpr hpo).pow_right k,
    (Nat.coprime_two_right.mpr hqo).pow_right k, hsig⟩

/-- Additional finite summaries can split a residue bucket, but the total
capacity is at most the number of summaries times the candidates per summary.
The hypotheses say exactly which information is shared. -/
theorem signature_summary_capacity {α : Type*} [DecidableEq α] {M K : ℕ}
    (B : Finset (ℕ × ℕ)) (C : Finset α)
    (signature : ℕ × ℕ → α) (residue : α → ℕ) (candidates : α → Finset ℕ)
    (hB : ∀ z ∈ B, PrimeSignaturePair M (residue (signature z)) z)
    (hC : ∀ z ∈ B, signature z ∈ C)
    (hS : ∀ c ∈ C, ∀ x ∈ candidates c, x < M)
    (hK : ∀ c ∈ C, (candidates c).card ≤ K)
    (hcover : ∀ z ∈ B, ∃ x ∈ candidates (signature z), ProperGcdWitness z.1 z.2 x) :
    B.card ≤ C.card * K := by
  classical
  calc
    B.card = ∑ c ∈ C, (B.filter (fun z => signature z = c)).card :=
      Finset.card_eq_sum_card_fiberwise hC
    _ ≤ ∑ _c ∈ C, K := by
      apply Finset.sum_le_sum
      intro c hc
      apply le_trans (signature_candidate_card_lower_bound (r := residue c)
        (B.filter (fun z => signature z = c)) (candidates c) ?_ (hS c hc) ?_) (hK c hc)
      · intro z hz
        obtain ⟨hzB, hzc⟩ := Finset.mem_filter.mp hz
        simpa [hzc] using hB z hzB
      · intro z hz
        obtain ⟨hzB, hzc⟩ := Finset.mem_filter.mp hz
        simpa [hzc] using hcover z hzB
    _ = C.card * K := by simp

/-- Numerical form of the summary/candidate tradeoff when there are at most
M residue-and-length classes and at most 2^a extra summary values. -/
theorem signature_bit_summary_tradeoff {α : Type*} [DecidableEq α] {M K a : ℕ}
    (B : Finset (ℕ × ℕ)) (C : Finset α)
    (signature : ℕ × ℕ → α) (residue : α → ℕ) (candidates : α → Finset ℕ)
    (hB : ∀ z ∈ B, PrimeSignaturePair M (residue (signature z)) z)
    (hC : ∀ z ∈ B, signature z ∈ C)
    (hS : ∀ c ∈ C, ∀ x ∈ candidates c, x < M)
    (hK : ∀ c ∈ C, (candidates c).card ≤ K)
    (hcover : ∀ z ∈ B, ∃ x ∈ candidates (signature z), ProperGcdWitness z.1 z.2 x)
    (hclasses : C.card ≤ M * 2 ^ a) : B.card ≤ M * 2 ^ a * K := by
  exact (signature_summary_capacity B C signature residue candidates hB hC hS hK hcover).trans
    (Nat.mul_le_mul_right K hclasses)

end KnownNReversibility

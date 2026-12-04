module
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Exact equal-order census for two finite cyclic groups, specialized to prime-field units. -/
public section
namespace OrderGroups
open Finset

noncomputable def equalOrders (A B : Type*) [Fintype A] [Fintype B] [Group A] [Group B] : Finset (A × B) :=
  univ.filter fun z => orderOf z.1 = orderOf z.2

theorem exact_census (A B : Type*) [Fintype A] [Fintype B] [Group A] [Group B]
    [IsCyclic A] [IsCyclic B] :
    (equalOrders A B).card =
      ∑ d ∈ (Nat.gcd (Fintype.card A) (Fintype.card B)).divisors, d.totient * d.totient := by
  classical
  let h := Nat.gcd (Fintype.card A) (Fintype.card B)
  have hh : h ≠ 0 := (Nat.gcd_pos_of_pos_left _ Fintype.card_pos).ne'
  calc
    _ = ∑ d ∈ h.divisors, ((equalOrders A B).filter (fun z => orderOf z.1 = d)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro z hz
      have he := (Finset.mem_filter.mp hz).2
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (orderOf_dvd_card (x := z.1)) (by simpa only [he] using orderOf_dvd_card (x := z.2)), hh⟩
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have divis := (Nat.mem_divisors.mp hd).1
      have e : ((equalOrders A B).filter (fun z => orderOf z.1 = d)) =
          (univ.filter fun a : A => orderOf a = d) ×ˢ (univ.filter fun b : B => orderOf b = d) := by
        ext z
        simp only [equalOrders, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
        exact ⟨fun ⟨hev, hx⟩ => ⟨hx, hev ▸ hx⟩, fun ⟨hx,hy⟩ => ⟨hx.trans hy.symm, hx⟩⟩
      rw [e, Finset.card_product, IsCyclic.card_orderOf_eq_totient (Nat.dvd_trans divis (Nat.gcd_dvd_left _ _)),
          IsCyclic.card_orderOf_eq_totient (Nat.dvd_trans divis (Nat.gcd_dvd_right _ _))]

theorem totient_half_even (h : Nat) (he : 2 ∣ h) : 2*h.totient ≤ h := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    obtain ⟨t,rfl⟩ := he
    by_cases ht : t=0
    · simp [ht]
    by_cases even : Even t
    · rw [Nat.totient_two_mul_of_even even]
      have earlier := ih t (by omega) even.two_dvd
      omega
    · rw [Nat.totient_two_mul_of_odd (Nat.not_even_iff_odd.mp even)]
      have basic := Nat.totient_le t
      omega

theorem common_count_bound {h : Nat} (hpos : h ≠ 0) (he : 2 ∣ h) :
    2*(∑ d ∈ h.divisors, d.totient*d.totient) ≤ h*h := by
  calc
    _ = ∑ d ∈ h.divisors, (2*d.totient)*d.totient := by
      rw [Finset.mul_sum]
      simp only [Nat.mul_assoc]
    _ ≤ ∑ d ∈ h.divisors, h*d.totient := by
      apply Finset.sum_le_sum
      intro d hd
      have h₀ : 0 < h.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hpos)
      have h₁ := Nat.le_of_dvd h₀ (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
      have h₂ := totient_half_even h he
      exact Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← Finset.mul_sum, Nat.sum_totient]

theorem group_bound (A B : Type*) [Fintype A] [Fintype B] [Group A] [Group B]
    [IsCyclic A] [IsCyclic B] (hlt : Fintype.card A < Fintype.card B)
    (he : 2 ∣ Nat.gcd (Fintype.card A) (Fintype.card B)) :
    4*(equalOrders A B).card ≤ Fintype.card A * Fintype.card B := by
  let h := Nat.gcd (Fintype.card A) (Fintype.card B)
  have hpos : 0 < h := Nat.gcd_pos_of_pos_left _ Fintype.card_pos
  have ha : 0 < Fintype.card A := Fintype.card_pos
  obtain ⟨u,hu⟩ : h ∣ Fintype.card A := Nat.gcd_dvd_left _ _
  obtain ⟨v,hv⟩ : h ∣ Fintype.card B := Nat.gcd_dvd_right _ _
  have hprod : 0 < h ∧ 0 < u := by simpa [hu] using ha
  have huz : 0 < u := hprod.2
  have huv : u < v := by
    by_contra! notlt
    have := Nat.mul_le_mul_left h notlt
    omega
  have more : 2 ≤ v := by omega
  have pair : 2 ≤ u*v := by simpa using Nat.mul_le_mul (show 1 ≤ u from huz) more
  have upper : 2*(h*h) ≤ (h*u)*(h*v) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_left (h*h) pair
  have lower := common_count_bound hpos.ne' he
  rw [exact_census]
  change 4*(∑ d ∈ h.divisors, d.totient*d.totient) ≤ _
  calc
    _ ≤ 2*(h*h) := by omega
    _ ≤ _ := by simpa only [← hu, ← hv] using upper

theorem prime_units_bound (p q : Nat) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp2 : 2 < p) (hlt : p < q) :
    4*(equalOrders (ZMod p)ˣ (ZMod q)ˣ).card ≤ (p-1)*(q-1) := by
  have cp : Fintype.card (ZMod p)ˣ = p-1 := by rw [ZMod.card_units_eq_totient,Nat.totient_prime hp.out]
  have cq : Fintype.card (ZMod q)ˣ = q-1 := by rw [ZMod.card_units_eq_totient,Nat.totient_prime hq.out]
  have factor_two {r : Nat} (hr : r.Prime) (h₂ : 2 < r) : 2 ∣ r-1 := by
    obtain ⟨k,hk⟩ := hr.odd_of_ne_two (by omega)
    exact ⟨k,by omega⟩
  rw [← cp, ← cq]
  apply group_bound
  · rw [cp,cq]; omega
  · rw [cp,cq]; exact Nat.dvd_gcd (factor_two hp.out hp2) (factor_two hq.out (by omega))

theorem prime_window_iff (p q : Nat) [hp : Fact p.Prime] [Fact q.Prime]
    (hlt : p < q) (x : (ZMod p)ˣ) (y : (ZMod q)ˣ) :
    (∃ e, 0 < e ∧ e ≤ Nat.sqrt (p*q) ∧
      ((x^e = 1 ∧ y^e ≠ 1) ∨ (y^e = 1 ∧ x^e ≠ 1))) ↔ orderOf x ≠ orderOf y := by
  have cardP : Fintype.card (ZMod p)ˣ = p-1 := by rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have ordP := Nat.le_of_dvd (Fintype.card_pos (α := (ZMod p)ˣ)) (orderOf_dvd_card (x := x))
  rw [cardP] at ordP
  have size : p ≤ Nat.sqrt (p*q) := Nat.le_sqrt.mpr (Nat.mul_le_mul_left p (Nat.le_of_lt hlt))
  have bound : min (orderOf x) (orderOf y) ≤ Nat.sqrt (p*q) :=
    Nat.le_trans (Nat.min_le_left _ _) (by omega)
  constructor
  · rintro ⟨e,_,_,hit⟩ eq
    rcases hit with ⟨h,g⟩ | ⟨h,g⟩
    · exact g (orderOf_dvd_iff_pow_eq_one.mp (eq ▸ orderOf_dvd_iff_pow_eq_one.mpr h))
    · exact g (orderOf_dvd_iff_pow_eq_one.mp (eq.symm ▸ orderOf_dvd_iff_pow_eq_one.mpr h))
  · intro ne
    by_cases lo : orderOf x < orderOf y
    · rw [Nat.min_eq_left (Nat.le_of_lt lo)] at bound
      exact ⟨orderOf x,orderOf_pos x,bound, Or.inl ⟨pow_orderOf_eq_one x,
        fun hd => (Nat.not_le_of_lt lo) (Nat.le_of_dvd (orderOf_pos x) (orderOf_dvd_iff_pow_eq_one.mpr hd))⟩⟩
    · have lo' : orderOf y < orderOf x := by omega
      rw [Nat.min_eq_right (Nat.le_of_lt lo')] at bound
      exact ⟨orderOf y,orderOf_pos y,bound, Or.inr ⟨pow_orderOf_eq_one y,
        fun hd => (Nat.not_le_of_lt lo') (Nat.le_of_dvd (orderOf_pos y) (orderOf_dvd_iff_pow_eq_one.mpr hd))⟩⟩

end OrderGroups

namespace OrderGlobal
open Finset

noncomputable def splitUnits (p q : Nat) (cop : Nat.Coprime p q) :
    (ZMod (p*q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder cop).toMulEquiv).trans MulEquiv.prodUnits

noncomputable def failureSet (p q : Nat) [Fact p.Prime] [Fact q.Prime] (cop : Nat.Coprime p q) :
    Finset (ZMod (p*q))ˣ :=
  (OrderGroups.equalOrders (ZMod p)ˣ (ZMod q)ˣ).map (splitUnits p q cop).symm.toEquiv.toEmbedding

theorem global_bound (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hp2 : 2<p) (hlt : p<q) (cop : Nat.Coprime p q) :
    4*(failureSet p q cop).card ≤ (p-1)*(q-1) := by
  rw [failureSet, Finset.card_map]
  exact OrderGroups.prime_units_bound p q hp2 hlt

theorem fails_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hlt : p<q) (cop : Nat.Coprime p q) (x : (ZMod (p*q))ˣ) :
    x ∈ failureSet p q cop ↔ ¬ ∃ e, 0<e ∧ e≤Nat.sqrt (p*q) ∧
      (((splitUnits p q cop x).1^e=1 ∧ (splitUnits p q cop x).2^e≠1) ∨
       ((splitUnits p q cop x).2^e=1 ∧ (splitUnits p q cop x).1^e≠1)) := by
  rw [OrderGroups.prime_window_iff p q hlt]
  simp only [failureSet, Finset.mem_map_equiv, OrderGroups.equalOrders, Finset.mem_filter,
    Finset.mem_univ, true_and, not_not]
  rfl

end OrderGlobal

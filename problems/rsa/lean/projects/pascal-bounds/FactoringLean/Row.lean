module

public import FactoringLean.Pascal
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Coprime.Lemmas

public section

namespace FactoringLean.Row
open Finset

@[expose] def support (N : ℕ) : Finset ℕ := (range (N+1)).filter fun j => ¬ N ∣ N.choose j

private theorem choose_unit {r n i : ℕ} (hr : r.Prime) (hn : n<r) (hi : i≤n) :
    ¬ r ∣ n.choose i := by
  intro h
  have hfac := Nat.choose_mul_factorial_mul_factorial hi
  have hd : n.choose i ∣ n.factorial := ⟨i.factorial*(n-i).factorial, by rw [← hfac]; ring⟩
  exact (not_le.mpr hn) (hr.dvd_factorial.mp (h.trans hd))

private theorem divides_iff {k a b : ℕ} (h : a ≡ b [MOD k]) : k ∣ a ↔ k ∣ b := by
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [show a%k=b%k from h]

private theorem samePrime {p q i : ℕ} (hp : p.Prime) :
    (p*q).choose (p*i) ≡ q.choose i [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact Choose.choose_mul_mul_modEq_choose_nat

private theorem otherPrime {p q i : ℕ} (hq : q.Prime) (hlt : q<p) (hb : p<2*q) (hi : i<p) :
    (¬ q ∣ p.choose i) ↔ i≤p-q ∨ q ≤ i := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hqpos := hq.pos
  have hr : p-q<q := by omega
  have hmod : p%q=p-q := by
    conv_lhs => rw [show p = (p-q)+q by omega]
    simp [Nat.mod_eq_of_lt hr]
  have hdiv : p/q=1 := (Nat.div_eq_iff hqpos).2 ⟨by omega,by omega⟩
  have he := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := q) (n := p) (k := i)
  rw [hmod,hdiv] at he
  rw [divides_iff he]
  by_cases h : i<q
  · simp only [Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,Nat.choose_zero_right,Nat.mul_one,
      not_le.mpr h,or_false]
    by_cases hs : i≤p-q
    · exact iff_of_true (choose_unit hq hr hs) hs
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hs),hs]
  · have hm : i%q=i-q := by
      conv_lhs => rw [show i=(i-q)+q by omega]
      simp [Nat.mod_eq_of_lt (show i-q<q by omega)]
    have hd : i/q=1 := (Nat.div_eq_iff hqpos).2 ⟨by omega,by omega⟩
    simp only [hm,hd,Nat.choose_self,Nat.mul_one,le_of_not_gt h,or_true,iff_true]
    exact choose_unit hq hr (by omega)

private theorem q_interior {p q i : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q<p)
    (hb : p<2*q) (hi : 0 < i) (hip : i<p) :
    (¬ (p*q) ∣ (p*q).choose (q*i)) ↔ i≤p-q ∨ q ≤ i := by
  have hc := (Nat.coprime_primes hp hq).2 hlt.ne.symm
  have hnq := hp.not_dvd_mul (fun h => (not_le.mpr hlt) (Nat.le_of_dvd hq.pos h))
    (fun h => (not_le.mpr hip) (Nat.le_of_dvd hi h))
  have hpd := Nat.modEq_zero_iff_dvd.mp (prime_vanishes hp (dvd_mul_right p q) hnq)
  have hcrt : (p*q) ∣ (p*q).choose (q*i) ↔ q ∣ (p*q).choose (q*i) :=
    ⟨fun h => (dvd_mul_left q p).trans h, fun h => hc.mul_dvd_of_dvd_of_dvd hpd h⟩
  rw [hcrt]
  have hqeq := samePrime (q := p) (i := i) hq
  rw [Nat.mul_comm q p] at hqeq
  rw [divides_iff hqeq,otherPrime hq hlt hb hip]

/-- Complete support, including endpoints. The two interior blocks for q have equal lengths. -/
theorem support_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q<p) (hb : p<2*q) :
    support (p*q) = ((range (q+1)).image (p*·)) ∪
      (((Icc 1 (p-q)) ∪ (Ico q p)).image (q*·)) := by
  ext j
  simp only [support,mem_filter,mem_range,mem_union,mem_image,mem_Icc,mem_Ico]
  constructor
  · rintro ⟨hj,hn⟩
    by_cases hd : p ∣ j
    · obtain ⟨i,rfl⟩ := hd
      exact Or.inl ⟨i, by have := (Nat.mul_le_mul_left_iff hp.pos).1 (show p*i≤p*q by omega); omega,rfl⟩
    · have hdq : q ∣ j := by
        by_contra hdq
        exact hn (((Nat.coprime_primes hp hq).2 hlt.ne.symm).mul_dvd_of_dvd_of_dvd
          (Nat.modEq_zero_iff_dvd.mp (prime_vanishes hp (dvd_mul_right p q) hd))
          (Nat.modEq_zero_iff_dvd.mp (prime_vanishes hq (dvd_mul_left q p) hdq)))
      obtain ⟨i,rfl⟩ := hdq
      have hi : 0 < i := by by_contra! he; simp [Nat.le_zero.mp he] at hd
      have hle : i≤p := (Nat.mul_le_mul_left_iff hq.pos).1 (by simpa [Nat.mul_comm p q] using Nat.le_of_lt_succ hj)
      have hip : i<p := lt_of_le_of_ne hle (fun he => hd (he ▸ dvd_mul_left p q))
      rcases (q_interior hp hq hlt hb hi hip).mp hn with h|h
      · exact Or.inr ⟨i,Or.inl ⟨hi,h⟩,rfl⟩
      · exact Or.inr ⟨i,Or.inr ⟨h,hip⟩,rfl⟩
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · have hle : i≤q := by omega
      have hc := choose_unit hp hlt hle
      exact ⟨Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hle),fun h =>
        hc ((divides_iff (samePrime (q := q) (i := i) hp)).1 ((dvd_mul_right p q).trans h))⟩
    · have hqpos := hq.pos
      have hpos : 0 < i := by rcases hi with h|h <;> omega
      have hip : i<p := by rcases hi with h|h <;> omega
      refine ⟨Nat.lt_succ_of_le (by simpa [Nat.mul_comm p q] using Nat.mul_le_mul_left q hip.le),
        (q_interior hp hq hlt hb hpos hip).2 ?_⟩
      rcases hi with h|h
      · exact Or.inl h.2
      · exact Or.inr h.1

theorem support_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q<p) (hb : p<2*q) :
    (support (p*q)).card = 2*p-q+1 := by
  rw [support_eq hp hq hlt hb]
  have hqpos := hq.pos
  have hdis : Disjoint ((range (q+1)).image (p*·))
      (((Icc 1 (p-q)) ∪ (Ico q p)).image (q*·)) := by
    apply Finset.disjoint_left.mpr
    intro j h₁ h₂
    obtain ⟨a,_,ha⟩ := mem_image.mp h₁
    obtain ⟨b,hb',hbq⟩ := mem_image.mp h₂
    have hbpos : 0<b := by simp only [mem_union,mem_Icc,mem_Ico] at hb'; rcases hb' with h|h <;> omega
    have hbLt : b<p := by simp only [mem_union,mem_Icc,mem_Ico] at hb'; rcases hb' with h|h <;> omega
    have hpb : p ∣ q*b := hbq.trans ha.symm ▸ dvd_mul_right p a
    exact hp.not_dvd_mul (fun h => (not_le.mpr hlt) (Nat.le_of_dvd hq.pos h))
      (fun h => (not_le.mpr hbLt) (Nat.le_of_dvd hbpos h)) hpb
  have hdi : Disjoint (Icc 1 (p-q)) (Ico q p) := by
    apply Finset.disjoint_left.mpr
    intro i h₁ h₂
    have := (mem_Icc.mp h₁).2
    have := (mem_Ico.mp h₂).1
    omega
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h),
    Finset.card_union_of_disjoint hdi]
  simp only [card_range,Nat.card_Icc,Nat.card_Ico]
  omega

/-- For any even W, roots of 2x²+(1-W)x-N modulo 2^s are unique if they exist. -/
theorem residue_unique {W N x y : ℤ} (hW : Even W) (s : ℕ)
    (hx : (2:ℤ)^s ∣ 2*x^2+(1-W)*x-N) (hy : (2:ℤ)^s ∣ 2*y^2+(1-W)*y-N) :
    x ≡ y [ZMOD (2:ℤ)^s] := by
  obtain ⟨w,hw⟩ := hW
  have hc : IsCoprime (2:ℤ) (2*(x+y)+1-W) := ⟨w-x-y,1,by rw [hw]; ring⟩
  have hprod : (2:ℤ)^s ∣ (y-x)*(2*(x+y)+1-W) := by
    convert dvd_sub hy hx using 1; ring
  exact Int.modEq_iff_dvd.mpr (hc.pow_left.dvd_of_dvd_mul_right hprod)

theorem factor_is_root {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q<p) (hb : p<2*q) :
    let W : ℤ := (support (p*q)).card
    2*(p:ℤ)^2+(1-W)*p-(p*q:ℤ)=0 := by
  dsimp only
  rw [support_count hp hq hlt hb]
  push_cast [Nat.cast_sub (show q≤2*p by omega)]
  ring

end FactoringLean.Row

import FactoringLean.Window
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic

namespace FactoringLean.Lehman

private theorem scaled_iff (p q Q c d s : ℕ) :
    PairOK p q Q (s*c) (s*d) ↔ 0 < s^2*(c*d) ∧ s^2*(c*d) ≤ 2*Q^2 ∧
    (16 : ℤ)*(Q+1 : ℤ)^4*(c*d : ℤ)*(c*q-d*p : ℤ)^2*(s : ℤ)^4 ≤
      (p*q : ℤ)*(16*(Q+1 : ℤ)^2*(c*d : ℤ)*(s : ℤ)^2+1) := by
  rw [pair_iff]
  push_cast
  ring_nf

private theorem scale_ineq {A B N s t : ℤ} (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hs : 0 < s) (hst : s ≤ t) (ht : A*t^4 ≤ N*(B*t^2+1)) :
    A*s^4 ≤ N*(B*s^2+1) := by
  have h2 := pow_le_pow_left₀ hs.le hst 2
  have h4 := pow_le_pow_left₀ hs.le hst 4
  have hcross : s^4*t^2 ≤ s^2*t^4 := by
    nlinarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ s^2*t^2 by positivity)]
  have hbr : (B*t^2+1)*s^4 ≤ (B*s^2+1)*t^4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hcross hB,h4]
  have hfinal : (A*s^4)*t^4 ≤ (N*(B*s^2+1))*t^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ s^4 by positivity),
      mul_le_mul_of_nonneg_left hbr hN]
  have htpos : 0 < t := by omega
  exact le_of_mul_le_mul_right hfinal (by positivity)

/-- The successful dilations on a ray are an initial segment. -/
theorem scale_down {p q Q c d s t : ℕ} (hs : 0 < s) (hst : s ≤ t)
    (h : PairOK p q Q (t*c) (t*d)) : PairOK p q Q (s*c) (s*d) := by
  obtain ⟨hpos,hdom,ht⟩ := (scaled_iff ..).1 h
  have hcd : 0 < c*d := by by_contra! hz; rw [Nat.le_zero.mp hz,mul_zero] at hpos; omega
  exact (scaled_iff ..).2 ⟨Nat.mul_pos (by positivity) hcd,
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hst 2)) hdom,
    scale_ineq (by positivity) (by positivity) (by exact_mod_cast hs) (by exact_mod_cast hst) ht⟩

private def color (a b : ZMod 3) : Fin 4 :=
  if b = 0 then 3 else ⟨(a*b).val, Nat.lt_trans (ZMod.val_lt (a*b)) (by decide)⟩

private theorem color_spec : ∀ a b c d : ZMod 3, color a b = color c d → a*d=c*b := by decide

def tag (z : ℕ × ℕ) : Fin 4 := color (z.1 : ZMod 3) (z.2 : ZMod 3)

private theorem components {p q Q a b : ℕ} (h : PairOK p q Q a b) :
    0 < a ∧ 0 < b ∧ a ≤ 2*Q^2 ∧ b ≤ 2*Q^2 := by
  have hab := h.1
  have hdom := h.2.1
  have ha : 0 < a := Nat.pos_of_ne_zero fun he => by rw [he,zero_mul] at hab; omega
  have hb : 0 < b := Nat.pos_of_ne_zero fun he => by rw [he,mul_zero] at hab; omega
  exact ⟨ha,hb,(Nat.le_mul_of_pos_right _ hb).trans hdom,(Nat.le_mul_of_pos_left _ ha).trans hdom⟩

/-- Finite reference set. Its definition uses the factors. -/
noncomputable def primitives (p q Q : ℕ) : Finset (ℕ × ℕ) := by
  classical
  let R := Finset.range (2*Q^2+1)
  exact (R ×ˢ R).filter fun z => z.1.Coprime z.2 ∧ PairOK p q Q z.1 z.2

theorem mem_primitives {p q Q a b : ℕ} : (a,b) ∈ primitives p q Q ↔
    a.Coprime b ∧ PairOK p q Q a b := by
  classical
  simp only [primitives,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨⟨by have := (components h.2).2.2.1; omega,
    by have := (components h.2).2.2.2; omega⟩,h⟩⟩

theorem tag_inj {p q Q : ℕ} (hp : 0 < p) (hq : 0 < q) (hQ : 0 < Q) :
    Set.InjOn tag (primitives p q Q : Set (ℕ×ℕ)) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  obtain ⟨hab₁,hab₂⟩ := mem_primitives.mp hab
  obtain ⟨hcd₁,hcd₂⟩ := mem_primitives.mp hcd
  have hm : a*d ≡ c*b [MOD 3] := (ZMod.natCast_eq_natCast_iff ..).1 (by
    simpa only [Nat.cast_mul] using color_spec (a : ZMod 3) (b : ZMod 3) (c : ZMod 3) (d : ZMod 3) he)
  have hdet : |((a*d : ℕ) : ℤ)-((c*b : ℕ) : ℤ)| < 3 := by
    simpa only [Nat.cast_mul] using determinant_lt_three hp hq hQ hab₂ hcd₂
  change (a*d)%3=(c*b)%3 at hm
  have hbounds := abs_lt.mp hdet
  have hline : a*d=c*b := by omega
  have ha : a ∣ c := hab₁.dvd_of_dvd_mul_right (hline ▸ dvd_mul_right a d : a ∣ c*b)
  have hc : c ∣ a := hcd₁.dvd_of_dvd_mul_right (hline.symm ▸ dvd_mul_right c b : c ∣ a*d)
  have heq := Nat.dvd_antisymm ha hc
  subst c
  have heq := Nat.eq_of_mul_eq_mul_left (components hab₂).1 hline
  exact Prod.ext rfl heq.symm

theorem at_most_four {p q Q : ℕ} (hp : 0<p) (hq : 0<q) (hQ : 0<Q) :
    (primitives p q Q).card ≤ 4 := by
  rw [← Finset.card_image_of_injOn (tag_inj hp hq hQ)]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)

noncomputable def extent (p q Q : ℕ) (z : ℕ×ℕ) : ℕ := by
  classical exact Nat.findGreatest (fun t => PairOK p q Q (t*z.1) (t*z.2)) (2*Q^2)

/-- All and only public hits form at most four finite lists of square multiples. -/
theorem four_families {p q Q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hQ : 0<Q) (hsize : (2*Q)^6 ≤ p*q) :
    (primitives p q Q).card ≤ 4 ∧ ∀ k, Hit (p*q) Q k ↔
      ∃ z ∈ primitives p q Q, ∃ t : ℕ, 0<t ∧ t ≤ extent p q Q z ∧ k=z.1*z.2*t^2 := by
  classical
  refine ⟨at_most_four hp.pos hq.pos hQ, fun k => ?_⟩
  rw [hit_iff_pair hp hq hne hQ hsize]
  constructor
  · rintro ⟨c,d,he,h⟩
    obtain ⟨hc,hd,hle,_⟩ := components h
    let t := c.gcd d
    let a := c/t
    let b := d/t
    have ht : 0<t := Nat.gcd_pos_of_pos_left d hc
    have hta : t*a=c := Nat.mul_div_cancel' (Nat.gcd_dvd_left c d)
    have htb : t*b=d := Nat.mul_div_cancel' (Nat.gcd_dvd_right c d)
    have htOK : PairOK p q Q (t*a) (t*b) := by rwa [hta,htb]
    have hbase := scale_down (by decide : 0<1) ht htOK
    have hcop := Nat.coprime_div_gcd_div_gcd ht
    have hmem : (a,b) ∈ primitives p q Q := mem_primitives.mpr ⟨hcop,by simpa using hbase⟩
    have hbound := (Nat.le_of_dvd hc (Nat.gcd_dvd_left c d)).trans hle
    have hex : t ≤ extent p q Q (a,b) := Nat.le_findGreatest hbound htOK
    refine ⟨(a,b),hmem,t,ht,hex,?_⟩
    change k=a*b*t^2
    rw [← he,← hta,← htb]
    ring
  · rintro ⟨⟨a,b⟩,hm,t,ht,hle,he⟩
    let T := extent p q Q (a,b)
    have hT : T ≠ 0 := by change t ≤ T at hle; omega
    have hOK : PairOK p q Q (T*a) (T*b) :=
      Nat.findGreatest_of_ne_zero (P := fun j => PairOK p q Q (j*a) (j*b)) rfl hT
    refine ⟨t*a,t*b,?_,scale_down ht hle hOK⟩
    change k=a*b*t^2 at he
    rw [he]; ring

end FactoringLean.Lehman

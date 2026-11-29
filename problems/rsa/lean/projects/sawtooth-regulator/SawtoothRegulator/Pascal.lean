module

public import SawtoothRegulator.Moments
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace SawtoothRegulator.Pascal

def signedBinom (N t : ℕ) : ZMod N := (-1)^t*((N-1).choose t : ℕ)

theorem coeff_at_prime {r s t : ℕ} (hr : r.Prime) (ht : 0<t) (limit : t<2*r) :
    (r*s).choose t ≡ (if t=r then s else 0) [MOD r] := by
  let _ : Fact r.Prime := ⟨hr⟩
  by_cases h : t=r
  · subst t; rw [if_pos rfl]
    simpa only [Nat.mul_one,Nat.choose_one_right] using
      (Choose.choose_mul_mul_modEq_choose_nat (p := r) (a := s) (b := 1))
  · rw [if_neg h]
    have nd : ¬r∣t := by
      rintro ⟨k, rfl⟩
      rcases k with _|k
      · simp at ht
      rcases k with _|k
      · simp at h
      · have := Nat.mul_le_mul_left r (show 2≤k+2 by omega)
        exact (not_le.mpr limit) (by simpa [Nat.mul_comm 2 r,Nat.add_assoc] using this)
    have low : 0<t%r := Nat.pos_of_ne_zero (fun z => nd (Nat.dvd_iff_mod_eq_zero.mpr z))
    simpa only [Nat.mod_eq_zero_of_dvd (dvd_mul_right r s),Nat.choose_eq_zero_of_lt low,zero_mul] using
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := r) (n := r*s) (k := t))

theorem row {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : q<p)
    (ht : 0<t) (cap : t<2*q) :
    ((p*q).choose t : ZMod (p*q)) =
      if t=q then (p : ZMod (p*q)) else if t=p then (q : ZMod (p*q)) else 0 := by
  have P := coeff_at_prime (s:=q) hp ht (show t<2*p by omega)
  have Q := coeff_at_prime (s:=p) hq ht cap
  rw [Nat.mul_comm q p] at Q
  have cop := (Nat.coprime_primes hp hq).2 (by omega)
  by_cases tq : t=q
  · have tp : t≠p := by omega
    simp only [tq,ite_true] at Q ⊢
    simp only [tp,ite_false] at P
    rw [tq] at P
    apply (ZMod.natCast_eq_natCast_iff ..).2
    exact (Nat.modEq_and_modEq_iff_modEq_mul cop).1
      ⟨P.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).symm,Q⟩
  · simp only [tq,ite_false] at Q ⊢
    by_cases tp : t=p
    · simp only [tp,ite_true] at P ⊢
      rw [tp] at Q
      apply (ZMod.natCast_eq_natCast_iff ..).2
      exact (Nat.modEq_and_modEq_iff_modEq_mul cop).1
        ⟨P,Q.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).symm⟩
    · simp only [tp,ite_false] at P ⊢
      rw [← Nat.cast_zero,ZMod.natCast_eq_natCast_iff]
      exact (Nat.modEq_and_modEq_iff_modEq_mul cop).1 ⟨P,Q⟩

theorem increment {N : ℕ} (pos : 0<N) (t : ℕ) :
    signedBinom N (t+1) = signedBinom N t+(-1:ZMod N)^(t+1)*(N.choose (t+1) : ℕ) := by
  have h : N.choose (t+1)=(N-1).choose t+(N-1).choose (t+1) := by
    conv_lhs => rw [show N=(N-1)+1 by omega]
    exact Nat.choose_succ_succ _ _
  rw [h]; simp only [signedBinom,pow_succ,Nat.cast_add]; ring

theorem three_plateaus {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (q2 : 2<q)
    (pq : q<p) (t : ℕ) (cap : t<2*q) :
    signedBinom (p*q) t =
      if t<q then 1 else if t<p then 1-(p:ZMod (p*q)) else 1-p-q := by
  induction t with
  | zero => simp [signedBinom,hq.pos]
  | succ t ih =>
    rw [increment (Nat.mul_pos hp.pos hq.pos),ih (by omega),row hp hq pq (by omega) cap]
    by_cases tq : t+1=q
    · have sign : (-1:ZMod (p*q))^(t+1) = -1 := by rw [tq]; exact (hq.odd_of_ne_two (by omega)).neg_one_pow
      simp [tq,show t<q by omega,show ¬q<q by omega,pq] at sign ⊢
      rw [sign]; ring
    · by_cases tp : t+1=p
      · have sign : (-1:ZMod (p*q))^(t+1) = -1 := by rw [tp]; exact (hp.odd_of_ne_two (by omega)).neg_one_pow
        simp [tp,pq.ne',show ¬p<q by omega,show ¬t<q by omega,show t<p by omega] at sign ⊢
        rw [sign]; ring
      · have eq₁ : (t+1<q) ↔ t<q := by omega
        have eq₂ : (t+1<p) ↔ t<p := by omega
        simp [tq,tp,eq₁,eq₂]

end SawtoothRegulator.Pascal


import FactoringLean.Pascal
import FactoringLean.Row

namespace FactoringLean.Bridge

private theorem at_larger_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) :
    ((p*q).choose p : ZMod (p*q)) = (q : ZMod (p*q)) := by
  apply (ZMod.natCast_eq_natCast_iff ..).2
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).2 hqp.ne.symm)).1
  constructor
  · let _ : Fact p.Prime := ⟨hp⟩
    simpa only [Nat.mul_one,Nat.choose_one_right,Nat.mul_comm p q] using
      (Choose.choose_mul_mul_modEq_choose_nat (p:=p) (a:=q) (b:=1))
  · have hnq : ¬ q ∣ p := fun h => hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
    exact (prime_vanishes hq (dvd_mul_left q p) hnq).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).symm

private theorem between_multiples {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (hpt : p<t) (ht : t<2*q) : ((p*q).choose t : ZMod (p*q)) = 0 := by
  rw [← Nat.cast_zero,ZMod.natCast_eq_natCast_iff]
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).2 hqp.ne.symm)).1
    ⟨prime_vanishes hp (dvd_mul_right p q) (no_second_multiple (by omega) (by omega) (by omega)),
     prime_vanishes hq (dvd_mul_left q p) (no_second_multiple (by omega) ht (by omega))⟩

/-- The second jump in the signed prefix includes both prime positions. -/
theorem second_plateau {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : 2<q) (hqp : q<p)
    (t : ℕ) (hpt : p≤t) (ht : t<2*q) :
    signedBinom (p*q) t = 1-(p : ZMod (p*q))-q := by
  induction t with
  | zero => omega
  | succ i ih =>
    rw [prefix_step (Nat.mul_pos hp.pos hq.pos)]
    by_cases he : i+1=p
    · have hi := signed_step hp hq hq2 hqp i (by omega) (by omega)
      rw [hi,ite_eq_right (by omega),he,at_larger_prime hp hq hqp,
        (hp.odd_of_ne_two (by omega)).neg_one_pow]
      ring
    · rw [ih (by omega) (by omega),between_multiples hp hq hqp (by omega) ht]
      ring

/-- One specified public index reads the exact sum for all balanced odd semiprimes. -/
theorem public_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : 2<q)
    (hqp : q<p) (hb : p<2*q) : readFactor (p*q) (2*(p*q)).sqrt=p+q := by
  have hpl : p≤(2*(p*q)).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.mul_le_mul_left p hb.le])
  have hqu : (2*(p*q)).sqrt<2*q := Nat.sqrt_lt.mpr (by nlinarith [Nat.mul_lt_mul_of_pos_right hb hq.pos])
  unfold readFactor
  rw [second_plateau hp hq hq2 hqp _ hpl hqu]
  have hv : (1-(1-(p:ZMod (p*q))-q))=((p+q:ℕ):ZMod (p*q)) := by push_cast; ring
  rw [hv,ZMod.val_natCast_of_lt]
  nlinarith [Nat.mul_le_mul_left p (show 3≤q by omega)]

/-- The small and large endpoints give two exact public coordinates for the Pascal row count. -/
theorem public_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : 2<q)
    (hqp : q<p) (hb : p<2*q) :
    (Row.support (p*q)).card =
      3*readFactor (p*q) (p*q).sqrt + 1 - readFactor (p*q) (2*(p*q)).sqrt := by
  have hs := factor_sqrt_bounds hq.pos hqp
  rw [Row.support_count hp hq hqp hb,public_sum hp hq hq2 hqp hb,
    readFactor_correct hp hq hq2 hqp hs.1 hs.2 (by omega)]
  omega

end FactoringLean.Bridge

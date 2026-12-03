import AntiprimeProbability
import Mathlib.Data.Nat.Factorization.Basic

/-! # Odd parts and two-adic depths of one positive divisor of another -/
namespace Antiprime.DyadicArithmetic

theorem parts_of_dvd {e h u s : ℕ} (hd : 2^e*h ∣ u*2^s) (hh : Odd h) (hu : Odd u) :
    h ∣ u ∧ 0 < h ∧ e ≤ s := by
  have hhu : h ∣ u*2^s := dvd_trans (dvd_mul_left h (2^e)) hd
  have hpow : 2^e ∣ u*2^s := dvd_trans (dvd_mul_right (2^e) h) hd
  have powdvd : 2^e ∣ 2^s :=
    (hu.coprime_two_left.pow_left e).dvd_of_dvd_mul_left hpow
  exact ⟨(hh.coprime_two_right.pow_right s).dvd_of_dvd_mul_right hhu,
    hh.pos,(Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp powdvd⟩

theorem exists_parts_of_dvd {g E : ℕ} (hg : 0 < g) (hE : 0 < E) (hd : g ∣ E) :
    ∃ e h u s : ℕ, g=2^e*h ∧ E=u*2^s ∧ Odd h ∧ Odd u ∧ h ∣ u ∧ 0<h ∧ e≤s := by
  obtain ⟨e,h,hh,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hg.ne'
  obtain ⟨s,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hE.ne'
  exact ⟨e,h,u,s,rfl,Nat.mul_comm ..,hh,hu,parts_of_dvd (by simpa [Nat.mul_comm] using hd) hh hu⟩

end Antiprime.DyadicArithmetic

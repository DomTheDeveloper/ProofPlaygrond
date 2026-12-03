import Init.Data.Nat.PowMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! A Pocklington certificate with individually witnessed prime powers in the known
part of a candidate's predecessor. -/

namespace Antiprime.Pocklington

/-- A composite has a prime divisor at most its square root. -/
theorem prime_of_large_common_factor {n F : ℕ} (hn : 1 < n) (hsize : n < F ^ 2)
    (hdiv : ∀ r : ℕ, r.Prime → r ∣ n → F ∣ r - 1) : n.Prime := by
  by_contra hc
  have hr := Nat.minFac_prime (by omega : n ≠ 1)
  have hF := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < n.minFac - 1)
    (hdiv n.minFac hr (Nat.minFac_dvd n))
  have hfac := Nat.minFac_sq_le_self (by omega : 0 < n) hc
  have hle : F ≤ n.minFac := by omega
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hle 2).trans hfac)) hsize

/-- The two modular checks force every prime divisor of the candidate to be
one modulo the whole indicated prime power. The cofactor is arbitrary. -/
theorem primePower_dvd_pred {n p k R a r : ℕ} (hp : p.Prime)
    (hr : r.Prime) (hrn : r ∣ n)
    (hfull : a ^ (R * p ^ (k + 1)) ≡ 1 [MOD n])
    (hshort : (a ^ (R * p ^ k) % n + n - 1).Coprime n) : p ^ (k + 1) ∣ r - 1 := by
  let : Fact r.Prime := ⟨hr⟩
  let z : ZMod r := (a : ZMod r) ^ R
  have hz : z ^ (p ^ (k + 1)) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ r).mpr (hfull.of_dvd hrn)
    simpa [z, ← pow_mul] using h
  have hz' : z ^ (p ^ k) ≠ 1 := by
    intro he
    have hmod : a ^ (R * p ^ k) ≡ 1 [MOD r] :=
      (ZMod.natCast_eq_natCast_iff _ _ r).mp (by simpa [z, ← pow_mul] using he)
    have hred := ((Nat.mod_modEq (a ^ (R * p ^ k)) n).of_dvd hrn).trans hmod
    have hdiv : n ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr hrn
    have hmod' : (a ^ (R * p ^ k) % n + n) ≡ 1 [MOD r] := by
      simpa using hred.add hdiv
    have hdvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod')
    have h1 : r ∣ 1 := hshort ▸ Nat.dvd_gcd hdvd hrn
    exact hr.not_dvd_one h1
  have horder := orderOf_dvd_of_pow_eq_one hz
  obtain ⟨j, hj, heq⟩ := (Nat.dvd_prime_pow hp).mp horder
  have hjfull : j = k + 1 := by
    by_contra h
    have hjk : j ≤ k := by omega
    exact hz' (orderOf_dvd_iff_pow_eq_one.mp (heq ▸ pow_dvd_pow p hjk))
  have hzn : z ≠ 0 := by
    intro h
    have hnz : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    rw [h, zero_pow hnz] at hz
    exact zero_ne_one hz
  simpa [heq, hjfull] using (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hzn))

/-- A Pocklington row in the usual exponents, using canonical reduced residues.
Each row certifies the full displayed divisor of the candidate's predecessor. -/
theorem witness {n p k a : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hd : p ^ (k + 1) ∣ n - 1)
    (hfull : a ^ (n - 1) % n = 1)
    (hshort : (a ^ ((n - 1) / p) % n + n - 1).Coprime n)
    {r : ℕ} (hr : r.Prime) (hrn : r ∣ n) : p ^ (k + 1) ∣ r - 1 := by
  let R := (n-1) / p ^ (k+1)
  have hR : R * p ^ (k+1) = n - 1 := Nat.div_mul_cancel hd
  have hshortExp : R * p ^ k = (n - 1) / p := by
    rw [← hR, pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ hp.pos]
  apply primePower_dvd_pred (R := R) (a := a) hp hr hrn
  · change a ^ (R * p ^ (k + 1)) % n = 1 % n
    rw [hR, Nat.mod_eq_of_lt hn]
    exact hfull
  · rwa [hshortExp]

/-- The computational form keeps intermediate residues reduced in closed
certificate checks, even when the exponents have thousands of bits. -/
theorem witness_powMod {n p k a : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hd : p ^ (k + 1) ∣ n - 1)
    (hfull : Nat.powMod a (n - 1) n = 1)
    (hshort : (Nat.powMod a ((n - 1) / p) n + n - 1).Coprime n)
    {r : ℕ} (hr : r.Prime) (hrn : r ∣ n) : p ^ (k + 1) ∣ r - 1 := by
  simp only [Nat.powMod_def] at hfull hshort
  exact witness hn hp hd hfull hshort hr hrn

/-- Pocklington's criterion. Only the distinct primes dividing the known
factor need witnesses, regardless of their multiplicities or the cofactor. -/
theorem prime_of_witnesses {n F : ℕ} (hn : 1 < n) (hF : F ∣ n - 1)
    (hsize : n < F ^ 2)
    (rows : ∀ p : ℕ, p.Prime → p ∣ F →
      ∃ a : ℕ, a ^ (n - 1) % n = 1 ∧ (a ^ ((n - 1) / p) % n + n - 1).Coprime n) :
    n.Prime := by
  apply prime_of_large_common_factor hn hsize
  intro r hr hrn
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  cases k with
  | zero => simp
  | succ k =>
    have hpd : p ∣ p ^ (k + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
    obtain ⟨a, hfull, hshort⟩ := rows p hp (hpd.trans hd)
    exact witness hn hp (hd.trans hF) hfull hshort hr hrn

end Antiprime.Pocklington

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

namespace SemiprimeProth

/-- A residue of -1 at the halfway power forces 2^(e+1) to divide
the order of the unit group modulo every prime divisor. -/
theorem primeOfWitness {n a k e : ℕ} (hn : n=k*2^(e+1)+1) (hk : 0<k)
    (hsmall : k<2^(e+1)) (cert : Nat.powMod a (k*2^e) n=n-1) : n.Prime := by
  have ht : 0<2^e := by positivity
  have hn1 : 1<n := by rw [hn,pow_succ]; nlinarith
  by_contra comp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ n := Nat.minFac_dvd n
  have h2 : p ≠ 2 := by
    intro he
    rw [he,hn,pow_succ] at hd
    obtain ⟨j,hj⟩ := hd
    rw [← Nat.mul_assoc] at hj
    omega
  have hmod : a^(k*2^e) ≡ n-1 [MOD n] := by
    change _%n = _%n
    simpa [Nat.powMod_def,Nat.mod_eq_of_lt (show n-1<n by omega)] using cert
  have hc := (ZMod.natCast_eq_natCast_iff _ _ p).2 (hmod.of_dvd hd)
  have hnzero := (ZMod.natCast_eq_zero_iff n p).2 hd
  have half : ((a:ZMod p)^k)^(2^e) = -1 := by
    rw [← pow_mul, ← Nat.cast_pow, hc, Nat.cast_sub (by omega : 1≤n), hnzero]
    simp
  have hne : (-1:ZMod p) ≠ 1 := by
    intro he
    have hz : (2:ZMod p)=0 := by linear_combination -he
    have hpd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have := Nat.le_of_dvd (by decide : 0<2) hpd
    have := hp.two_le
    omega
  have ord : orderOf ((a:ZMod p)^k) = 2^(e+1) := by
    apply orderOf_eq_prime_pow
    · rw [half]; exact hne
    · rw [pow_succ 2, pow_mul, half]; norm_num
  have nz : (a:ZMod p)^k ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity : 2^e ≠ 0)] at half
    simp at half
  have dvd := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at dvd
  have bound := Nat.le_of_dvd (show 0<p-1 by have := hp.two_le; omega) dvd
  have psq : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) comp
  have hpk : k < p := by omega
  have hp2 : 2^(e+1)<p := by omega
  nlinarith [Nat.mul_le_mul (show k+1≤p by omega) (show 2^(e+1)+1≤p by omega)]

end SemiprimeProth

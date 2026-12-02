import FactoringLean.Row

namespace FactoringLean.Row

/-- Lift one more factor bit using the Pascal row count, keeping the least residue at every step. -/
def decode (N W : ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 =>
    let x := decode N W j
    (N + (W-2*x)*x) % (2:ℤ)^(j+1)

theorem decode_exact {N W p : ℤ} (hW : Even W) (hroot : 2*p^2+(1-W)*p-N=0) (s : ℕ) :
    decode N W s = p % (2:ℤ)^s := by
  obtain ⟨w,hw⟩ := hW
  induction s with
  | zero => simp [decode]
  | succ j ih =>
    let x := decode N W j
    have hx : x ≡ p [ZMOD (2:ℤ)^j] := by
      change decode N W j % ((2:ℤ)^j) = p % ((2:ℤ)^j)
      rw [ih,Int.emod_emod]
    obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp hx
    change (N + (W-2*x)*x) % (2:ℤ)^(j+1) = p % (2:ℤ)^(j+1)
    apply Int.modEq_iff_dvd.mpr
    refine ⟨a*(w-(p+x)),?_⟩
    calc
      p-(N+(W-2*x)*x) = (p-x)*(W-2*(p+x)) := by
        nlinarith only [hroot]
      _ = _ := by rw [ha,hw,pow_succ]; ring

theorem decode_congr (N : ℤ) {W V : ℤ} (s : ℕ)
    (hc : W ≡ V [ZMOD (2:ℤ)^s]) : decode N W s = decode N V s := by
  induction s with
  | zero => rfl
  | succ j ih =>
    have hprev := ih (Int.ModEq.of_dvd (pow_dvd_pow (2:ℤ) (Nat.le_succ j)) hc)
    simp only [decode,hprev]
    exact (((hc.sub_right _).mul_right _).add_left N)

theorem decode_residue {N W p : ℤ} (hW : Even W) (hroot : 2*p^2+(1-W)*p-N=0) (s : ℕ) :
    decode N (W % (2:ℤ)^s) s = p % (2:ℤ)^s := by
  trans decode N W s
  · apply decode_congr
    exact Int.emod_emod ..
  · exact decode_exact hW hroot s

/-- On balanced odd semiprimes the low s bits of the Pascal support count determine the
low s bits of the larger prime, via a public recurrence with exactly s iterations. -/
theorem count_bits_to_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : 2<q)
    (hlt : q<p) (hb : p<2*q) (s : ℕ) :
    let W : ℤ := (support (p*q)).card
    decode (p*q : ℤ) (W % (2:ℤ)^s) s = (p:ℤ) % (2:ℤ)^s := by
  dsimp only
  apply decode_residue _ (factor_is_root hp hq hlt hb)
  rw [support_count hp hq hlt hb]
  obtain ⟨k,hk⟩ := hq.odd_of_ne_two (by omega)
  refine ⟨(p:ℤ)-k,?_⟩
  push_cast [Nat.cast_sub (show q≤2*p by omega)]
  omega

/-- From an odd candidate factor residue one can go back using its modular inverse. -/
theorem reverse_residue {N W p u : ℤ} (hroot : 2*p^2+(1-W)*p-N=0) (s : ℕ)
    (hu : p*u ≡ 1 [ZMOD (2:ℤ)^s]) : W ≡ 2*p+1-N*u [ZMOD (2:ℤ)^s] := by
  have hp : (2*p+1-W)*p=N := by nlinarith only [hroot]
  have hc : N*u ≡ 2*p+1-W [ZMOD (2:ℤ)^s] := by
    simpa only [←mul_assoc,hp,mul_one] using hu.mul_left (2*p+1-W)
  simpa only [sub_sub_cancel] using (Int.ModEq.refl (2*p+1)).sub hc.symm

theorem demo_residues : (List.range 6).map (fun s => decode 667 (36 % (2:ℤ)^s) s) =
    [0,1,1,5,13,29] := by decide +kernel

end FactoringLean.Row

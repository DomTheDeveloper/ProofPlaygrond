import Bridge.Pascal
import Bridge.Fast
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases

namespace Bridge.Fold

structure Three where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

/-- Multiplication by 1+X on the coefficient vector modulo X³-1. -/
def step (v : Three) : Three := ⟨v.a+v.c,v.b+v.a,v.c+v.b⟩
def coeff : ℕ → Three
  | 0 => ⟨1,0,0⟩
  | n+1 => step (coeff n)

def phase (n : ℕ) : Three :=
  match n%6 with
  | 0 => ⟨2,-1,-1⟩
  | 1 => ⟨1,1,-2⟩
  | 2 => ⟨-1,2,-1⟩
  | 3 => ⟨-2,1,1⟩
  | 4 => ⟨-1,-1,2⟩
  | _ => ⟨1,-2,1⟩

theorem phase_step (n : ℕ) : phase (n+1)=step (phase n) := by
  unfold phase
  rw [Nat.add_mod]
  have h := Nat.mod_lt n (by decide : 0<6)
  generalize n%6 = j at *
  interval_cases j <;> decide

/-- Exact evaluation of all three folded coefficients via a single modular power. -/
theorem three_coeff (n : ℕ) :
    3*(coeff n).a=2^n+(phase n).a ∧
    3*(coeff n).b=2^n+(phase n).b ∧
    3*(coeff n).c=2^n+(phase n).c := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [coeff,phase_step,pow_succ]
    obtain ⟨a,b,c⟩ := ih
    simp only [step]
    exact ⟨by linarith,by linarith,by linarith⟩

/-- For this prime-pair family the even-row folded numerator 2^U-1 splits the product. -/
theorem structured_fold {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (big : 3<p)
    (shape : q+3=2*p) :
    Nat.gcd (p*q) (2^((2*(p*q)).sqrt)-1) = p := by
  have hq : 4<q := by omega
  have hs : (2*(p*q)).sqrt=q+1 := by
    apply le_antisymm
    · have eqn : 2*(p*q)<(q+2)*(q+2) := by nlinarith
      have := Nat.sqrt_lt.mpr eqn
      omega
    · apply Nat.le_sqrt.mpr
      nlinarith
  rw [hs]
  have hp2 : Nat.Coprime 2 p := (pp.coprime_iff_not_dvd.mpr (by
    intro d
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega)).symm
  have hφ := Nat.ModEq.pow_card_sub_one_eq_one pp hp2
  have ha : 2^(q+1) ≡ 1 [MOD p] := by
    have he : q+1=(p-1)*2 := by omega
    rw [he,pow_mul]
    simpa using hφ.pow 2
  have hb : 2^(q+1) ≡ 4 [MOD q] := by
    have hqr : (2:ℤ)^q ≡ 2 [ZMOD (q:ℤ)] := Int.ModEq.pow_prime_eq_self pq 2
    have hqn : (2:ℕ)^q ≡ 2 [MOD q] := by
      rw [← Int.natCast_modEq_iff]
      simpa using hqr
    simpa [pow_succ] using hqn.mul_right 2
  have npc : ¬q ∣ 2^(q+1)-1 := by
    intro d
    have pos : 1≤2^(q+1) := Nat.one_le_two_pow
    have hd := (Nat.modEq_iff_dvd' pos).mpr d
    have he := hd.trans hb
    have hd₃ : q ∣ 3 := (Nat.modEq_iff_dvd' (by decide : 1≤4)).mp he
    exact (by omega : ¬q≤3) (Nat.le_of_dvd (by decide : 0<3) hd₃)
  rw [Nat.mul_comm p q]
  exact Nat.gcd_mul_of_coprime_of_dvd (pq.coprime_iff_not_dvd.mpr npc) (ha.symm.dvd')

theorem structured_algorithm {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (big : 3<p)
    (shape : q+3=2*p) : Bridge.foldCandidate (p*q) = p := by
  rw [Bridge.foldCandidate_eq _ (Nat.mul_pos pp.pos pq.pos)]
  exact structured_fold pp pq big shape

end Bridge.Fold

module

public import SawtoothRegulator.Base
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace SawtoothRegulator

theorem weighted_square (u v p q : ℤ) :
    (u*p+v*q)^2 - 4*(u*v)*(p*q) = (u*p-v*q)^2 := by ring

theorem half_square {A B u v p q : ℤ} (ha : 2*A = u*p+v*q) (hb : 2*B = u*p-v*q) :
    A^2-u*v*(p*q)=B^2 := by
  nlinarith only [weighted_square u v p q, congrArg (·^2) ha, congrArg (·^2) hb]

theorem recover_weighted_numerators {A B u v p q : ℤ}
    (ha : 2*A=u*p+v*q) (hb : 2*B=u*p-v*q) :
    A+B=u*p ∧ A-B=v*q := by omega

theorem tangent_band {u v N p K : ℤ} (hu : 0 < u) :
    u*p^2-2*K*p+v*N ≤ 0 ↔ (u*p-K)^2 ≤ K^2-u*v*N := by
  have id : (u*p-K)^2-(K^2-u*v*N)=u*(u*p^2-2*K*p+v*N) := by ring
  constructor
  · intro h; have := mul_nonpos_of_nonneg_of_nonpos hu.le h; linarith
  · intro h; by_contra! bad; have := mul_pos hu bad; linarith

theorem tangent_gap (x y : ℝ) :
    (x^2+y^2)/2-x*y = (x-y)^2/2 := by ring

theorem orbit_square {V a c e : ℤ} (h : a^2-V=4*e*c) (t : ℤ) :
    (a+2*e*t)^2-V = 4*e*(c+a*t+e*t^2) := by nlinarith only [h]

theorem valuation_level {u v p q A B m : ℤ}
    (ha : 2*A=u*p+v*q) (hb : 2*B=u*p-v*q) (hm : m ∣ B) :
    m^2 ∣ A^2-u*v*(p*q) := by
  obtain ⟨t, ht⟩ := hm
  rw [half_square ha hb, ht, mul_pow]
  exact dvd_mul_right _ _

theorem suffix_equivalence {u v p q m : ℤ} (hp : IsCoprime m p) :
    m ∣ u*p^2 - v*(p*q) ↔ m ∣ u*p - v*q := by
  have id : u*p^2 - v*(p*q)=p*(u*p-v*q) := by ring
  rw [id]
  constructor
  · exact hp.dvd_of_dvd_mul_left
  · intro h; exact dvd_mul_of_dvd_right h _

/-- Taylor's strengthened sum congruence. A unit is used only to cancel p and a.
The hypotheses on G allow substituting the greatest common divisor. -/
theorem learned_residue {u v N p q a K G x inv : ℤ}
    (Npq : N=p*q) (px : p=a+K*x) (gK : G ∣ K) (dg : G ∣ u*a^2-v*N)
    (unit : IsCoprime (K*G) (p*a)) (invOK : K*G ∣ a*inv-1) :
    K*G ∣ (u*p+v*q) - (u*a+v*N*inv) := by
  obtain ⟨j,hj⟩ := dg
  obtain ⟨k,hk⟩ := gK
  obtain ⟨i,hi⟩ := invOK
  apply unit.dvd_of_dvd_mul_left
  refine ⟨x*j + k*x^2*u*a - v*N*p*i, ?_⟩
  have identity : p*a*((u*p+v*q)-(u*a+v*N*inv)) =
      (p-a)*(u*a^2-v*N)+u*a*(p-a)^2-v*N*p*(a*inv-1) := by rw [Npq]; ring
  rw [identity, hj, hi, show p-a=K*x by omega]
  conv_lhs => pattern (K*x)^2; rw [mul_pow]
  rw [show K^2 = K*(G*k) by rw [← hk]; ring]
  ring

theorem square_roots_propagate {n u z Q Q' δ σ : ℤ}
    (step : z^2 ≡ δ*Q*Q' [ZMOD n]) (old : u^2 ≡ σ*Q [ZMOD n]) :
    (u*z)^2 ≡ (δ*σ*Q')*Q^2 [ZMOD n] := by
  rw [mul_pow]
  convert old.mul step using 1 <;> ring

theorem square_sieve_sound (s : ℤ) (m : ℕ) : IsSquare ((s^2 : ℤ) : ZMod m) := by
  exact ⟨(s : ZMod m), by push_cast; ring⟩

end SawtoothRegulator

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace FactoringLean.Lehman

/-- Squared upper edge of the unrounded window. The square-discriminant equation
supplies the lower edge. Integer arithmetic removes every rounding choice. -/
def Band (N Q k u : ℕ) : Prop :=
  0 < k ∧ k ≤ 2*Q^2 ∧
  (16 : ℤ) * (Q + 1 : ℤ)^4 * k * (u : ℤ)^2 ≤ N * (8*(Q+1 : ℤ)^2*k+1)^2

def Hit (N Q k : ℕ) : Prop := ∃ u v : ℕ, Band N Q k u ∧ u^2 = 4*k*N+v^2

def PairOK (p q Q c d : ℕ) : Prop := Band (p*q) Q (c*d) (c*q+d*p)

private theorem error_condition (N L k U E : ℤ) (hs : U^2 = 4*k*N+E^2) :
    16*L^4*k*U^2 ≤ N*(8*L^2*k+1)^2 ↔ 16*L^4*k*E^2 ≤ N*(16*L^2*k+1) := by
  rw [hs]
  constructor <;> intro h <;> nlinarith only [h]

theorem pair_iff (p q Q c d : ℕ) :
    PairOK p q Q c d ↔ 0 < c*d ∧ c*d ≤ 2*Q^2 ∧
    (16 : ℤ)*(Q+1 : ℤ)^4*(c*d : ℤ)*(c*q-d*p : ℤ)^2 ≤
      (p*q : ℤ)*(16*(Q+1 : ℤ)^2*(c*d : ℤ)+1) := by
  unfold PairOK Band
  push_cast
  rw [error_condition (p*q) (Q+1) (c*d) (c*q+d*p) (c*q-d*p) (by ring)]

/-- The discriminant condition is equivalent to two natural roots; this includes parity. -/
theorem square_iff_roots (u M : ℕ) :
    (∃ v : ℕ, u^2 = 4*M+v^2) ↔ ∃ x y : ℕ, x+y=u ∧ x*y=M := by
  constructor
  · rintro ⟨v, h⟩
    have hvu : v ≤ u := by nlinarith
    have hpar : u%2 = v%2 := by
      have hm : u^2 % 2 = v^2 % 2 := by omega
      rw [Nat.pow_mod u, Nat.pow_mod v] at hm
      have hu := Nat.mod_lt u (by decide : 0 < 2)
      have hv := Nat.mod_lt v (by decide : 0 < 2)
      rcases (show u%2=0 ∨ u%2=1 by omega) with h0|h0 <;>
        rcases (show v%2=0 ∨ v%2=1 by omega) with h1|h1 <;> simp_all
    let x := (u+v)/2
    let y := (u-v)/2
    have hsum : x+y=u := by dsimp [x,y]; omega
    have hdiff : x=y+v := by dsimp [x,y]; omega
    refine ⟨x,y,hsum,?_⟩
    rw [← hsum, hdiff] at h
    rw [hdiff]
    nlinarith only [h]
  · rintro ⟨x,y,rfl,rfl⟩
    rcases le_total x y with he|he
    · refine ⟨y-x,?_⟩; zify [he]; ring
    · refine ⟨x-y,?_⟩; zify [he]; ring

/-- Two inequalities in integer coordinates. Neither division nor a square root is used. -/
private theorem box_bounds {N Q k U E : ℤ} (hN : 0 ≤ N) (hQ : 1 ≤ Q) (hk : 1 ≤ k)
    (hdom : k ≤ 2*Q^2) (hs : U^2 = 4*k*N+E^2)
    (hu : 16*(Q+1)^4*k*U^2 ≤ N*(8*(Q+1)^2*k+1)^2) :
    16*(Q+1)^2*E^2 ≤ 17*N ∧ U^2 ≤ 8*(Q+1)^2*N := by
  let L := Q+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hL2 : 1 ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
  have hfactor : 1 ≤ L^2*k := by simpa using mul_le_mul hL2 hk (by decide : (0:ℤ) ≤ 1) (by positivity : 0 ≤ L^2)
  have herr := (error_condition N L k U E hs).1 hu
  have hco : 16*L^2*k+1 ≤ 17*(L^2*k) := by nlinarith only [hfactor]
  have hscaled : (L^2*k)*(16*L^2*E^2) ≤ (L^2*k)*(17*N) := by
    nlinarith only [herr, mul_le_mul_of_nonneg_left hco hN]
  have he : 16*L^2*E^2 ≤ 17*N := le_of_mul_le_mul_left hscaled (by omega)
  have he' : E^2 ≤ 17*N := le_trans
    (le_mul_of_one_le_left (sq_nonneg E) (show 1 ≤ 16*L^2 by omega)) he
  refine ⟨he, ?_⟩
  have hcap : 8*Q^2+17 ≤ 8*(Q+1)^2 := by nlinarith only [hQ]
  nlinarith only [hs, he', mul_le_mul_of_nonneg_right hdom hN, mul_le_mul_of_nonneg_right hcap hN]

private theorem pair_box {p q Q c d : ℕ} (hQ : 0 < Q) (h : PairOK p q Q c d) :
    16*(Q+1 : ℤ)^2*(c*q-d*p : ℤ)^2 ≤ 17*(p*q : ℤ) ∧
    (c*q+d*p : ℤ)^2 ≤ 8*(Q+1 : ℤ)^2*(p*q : ℤ) := by
  obtain ⟨hk,hdom,hu⟩ := h
  push_cast at hu
  exact box_bounds (by positivity) (by exact_mod_cast hQ) (by exact_mod_cast hk)
    (by exact_mod_cast hdom) (by ring) hu

private theorem cross_lt {N L U E : ℤ} (hN : 0 < N) (hL : 0 < L)
    (hs : U^2 ≤ 8*L^2*N) (he : 16*L^2*E^2 ≤ 17*N) : |U*E| < 3*N := by
  have hm := mul_le_mul hs he (by positivity) (by positivity)
  have hmul : L^2*(16*(U*E)^2) ≤ L^2*(136*N^2) := by nlinarith only [hm]
  have hsq : 16*(U*E)^2 ≤ 136*N^2 := le_of_mul_le_mul_left hmul (by positivity)
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (U*E - 3*N), sq_nonneg (U*E + 3*N),
    mul_self_pos.mpr (ne_of_gt hN)]

/-- Any two factor-bearing directions have determinant of absolute value at most two. -/
theorem determinant_lt_three {p q Q a b c d : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hQ : 0 < Q) (hab : PairOK p q Q a b) (hcd : PairOK p q Q c d) :
    |(a*d-c*b : ℤ)| < 3 := by
  obtain ⟨he₁,hs₁⟩ := pair_box hQ hab
  obtain ⟨he₂,hs₂⟩ := pair_box hQ hcd
  have hN : (0 : ℤ) < p*q := by positivity
  have hL : (0 : ℤ) < Q+1 := by positivity
  have h₁ := abs_lt.mp (cross_lt hN hL hs₁ he₂)
  have h₂ := abs_lt.mp (cross_lt hN hL hs₂ he₁)
  have hu : (2*(p*q : ℤ))*(a*d-c*b) < (2*(p*q : ℤ))*3 := by nlinarith only [h₂.2,h₁.1]
  have hl : (2*(p*q : ℤ))*(-3) < (2*(p*q : ℤ))*(a*d-c*b) := by nlinarith only [h₁.2,h₂.1]
  exact abs_lt.mpr ⟨lt_of_mul_lt_mul_left hl (by positivity),lt_of_mul_lt_mul_left hu (by positivity)⟩

private theorem small_sum {N Q k u v : ℕ} (hQ : 0 < Q) (hsize : (2*Q)^6 ≤ N)
    (hw : Band N Q k u) (hs : u^2=4*k*N+v^2) : u < N := by
  obtain ⟨hk,hd,hu⟩ := hw
  have hb := (box_bounds (N := (N : ℤ)) (U := (u : ℤ)) (E := (v : ℤ)) (by positivity)
    (by exact_mod_cast hQ) (by exact_mod_cast hk) (by exact_mod_cast hd) (by exact_mod_cast hs) hu).2
  have hqpow : Q^2 ≤ Q^6 := Nat.pow_le_pow_right hQ (by decide)
  have hq1 : 1 ≤ Q^2 := Nat.one_le_pow 2 _ hQ
  have hc := Nat.pow_le_pow_left (show Q+1 ≤ 2*Q by omega) 2
  have hcap : 8*(Q+1)^2 < N := by nlinarith only [hc,hq1,hqpow,hsize]
  have hN : 0 < N := by omega
  have hb' : u^2 ≤ 8*(Q+1)^2*N := by exact_mod_cast hb
  have := Nat.mul_lt_mul_of_pos_right hcap hN
  nlinarith

/-- A public hit separates the two given primes among its roots. Balance is unnecessary here. -/
theorem hit_iff_pair {p q Q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hQ : 0 < Q) (hsize : (2*Q)^6 ≤ p*q) :
    Hit (p*q) Q k ↔ ∃ c d : ℕ, c*d=k ∧ PairOK p q Q c d := by
  constructor
  · rintro ⟨u,v,hw,hs⟩
    have hsmall := small_sum hQ hsize hw hs
    obtain ⟨x,y,hsum,hprod⟩ := (square_iff_roots u (k*(p*q))).1
      ⟨v, by simpa only [mul_assoc] using hs⟩
    have hn : 0 < k*(p*q) := Nat.mul_pos hw.1 (Nat.mul_pos hp.pos hq.pos)
    have hxypos : 0 < x*y := by rwa [hprod]
    have hxpos : 0 < x := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hxypos; omega
    have hypos : 0 < y := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hxypos; omega
    have hc := (Nat.coprime_primes hp hq).2 hne
    have distinct {z : ℕ} (hz : 0 < z) (hlt : z < p*q) : ¬(p ∣ z ∧ q ∣ z) :=
      fun h => (not_le.mpr hlt) (Nat.le_of_dvd hz (hc.mul_dvd_of_dvd_of_dvd h.1 h.2))
    have hpM : p ∣ x*y := hprod ▸ (dvd_mul_of_dvd_right (dvd_mul_right p q) k)
    have hqM : q ∣ x*y := hprod ▸ (dvd_mul_of_dvd_right (dvd_mul_left q p) k)
    have get {x y : ℕ} (hx : q ∣ x) (hy : p ∣ y) (hxy : x*y=k*(p*q)) (hsu : x+y=u) :
        ∃ c d : ℕ, c*d=k ∧ PairOK p q Q c d := by
      obtain ⟨c,rfl⟩ := hx
      obtain ⟨d,rfl⟩ := hy
      have he : c*d=k := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos)
        (by calc (p*q)*(c*d) = (q*c)*(p*d) := by ring
                 _ = (p*q)*k := hxy.trans (Nat.mul_comm ..))
      refine ⟨c,d,he,?_⟩
      simpa only [PairOK, he,Nat.mul_comm c q,Nat.mul_comm d p,hsu] using hw
    rcases hp.dvd_mul.mp hpM with hpx | hpy
    · have hqy := (hq.dvd_mul.mp hqM).resolve_left (fun hqx => distinct hxpos (by omega) ⟨hpx,hqx⟩)
      exact get hqy hpx (by simpa [mul_comm y x] using hprod) (by simpa [add_comm y x] using hsum)
    · have hqx := (hq.dvd_mul.mp hqM).resolve_right (fun hqy => distinct hypos (by omega) ⟨hpy,hqy⟩)
      exact get hqx hpy hprod hsum
  · rintro ⟨c,d,rfl,h⟩
    obtain ⟨v,hv⟩ := (square_iff_roots (c*q+d*p) ((c*d)*(p*q))).2 ⟨c*q,d*p,rfl,by ring⟩
    exact ⟨_,v,h,by simpa only [mul_assoc] using hv⟩

end FactoringLean.Lehman

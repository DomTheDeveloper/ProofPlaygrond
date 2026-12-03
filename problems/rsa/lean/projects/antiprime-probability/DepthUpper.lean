import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The uniform upper bound for the first offset in a capped multiplier search. -/

namespace Antiprime.DepthUpper

/-- A denominator and numerator with the required one-sided product cap. -/
theorem dirichlet_capped {r : ℝ} {A K : ℕ} (hr : 1 ≤ r) (hA : 0 < A)
    (hcap : (A : ℝ)^2*r ≤ K) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ a*b≤K ∧ |a*r-b| ≤ 1/((A:ℝ)+1) := by
  obtain ⟨a,ha,haA,h⟩ := Real.exists_nat_abs_mul_sub_round_le r hA
  let j : ℤ := round ((a:ℝ)*r)
  change |(a:ℝ)*r-j| ≤ 1/((A:ℝ)+1) at h
  have hA' : (0:ℝ)<A := by exact_mod_cast hA
  have hfrac : 1/((A:ℝ)+1)<1 := (div_lt_one (by positivity)).2 (by linarith)
  have ha' : (1:ℝ)≤a := by exact_mod_cast ha
  have har : (1:ℝ)≤a*r := one_le_mul_of_one_le_of_one_le ha' hr
  have hjr : (0:ℝ)<j := by linarith [(abs_le.mp h).2]
  have hj : (0:ℤ)<j := by exact_mod_cast hjr
  let b := j.toNat
  have hbint : (b:ℤ)=j := Int.toNat_of_nonneg hj.le
  have hbr : (b:ℝ)=j := by exact_mod_cast hbint
  have hb : 0<b := by omega
  rw [← hbr] at h
  have aA : (a:ℝ)≤A := by exact_mod_cast haA
  have hprod : (a:ℝ)*b ≤ (a:ℝ)^2*r + a/((A:ℝ)+1) := by
    have bound : (b:ℝ) ≤ a*r + 1/((A:ℝ)+1) := by linarith [(abs_le.mp h).1]
    calc (a:ℝ)*b ≤ a*(a*r+1/((A:ℝ)+1)) := mul_le_mul_of_nonneg_left bound (by positivity)
      _ = _ := by ring
  have hsr : (a:ℝ)^2*r ≤ (A:ℝ)^2*r :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have hsmall : (a:ℝ)/((A:ℝ)+1)<1 := (div_lt_one (by positivity)).2 (by linarith)
  have hp : ((a*b:ℕ):ℝ)<(K:ℝ)+1 := by push_cast; linarith
  have hp' : a*b<K+1 := by exact_mod_cast hp
  exact ⟨a,b,ha,hb,by omega,h⟩

/-- A Dirichlet-sized error gives the leading constant one quarter. -/
theorem offset_bound {r a b A K : ℝ} (hr : 0<r) (ha : 1≤a) (hb : 1≤b)
    (hA : 0≤A) (hK : 0<K) (hcut : K<(A+1)^2*r)
    (h : |a*r-b| ≤ 1/(A+1)) :
    (Real.sqrt (a*r)-Real.sqrt b)^2 < Real.sqrt r/(4*K*Real.sqrt (a*b)) := by
  have hden : 0<A+1 := by linarith
  have hs : (a*r-b)^2 ≤ 1/(A+1)^2 := by
    have h' := mul_self_le_mul_self (abs_nonneg (a*r-b)) h
    rw [← sq, sq_abs] at h'
    simpa only [← sq, div_pow, one_pow] using h'
  have hsmall : (a*r-b)^2*K < r := by
    calc (a*r-b)^2*K ≤ (1/(A+1)^2)*K := mul_le_mul_of_nonneg_right hs hK.le
      _ = K/(A+1)^2 := by ring
      _ < r := (div_lt_iff₀ (sq_pos_of_pos hden)).2 (by linarith)
  have hac : 0≤a*r := mul_nonneg (by linarith) hr.le
  have hbc : 0≤b := by linarith
  let u:=Real.sqrt (a*r)
  let v:=Real.sqrt b
  have h1 : u^2=a*r := Real.sq_sqrt hac
  have h2 : v^2=b := Real.sq_sqrt hbc
  have hid : (a*r-b)^2 = (u-v)^2*(u+v)^2 := by rw [← h1,←h2]; ring
  have huv : u*v=Real.sqrt r*Real.sqrt (a*b) := by
    dsimp [u,v]
    rw [← Real.sqrt_mul hac, ← Real.sqrt_mul hr.le]
    ring_nf
  have hle : 4*(u*v)≤(u+v)^2 := by nlinarith [sq_nonneg (u-v)]
  have hreal : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hsqrt : 0 < Real.sqrt (a*b) := Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))
  apply (lt_div_iff₀ (by positivity)).2
  refine lt_of_mul_lt_mul_left (a := Real.sqrt r) ?_ hreal.le
  calc Real.sqrt r * ((u-v)^2*(4*K*Real.sqrt (a*b))) = (4*(u*v))*((u-v)^2*K) := by rw [huv]; ring
    _ ≤ (u+v)^2*((u-v)^2*K) := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (a*r-b)^2*K := by rw [hid]; ring
    _ < r := hsmall
    _ = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr.le).symm

/-- For any ratio up to the integer cap, Dirichlet supplies a capped multiplier
with strict real depth below the one-quarter bound. -/
theorem normalized_upper {r : ℝ} {K : ℕ} (hr : 1≤r) (hrK : r≤K) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ a*b≤K ∧
      (Real.sqrt (a*r)-Real.sqrt b)^2 < Real.sqrt r/(4*K*Real.sqrt ((a:ℝ)*b)) := by
  have hrp : 0<r := by linarith
  have hK : (0:ℝ)<K := by linarith
  let t := (K:ℝ)/r
  have ht : 1≤t := (le_div_iff₀ hrp).2 (by simpa using hrK)
  have ht0 : 0≤t := by linarith
  let A := ⌊Real.sqrt t⌋₊
  have hA : 0<A := (Nat.one_le_floor_iff _).2 (Real.one_le_sqrt.2 ht)
  have hfloor : (A:ℝ)≤Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg _)
  have hnext : Real.sqrt t < (A:ℝ)+1 := Nat.lt_floor_add_one _
  have hsq := Real.sq_sqrt ht0
  have hleft : (A:ℝ)^2 ≤ t := by nlinarith [Real.sqrt_nonneg t]
  have hright : t < ((A:ℝ)+1)^2 := by nlinarith [Real.sqrt_nonneg t]
  have hcap : (A:ℝ)^2*r ≤ K := (le_div_iff₀ hrp).1 hleft
  have hcut : (K:ℝ) < ((A:ℝ)+1)^2*r := (div_lt_iff₀ hrp).1 hright
  obtain ⟨a,b,ha,hb,hab,h⟩ := dirichlet_capped hr hA hcap
  exact ⟨a,b,ha,hb,hab,offset_bound hrp (by exact_mod_cast ha)
    (by exact_mod_cast hb) (by positivity) hK hcut h⟩

/-- The real depth at factor coordinates p,q, including the gain sqrt(ab). -/
theorem depth_upper {p q : ℝ} {K : ℕ} (hq : 0<q) (hqp : q≤p) (hK : p/q≤K) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ a*b≤K ∧
      (Real.sqrt (a*p)-Real.sqrt (b*q))^2 <
        Real.sqrt (p*q)/(4*K*Real.sqrt ((a:ℝ)*b)) := by
  let r := p/q
  have hr : 1≤r := (le_div_iff₀ hq).2 (by simpa using hqp)
  have hpr : p=r*q := (div_mul_cancel₀ _ hq.ne').symm
  obtain ⟨a,b,ha,hb,hab,H⟩ := normalized_upper hr hK
  have h1 : Real.sqrt ((a:ℝ)*p)=Real.sqrt q*Real.sqrt ((a:ℝ)*r) := by
    rw [← Real.sqrt_mul hq.le, hpr]; ring_nf
  have h2 : Real.sqrt ((b:ℝ)*q)=Real.sqrt q*Real.sqrt b := by
    rw [← Real.sqrt_mul hq.le, mul_comm]
  have h3 : Real.sqrt (p*q)=q*Real.sqrt r := by
    rw [hpr, show r*q*q=q^2*r by ring, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.le]
  refine ⟨a,b,ha,hb,hab,?_⟩
  rw [h1,h2,h3, ←mul_sub, mul_pow, Real.sq_sqrt hq.le, mul_div_assoc]
  exact mul_lt_mul_of_pos_left H hq

/-- In particular the worst-case normalized depth is bounded by one quarter. -/
theorem quarter_bound {p q : ℝ} {K : ℕ} (hq : 0<q) (hqp : q≤p) (hK : p/q≤K) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ a*b≤K ∧
      (Real.sqrt (a*p)-Real.sqrt (b*q))^2 < Real.sqrt (p*q)/(4*K) := by
  obtain ⟨a,b,ha,hb,hm,H⟩ := depth_upper hq hqp hK
  have hr : 1≤p/q := (le_div_iff₀ hq).2 (by simpa using hqp)
  have hKpos : (0:ℝ)<K := by linarith
  have ha1 : (1:ℝ)≤a := by exact_mod_cast ha
  have hb1 : (1:ℝ)≤b := by exact_mod_cast hb
  have hroot : 1≤Real.sqrt ((a:ℝ)*b) := Real.one_le_sqrt.2
    (one_le_mul_of_one_le_of_one_le ha1 hb1)
  refine ⟨a,b,ha,hb,hm,H.trans_le ?_⟩
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
  nlinarith

end Antiprime.DepthUpper

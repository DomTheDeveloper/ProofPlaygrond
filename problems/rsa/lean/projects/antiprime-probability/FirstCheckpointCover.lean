import ScaleSelector
import Envelope
import DepthUpper

/-! Scanning a list of capped-cell endpoints at the first integer checkpoint. -/
namespace Antiprime.FirstCheckpointCover

open Antiprime.FermatWindow (ceilSqrt)
open Antiprime.WeightedFermat (step step_sound step_recovers weighted_identity)

/-- A real excess strictly smaller than one forces the integer ceiling to be
exactly the hidden weighted sum. -/
theorem center_of_excess {a b p q : ℕ} (hs : 0<a*p+b*q)
    (close : (Real.sqrt ((a:ℝ)*p)-Real.sqrt ((b:ℝ)*q))^2<1) :
    ceilSqrt (4*a*b*(p*q))=a*p+b*q := by
  have hi : 4*a*b*(p*q)≤(a*p+b*q)^2 := by
    have hh := weighted_identity a b p q
    omega
  apply (Antiprime.DoubleMidpoint.ceil_eq_iff_previous_square hs hi).mpr
  let x := Real.sqrt ((a:ℝ)*p)
  let y := Real.sqrt ((b:ℝ)*q)
  have hx : x^2=(a:ℝ)*p := Real.sq_sqrt (by positivity)
  have hy : y^2=(b:ℝ)*q := Real.sq_sqrt (by positivity)
  change (x-y)^2<1 at close
  have hs' : (1:ℝ)≤(a:ℝ)*p+b*q := by exact_mod_cast (show 1≤a*p+b*q by omega)
  have hlt : (a:ℝ)*p+b*q-1 < 2*x*y := by nlinarith
  have square := pow_lt_pow_left₀ hlt (by linarith : 0≤(a:ℝ)*p+b*q-1) (by decide : (2:ℕ)≠0)
  have ident : (2*x*y)^2=4*(a:ℝ)*b*(p*q) := by
    calc (2*x*y)^2=4*x^2*y^2 := by ring
         _ = _ := by rw [hx,hy]; ring
  rw [ident] at square
  have prev : ((a*p+b*q-1:ℕ):ℝ)=(a:ℝ)*p+b*q-1 := by
    rw [Nat.cast_sub hs]
    push_cast
    rfl
  rw [←prev] at square
  exact_mod_cast square

/-- The only inputs are N and a multiplier allocation. A useful gcd can
terminate the test before its first weighted square is inspected. -/
def probe (N : ℕ) (ray : ℕ × ℕ) : Option ℕ :=
  let (a,b) := ray
  let g := (a*b).gcd N
  if 1<g ∧ g<N then some g else step N a b (ceilSqrt (4*a*b*N))

theorem probe_sound {N a b g : ℕ} (h : probe N (a,b)=some g) : 1<g ∧ g<N ∧ g∣N := by
  unfold probe at h
  dsimp only at h
  split at h
  next hc => cases h; exact ⟨hc.1,hc.2,Nat.gcd_dvd_right ..⟩
  next => exact step_sound h

theorem probe_complete {a b p q : ℕ} (hp : 1<p) (hq : 1<q)
    (ha : 0<a) (hb : 0<b) (cap : a*b<p*q)
    (close : (Real.sqrt ((a:ℝ)*p)-Real.sqrt ((b:ℝ)*q))^2<1) :
    (probe (p*q) (a,b)).isSome := by
  have hs : 0<a*p+b*q := Nat.add_pos_left (Nat.mul_pos ha (by omega)) _
  have hc := center_of_excess hs close
  unfold probe
  dsimp only
  split
  · rfl
  next h =>
    have pos := Nat.mul_pos ha hb
    have gp := Nat.gcd_pos_of_pos_left (p*q) pos
    have gl := Nat.gcd_le_left (p*q) pos
    have cp : (a*b).Coprime (p*q) := by change (a*b).gcd (p*q)=1; omega
    have ca := cp.coprime_dvd_left (dvd_mul_right a b)
    have cb := cp.coprime_dvd_left (dvd_mul_left b a)
    rw [hc,step_recovers hp hq ca cb]
    rfl

/-- Scan the supplied list in order. No ratio or putative factor is an input. -/
def scan (N : ℕ) (rays : List (ℕ × ℕ)) : Option ℕ := rays.findSome? (probe N)

theorem scan_sound {N g : ℕ} {rays : List (ℕ × ℕ)} (hit : scan N rays=some g) :
    1<g ∧ g<N ∧ g∣N := by
  obtain ⟨⟨a,b⟩,_,res⟩ := List.exists_of_findSome?_eq_some hit
  exact probe_sound res

theorem scan_complete {a b p q : ℕ} {rays : List (ℕ × ℕ)} (hp : 1<p) (hq : 1<q)
    (ha : 0<a) (hb : 0<b) (cap : a*b<p*q) (mem : (a,b)∈rays)
    (close : (Real.sqrt ((a:ℝ)*p)-Real.sqrt ((b:ℝ)*q))^2<1) :
    ∃ g, scan (p*q) rays=some g ∧ 1<g ∧ g<p*q ∧ g∣p*q := by
  have hit : (scan (p*q) rays).isSome :=
    List.findSome?_isSome_iff.mpr ⟨(a,b),mem,probe_complete hp hq ha hb cap close⟩
  obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp hit
  exact ⟨g,hg,scan_sound hg⟩

theorem scale_excess {p q : ℝ} (hq : 0<q) (a b : ℕ) :
    (Real.sqrt ((a:ℝ)*p)-Real.sqrt ((b:ℝ)*q))^2 =
    q*(Real.sqrt ((a:ℝ)*(p/q))-Real.sqrt b)^2 := by
  have hap : (a:ℝ)*p=q*(a*(p/q)) := by field_simp
  rw [hap,Real.sqrt_mul hq.le,mul_comm (b:ℝ) q,Real.sqrt_mul hq.le,
    ←mul_sub,mul_pow,Real.sq_sqrt hq.le]

/-- At every cap with √N ≤ 4K and K < N it suffices to receive both
endpoints of the true determinant-one cell. Other rays in the supplied list
are unrestricted. The certificate does not require primality. -/
theorem cell_complete {p q K a b c d : ℕ} {rays : List (ℕ × ℕ)}
    (hp : 1<p) (hq : 1<q) (ord : q≤p) (ratioCap : (p:ℝ)/q≤K)
    (cutoff : Real.sqrt ((p:ℝ)*q)≤4*K) (capN : K<p*q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (capL : a*b≤K) (capR : c*d≤K) (det : a*d=b*c+1) (med : K<(a+c)*(b+d))
    (lo : (b:ℝ)≤a*((p:ℝ)/q)) (hi : (c:ℝ)*((p:ℝ)/q)≤d)
    (memL : (a,b)∈rays) (memR : (c,d)∈rays) :
    ∃ g, scan (p*q) rays=some g ∧ 1<g ∧ g<p*q ∧ g∣p*q := by
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have ord' : (q:ℝ)≤p := by exact_mod_cast ord
  have kpos : 0<K := (Nat.mul_pos ha hb).trans_le capL
  have kp : 0<(4:ℝ)*K := by exact_mod_cast Nat.mul_pos (by decide : 0<4) kpos
  obtain ⟨i,j,ipos,jpos,mcap,upper⟩ := Antiprime.DepthUpper.quarter_bound qp ord' ratioCap
  have small := upper.trans_le ((div_le_one kp).mpr cutoff)
  let r : ℝ := (p:ℝ)/q
  have bound := Antiprime.WeightEnvelope.cap_two_endpoints (by dsimp [r]; positivity : 0≤r)
    det med mcap ipos jpos lo hi
  rw [scale_excess qp i j] at small
  change (q:ℝ)*(Real.sqrt (i*r)-Real.sqrt j)^2<1 at small
  have Hl := Real.sqrt_le_sqrt lo
  have Hr := Real.sqrt_le_sqrt hi
  rcases le_total (Real.sqrt (a*r)-Real.sqrt b) (Real.sqrt d-Real.sqrt (c*r)) with H|H
  · rw [min_eq_left H] at bound
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr Hl) bound 2
    rw [sq_abs] at hh
    apply scan_complete hp hq ha hb (capL.trans_lt capN) memL
    rw [scale_excess qp a b]
    exact (mul_le_mul_of_nonneg_left hh qp.le).trans_lt small
  · rw [min_eq_right H] at bound
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr Hr) bound 2
    rw [sq_abs] at hh
    apply scan_complete hp hq hc hd (capR.trans_lt capN) memR
    rw [scale_excess qp c d]
    have inv : (Real.sqrt ((c:ℝ)*r)-Real.sqrt d)^2=(Real.sqrt d-Real.sqrt ((c:ℝ)*r))^2 := by ring
    change (q:ℝ)*(Real.sqrt ((c:ℝ)*r)-Real.sqrt d)^2<1
    rw [inv]
    exact (mul_le_mul_of_nonneg_left hh qp.le).trans_lt small

end Antiprime.FirstCheckpointCover

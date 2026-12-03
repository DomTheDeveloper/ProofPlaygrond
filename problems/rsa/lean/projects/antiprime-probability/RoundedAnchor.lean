import ScaleSelector
import Mathlib.Algebra.Order.Ring.Abs

/-! Choosing a multiplier by rounding a product-only estimate of the slope. -/
namespace Antiprime.RoundedAnchor

open Antiprime.FermatWindow (ceilSqrt)
open Antiprime.WeightedFermat (step step_sound step_recovers)

/-- Nearest integer to v/r, rounding an exact tie up. -/
def nearest (v r : ℕ) : ℕ := (2*v+r)/(2*r)

theorem nearest_of_close {v r b : ℕ} (hr : 0<r)
    (close : 2*|(v:ℤ)-b*r|<r) : nearest v r=b := by
  have l := neg_abs_le ((v:ℤ)-b*r)
  have h := le_abs_self ((v:ℤ)-b*r)
  have lo : b*(2*r) ≤ 2*v+r := by
    exact_mod_cast (show (b:ℤ)*(2*r) ≤ 2*v+r by nlinarith)
  have hi : 2*v+r < (b+1)*(2*r) := by
    exact_mod_cast (show 2*(v:ℤ)+r < (b+1)*(2*r) by nlinarith)
  apply Nat.le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0<2*r)).mpr hi)
  · exact (Nat.le_div_iff_mul_le (by omega : 0<2*r)).mpr lo

/-- Estimate of the unknown numerator b, assuming an anchor Q and denominator A. -/
def numerator (n Q A : ℕ) : ℕ := nearest (A*n) (Q^2)

def radius (Q A : ℕ) : ℕ := (Q/A).sqrt

theorem radius_bounds {Q A : ℕ} (ha : 0<A) (hQ : 64*A≤Q) :
    8≤radius Q A ∧ A*(radius Q A)^2≤Q ∧ 8*(A*radius Q A)≤Q := by
  let H := radius Q A
  have h8 : 8≤H := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le ha).mpr (by simpa using hQ))
  have hs : H^2*A≤Q := (Nat.le_div_iff_mul_le ha).mp (Nat.sqrt_le' (Q/A))
  have lo := Nat.mul_le_mul_left (A*H) h8
  change 8≤H ∧ A*H^2≤Q ∧ 8*(A*H)≤Q
  exact ⟨h8,by nlinarith,by nlinarith⟩

/-- Recovery of the numerator from the product in the specified anchor and
slope lane. No primality hypotheses enter the rounding calculation. -/
theorem numerator_recovers {p q Q A b : ℕ}
    (ha : 0<A) (hQ : 64*A≤Q) (hl : Q≤q) (hw : 32*A*(q-Q)≤Q)
    (hb : 4*b≤6*A) (gap : |(A:ℤ)*p-b*q|≤A*radius Q A) :
    numerator (p*q) Q A=b := by
  let H := radius Q A
  have Hr : 8*(A*H)≤Q := (radius_bounds ha hQ).2.2
  have hq : q≤2*Q := by
    have prod := Nat.mul_le_mul_right (q-Q) (show 1≤32*A by omega)
    omega
  have ia : (0:ℤ)<A := by exact_mod_cast ha
  have iQ : (0:ℤ)<Q := by exact_mod_cast (show 0<Q by omega)
  have id : (0:ℤ)≤(q:ℤ)-Q := by omega
  have iw : 32*(A:ℤ)*((q:ℤ)-Q)≤Q := by
    have := (show (32:ℤ)*A*((q-Q:ℕ):ℤ) ≤ Q by exact_mod_cast hw)
    rwa [Nat.cast_sub hl] at this
  have ib : (b:ℤ)≤2*A := by exact_mod_cast (show b≤2*A by omega)
  have iq : (q:ℤ)≤2*Q := by exact_mod_cast hq
  have ir : (8:ℤ)*(A*H)≤Q := by exact_mod_cast Hr
  have e1 : 8*(q:ℤ)*(A*H) ≤ 2*(Q:ℤ)^2 := by
    have h1 := mul_le_mul_of_nonneg_left ir (show 0≤(q:ℤ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right iq iQ.le
    nlinarith
  have e2 : 16*(b:ℤ)*((q:ℤ)-Q)*((q:ℤ)+Q) ≤ 3*(Q:ℤ)^2 := by
    have bd := mul_le_mul_of_nonneg_right ib id
    have db : 16*(b:ℤ)*((q:ℤ)-Q)≤Q := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right db (show 0≤(q:ℤ)+Q by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show (q:ℤ)+Q≤3*Q by omega) iQ.le
    nlinarith
  have iprod : |(A:ℤ)*p-b*q| * (q:ℤ)≤((A:ℤ)*H)*q :=
    mul_le_mul_of_nonneg_right gap (by positivity)
  have f : 0≤(b:ℤ)*((q:ℤ)-Q)*((q:ℤ)+Q) := by positivity
  have ident : (A:ℤ)*(p*q)-b*(Q:ℤ)^2=(A*p-b*q)*q+b*(q-Q)*(q+Q) := by ring
  have err := abs_add_le (((A:ℤ)*p-b*q)*q) ((b:ℤ)*(q-Q)*(q+Q))
  rw [←ident,abs_mul,abs_of_nonneg (show 0≤(q:ℤ) by positivity),abs_of_nonneg f] at err
  have strict : 2*|(A:ℤ)*(p*q)-b*(Q:ℤ)^2|<(Q:ℤ)^2 := by nlinarith [sq_pos_of_pos iQ]
  unfold numerator
  apply nearest_of_close (pow_pos (show 0<Q by omega) 2)
  simpa using strict

/-- The algorithm only receives the product and public anchor parameters. -/
def solve (n Q A : ℕ) : Option ℕ :=
  let b := numerator n Q A
  let g := (A*b).gcd n
  if 1<g ∧ g<n then some g else step n A b (ceilSqrt (4*A*b*n))

theorem solve_sound {n Q A g : ℕ} (hit : solve n Q A=some g) :
    1<g ∧ g<n ∧ g∣n := by
  unfold solve at hit
  dsimp only at hit
  split at hit
  next h => cases hit; exact ⟨h.1,h.2,Nat.gcd_dvd_right ..⟩
  next => exact step_sound hit

/-- Under the stated lane inequalities the single selected multiplier
returns a proper divisor. The numerator and factor heights are absent from the
arguments of the executable. -/
theorem lane {p q Q A b : ℕ} (hp : 1<p) (hq : 1<q)
    (ha : 0<A) (hQ : 64*A≤Q) (hl : Q≤q) (hw : 32*A*(q-Q)≤Q)
    (hblo : 5*A≤4*b) (hbhi : 4*b≤6*A)
    (gap : |(A:ℤ)*p-b*q|≤A*radius Q A) : (solve (p*q) Q A).isSome := by
  have selected := numerator_recovers ha hQ hl hw hbhi gap
  let H := radius Q A
  have hlo : A≤b := by omega
  have hb : 0<b := by omega
  obtain ⟨h8,hH2,hH⟩ := radius_bounds ha hQ
  change A*H^2≤Q at hH2
  change 8*(A*H)≤Q at hH
  have hHbound : H≤A*H := by simpa using Nat.mul_le_mul_right H ha
  have hsmall : A*q ≤ b*q := Nat.mul_le_mul_right q hlo
  have eabs := neg_abs_le ((A:ℤ)*p-b*q)
  have gapq : (b:ℤ)*q≤A*p+A*H := by nlinarith
  have gn : b*q≤A*(p+H) := by exact_mod_cast (show (b:ℤ)*q≤A*(p+H) by nlinarith)
  have qle : q≤p+H := Nat.le_of_mul_le_mul_left (hsmall.trans gn) ha
  have bp : b<p := by omega
  have Aq : A<q := by omega
  have magn := Nat.mul_le_mul_right A (Nat.le_of_lt bp)
  have magn' := Nat.mul_lt_mul_of_pos_left Aq (show 0<p by omega)
  have mlt : A*b<p*q := by nlinarith
  have isq : (((A:ℤ)*p-b*q)^2)≤(A:ℤ)*Q := by
    have hi : |(A:ℤ)*p-b*q| ≤ (A:ℤ)*H := gap
    have le2 : |(A:ℤ)*p-b*q|^2 ≤ ((A:ℤ)*H)^2 := by
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at le2
    have aux := Nat.mul_le_mul_left A hH2
    have elt : (A:ℤ)*(A*(H:ℤ)^2)≤(A:ℤ)*Q := by exact_mod_cast aux
    nlinarith
  have qscale := Nat.mul_le_mul_left A hl
  have leS : A*Q ≤ A*p+b*q := by omega
  have posS : 1<A*p+b*q := by nlinarith [Nat.mul_le_mul_left A hp, Nat.mul_le_mul_left b hq]
  have leZ : (A:ℤ)*Q ≤ A*p+b*q := by exact_mod_cast leS
  have posZ : (1:ℤ)<A*p+b*q := by exact_mod_cast posS
  have midpoint := (Antiprime.ScaleSelector.first_iff (Nat.zero_lt_of_lt posS)).mpr
    (show ((A:ℤ)*p-b*q)^2 < 2*(A*p+b*q)-1 by nlinarith)
  unfold solve
  dsimp only
  rw [selected]
  split
  · rfl
  next h =>
    have mpos := Nat.mul_pos ha hb
    have dg := Nat.gcd_le_left (p*q) mpos
    have dpos := Nat.gcd_pos_of_pos_left (p*q) mpos
    have cop : (A*b).Coprime (p*q) := by change (A*b).gcd (p*q)=1; omega
    have ca := cop.coprime_dvd_left (dvd_mul_right A b)
    have cb := cop.coprime_dvd_left (dvd_mul_left b A)
    rw [midpoint,step_recovers hp hq ca cb]
    rfl

/-- The anchor is a power of two at odd widths and three quarters of a power
of two at even widths, matching the integer public decoder. -/
def bitAnchor (n : ℕ) : ℕ :=
  let k := n.log2+1
  if k%2=1 then 2^((k-1)/2) else 3*2^(k/2-2)

def denominator (n : ℕ) : ℕ := 2^((bitAnchor n).log2/3)

def decode (n : ℕ) : Option ℕ := solve n (bitAnchor n) (denominator n)

theorem public_sound {n g : ℕ} (hit : decode n=some g) :
    1<g ∧ g<n ∧ g∣n := solve_sound hit

theorem public_lane {p q b : ℕ} (hp : 1<p) (hq : 1<q) :
    let Q := bitAnchor (p*q)
    let A := denominator (p*q)
    64*A≤Q → Q≤q → 32*A*(q-Q)≤Q → 5*A≤4*b → 4*b≤6*A →
    |(A:ℤ)*p-b*q|≤A*radius Q A → (decode (p*q)).isSome := by
  intro Q A hQ hl hw blo bhi gap
  exact lane hp hq (Nat.pow_pos (by decide : 0 < (2:ℕ))) hQ hl hw blo bhi gap

end Antiprime.RoundedAnchor

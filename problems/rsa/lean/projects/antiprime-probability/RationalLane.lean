import RoundedAnchor
import Mathlib.Algebra.Order.Ring.Abs

/-! Bounded-denominator reconstruction from a weighted product. -/

namespace Antiprime.RationalLane

open Antiprime.RoundedAnchor (nearest radius solve)

/-- Integer form of |N/Q²-b/a|<1/(2A²), for positive Q and a. -/
def Close (N Q A a b : ℕ) : Prop :=
  2*(A:ℤ)^2*|(a:ℤ)*N-b*Q^2| < a*(Q:ℤ)^2

instance (N Q A a b : ℕ) : Decidable (Close N Q A a b) := by unfold Close; infer_instance

/-- Cross-multiplied form of the separation bound 1/A². -/
theorem separation {A a b d c : ℕ} (ha : a≤A) (hd : d≤A) (ne : b*d≠c*a) :
    (a:ℤ)*d≤(A:ℤ)^2*|(b:ℤ)*d-c*a| := by
  have cross : (b:ℤ)*d≠c*a := by exact_mod_cast ne
  have unit : 1≤|(b:ℤ)*d-c*a| := by
    have := le_abs_self ((b:ℤ)*d-c*a)
    have := neg_abs_le ((b:ℤ)*d-c*a)
    omega
  have prod : (a:ℤ)*d≤(A:ℤ)*A := by exact_mod_cast Nat.mul_le_mul ha hd
  have scale := mul_le_mul_of_nonneg_left unit (sq_nonneg (A:ℤ))
  nlinarith

/-- Two fractions within the strict reconstruction threshold agree. -/
theorem cross_unique {N Q A a b d c : ℕ} (ha : 0<a) (hd : 0<d)
    (capA : a≤A) (capD : d≤A) (goodA : Close N Q A a b) (goodD : Close N Q A d c) :
    b*d=c*a := by
  by_contra diff
  have sep := separation capA capD diff
  let E := (a:ℤ)*N-b*(Q:ℤ)^2
  let F := (d:ℤ)*N-c*(Q:ℤ)^2
  have errA : 2*(A:ℤ)^2*|E|<a*(Q:ℤ)^2 := goodA
  have errD : 2*(A:ℤ)^2*|F|<d*(Q:ℤ)^2 := goodD
  have e1 := mul_lt_mul_of_pos_right errA (show 0<(d:ℤ) by exact_mod_cast hd)
  have e2 := mul_lt_mul_of_pos_right errD (show 0<(a:ℤ) by exact_mod_cast ha)
  have tri : |F*(a:ℤ)-E*(d:ℤ)| ≤ |F*(a:ℤ)| + |E*(d:ℤ)| := by
    simpa using abs_sub_le (F*(a:ℤ)) 0 (E*(d:ℤ))
  have ident : F*(a:ℤ)-E*(d:ℤ)=((b:ℤ)*d-c*a)*(Q:ℤ)^2 := by dsimp [E,F]; ring
  rw [ident,abs_mul,abs_of_nonneg (sq_nonneg (Q:ℤ)),abs_mul,abs_mul,
    abs_of_nonneg (show 0≤(a:ℤ) by positivity), abs_of_nonneg (show 0≤(d:ℤ) by positivity)] at tri
  have scaled := mul_le_mul_of_nonneg_left tri (show 0≤2*(A:ℤ)^2 by positivity)
  have lower := mul_le_mul_of_nonneg_right sep (sq_nonneg (Q:ℤ))
  nlinarith only [e1,e2,scaled,lower]

theorem pair_unique {N Q A a b d c : ℕ} (ha : 0<a) (hd : 0<d)
    (capA : a≤A) (capD : d≤A) (hab : a.Coprime b) (hdc : d.Coprime c)
    (goodA : Close N Q A a b) (goodD : Close N Q A d c) : (a,b)=(d,c) := by
  have cross := cross_unique ha hd capA capD goodA goodD
  have ad : a∣d := hab.dvd_of_dvd_mul_left (by rw [cross]; exact dvd_mul_left a c)
  have da : d∣a := hdc.dvd_of_dvd_mul_left (by rw [←cross]; exact dvd_mul_left d b)
  obtain rfl : a=d := Nat.dvd_antisymm ad da
  obtain rfl : b=c := Nat.eq_of_mul_eq_mul_right hd cross
  rfl

theorem rounds {N Q A a b : ℕ} (ha : 0<a) (cap : a≤A) (good : Close N Q A a b) :
    nearest (a*N) (Q^2)=b := by
  have hA : 1≤A := by omega
  have hsq : a≤A*A := cap.trans (by simpa using Nat.mul_le_mul_left A hA)
  have hZ : (a:ℤ)≤(A:ℤ)^2 := by exact_mod_cast (show a≤A^2 by simpa [pow_two] using hsq)
  have small := mul_le_mul_of_nonneg_right hZ (mul_nonneg (by decide : (0:ℤ)≤2)
    (abs_nonneg ((a:ℤ)*N-b*(Q:ℤ)^2)))
  have bounds : (a:ℤ)*(2*|(a:ℤ)*N-b*(Q:ℤ)^2|)<a*(Q:ℤ)^2 := by
    unfold Close at good
    nlinarith only [small,good]
  have narrow := Int.lt_of_mul_lt_mul_left bounds (by positivity : 0≤(a:ℤ))
  have size : 0<Q := by
    by_contra! hz
    have : Q=0 := by omega
    simp [this] at narrow
    exact (not_lt_of_ge (show 0≤(2:ℤ)*((a:ℤ)*N) by positivity)) narrow
  apply Antiprime.RoundedAnchor.nearest_of_close (pow_pos size 2)
  simpa using narrow

/-- Test the one possible numerator for a given denominator. -/
def candidate (N Q A a : ℕ) : Option (ℕ×ℕ) :=
  let b := nearest (a*N) (Q^2)
  if 0<a ∧ a≤A ∧ a.Coprime b ∧ Close N Q A a b then some (a,b) else none

/-- Finite reference implementation; all inputs are public. -/
def reconstruct (N Q A : ℕ) : Option (ℕ×ℕ) :=
  (List.range (A+1)).findSome? (candidate N Q A)

theorem reconstruct_spec {N Q A a b : ℕ} :
    reconstruct N Q A=some (a,b) ↔ 0<a ∧ a≤A ∧ a.Coprime b ∧ Close N Q A a b := by
  have valid {j r s : ℕ} (h : candidate N Q A j=some (r,s)) :
      0<r ∧ r≤A ∧ r.Coprime s ∧ Close N Q A r s := by
    unfold candidate at h
    dsimp only at h
    split at h
    next yes => cases h; exact yes
    next => contradiction
  constructor
  · intro hit
    obtain ⟨_,_,eq⟩ := List.exists_of_findSome?_eq_some hit
    exact valid eq
  · rintro ⟨ha,cap,cop,good⟩
    have cb : candidate N Q A a=some (a,b) := by simp [candidate,rounds ha cap good,ha,cap,cop,good]
    have one : (reconstruct N Q A).isSome :=
      List.findSome?_isSome_iff.mpr ⟨a,List.mem_range.mpr (by omega),by simp [cb]⟩
    obtain ⟨⟨d,c⟩,hit⟩ := Option.isSome_iff_exists.mp one
    obtain ⟨_,_,eq⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨hd,capD,dc,other⟩ := valid eq
    rw [pair_unique ha hd cap capD cop dc good other]
    exact hit

/-- Select the reconstructed denominator and perform its checked weighted split. -/
def decode (N Q A : ℕ) : Option ℕ :=
  (reconstruct N Q A).bind fun ab => solve N Q ab.1

theorem decode_sound {N Q A d : ℕ} (hit : decode N Q A=some d) : 1<d ∧ d<N ∧ d∣N := by
  unfold decode at hit
  cases rec : reconstruct N Q A with
  | none => simp [rec] at hit
  | some ab => exact Antiprime.RoundedAnchor.solve_sound (by simpa [rec] using hit)

/-- A geometric lane with two public precision budgets implies the strict
rational certificate. H controls |p-(b/a)q| and Q is the lower q anchor. -/
theorem close_of_lane {p q Q A a b H : ℕ} (ha : 0<a) (cap : a≤A) (pos : 0<Q)
    (hl : Q≤q) (hw : 32*A^2*(q-Q)≤Q) (hr : 16*A^2*H≤Q)
    (hb : b≤2*a) (gap : |(a:ℤ)*p-b*q|≤a*H) : Close (p*q) Q A a b := by
  have Apos : 0<A := by omega
  have Ap : 1≤32*A^2 := Nat.succ_le_of_lt (show 0<32*A^2 by positivity)
  have small := Nat.mul_le_mul_right (q-Q) Ap
  have qbound : q≤2*Q := by omega
  have iQ : (0:ℤ)<Q := by exact_mod_cast pos
  have ia : (0:ℤ)<a := by exact_mod_cast ha
  have dq : (0:ℤ)≤(q:ℤ)-Q := by omega
  have wh : 32*(A:ℤ)^2*((q:ℤ)-Q)≤Q := by
    have := (show (32:ℤ)*A^2*((q-Q:ℕ):ℤ) ≤ Q by exact_mod_cast hw)
    rwa [Nat.cast_sub hl] at this
  have rh : 16*(A:ℤ)^2*H≤Q := by exact_mod_cast hr
  have qq : (q:ℤ)≤2*Q := by exact_mod_cast qbound
  have bh : (b:ℤ)≤2*a := by exact_mod_cast hb
  let u := |(a:ℤ)*p-b*q| * (q:ℤ)
  let v := (b:ℤ)*((q:ℤ)-Q)*((q:ℤ)+Q)
  have u0 : u≤((a:ℤ)*H)*q := mul_le_mul_of_nonneg_right gap (by positivity)
  have u1 := mul_le_mul_of_nonneg_right rh (show 0≤(a:ℤ)*q by positivity)
  have u2 := mul_le_mul_of_nonneg_right qq (show 0≤(a:ℤ)*Q by positivity)
  have u3 := mul_le_mul_of_nonneg_left u0 (show 0≤16*(A:ℤ)^2 by positivity)
  have ucap : 16*(A:ℤ)^2*u≤2*(a:ℤ)*Q^2 := by nlinarith only [u1,u2,u3]
  have dv := mul_le_mul_of_nonneg_right bh dq
  have dv' := mul_le_mul_of_nonneg_right dv (show 0≤(q:ℤ)+Q by positivity)
  have v0 := mul_le_mul_of_nonneg_left dv' (show 0≤32*(A:ℤ)^2 by positivity)
  have v1 := mul_le_mul_of_nonneg_right wh (show 0≤2*(a:ℤ)*((q:ℤ)+Q) by positivity)
  have v2 := mul_le_mul_of_nonneg_left (show (q:ℤ)+Q≤3*Q by omega)
    (show 0≤2*(a:ℤ)*Q by positivity)
  have vcap : 32*(A:ℤ)^2*v≤6*(a:ℤ)*Q^2 := by dsimp [v]; nlinarith only [v0,v1,v2]
  have iden : (a:ℤ)*(p*q)-b*(Q:ℤ)^2=(a*p-b*q)*q+b*(q-Q)*(q+Q) := by ring
  have err := abs_add_le (((a:ℤ)*p-b*q)*q) ((b:ℤ)*(q-Q)*(q+Q))
  rw [←iden,abs_mul,abs_of_nonneg (show 0≤(q:ℤ) by positivity),
    abs_of_nonneg (show 0≤(b:ℤ)*((q:ℤ)-Q)*((q:ℤ)+Q) by positivity)] at err
  change |(a:ℤ)*(p*q)-b*(Q:ℤ)^2|≤u+v at err
  have ess := mul_le_mul_of_nonneg_left err (show 0≤32*(A:ℤ)^2 by positivity)
  unfold Close
  push_cast
  have apos : 0<(a:ℤ)*(Q:ℤ)^2 := by positivity
  nlinarith only [ess,ucap,vcap,apos]

/-- Recovery of both the primitive weights and a proper divisor when the
anchor and gap budgets hold. -/
theorem lane {p q Q A a b H : ℕ} (hp : 1<p) (hq : 1<q) (ha : 0<a)
    (cap : a≤A) (cop : a.Coprime b) (size : 64*a≤Q) (hl : Q≤q)
    (hw : 32*A^2*(q-Q)≤Q) (hr : 16*A^2*H≤Q) (rangeH : H≤radius Q a)
    (blo : 5*a≤4*b) (bhi : 4*b≤6*a)
    (gap : |(a:ℤ)*p-b*q|≤a*H) :
    reconstruct (p*q) Q A=some (a,b) ∧ (decode (p*q) Q A).isSome := by
  have one : 1≤A := by omega
  have hsq : a≤A^2 := by simpa [pow_two] using cap.trans (show A≤A*A by
    simpa using Nat.mul_le_mul_left A one)
  have weak := Nat.mul_le_mul_right (q-Q) (Nat.mul_le_mul_left 32 hsq)
  have good := close_of_lane ha cap (show 0<Q by omega) hl hw hr (show b≤2*a by omega) gap
  have chosen := reconstruct_spec.mpr ⟨ha,cap,cop,good⟩
  refine ⟨chosen,?_⟩
  unfold decode
  rw [chosen]
  have hg : (a:ℤ)*H≤a*radius Q a := by exact_mod_cast Nat.mul_le_mul_left a rangeH
  exact Antiprime.RoundedAnchor.lane hp hq ha size hl (weak.trans hw) blo bhi (gap.trans hg)

/-- A simple public size condition covers the radius budget of the selector. -/
theorem radius_budget {Q A : ℕ} (ha : 0<A) (big : 256*A^3≤Q) :
    16*A^2*radius Q A≤Q := by
  have sq : (radius Q A)^2*A≤Q := (Nat.le_div_iff_mul_le ha).mp (Nat.sqrt_le' (Q/A))
  have lower := Nat.mul_le_mul_left (256*A^3) sq
  have upper := Nat.mul_le_mul_right Q big
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  nlinarith only [lower,upper]

/-- Integer interval version with no signed-gap or precision hypothesis. -/
theorem integer_lane {p q Q A a b : ℕ} (hp : 1<p) (hq : 1<q)
    (ha : 0<a) (cap : a≤A) (cop : a.Coprime b) (size : 256*A^3≤Q)
    (hl : Q≤q) (hu : q≤Q+Q/(32*A^2)) (blo : 5*a≤4*b) (bhi : 4*b≤6*a)
    (pl : b*q/a≤p) (pu : p<b*q/a+radius Q A) :
    reconstruct (p*q) Q A=some (a,b) ∧ (decode (p*q) Q A).isSome := by
  let H := radius Q A
  have pos : 0<A := by omega
  have third : A≤A^3 := by
    have h := Nat.mul_le_mul_left A (Nat.succ_le_of_lt (show 0<A^2 by positivity))
    simpa [pow_succ,Nat.mul_comm] using h
  have hQ : 64*a≤Q := by omega
  have rangeH : H≤radius Q a := Nat.sqrt_le_sqrt (Nat.div_le_div_left cap ha)
  have h1 : 1≤H := by change p<b*q/a+H at pu; omega
  have hw : q-Q≤Q/(32*A^2) := by omega
  have width := (Nat.le_div_iff_mul_le (show 0<32*A^2 by positivity)).mp hw
  have lower := Nat.mul_le_mul_left a pl
  have upper := Nat.mul_lt_mul_of_pos_left pu ha
  have rem := Nat.mod_lt (b*q) ha
  have identity := Nat.mod_add_div (b*q) a
  have ah := Nat.mul_le_mul_left a h1
  have neg : b*q≤a*p+a*H := by nlinarith only [lower,rem,identity,ah]
  have plus : a*p≤b*q+a*H := by nlinarith only [upper,identity,Nat.zero_le ((b*q)%a)]
  have gap : |(a:ℤ)*p-b*q|≤a*H := by
    have l : (b:ℤ)*q≤a*p+a*H := by exact_mod_cast neg
    have u : (a:ℤ)*p≤b*q+a*H := by exact_mod_cast plus
    apply abs_le.mpr
    omega
  exact lane hp hq ha cap cop hQ hl (by simpa [Nat.mul_comm] using width)
    (radius_budget pos size) rangeH blo bhi gap

end Antiprime.RationalLane

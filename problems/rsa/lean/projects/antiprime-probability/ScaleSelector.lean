import DoubleMidpoint

/-! A smooth product-only weight selector. Its hidden gap is used in the
correctness theorem; the executable receives only the product. -/
namespace Antiprime.ScaleSelector

open Antiprime.FermatWindow (ceilSqrt)
open Antiprime.WeightedFermat (step step_sound step_recovers weighted_identity)
open Antiprime.DoubleMidpoint (ceil_eq_iff_previous_square)

/-- The selected denominator, the integer part of the fourth root of n/25. -/
def scale (n : ℕ) : ℕ := (n/25).sqrt.sqrt

theorem le_scale_iff (t n : ℕ) : t≤scale n ↔ 25*t^4≤n := by
  rw [scale, Nat.le_sqrt', Nat.le_sqrt', Nat.le_div_iff_mul_le (by decide)]
  ring_nf

theorem scale_window (n : ℕ) :
    25*(scale n)^4≤n ∧ n<25*(scale n+1)^4 := by
  refine ⟨(le_scale_iff ..).mp le_rfl,?_⟩
  by_contra! h
  have bad := (le_scale_iff _ n).mpr h
  omega

theorem weight_bounds {n : ℕ} (hn : 25≤n) :
    0<scale n ∧ scale n*(scale n+1)<n := by
  let a := scale n
  have ha : 1≤a := (le_scale_iff 1 n).mpr (by simpa using hn)
  have lo : 25*a^4≤n := (scale_window n).1
  have h1 := Nat.le_mul_self a
  have h2 := Nat.le_mul_self (a*a)
  change 0<a ∧ a*(a+1)<n
  exact ⟨ha,by nlinarith⟩

/-- General first-ceiling criterion. Both sides of the rational slope are allowed. -/
theorem first_iff {a b p q : ℕ} (hS : 0<a*p+b*q) :
    ceilSqrt (4*a*b*(p*q))=a*p+b*q ↔
    (((a:ℤ)*p-b*q)^2 < 2*((a:ℤ)*p+b*q)-1) := by
  have hi : 4*a*b*(p*q)≤(a*p+b*q)^2 := by
    have hh := weighted_identity a b p q
    omega
  rw [ceil_eq_iff_previous_square hS hi]
  have shift : ((a*p+b*q-1:ℕ):ℤ)=(a:ℤ)*p+b*q-1 := by
    rw [Nat.cast_sub (by omega : 1≤a*p+b*q)]
    push_cast
    rfl
  have castiff : (a*p+b*q-1)^2 < 4*a*b*(p*q) ↔
      (((a*p+b*q-1:ℕ):ℤ))^2 < (4:ℤ)*a*b*(p*q) := by
    exact_mod_cast Iff.rfl
  rw [castiff,shift]
  constructor <;> intro h <;> nlinarith

/-- The selected slope's signed mismatch, evaluated in the theorem only. -/
def mismatch (p q : ℕ) : ℤ := (scale (p*q):ℤ)*((p:ℤ)-q)-q

/-- Exact characterization of the designated weighted midpoint at the
publicly selected scale. -/
theorem selected_first_iff {p q : ℕ} (hq : 0<q) :
    let a := scale (p*q)
    ceilSqrt (4*a*(a+1)*(p*q))=a*p+(a+1)*q ↔
      (mismatch p q)^2 < 2*((a:ℤ)*p+(a+1)*q)-1 := by
  let a := scale (p*q)
  have hS : 0<a*p+(a+1)*q := by positivity
  have h := first_iff hS
  push_cast at h
  have alg : (a:ℤ)*p-(a+1)*q=mismatch p q := by unfold mismatch; dsimp [a]; ring
  simpa only [alg] using h

/-- Check the public multiplier for a common factor, then test one weighted
square. Each returned value is a verified proper divisor. -/
def solve (n : ℕ) : Option ℕ :=
  let a := scale n
  let g := (a*(a+1)).gcd n
  if 1<g ∧ g<n then some g
  else step n a (a+1) (ceilSqrt (4*a*(a+1)*n))

theorem solve_sound {n g : ℕ} (hit : solve n=some g) :
    1<g ∧ g<n ∧ g∣n := by
  unfold solve at hit
  dsimp only at hit
  split at hit
  next h =>
    cases hit
    exact ⟨h.1,h.2,Nat.gcd_dvd_right ..⟩
  next => exact step_sound hit

theorem solve_complete {p q : ℕ} (hp : 1<p) (hq : 1<q) (hn : 25≤p*q)
    (gap : (mismatch p q)^2 <
      2*((scale (p*q):ℤ)*p+(scale (p*q)+1)*q)-1) :
    (solve (p*q)).isSome := by
  let n := p*q
  let a := scale n
  let m := a*(a+1)
  obtain ⟨ha,hm⟩ := weight_bounds hn
  have hm0 : 0<m := Nat.mul_pos ha (by omega)
  have hgn : m.gcd n < n := lt_of_le_of_lt (Nat.gcd_le_left n hm0) hm
  change (if 1<m.gcd n ∧ m.gcd n<n then some (m.gcd n)
          else step n a (a+1) (ceilSqrt (4*a*(a+1)*n))).isSome
  split
  · rfl
  next h =>
    have gpos := Nat.gcd_pos_of_pos_left n hm0
    have hc : m.Coprime n := by change m.gcd n=1; omega
    have hca := hc.coprime_dvd_left (dvd_mul_right a (a+1))
    have hcb := hc.coprime_dvd_left (dvd_mul_left (a+1) a)
    have atTarget : ceilSqrt (4*a*(a+1)*n)=a*p+(a+1)*q :=
      (selected_first_iff (p:=p) (by omega : 0<q)).mpr gap
    rw [atTarget,step_recovers hp hq hca hcb]
    rfl

/-- A convenient whole-integer sufficient band around the selected slope. -/
theorem lane {p q : ℕ} (hpq : q≤p) (hp : 1<p) (hq : 1<q) (hn : 25≤p*q)
    (band : (mismatch p q)^2 ≤ 4*(scale (p*q):ℤ)*q) :
    (solve (p*q)).isSome := by
  apply solve_complete hp hq hn
  have hmul := mul_le_mul_of_nonneg_left (show (q:ℤ)≤(p:ℤ) by exact_mod_cast hpq)
    (show 0≤(scale (p*q):ℤ) by positivity)
  have qpos : (1:ℤ)<q := by exact_mod_cast hq
  nlinarith

end Antiprime.ScaleSelector

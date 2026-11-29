import FactoringLean.Row
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq

namespace MixedCenters

/-- Executable exact square and common-divisor test at a proposed center. -/
def splitAt (n k h : ℕ) : Option (ℕ × ℕ) :=
  let delta := h^2-k*n
  let e := delta.sqrt
  let g := (h+e).gcd n
  if k*n ≤ h^2 ∧ e^2 = delta ∧ 1 < g ∧ g < n then some (g,n/g) else none

theorem split_sound {n k h g t : ℕ} (hs : splitAt n k h = some (g,t)) :
    1 < g ∧ g < n ∧ g*t = n := by
  unfold splitAt at hs
  dsimp only at hs
  split at hs
  next hcond =>
    cases hs
    exact ⟨hcond.2.2.1,hcond.2.2.2,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)⟩
  next => contradiction

theorem split_of_square {n k h e : ℕ} (hs : h^2 = k*n+e^2)
    (hg : 1 < (h+e).gcd n ∧ (h+e).gcd n < n) :
    splitAt n k h = some ((h+e).gcd n, n / (h+e).gcd n) := by
  have hd : h^2-k*n=e^2 := by omega
  have hr : (e^2).sqrt=e := by rw [pow_two,Nat.sqrt_eq]
  simp [splitAt,hd,hr,show k*n ≤ h^2 by omega,hg]

def splitGap (n k e : ℕ) : Option (ℕ × ℕ) :=
  let square := k*n+e^2
  let h := square.sqrt
  if h^2=square then splitAt n k h else none

theorem splitGap_of_square {n k h e : ℕ} (hs : h^2=k*n+e^2) :
    splitGap n k e = splitAt n k h := by
  have hr : (k*n+e^2).sqrt=h := by rw [← hs,pow_two,Nat.sqrt_eq]
  simp [splitGap,hr,hs]

theorem both_decode_factors {p q h e : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hh : h+e=p) (he : q+e=h) :
    splitAt (p*q) 1 h = some (p,q) ∧ splitGap (p*q) 1 e = some (p,q) := by
  have hs : h^2=1*(p*q)+e^2 := by rw [←hh,←he]; ring
  have hg : (h+e).gcd (p*q)=p := by rw [hh,Nat.gcd_eq_left (Nat.dvd_mul_right _ _)]
  have hpos : 0 < p := by omega
  have ht : p < p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq hpos
  have hres := split_of_square hs (by rw [hg]; exact ⟨hp,ht⟩)
  rw [hg] at hres
  have hub : splitAt (p*q) 1 h=some (p,q) := by simpa [hpos] using hres
  exact ⟨hub,(splitGap_of_square hs).trans hub⟩

theorem balanced_band {a d h : ℤ} (hl : a ≤ 2*d) (hu : d ≤ 2*a)
    (hh : 2*h = a+d) : 8*h^2 ≤ 9*(a*d) := by
  have hid := congrArg (fun t : ℤ => t^2) hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

/-- The square-modulus condition follows by squaring the half-gap multiple. -/
theorem gap_modulus {x h e u : ℕ} (hs : h^2 = x+e^2) (hu : u ∣ e) :
    h^2 ≡ x [MOD u^2] := by
  obtain ⟨t, rfl⟩ := hu
  rw [hs, mul_pow]
  exact Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl x) |>.symm

/-- When the center is divisible by v, the complementary gap is a root of -x modulo v². -/
theorem complementary_root {x h e v : ℤ} (hs : h^2=x+e^2) (hv : v ∣ h) :
    e^2 ≡ -x [ZMOD v^2] := by
  obtain ⟨t, rfl⟩ := hv
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-(t^2), by nlinarith only [hs]⟩

/-- At the cubic threshold at least one of the two scan strides covers the whole band. -/
theorem one_wide {u v width : ℕ} (h : width^2 ≤ (u*v)^3) :
    width ≤ u^2*v ∨ width ≤ v^2*u := by
  by_contra! hh
  have hid : u^2*v*(v^2*u) = (u*v)^3 := by ring
  have hw : 0 < width := by omega
  have h₁ := Nat.mul_le_mul_left (u^2*v) hh.2.le
  have h₂ := Nat.mul_lt_mul_of_pos_right hh.1 hw
  nlinarith only [hid,h₁,h₂,h]

/-- A successful two-prime exponent pair dominates a boundary pair actually needed by the scan. -/
theorem frontier_complete {a b width x y : ℕ} (hc : width ≤ a^x*b^y) :
    ∃ i ≤ x, ∃ j ≤ y, width ≤ a^i*b^j ∧
      (i=0 ∨ a^(i-1)*b^j < width) ∧ (j=0 ∨ a^i*b^(j-1) < width) := by
  classical
  let P (s : ℕ) := ∃ i j : ℕ, i ≤ x ∧ j ≤ y ∧ i+j=s ∧ width ≤ a^i*b^j
  have ex : ∃ s, P s := ⟨x+y,x,y,le_rfl,le_rfl,rfl,hc⟩
  obtain ⟨i,j,hi,hj,hs,h⟩ := Nat.find_spec ex
  refine ⟨i,hi,j,hj,h,?_,?_⟩
  · by_cases he : i=0
    · exact Or.inl he
    · right
      by_contra! bad
      have lower : P (i-1+j) := ⟨i-1,j,by omega,hj,rfl,bad⟩
      have := Nat.find_min' ex lower
      omega
  · by_cases he : j=0
    · exact Or.inl he
    · right
      by_contra! bad
      have lower : P (i+(j-1)) := ⟨i,j-1,hi,by omega,rfl,bad⟩
      have := Nat.find_min' ex lower
      omega

/-- The CRT side conditions also constrain the larger prime itself modulo u and v. -/
theorem signed_factor_residues {p q h e u v : ℤ} (hh : p+q=2*h) (he : p-q=2*e)
    (hu : u ∣ e) (hv : v ∣ h) :
    p^2 ≡ p*q [ZMOD u] ∧ p^2 ≡ -(p*q) [ZMOD v] := by
  obtain ⟨t,rfl⟩ := hu
  obtain ⟨s,rfl⟩ := hv
  constructor
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-2*p*t, by nlinarith only [congrArg (p*·) he]⟩
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-2*p*s, by nlinarith only [congrArg (p*·) hh]⟩

def liftLayer (x base m : ℕ) (roots : List ℕ) : List ℕ :=
  roots.flatMap fun r => ((List.range base).map (fun j => r+m*j)).filter
    (fun z => decide (z^2 ≡ x [MOD m*base]))

theorem liftLayer_spec {x base m : ℕ} {roots : List ℕ} (hm : 0 < m)
    (hs : ∀ r, r ∈ roots ↔ r < m ∧ r^2 ≡ x [MOD m]) (y : ℕ) :
    y ∈ liftLayer x base m roots ↔ y < m*base ∧ y^2 ≡ x [MOD m*base] := by
  constructor
  · intro hy
    obtain ⟨r,hr,hlist⟩ := List.mem_flatMap.mp hy
    obtain ⟨hmap,hy'⟩ := List.mem_filter.mp hlist
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hmap
    have hj' := List.mem_range.mp hj
    have hr' := ((hs _).mp hr).1
    exact ⟨by nlinarith [Nat.mul_le_mul_left m (show j+1 ≤ base by omega)],
      of_decide_eq_true hy'⟩
  · rintro ⟨hlt,hres⟩
    have hroot : y % m ∈ roots := (hs _).mpr ⟨Nat.mod_lt _ hm,
      ((Nat.mod_modEq y m).pow 2).trans (hres.of_dvd (Nat.dvd_mul_right _ _))⟩
    apply List.mem_flatMap.mpr
    refine ⟨y%m,hroot,List.mem_filter.mpr ⟨?_,decide_eq_true hres⟩⟩
    exact List.mem_map.mpr ⟨y/m,List.mem_range.mpr (Nat.div_lt_of_lt_mul hlt),
      Nat.mod_add_div y m⟩

def rootsAt (x base : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | e+1 => liftLayer x base (base^e) (rootsAt x base e)

theorem rootsAt_spec {x base : ℕ} (hb : 0 < base) (e y : ℕ) :
    y ∈ rootsAt x base e ↔ y < base^e ∧ y^2 ≡ x [MOD base^e] := by
  induction e generalizing y with
  | zero =>
    simp [rootsAt,Nat.ModEq]
    omega
  | succ e ih =>
    rw [rootsAt,pow_succ]
    exact liftLayer_spec (pow_pos hb _) ih y

/-- Offset of the first integer in the residue class at or above the lower endpoint. -/
def firstCenter (low step r : ℕ) : ℕ := low+(((r:ℤ)-(low:ℤ))%(step:ℤ)).toNat

theorem firstCenter_eq {h low r step : ℕ} (hl : low ≤ h) (hw : h < low+step)
    (hr : h ≡ r [MOD step]) : firstCenter low step r = h := by
  have hz := (Int.natCast_modEq_iff.mpr hr).symm.sub (Int.ModEq.refl (low:ℤ))
  have hv : ((r:ℤ)-(low:ℤ))%(step:ℤ) = (h:ℤ)-(low:ℤ) := by
    change ((r:ℤ)-(low:ℤ))%(step:ℤ) = ((h:ℤ)-(low:ℤ))%(step:ℤ) at hz
    rw [hz, Int.emod_eq_of_lt (by omega) (by omega)]
  unfold firstCenter
  rw [hv]
  omega

/-- CRT sweep for one whole band. The local root list is computed by digit lifting. -/
def centers (low x base e v : ℕ) (hc : (base^e).Coprime v) : List ℕ :=
  (rootsAt x base e).map (fun r =>
    firstCenter low (base^e*v) (Nat.chineseRemainder hc r 0).val)

theorem centers_mem {h low x base e v : ℕ} (hb : 0 < base) (hc : (base^e).Coprime v)
    (hr : h^2 ≡ x [MOD base^e]) (hv : v ∣ h)
    (hl : low ≤ h) (hw : h < low+base^e*v) : h ∈ centers low x base e v hc := by
  let r := h % (base^e)
  have hh : h ≡ r [MOD base^e] := (Nat.mod_modEq _ _).symm
  have hroot : r ∈ rootsAt x base e := (rootsAt_spec hb e r).mpr
    ⟨Nat.mod_lt _ (pow_pos hb _), (hh.symm.pow 2).trans hr⟩
  let crt := Nat.chineseRemainder hc r 0
  have eq1 := hh.trans crt.property.1.symm
  have eq2 := (Nat.modEq_zero_iff_dvd.mpr hv).trans crt.property.2.symm
  exact List.mem_map.mpr ⟨r,hroot,firstCenter_eq hl hw
    ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨eq1,eq2⟩)⟩

/-- A true weighted factor center is among public candidates and produces a proper divisor. -/
theorem promised_split {n k h e low base r v : ℕ} (hb : 0 < base)
    (hc : (base^(2*r)).Coprime v) (hs : h^2=k*n+e^2)
    (hu : base^r ∣ e) (hv : v ∣ h) (hl : low ≤ h) (hw : h < low+base^(2*r)*v)
    (hg : 1 < (h+e).gcd n ∧ (h+e).gcd n < n) :
    ∃ z ∈ centers low (k*n) base (2*r) v hc,
      splitAt n k z = some ((h+e).gcd n,n / (h+e).gcd n) := by
  have hpow : (base^r)^2 = base^(2*r) := by rw [← pow_mul,Nat.mul_comm]
  have hr := gap_modulus hs hu
  rw [hpow] at hr
  exact ⟨h,centers_mem hb hc hr hv hl hw,split_of_square hs hg⟩

def negTarget (x m : ℕ) := ((-(x:ℤ))%(m:ℤ)).toNat

private theorem negative_target {e x m : ℕ} (hm : 0 < m)
    (hr : (e:ℤ)^2 ≡ -(x:ℤ) [ZMOD (m:ℤ)]) :
    e^2 ≡ negTarget x m [MOD m] := by
  apply Int.natCast_modEq_iff.mp
  rw [Nat.cast_pow,negTarget,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact hr.trans (Int.mod_modEq _ _).symm

theorem promised_gap_split {n k h e low base r u : ℕ} (hb : 0 < base)
    (hc : (base^(2*r)).Coprime u) (hs : h^2=k*n+e^2)
    (hv : base^r ∣ h) (hu : u ∣ e) (hl : low ≤ e) (hw : e < low+base^(2*r)*u)
    (hg : 1 < (h+e).gcd n ∧ (h+e).gcd n < n) :
    ∃ z ∈ centers low (negTarget (k*n) (base^(2*r))) base (2*r) u hc,
      splitGap n k z = some ((h+e).gcd n,n / (h+e).gcd n) := by
  have hz : (h:ℤ)^2=(k*n:ℕ)+(e:ℤ)^2 := by exact_mod_cast hs
  have hd : ((base^r:ℕ):ℤ) ∣ h := by exact_mod_cast hv
  have roots := complementary_root hz hd
  have hpow : ((base^r:ℕ):ℤ)^2 = ((base^(2*r):ℕ):ℤ) := by
    push_cast; rw [←pow_mul,Nat.mul_comm]
  rw [hpow] at roots
  exact ⟨e,centers_mem hb hc (negative_target (pow_pos hb _) roots) hu hl hw,
    (splitGap_of_square hs).trans (split_of_square hs hg)⟩

/-- Connect the earlier exact binomial support theorem directly to the recovered center and gap. -/
theorem pascal_from_center {p q h e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : q < p) (hb : p < 2*q) (hh : p+q=2*h) (he : p-q=2*e) :
    (FactoringLean.Row.support (p*q)).card = h+3*e+1 := by
  rw [FactoringLean.Row.support_count hp hq hlt hb]
  omega

/-- Bound on the size of the gap for a hit in the first residue-class interval. -/
theorem gap_budget {x h e low step : ℤ} (hlo : 0 < low) (hs : h^2=x+e^2)
    (hc : (low-1)^2 < x) (hh : low ≤ h) (hw : h < low+step) :
    e^2 < 2*h*step := by
  have h₁ : h-low+1 ≤ step := by omega
  have h₂ : h+low-1 ≤ 2*h := by omega
  nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ h+low-1 by omega),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ step by omega)]

#eval splitAt 8684057 1 2949
#print axioms promised_split
#print axioms rootsAt_spec
#print axioms gap_budget
#print axioms pascal_from_center
#print axioms split_sound
#print axioms complementary_root
#print axioms one_wide
#print axioms signed_factor_residues
#print axioms promised_gap_split
#print axioms both_decode_factors
#print axioms frontier_complete

end MixedCenters

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short rational directions for products of two primes

All arithmetic is exact. The existence proof uses the factors as mathematical
variables. The public recognition test takes a product and a proposed multiplier.
No bound for finding that multiplier in polynomial time is assumed.
-/

namespace SemiprimeDirections

/-- A rational direction with a positive denominator and a strict approximation bound. -/
def Good (p q Q a d : ℤ) : Prop :=
  0 < d ∧ d ≤ Q ∧ Q * |a*q - d*p| < q

private theorem sameBucket {x y q : ℤ} (hq : 0 < q) (h : x / q = y / q) :
    |x - y| < q := by
  have hx := Int.emod_add_mul_ediv x q
  have hy := Int.emod_add_mul_ediv y q
  rw [h] at hx
  have h₁ := Int.emod_nonneg x (ne_of_gt hq)
  have h₂ := Int.emod_nonneg y (ne_of_gt hq)
  have h₃ := Int.emod_lt_of_pos x hq
  have h₄ := Int.emod_lt_of_pos y hq
  exact abs_lt.mpr ⟨by omega, by omega⟩

/-- Integer pigeonhole form of Dirichlet approximation. -/
theorem exists_good (p q : ℤ) (Q : ℕ) (hq : 0 < q) (hQ : 0 < Q) :
    ∃ a d : ℤ, Good p q Q a d := by
  have hQz : (0:ℤ) < Q := by exact_mod_cast hQ
  let t (i : Fin (Q+1)) : ℤ := (i.val : ℤ) * p
  let r (i : Fin (Q+1)) : ℤ := t i % q
  let c (i : Fin (Q+1)) : ℤ := (Q * r i) / q
  have hc0 (i) : 0 ≤ c i :=
    Int.ediv_nonneg (mul_nonneg hQz.le (Int.emod_nonneg _ hq.ne')) hq.le
  have hcQ (i) : c i < (Q : ℤ) :=
    Int.ediv_lt_of_lt_mul hq (mul_lt_mul_of_pos_left (Int.emod_lt_of_pos _ hq) hQz)
  let f (i : Fin (Q+1)) : Fin Q := ⟨(c i).toNat, (Int.toNat_lt (hc0 i)).mpr (hcQ i)⟩
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hcx : c x = c y := by
    have hv : (c x).toNat = (c y).toNat := congrArg Fin.val heq
    have hh := congrArg (fun n : ℕ => (n : ℤ)) hv
    simpa only [Int.toNat_of_nonneg (hc0 x), Int.toNat_of_nonneg (hc0 y)] using hh
  have step (i j : Fin (Q+1)) (hij : i.val < j.val) (hc : c i = c j) :
      ∃ a d : ℤ, Good p q Q a d := by
    have hr := sameBucket hq hc
    change |(Q : ℤ) * r i - Q * r j| < q at hr
    have hri : r i + q * (t i / q) = t i := Int.emod_add_mul_ediv _ _
    have hrj : r j + q * (t j / q) = t j := Int.emod_add_mul_ediv _ _
    refine ⟨t j / q - t i / q, (j.val : ℤ) - i.val, ?_, ?_, ?_⟩
    · omega
    · have := j.isLt; omega
    · have hid : (t j / q - t i / q) * q - ((j.val : ℤ) - i.val) * p = r i - r j := by
        dsimp only [t] at hri hrj ⊢
        linarith only [hri, hrj]
      rw [hid, ← abs_of_pos hQz, ← abs_mul]
      simpa only [mul_sub] using hr
  by_cases hxy : x.val < y.val
  · exact step x y hxy hcx
  · exact step y x (by have hn : x.val ≠ y.val := fun h => hne (Fin.ext h); omega) hcx.symm

private theorem absError {p q Q a d : ℤ} (hQ : 0 < Q) (h : Good p q Q a d) :
    |a*q-d*p| < q := by
  have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ Q by omega) (abs_nonneg (a*q-d*p))
  have hh := h.2.2
  linarith

/-- The numerator also lies strictly inside the corresponding prime bound. -/
theorem numerator_bounds {p q Q a d : ℤ} (hq : 0 < q) (hp : q < p) (hQ : 0 < Q)
    (hsmall : Q < q) (h : Good p q Q a d) : 0 < a ∧ a < p := by
  obtain ⟨hlo,hhi⟩ := abs_lt.mp (absError hQ h)
  obtain ⟨hd,hdQ,_⟩ := h
  have hp0 : 0 < p := by omega
  constructor
  · by_contra! ha
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hq.le,
      mul_nonneg (show 0 ≤ d-1 by omega) hp0.le]
  · by_contra! ha
    nlinarith [mul_le_mul_of_nonneg_right ha hq.le,
      mul_nonneg (show 0 ≤ q-1-d by omega) hp0.le]

/-- Every marked multiplier needs just the first integer square-root ceiling. -/
theorem one_ceiling {p q Q a d : ℤ} (hq : 0 < q) (hp : q < p)
    (hQ : 0 < Q) (hsmall : Q < q) (hscale : q ≤ Q*Q)
    (h : Good p q Q a d) :
    (a*q+d*p-1)^2 < 4*(a*d)*(p*q) ∧
    4*(a*d)*(p*q) ≤ (a*q+d*p)^2 ∧ (a*q-d*p)^2 < q := by
  let e := a*q-d*p
  have he : Q*|e| < q := h.2.2
  have hlt : |e| < Q := by
    by_contra! hge
    linarith [mul_le_mul_of_nonneg_left hge hQ.le]
  have hsq : e^2 < q := by
    have hm := mul_le_mul_of_nonneg_right hlt.le (abs_nonneg e)
    rw [← sq, sq_abs] at hm
    linarith
  have hidentity : (a*q+d*p)^2 - 4*(a*d)*(p*q) = e^2 := by dsimp [e]; ring
  have ha := (numerator_bounds hq hp hQ hsmall h).1
  have hd := h.1
  have hu : q < a*q+d*p := by
    nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) hq.le,
      mul_pos hd (show 0 < p by omega)]
  exact ⟨by nlinarith, by nlinarith [sq_nonneg e], hsq⟩

/-- On either side of the factor ratio all good directions have the same slope. -/
theorem same_side {p q Q a d A D : ℤ} (hq : 0 < q)
    (h : Good p q Q a d) (h' : Good p q Q A D)
    (hs : (0 ≤ a*q-d*p ∧ 0 ≤ A*q-D*p) ∨ (a*q-d*p ≤ 0 ∧ A*q-D*p ≤ 0)) :
    a*D = A*d := by
  let e := a*q-d*p
  let f := A*q-D*p
  have hd := h.1
  have hD := h'.1
  have h₁ : D*|e| < q := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right h'.2.1 (abs_nonneg e)) h.2.2
  have h₂ : d*|f| < q := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right h.2.1 (abs_nonneg f)) h'.2.2
  have hid : (a*D-A*d)*q = D*e-d*f := by dsimp [e,f]; ring
  change (0 ≤ e ∧ 0 ≤ f) ∨ (e ≤ 0 ∧ f ≤ 0) at hs
  have hdet : -q < (a*D-A*d)*q ∧ (a*D-A*d)*q < q := by
    rw [hid]
    rcases hs with ⟨he,hf⟩ | ⟨he,hf⟩
    · rw [abs_of_nonneg he] at h₁
      rw [abs_of_nonneg hf] at h₂
      constructor <;> linarith [mul_nonneg hD.le he, mul_nonneg hd.le hf]
    · rw [abs_of_nonpos he] at h₁
      rw [abs_of_nonpos hf] at h₂
      constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hD.le he,
        mul_nonpos_of_nonneg_of_nonpos hd.le hf]
  have hlo : (-1:ℤ) < a*D-A*d :=
    (mul_lt_mul_iff_of_pos_right hq).mp (by simpa using hdet.1)
  have hhi : a*D-A*d < (1:ℤ) :=
    (mul_lt_mul_iff_of_pos_right hq).mp (by simpa using hdet.2)
  omega

/-- The abundance threshold and the geometric direction are the same comparison. -/
theorem ratio_cut {p q a d : ℤ} (hq : 0 < q) (hp : q < p)
    (hd : 0 < d) (ha : d ≤ a) :
    (a+d)^2*(p*q) ≤ a*d*(p+q)^2 ↔ a*q ≤ d*p := by
  have ht : 0 < a*p-d*q := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ p by omega),
      mul_pos hd (sub_pos.mpr hp)]
  have hfactor : a*d*(p+q)^2-(a+d)^2*(p*q) = (d*p-a*q)*(a*p-d*q) := by ring
  constructor
  · intro h
    by_contra! hbad
    nlinarith [mul_neg_of_neg_of_pos (show d*p-a*q < 0 by omega) ht]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) ht.le]

end SemiprimeDirections

namespace SemiprimeDirections

/-- The two reduced good directions on a fixed side, if present, are equal. -/
theorem reduced_same_side {p q Q : ℤ} {a d A D : ℕ} (hq : 0 < q)
    (h : Good p q Q a d) (h' : Good p q Q A D) (hc : a.Coprime d) (hc' : A.Coprime D)
    (hs : (0 ≤ (a:ℤ)*q-d*p ∧ 0 ≤ (A:ℤ)*q-D*p) ∨
          ((a:ℤ)*q-d*p ≤ 0 ∧ (A:ℤ)*q-D*p ≤ 0)) :
    a = A ∧ d = D := by
  have he : a*D=A*d := by exact_mod_cast same_side hq h h' hs
  have hd : d ∣ D := hc.symm.dvd_of_dvd_mul_left (he ▸ Nat.dvd_mul_left d A)
  have hD : D ∣ d := hc'.symm.dvd_of_dvd_mul_left (he.symm ▸ Nat.dvd_mul_left D a)
  have hh := Nat.dvd_antisymm hd hD
  subst D
  have hpos := h.1
  exact ⟨Nat.mul_right_cancel (by omega) he, rfl⟩

/-- Correct for positive radicands; the zero case is irrelevant to positive multipliers. -/
def ceilRoot (x : ℕ) : ℕ := if x = 0 then 0 else (x-1).sqrt+1

private theorem ceilRoot_eq {x u : ℕ} (hu : 0 < u)
    (hlo : ((u:ℤ)-1)^2 < (x:ℤ)) (hhi : (x:ℤ) ≤ (u:ℤ)^2) : ceilRoot x = u := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ u by omega)
  have h₁ : v ^ 2 < x := by
    have : (v:ℤ)^2 < (x:ℤ) := by simpa using hlo
    exact_mod_cast this
  have h₂ : x ≤ (1+v)^2 := by exact_mod_cast hhi
  have he : v = (x-1).sqrt := Nat.eq_sqrt'.mpr
    ⟨by omega, by rw [Nat.add_comm v 1]; omega⟩
  simp [ceilRoot, show x ≠ 0 by omega, ← he, Nat.add_comm]

/-- Check one proposed public multiplier with integer square roots and a gcd. -/
def split? (n k : ℕ) : Option (ℕ × ℕ) :=
  let u := ceilRoot (4*k*n)
  let delta := u^2-4*k*n
  let v := delta.sqrt
  let g := ((u+v)/2).gcd n
  if v^2 = delta ∧ 1 < g ∧ g < n then some (g, n/g) else none

private theorem split_roots {n k x y : ℕ} (hxy : x ≤ y) (hprod : x*y = k*n)
    (hceil : ceilRoot (4*k*n) = x+y) (hg : 1 < y.gcd n ∧ y.gcd n < n) :
    split? n k = some (y.gcd n, n / y.gcd n) := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hxy
  have hdisc : (x+(x+w))^2-4*k*n = w*w := by
    have hi : (x+(x+w))^2 = 4*(k*n)+w*w := by rw [← hprod]; ring
    rw [hi, Nat.mul_assoc]
    omega
  have hhalf : (x+(x+w)+w)/2 = x+w := by omega
  simp only [split?, hceil, hdisc, Nat.sqrt_eq, hhalf]
  simp [pow_two, hg.1, hg.2]

theorem split_sound {n k g t : ℕ} (h : split? n k = some (g,t)) :
    1 < g ∧ g < n ∧ g*t = n := by
  unfold split? at h
  dsimp only at h
  split at h
  next hh =>
    obtain ⟨_,h₁,h₂⟩ := hh
    cases h
    exact ⟨h₁,h₂, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)⟩
  next => contradiction

/-- Every good direction is decoded by the executable public test. -/
theorem split_good {p q Q a d : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : q < p)
    (hQ : 0 < Q) (hs : Q < q) (hscale : q ≤ Q*Q) (h : Good p q Q a d) :
    split? (p*q) (a*d) = some (p,q) ∨ split? (p*q) (a*d) = some (q,p) := by
  have hqz : (0:ℤ) < q := by exact_mod_cast pq.pos
  have hpz : (q:ℤ) < p := by exact_mod_cast hp
  have hQz : (0:ℤ) < Q := by exact_mod_cast hQ
  have hsz : (Q:ℤ) < q := by exact_mod_cast hs
  obtain ⟨ha,hap⟩ := numerator_bounds hqz hpz hQz hsz h
  have han : 0 < a := by exact_mod_cast ha
  have hapn : a < p := by exact_mod_cast hap
  have hd : 0 < d := by exact_mod_cast h.1
  have hdq : d < q := by have ht := h.2.1; omega
  have cc := one_ceiling hqz hpz hQz hsz (by exact_mod_cast hscale) h
  have hceil : ceilRoot (4*(a*d)*(p*q)) = a*q+d*p := ceilRoot_eq
    (by have hpn := pp.pos; have hqn := pq.pos; positivity)
    (by exact_mod_cast cc.1) (by exact_mod_cast cc.2.1)
  have hx : (a*q).gcd (p*q) = q := by
    have hc := (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt han hapn)).symm
    simp [Nat.gcd_mul_right, hc.gcd_eq_one]
  have hy : (d*p).gcd (p*q) = p := by
    have hc := (pq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hdq)).symm
    rw [Nat.mul_comm p q, Nat.gcd_mul_right, hc.gcd_eq_one, Nat.one_mul]
  have hpn : p < p*q := by nlinarith [Nat.mul_lt_mul_of_pos_left pq.one_lt pp.pos]
  have hqn : q < p*q := by omega
  by_cases hxy : a*q ≤ d*p
  · left
    have got := split_roots hxy (show a*q*(d*p)=a*d*(p*q) by ring) hceil
      (by rw [hy]; exact ⟨pp.one_lt,hpn⟩)
    simpa [hy, pp.pos] using got
  · right
    have hc : ceilRoot (4*(a*d)*(p*q)) = d*p+a*q := by rw [hceil, Nat.add_comm]
    have got := split_roots (show d*p ≤ a*q by omega) (show d*p*(a*q)=a*d*(p*q) by ring) hc
      (by rw [hx]; exact ⟨pq.one_lt,hqn⟩)
    simpa [hx, pq.pos] using got

/-- The scale is computed from the smaller prime only to prove existence or to
recognize a direction after decoding. The public test itself does not take it. -/
def scale (q : ℕ) := q.sqrt+1

theorem scale_bounds {q : ℕ} (hq : 3 ≤ q) :
    0 < scale q ∧ scale q < q ∧ q ≤ scale q * scale q := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq
  have hsmall : (3+t).sqrt < 2+t := Nat.sqrt_lt.mpr (by nlinarith [Nat.zero_le (t*t)])
  have hb := Nat.lt_succ_sqrt (3+t)
  exact ⟨by simp [scale], by unfold scale; omega, by simpa [scale] using hb.le⟩

/-- A bounded successful multiplier exists for every product of distinct odd primes. -/
theorem exists_split {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : q < p) (hq : 3 ≤ q) :
    ∃ k : ℕ, 0 < k ∧ k < p*q ∧
      (split? (p*q) k = some (p,q) ∨ split? (p*q) k = some (q,p)) := by
  obtain ⟨hQ,hs,hscale⟩ := scale_bounds hq
  have hqz : (0:ℤ) < q := by exact_mod_cast pq.pos
  obtain ⟨a,d,h⟩ := exists_good (p:ℤ) q (scale q) hqz hQ
  have hpz : (q:ℤ) < p := by exact_mod_cast hp
  obtain ⟨ha,hap⟩ := numerator_bounds hqz hpz (by exact_mod_cast hQ) (by exact_mod_cast hs) h
  have hd := h.1
  have hdq := h.2.1
  have h' : Good p q (scale q) a.toNat d.toNat := by
    rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hd.le]; exact h
  have haN : a.toNat < p := (Int.toNat_lt ha.le).mpr hap
  have hdN : d.toNat < q := (Int.toNat_lt hd.le).mpr (by omega)
  refine ⟨a.toNat*d.toNat, Nat.mul_pos (by omega) (by omega), ?_, split_good pp pq hp hQ hs hscale h'⟩
  exact Nat.mul_lt_mul_of_lt_of_le haN hdN.le (by omega)

/-- The exact reduced directions used by the sparse counting formulation. -/
def Direction (p q Q : ℕ) :=
  { w : ℕ × ℕ // w.1.Coprime w.2 ∧ Good p q Q w.1 w.2 }

private theorem reduce_good {p q Q a d : ℕ} (hQ : 0 < Q) (h : Good p q Q a d) :
    (a / a.gcd d).Coprime (d / a.gcd d) ∧
    Good p q Q ((a / a.gcd d : ℕ) : ℤ) ((d / a.gcd d : ℕ) : ℤ) := by
  let g := a.gcd d
  have hd : 0 < d := by exact_mod_cast h.1
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hA : (a / g)*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hD : (d / g)*g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hd' : 0 < d/g := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg
  have hA' : ((a/g:ℕ):ℤ) * g = a := by exact_mod_cast hA
  have hD' : ((d/g:ℕ):ℤ) * g = d := by exact_mod_cast hD
  let e : ℤ := ((a/g:ℕ):ℤ)*q - ((d/g:ℕ):ℤ)*p
  have he : (a:ℤ)*q-d*p = e*g := by
    calc
      _ = (((a/g:ℕ):ℤ) * g)*q - (((d/g:ℕ):ℤ) * g)*p := by rw [hA',hD']
      _ = e*g := by unfold e; ring
  have hz : (1:ℤ) ≤ g := by exact_mod_cast hg
  have hab : |e| ≤ |(a:ℤ)*q-d*p| := by
    rw [he, abs_mul, abs_of_nonneg (by omega : 0 ≤ (g:ℤ))]
    simpa using (mul_le_mul_of_nonneg_left hz (abs_nonneg e))
  have hden : d/g ≤ Q := by
    have hh : d ≤ Q := by exact_mod_cast h.2.1
    exact le_trans (Nat.div_le_self d g) hh
  exact ⟨Nat.coprime_div_gcd_div_gcd hg, by exact_mod_cast hd', by exact_mod_cast hden,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hab (by positivity)) h.2.2⟩

theorem direction_exists {p q : ℕ} (ppq : q < p) (hq : 3 ≤ q) :
    Nonempty (Direction p q (scale q)) := by
  obtain ⟨hQ,hs,_⟩ := scale_bounds hq
  have hqz : (0:ℤ) < q := by omega
  obtain ⟨a,d,h⟩ := exists_good (p:ℤ) q (scale q) hqz hQ
  obtain ⟨ha,_⟩ := numerator_bounds hqz (by exact_mod_cast ppq)
    (by exact_mod_cast hQ) (by exact_mod_cast hs) h
  have hd := h.1
  have h' : Good p q (scale q) a.toNat d.toNat := by
    rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hd.le]; exact h
  let g := a.toNat.gcd d.toNat
  exact ⟨⟨(a.toNat/g, d.toNat/g), reduce_good hQ h'⟩⟩

def side {p q Q : ℕ} (w : Direction p q Q) : Bool :=
  decide (w.val.2*p ≤ w.val.1*q)

theorem side_injective {p q Q : ℕ} (hq : 0 < q) :
    Function.Injective (@side p q Q) := by
  rintro ⟨⟨a,d⟩, hc, h⟩ ⟨⟨A,D⟩, hc', h'⟩ he
  simp only [side, decide_eq_decide] at he
  have hs : (0 ≤ (a:ℤ)*q-d*p ∧ 0 ≤ (A:ℤ)*q-D*p) ∨
      ((a:ℤ)*q-d*p ≤ 0 ∧ (A:ℤ)*q-D*p ≤ 0) := by
    by_cases hb : d*p ≤ a*q
    · have hb' := he.mp hb
      exact Or.inl ⟨sub_nonneg.mpr (by exact_mod_cast hb), sub_nonneg.mpr (by exact_mod_cast hb')⟩
    · have hb' := fun h₂ => hb (he.mpr h₂)
      exact Or.inr ⟨sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hb)),
        sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hb'))⟩
  obtain ⟨hA, hD⟩ := reduced_same_side (by exact_mod_cast hq) h h' hc hc' hs
  change a = A at hA
  change d = D at hD
  subst A; subst D; rfl

noncomputable abbrev finiteDirections (p q Q : ℕ) (hq : 0 < q) : Fintype (Direction p q Q) :=
  Fintype.ofInjective _ (side_injective hq)

/-- There is one or there are two marked directions, counting reduced pairs. -/
theorem direction_count {p q : ℕ} (hp : q < p) (hq : 3 ≤ q) :
    letI := finiteDirections p q (scale q) (by omega)
    1 ≤ Fintype.card (Direction p q (scale q)) ∧ Fintype.card (Direction p q (scale q)) ≤ 2 := by
  let _ := finiteDirections p q (scale q) (by omega)
  have _ := direction_exists hp hq
  exact ⟨Fintype.card_pos, by simpa only [Fintype.card_bool] using
    Fintype.card_le_of_injective (@side p q (scale q)) (side_injective (by omega))⟩

/-- Pack the first and second power sums of up to two keys. Zero pads a missing key. -/
def packed (B x y : ℕ) := x+y+B*(x^2+y^2)

def unpackLargest (B z : ℕ) : ℕ :=
  let s := z % B
  (s + (2*(z/B)-s^2).sqrt)/2

theorem unpack_largest {B x y : ℕ} (hxy : x ≤ y) (hB : x+y < B) :
    unpackLargest B (packed B x y) = y := by
  have hpos : 0 < B := by omega
  have hm : packed B x y % B = x+y := by
    rw [packed, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]
  have hd : packed B x y / B = x^2+y^2 := by
    rw [packed, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hB, Nat.zero_add]
  unfold unpackLargest
  simp only [hm, hd]
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hxy
  have hid : 2*(x^2+(x+w)^2) = (x+(x+w))^2+w*w := by ring
  rw [hid, Nat.add_sub_cancel_left, Nat.sqrt_eq]
  omega

/-- End-to-end decoding when the larger packed multiplier is a marked direction. -/
theorem split_packed {p q x : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : q < p) (hq : 3 ≤ q)
    (w : Direction p q (scale q)) (hx : x ≤ w.val.1*w.val.2)
    (hB : x+w.val.1*w.val.2 < 2*(p*q)) :
    let k := unpackLargest (2*(p*q)) (packed (2*(p*q)) x (w.val.1*w.val.2))
    split? (p*q) k = some (p,q) ∨ split? (p*q) k = some (q,p) := by
  dsimp only
  rw [unpack_largest hx hB]
  obtain ⟨hQ, hs, hscale⟩ := scale_bounds hq
  exact split_good pp pq hp hQ hs hscale w.property.2

/-- Put the below-ratio key and the above-ratio key into separate base-n digits. -/
def sidePacked (n below above : ℕ) := below+n*above

def choosePacked (n z : ℕ) := if z % n = 0 then z / n else z % n

theorem choose_packed {n below above : ℕ} (hbelow : below < n) :
    choosePacked n (sidePacked n below above) = if below = 0 then above else below := by
  have hpos : 0 < n := by omega
  have hm : sidePacked n below above % n = below := by
    rw [sidePacked, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbelow]
  have hd : sidePacked n below above / n = above := by
    rw [sidePacked, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hbelow, Nat.zero_add]
  simp only [choosePacked, hm, hd]

theorem side_packed_bound {n below above : ℕ} (hb : below < n) (ha : above < n) :
    sidePacked n below above < n^2 := by
  unfold sidePacked
  nlinarith [Nat.mul_le_mul_left n (show above+1 ≤ n by omega)]

/-- For a fixed denominator and smaller factor, two admissible larger factors are close. -/
theorem fixed_direction_spread {a d p P q R : ℤ}
    (hp : |a*q-d*p| ≤ R) (hP : |a*q-d*P| ≤ R) : d*|p-P| ≤ 2*R := by
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  obtain ⟨hP₁,hP₂⟩ := abs_le.mp hP
  by_cases hs : 0 ≤ p-P
  · rw [abs_of_nonneg hs]
    nlinarith only [hp₁,hP₂]
  · rw [abs_of_nonpos (le_of_not_ge hs)]
    nlinarith only [hp₂,hP₁]

#eval split? (23*29) 20
#eval split? 8684057 1558

#print axioms direction_count
#print axioms unpack_largest
#print axioms exists_split
#print axioms split_sound
#print axioms reduced_same_side
#print axioms ratio_cut
#print axioms split_packed
#print axioms fixed_direction_spread
#print axioms choose_packed
#print axioms side_packed_bound

end SemiprimeDirections

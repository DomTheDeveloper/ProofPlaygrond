import FactoringLean.Alignment

namespace FactoringLean.Certificate

structure Triple where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr

structure Frame where
  a : Triple
  b : Triple
  c : Triple
  deriving Repr

def dot (a b : Triple) := a.x*b.x+a.y*b.y+a.z*b.z
def oneNorm (a : Triple) := |a.x|+|a.y|+|a.z|
def height (a : Triple) := max |a.x| (max |a.y| |a.z|)
def cross (a b : Triple) : Triple :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def dual (f : Frame) : Frame := ⟨cross f.b f.c,cross f.c f.a,cross f.a f.b⟩
def det (f : Frame) := dot f.a (cross f.b f.c)
def combine (f : Frame) (a b c : ℤ) : Triple :=
  ⟨f.a.x*a+f.b.x*b+f.c.x*c,f.a.y*a+f.b.y*b+f.c.y*c,f.a.z*a+f.b.z*b+f.c.z*c⟩

abbrev aligned (p q M : ℤ) (x : Triple) := M ∣ p*x.x-q*x.y-x.z
abbrev testsDual (p q M : ℤ) (a : Triple) :=
  a.x ≡ -a.z*p [ZMOD M] ∧ a.y ≡ a.z*q [ZMOD M]

theorem plane_dvd {p q M : ℤ} {a x : Triple} (hc : testsDual p q M a)
    (hv : aligned p q M x) : M ∣ dot a x := by
  have hm := ((hc.1.mul_right x.x).add (hc.2.mul_right x.y)).add_right (a.z*x.z)
  apply Int.modEq_zero_iff_dvd.mp
  apply hm.trans
  apply Int.modEq_zero_iff_dvd.mpr
  obtain ⟨v,hd⟩ := hv
  refine ⟨-a.z*v,?_⟩
  calc -a.z*p*x.x+a.z*q*x.y+a.z*x.z = -a.z*(p*x.x-q*x.y-x.z) := by ring
       _ = _ := by rw [hd]; ring

theorem dot_bound (a x : Triple) : |dot a x| ≤ oneNorm a*height x := by
  have hx : |x.x|≤height x := le_max_left ..
  have hy : |x.y|≤height x := le_trans (le_max_left ..) (le_max_right ..)
  have hz : |x.z|≤height x := le_trans (le_max_right ..) (le_max_right ..)
  calc |dot a x| ≤ |a.x*x.x+a.y*x.y|+|a.z*x.z| := abs_add_le ..
       _ ≤ (|a.x*x.x|+|a.y*x.y|)+|a.z*x.z| := add_le_add_left (abs_add_le ..) _
       _ ≤ _ := by
         rw [abs_mul,abs_mul,abs_mul]
         unfold oneNorm
         nlinarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg a.x),
           mul_le_mul_of_nonneg_left hy (abs_nonneg a.y),mul_le_mul_of_nonneg_left hz (abs_nonneg a.z)]

/-- An integral version of Cramer's formula, with no matrix library or inversion oracle. -/
theorem reconstruction (f : Frame) (x : Triple) :
    combine f (dot (dual f).a x) (dot (dual f).b x) (dot (dual f).c x) =
      ⟨det f*x.x,det f*x.y,det f*x.z⟩ := by
  dsimp [combine,dual,cross,dot,det]
  congr 1 <;> ring

abbrev validRows (p q M : ℤ) (f : Frame) :=
  testsDual p q M f.a ∧ testsDual p q M f.b ∧ testsDual p q M f.c

abbrev exclusionOK (p q M H : ℤ) (f : Frame) :=
  validRows p q M f ∧ det f≠0 ∧ oneNorm f.a*H<M ∧ oneNorm f.b*H<M ∧ oneNorm f.c*H<M

private theorem zero_dot {p q M H : ℤ} {a x : Triple} (ha : testsDual p q M a)
    (hv : aligned p q M x) (hs : oneNorm a*H<M) (hx : height x≤H) : dot a x=0 := by
  by_contra hn
  have hpos := abs_pos.mpr hn
  have hdiv : M ∣ |dot a x| := by
    rcases le_total 0 (dot a x) with h|h
    · rw [abs_of_nonneg h]; exact plane_dvd ha hv
    · rw [abs_of_nonpos h]; exact dvd_neg.mpr (plane_dvd ha hv)
  have hl := Int.le_of_dvd hpos hdiv
  have h₀ : 0≤oneNorm a := by unfold oneNorm; positivity
  have hh := (dot_bound a x).trans (mul_le_mul_of_nonneg_left hx h₀)
  omega

theorem excludes_all {p q M H : ℤ} {f : Frame} (hc : exclusionOK p q M H f)
    (x : Triple) (hv : aligned p q M x) (hx : height x≤H) : x=⟨0,0,0⟩ := by
  obtain ⟨⟨ha,hb,hd⟩,hdet,sa,sb,sd⟩ := hc
  have h1 := zero_dot ha hv sa hx
  have h2 := zero_dot hb hv sb hx
  have h3 := zero_dot hd hv sd hx
  have kn (a b c : Triple) (ha : dot a x=0) (hb : dot b x=0) (hc : dot c x=0) :
      dot a (cross b c)*x.x=0 ∧ dot a (cross b c)*x.y=0 ∧ dot a (cross b c)*x.z=0 := by
    have eqn : combine ⟨cross b c,cross c a,cross a b⟩ (dot a x) (dot b x) (dot c x) =
        ⟨dot a (cross b c)*x.x,dot a (cross b c)*x.y,dot a (cross b c)*x.z⟩ := by
      dsimp [combine,dot,cross]; congr 1 <;> ring
    rw [ha,hb,hc] at eqn
    simpa [combine] using eqn.symm
  obtain ⟨hx,hy,hz⟩ := kn f.a f.b f.c h1 h2 h3
  have dx := (mul_eq_zero.mp hx).resolve_left hdet
  have dy := (mul_eq_zero.mp hy).resolve_left hdet
  have dz := (mul_eq_zero.mp hz).resolve_left hdet
  cases x
  simp_all

/-- The admissibility conditions used by the square-root decoder. -/
abbrev eligible (v : Triple) :=
  0<v.x ∧ 0<v.y ∧ v.x%2=1 ∧ v.y%2=1 ∧ v.z%4=0

def offsets (n : ℕ) : List ℤ := (List.range (2*n+1)).map (fun i : ℕ => (i : ℤ)-n)

private theorem mem_offsets {v : ℤ} {n : ℕ} (h : |v|≤n) : v∈offsets n := by
  have hh := abs_le.mp h
  apply List.mem_map.mpr
  refine ⟨(v+n).toNat,List.mem_range.mpr ?_,?_⟩ <;> omega

def noShort (f : Frame) (A B C : ℕ) (H : ℤ) : Bool :=
  (offsets A).all fun a => (offsets B).all fun b => (offsets C).all fun c =>
    let v := combine f a b c
    decide (¬(eligible v ∧ height v<H))

abbrev coversBox (M H : ℤ) (f : Frame) (A B C : ℕ) :=
  oneNorm (dual f).a*H < M*((A:ℤ)+1) ∧ oneNorm (dual f).b*H < M*((B:ℤ)+1) ∧
    oneNorm (dual f).c*H < M*((C:ℤ)+1)

private theorem coordinate_bound {M H k : ℤ} {n : ℕ} {d v : Triple} (hM : 0<M)
    (h : dot d v=M*k) (hv : height v≤H) (hb : oneNorm d*H < M*((n:ℤ)+1)) :
    |k|≤n := by
  have h₀ : 0≤oneNorm d := by unfold oneNorm; positivity
  have hh := (dot_bound d v).trans (mul_le_mul_of_nonneg_left hv h₀)
  rw [h,abs_mul,abs_of_pos hM] at hh
  have := (mul_lt_mul_iff_right₀ hM).mp (hh.trans_lt hb)
  omega

/-- Complete finite check for the smallest positive odd-slope relation with offset a multiple of four.
All candidate triples in the infinite lattice of height < H have coefficients in the checked box. -/
theorem exact_lower {p q M H : ℤ} {f : Frame} {A B C : ℕ} (hM : 0<M) (hdet : det f=M)
    (hc : validRows p q M (dual f)) (hb : coversBox M H f A B C)
    (hs : noShort f A B C H = true) (v : Triple) (hg : eligible v) (hv : aligned p q M v) :
    H≤height v := by
  by_contra! hsmall
  obtain ⟨a,ha⟩ := plane_dvd hc.1 hv
  obtain ⟨b,hh⟩ := plane_dvd hc.2.1 hv
  obtain ⟨c,hd⟩ := plane_dvd hc.2.2 hv
  have h1 := coordinate_bound hM ha hsmall.le hb.1
  have h2 := coordinate_bound hM hh hsmall.le hb.2.1
  have h3 := coordinate_bound hM hd hsmall.le hb.2.2
  have eq := reconstruction f v
  rw [ha,hh,hd,hdet] at eq
  have hmul (r : ℤ) {x y : ℤ} (he : r*x=r*y) (hr : 0<r) : x=y := mul_left_cancel₀ hr.ne' he
  have heq : combine f a b c=v := by
    have hx := congrArg Triple.x eq
    have hy := congrArg Triple.y eq
    have hz := congrArg Triple.z eq
    cases v
    dsimp [combine] at hx hy hz ⊢
    congr 1 <;> apply hmul M (hr:=hM) <;> nlinarith only [hx,hy,hz]
  have h₁ := List.all_eq_true.mp hs a (mem_offsets h1)
  have h₂ := List.all_eq_true.mp h₁ b (mem_offsets h2)
  have h₃ := List.all_eq_true.mp h₂ c (mem_offsets h3)
  exact (of_decide_eq_true h₃) (heq ▸ ⟨hg,hsmall⟩)

end FactoringLean.Certificate

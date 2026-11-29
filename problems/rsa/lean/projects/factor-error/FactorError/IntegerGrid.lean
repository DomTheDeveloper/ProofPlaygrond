import FactorError.Records

namespace FactorError.IntegerGrid
open FactorError.Cases FactorError.Records Real
set_option maxRecDepth 24000
set_option maxHeartbeats 0

structure Box where
  lo : ℕ
  hi : ℕ
def advance (S a b : ℕ) (u : Box) : Box :=
  ⟨u.lo*a/S,(u.hi*b+S-1)/S⟩
def candidate (S i j : ℕ) := (4*i*j+S*(i+j))/(2*S*(i+j))
def test (N S : ℕ) (u v : Box) :=
  let c := candidate S u.lo v.lo
  decide (0<u.lo ∧ 0<v.lo ∧ 0<c ∧
    (2*c-1)*S*(u.lo+v.lo) < 4*u.lo*v.lo ∧
    4*u.hi*v.hi < (2*c+1)*S*(u.hi+v.hi) ∧ N%c≠0)

def check (N S a b : ℕ) : ℕ → Box → Bool
  | 0, _ => true
  | k+1, u =>
    let v := advance S a b u
    test N S u v && check N S a b k v

def encloses (S : ℕ) (u : Box) (x : ℝ) := (u.lo:ℝ)≤S*x ∧ S*x≤(u.hi:ℝ)

theorem advance_sound {S a b : ℕ} (s : 0<S) {r x : ℝ} (rx : 0≤x) (rr : 0≤r)
    (al : (a:ℝ)≤S*r) (bh : S*r≤(b:ℝ)) {u : Box} (hx : encloses S u x) :
    encloses S (advance S a b u) (x*r) := by
  have sp : 0<(S:ℝ) := by exact_mod_cast s
  have f : (u.lo*a/S)*S≤u.lo*a := Nat.div_mul_le_self _ _
  have g : u.hi*b≤((u.hi*b+S-1)/S)*S := by
    have rem := Nat.mod_lt (u.hi*b+S-1) s
    have div := Nat.div_add_mod (u.hi*b+S-1) S
    rw [Nat.mul_comm S] at div; omega
  have f' : ((u.lo*a/S:ℕ):ℝ)*S≤(u.lo:ℝ)*a := by exact_mod_cast f
  have g' : (u.hi:ℝ)*b≤(((u.hi*b+S-1)/S:ℕ):ℝ)*S := by exact_mod_cast g
  have l := f'.trans (mul_le_mul hx.1 al (Nat.cast_nonneg _) (mul_nonneg sp.le rx))
  have h := (mul_le_mul hx.2 bh (mul_nonneg sp.le rr) (Nat.cast_nonneg _)).trans g'
  constructor
  · apply (mul_le_mul_iff_left₀ sp).mp; dsimp [advance]; linarith
  · apply (mul_le_mul_iff_left₀ sp).mp; dsimp [advance]; linarith

private theorem mono_harmonic {l u x y : ℝ} (lo : 0<l) (hi : 0<u) (a : l≤x) (b : u≤y) :
    harmonic l u≤harmonic x y := by
  unfold harmonic
  apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
  have h₂ := mul_nonneg (mul_nonneg lo.le (lo.le.trans a)) (sub_nonneg.mpr b)
  have h₃ := mul_nonneg (mul_nonneg hi.le (hi.le.trans b)) (sub_nonneg.mpr a)
  nlinarith only [h₂,h₃]

private theorem scale_harmonic {S x y : ℝ} (sp : 0<S) (xp : 0<x) (yp : 0<y) :
    harmonic (S*x) (S*y)=S*harmonic x y := by unfold harmonic; field_simp

theorem checked_center {N S : ℕ} (s : 0<S) {u v : Box} {x y : ℝ}
    (ux : encloses S u x) (vy : encloses S v y) (ok : test N S u v=true) :
    ¬ round (harmonic x y) ∣ (N:ℤ) := by
  let c := candidate S u.lo v.lo
  change decide (_ ∧ _ ∧ 0<c ∧ _ ∧ _ ∧ _) = true at ok
  obtain ⟨lu,lv,cp,low,high,miss⟩ := of_decide_eq_true ok
  have sp : 0<(S:ℝ) := by exact_mod_cast s
  have ul : 0<(u.lo:ℝ) := by exact_mod_cast lu
  have vl : 0<(v.lo:ℝ) := by exact_mod_cast lv
  have xp : 0<x := pos_of_mul_pos_right (ul.trans_le ux.1) sp.le
  have yp : 0<y := pos_of_mul_pos_right (vl.trans_le vy.1) sp.le
  have hlow := mono_harmonic ul vl ux.1 vy.1
  have hhigh := mono_harmonic (mul_pos sp xp) (mul_pos sp yp) ux.2 vy.2
  rw [scale_harmonic sp xp yp] at hlow hhigh
  have leq : ((2*c-1:ℕ):ℝ)=2*(c:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1≤2*c)]; push_cast; ring
  have l : ((2*c-1:ℕ):ℝ)*S*((u.lo:ℝ)+v.lo)<4*u.lo*v.lo := by exact_mod_cast low
  rw [leq] at l
  have h : 4*(u.hi:ℝ)*v.hi<(2*(c:ℝ)+1)*S*((u.hi:ℝ)+v.hi) := by exact_mod_cast high
  have l' : ((c:ℝ)-1/2)*S<harmonic u.lo v.lo := by
    unfold harmonic; apply (lt_div_iff₀ (by positivity)).mpr; linarith
  have h' : harmonic u.hi v.hi<((c:ℝ)+1/2)*S := by
    unfold harmonic
    apply (div_lt_iff₀ (by linarith [ux.1,ux.2,vy.1,vy.2])).mpr
    linarith
  have cl : (c:ℝ)-1/2<harmonic x y := (mul_lt_mul_iff_left₀ sp).mp (by linarith [l'.trans_le hlow])
  have ch : harmonic x y<(c:ℝ)+1/2 := (mul_lt_mul_iff_left₀ sp).mp (by linarith [hhigh.trans_lt h'])
  have rounded : round (harmonic x y)=(c:ℤ) := round_eq_iff.mpr (by exact_mod_cast And.intro cl.le ch)
  rw [rounded,Int.natCast_dvd_natCast]; exact fun hd => miss (Nat.mod_eq_zero_of_dvd hd)

theorem checked_grid {N S a b : ℕ} (s : 0<S) {r : ℝ} (rr : 0<r)
    (al : (a:ℝ)≤S*r) (bh : S*r≤(b:ℝ)) (M : ℕ) {x : ℝ} (xp : 0<x) {u : Box}
    (hx : encloses S u x) (ok : check N S a b M u=true) {i : ℕ} (hi : i<M) :
    ¬ round (harmonic (x*r^i) (x*r^(i+1))) ∣ (N:ℤ) := by
  induction M generalizing x i u with
  | zero => omega
  | succ m ih =>
    simp only [check,Bool.and_eq_true] at ok
    obtain ⟨h₁,h₂⟩ := ok
    have v := advance_sound s xp.le rr.le al bh hx
    cases i with
    | zero => simpa using checked_center s hx v h₁
    | succ k =>
      have sign := ih (mul_pos xp rr) v h₂ (show k<m by omega)
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using sign

def scale : ℕ := 2^1217
def stepLo : ℕ := 2257005825853729605624673189845650438426313269903382088146858057611739729417346763879386852181245259525733562234068484924448619141670020509635975390316851956781782713292707062220475129028805892163137312173183234988968159308815809716773662274051116642091602534810277125674171200733651721380422765932383729636774001202993176069452453503403737585132315105646434896600130
def stepHi : ℕ := 2257005825853729605624673189845650438426313269903382088146858057611739729417346763879386852181245259525733562234068484924448619141670020509635975390316851956781782713292707062220475129028805892163137312173183234988968159308815809716773662274051116642091602534810277125674171200733651721380422765932383729636774001202993176069452453503403737585132315105646434896600132

def initial : Box := ⟨n21*scale/2^1024,(n21*scale+2^1024-1)/2^1024⟩
private theorem steps_certified : n21*stepLo^4096 ≤ 2^2048*scale^4096 ∧
    2^2048*scale^4096 ≤ n21*stepHi^4096 := by decide +kernel
private theorem cells_certified : check n21 scale stepLo stepHi 2048 initial=true := by decide +kernel


private theorem step_power {n B : ℝ} (hn : 0<n) (hb : 0<B) :
    n*(stepRatio (n/B) (sqrt n) 2048)^4096=B^2 := by
  let r := stepRatio (n/B) (sqrt n) 2048
  have span : n/B*r^2048=sqrt n := grid_span (div_pos hn hb) (sqrt_pos.mpr hn) (by decide)
  have e : n*r^2048=B*sqrt n := by field_simp at span; linarith only [span]
  have sq := congrArg (fun t : ℝ => t^2) e
  change (n*r^2048)^2=(B*sqrt n)^2 at sq
  rw [mul_pow,mul_pow,sq_sqrt hn.le] at sq
  change n*r^4096=B^2
  apply mul_left_cancel₀ hn.ne' (b := n*r^4096) (c := B^2)
  calc n*(n*r^4096) = n^2*(r^2048)^2 := by rw [←pow_mul]; ring
       _ = B^2*n := sq
       _ = n*B^2 := mul_comm _ _

private theorem bracket {n S a b Y r : ℝ} (hn : 0<n) (hs : 0<S) (hr : 0<r)
    (ha : 0≤a) (hb : 0≤b) (eq : n*r^4096=Y)
    (low : n*a^4096≤Y*S^4096) (high : Y*S^4096≤n*b^4096) :
    a≤S*r ∧ S*r≤b := by
  have e : Y*S^4096=n*(S*r)^4096 := by rw [←eq,mul_pow]; ring
  rw [e] at low high
  exact ⟨(pow_le_pow_iff_left₀ ha (mul_nonneg hs.le hr.le) (by decide : 4096≠0)).mp
    ((mul_le_mul_iff_right₀ hn).mp low),
    (pow_le_pow_iff_left₀ (mul_nonneg hs.le hr.le) hb (by decide : 4096≠0)).mp
    ((mul_le_mul_iff_right₀ hn).mp high)⟩

theorem case21_grid_miss : gridMiss n21 2048 := by
  let L := continuousLo n21
  let U := continuousHi n21
  let r := stepRatio L U 2048
  have nn : 0<n21 := by decide
  have hn : 0<(n21:ℝ) := by exact_mod_cast nn
  have ss : 0<scale := by decide
  have hs : 0<(scale:ℝ) := by exact_mod_cast ss
  have hb : 0<(2:ℝ)^1024 := by positivity
  have hl : 0<L := div_pos hn hb
  have hr : 0<r := exp_pos _
  have eq : (n21:ℝ)*r^4096 = (2:ℝ)^2048 := by
    have e := step_power hn hb
    change (n21:ℝ)*r^4096 = ((2:ℝ)^1024)^2 at e
    rw [←pow_mul] at e; exact e
  have bounds := bracket hn hs hr (Nat.cast_nonneg stepLo) (Nat.cast_nonneg stepHi) eq
    (by exact_mod_cast steps_certified.1) (by exact_mod_cast steps_certified.2)
  have initExact : initial.lo*2^1024=n21*scale ∧ initial.hi*2^1024=n21*scale := by decide +kernel
  have eq₁ : (initial.lo:ℝ)*2^1024=(n21:ℝ)*scale := by exact_mod_cast initExact.1
  have eq₂ : (initial.hi:ℝ)*2^1024=(n21:ℝ)*scale := by exact_mod_cast initExact.2
  have init : encloses scale initial L := by
    change _≤(scale:ℝ)*((n21:ℝ)/2^1024) ∧ (scale:ℝ)*((n21:ℝ)/2^1024)≤_
    rw [←mul_div_assoc]
    exact ⟨(le_div_iff₀ hb).mpr (by linarith only [eq₁]),
      (div_le_iff₀ hb).mpr (by linarith only [eq₂])⟩
  intro i hi
  exact checked_grid ss hr bounds.1 bounds.2 2048 hl init cells_certified hi
end FactorError.IntegerGrid

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer stopping tests for the unimodular sparse weight menu. -/
namespace Antiprime.SparseCells

noncomputable def cellScale (a b c d : ℝ) : ℝ :=
  (Real.sqrt a + Real.sqrt c) * (Real.sqrt b + Real.sqrt d) *
    (Real.sqrt (a*d) + Real.sqrt (b*c))^2

private lemma product_sum {x u : ℝ} (hx : 1 ≤ x) (hu : 1 ≤ u) :
    x^2+u^2 ≤ x*u*(x+u) := by
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hu),
    mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hx)]

private lemma root_product_gate {x y u v : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hdet : y*u < x*v) :
    4*(x^2+u^2)*(y^2+v^2) < (x+u)*(y+v)*(x*v+y*u)^2 := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  calc
    4*(x^2+u^2)*(y^2+v^2) ≤ 4*(x*u*(x+u))*(y*v*(y+v)) := by
      gcongr
      · exact product_sum hx hu
      · exact product_sum hy hv
    _ = (x+u)*(y+v)*(4*(x*v)*(y*u)) := by ring
    _ < (x+u)*(y+v)*(x*v+y*u)^2 := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      nlinarith [sq_pos_of_pos (sub_pos.mpr hdet)]

private lemma root_denominator_gate {x y u v : ℝ}
    (hx : 0 < x) (hu : 0 < u) (hxy : x ≤ y) (huv : u ≤ v) :
    4*x^2*u^2*(x^2+u^2) < (x+u)*(y+v)*(x*v+y*u)^2 := by
  have hy : 0 < y := hx.trans_le hxy
  have hv : 0 < v := hu.trans_le huv
  calc
    4*x^2*u^2*(x^2+u^2) < 4*x^2*u^2*(x+u)^2 := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      nlinarith [mul_pos hx hu]
    _ = (x+u)*(x+u)*(x*u+x*u)^2 := by ring
    _ ≤ (x+u)*(y+v)*(x*v+y*u)^2 := by gcongr

/-- Both integer tests certify a scale strictly larger than four times
the respective threshold. Only strict ordering of the slopes is needed here. -/
theorem scale_gates {a b c d : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hb : a ≤ b) (hd : c ≤ d) (hdet : b*c < a*d) :
    4*((a+c)*(b+d)) < cellScale a b c d ∧
    4*(a*c*(a+c)) < cellScale a b c d := by
  have a0 : 0 ≤ a := by linarith
  have b0 : 0 ≤ b := by linarith
  have c0 : 0 ≤ c := by linarith
  have d0 : 0 ≤ d := by linarith
  have xa : 1 ≤ Real.sqrt a := by simpa using Real.sqrt_le_sqrt ha
  have yb : 1 ≤ Real.sqrt b := by simpa using Real.sqrt_le_sqrt (ha.trans hb)
  have uc : 1 ≤ Real.sqrt c := by simpa using Real.sqrt_le_sqrt hc
  have vd : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt (hc.trans hd)
  have hdet' := Real.sqrt_lt_sqrt (mul_nonneg b0 c0) hdet
  rw [Real.sqrt_mul a0, Real.sqrt_mul b0] at hdet'
  have h₁ := root_product_gate xa yb uc vd hdet'
  have h₂ := root_denominator_gate (by linarith : 0 < Real.sqrt a)
    (by linarith : 0 < Real.sqrt c) (Real.sqrt_le_sqrt hb) (Real.sqrt_le_sqrt hd)
  simp only [Real.sq_sqrt a0, Real.sq_sqrt b0, Real.sq_sqrt c0,
    Real.sq_sqrt d0] at h₁ h₂
  unfold cellScale
  rw [Real.sqrt_mul a0, Real.sqrt_mul b0]
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- Either stopping comparison gives the desired certificate for integer cells. -/
theorem prune {a b c d K : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hb : a ≤ b)
    (hd : c ≤ d) (hdet : a*d = b*c+1)
    (stop : K ≤ a*c*(a+c) ∨ K ≤ (a+c)*(b+d)) :
    4*(K:ℝ) < cellScale a b c d := by
  have hpos : b*c < a*d := by omega
  obtain ⟨hp, hg⟩ := scale_gates (a := (a:ℝ)) (b := (b:ℝ))
    (c := (c:ℝ)) (d := (d:ℝ)) (by exact_mod_cast ha) (by exact_mod_cast hc)
    (by exact_mod_cast hb) (by exact_mod_cast hd) (by exact_mod_cast hpos)
  rcases stop with stop | stop
  · have h : (K:ℝ) ≤ a*c*(a+c) := by exact_mod_cast stop
    linarith
  · have h : (K:ℝ) ≤ (a+c)*(b+d) := by exact_mod_cast stop
    linarith

/-- Inserting the mediant preserves the two unit determinants and the cap. -/
theorem split {a b c d K : ℕ} (hdet : a*d = b*c+1)
    (keep : ¬(K ≤ a*c*(a+c) ∨ K ≤ (a+c)*(b+d))) :
    (a+c)*(b+d) < K ∧ a*(b+d) = b*(a+c)+1 ∧ (a+c)*d = (b+d)*c+1 := by
  constructor
  · exact lt_of_not_ge (fun h => keep (Or.inr h))
  constructor <;> nlinarith [hdet]


private lemma left_mono {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 < z) (ht : 0 < t) (hzt : z ≤ t) (hlo : y ≤ x*z) :
    (x*z-y)^2/z ≤ (x*t-y)^2/t := by
  apply (div_le_div_iff₀ hz ht).2
  have hm : y*y ≤ (x*z)*(x*t) :=
    mul_le_mul hlo (hlo.trans (mul_le_mul_of_nonneg_left hzt hx)) hy (by positivity)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hzt) (sub_nonneg.mpr hm)]

private lemma right_mono {u v z t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : 0 < z) (ht : 0 < t) (htz : t ≤ z) (hhi : u*z ≤ v) :
    (u*z-v)^2/z ≤ (u*t-v)^2/t := by
  apply (div_le_div_iff₀ hz ht).2
  have hm : (u*t)*(u*z) ≤ v*v :=
    mul_le_mul ((mul_le_mul_of_nonneg_left htz hu).trans hhi) hhi (by positivity) hv
  nlinarith only [mul_nonneg (sub_nonneg.mpr htz) (sub_nonneg.mpr hm)]

/-- The exact crossing value bounds the minimum throughout its unimodular cell. -/
theorem root_envelope {x y u v z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) (hz : 0 < z)
    (hdet : (x*v-y*u)*(x*v+y*u) = 1) (lo : y ≤ x*z) (hi : u*z ≤ v) :
    min ((x*z-y)^2) ((u*z-v)^2)/z ≤ 1/((x+u)*(y+v)*(x*v+y*u)^2) := by
  let t := (y+v)/(x+u)
  have ht : 0 < t := by dsimp [t]; positivity
  have hsum : 0 < x+u := by positivity
  have htId : (x+u)*t = y+v := by dsimp [t]; field_simp
  have hcross : ((x+u)*(x*t-y))*(x*v+y*u) = 1 := by
    calc
      _ = (x*v-y*u)*(x*v+y*u) := by
        congr 1
        nlinarith only [congrArg (fun w : ℝ => x*w) htId]
      _ = 1 := hdet
  have hpeak : (x*t-y)^2/t = 1/((x+u)*(y+v)*(x*v+y*u)^2) := by
    apply (div_eq_div_iff (ne_of_gt ht) (by positivity)).2
    calc
      (x*t-y)^2*((x+u)*(y+v)*(x*v+y*u)^2) =
          t*(((x+u)*(x*t-y))*(x*v+y*u))^2 := by rw [←htId]; ring
      _ = 1*t := by rw [hcross]; ring
  rw [←hpeak]
  rcases le_total z t with h | h
  · exact (div_le_div_of_nonneg_right (min_le_left ..) hz.le).trans
      (left_mono hx.le hy.le hz ht h lo)
  · have same : (u*t-v)^2 = (x*t-y)^2 := by
      have eq : u*t-v = -(x*t-y) := by linarith only [htId]
      rw [eq, neg_sq]
    exact (div_le_div_of_nonneg_right (min_le_right ..) hz.le).trans
      ((right_mono hu.le hv.le hz ht h hi).trans_eq (by rw [same]))

private theorem terminal_of_scale {a b c d K : ℕ} {r : ℝ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hb : a ≤ b) (hd : c ≤ d) (hK : 0 < K)
    (hdet : a*d = b*c+1) (gate : 4*(K:ℝ) < cellScale a b c d)
    (lo : (b:ℝ) ≤ a*r) (hi : (c:ℝ)*r ≤ d) :
    min ((Real.sqrt ((a:ℝ)*r)-Real.sqrt b)^2)
      ((Real.sqrt ((c:ℝ)*r)-Real.sqrt d)^2)/Real.sqrt r < 1/(4*(K:ℝ)) := by
  have a0 : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have b0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have c0 : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c by omega)
  have d0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have r0 : 0 < r := pos_of_mul_pos_right (b0.trans_le lo) a0.le
  have h₁ := Real.sqrt_le_sqrt lo
  have h₂ := Real.sqrt_le_sqrt hi
  rw [Real.sqrt_mul a0.le] at h₁ ⊢
  rw [Real.sqrt_mul c0.le] at h₂ ⊢
  have hdet' : (a:ℝ)*d = b*c+1 := by exact_mod_cast hdet
  have detRoots :
      (Real.sqrt a*Real.sqrt d-Real.sqrt b*Real.sqrt c)*
        (Real.sqrt a*Real.sqrt d+Real.sqrt b*Real.sqrt c) = 1 := by
    calc
      _ = (Real.sqrt a)^2*(Real.sqrt d)^2-(Real.sqrt b)^2*(Real.sqrt c)^2 := by ring
      _ = 1 := by rw [Real.sq_sqrt a0.le, Real.sq_sqrt b0.le,
                        Real.sq_sqrt c0.le, Real.sq_sqrt d0.le]; linarith
  have env := root_envelope (Real.sqrt_pos.2 a0) (Real.sqrt_pos.2 b0)
    (Real.sqrt_pos.2 c0) (Real.sqrt_pos.2 d0) (Real.sqrt_pos.2 r0) detRoots h₁ h₂
  apply env.trans_lt
  unfold cellScale at gate
  rw [Real.sqrt_mul a0.le, Real.sqrt_mul b0.le] at gate
  exact one_div_lt_one_div_of_lt (by positivity) gate

/-- A stopped integer cell certifies the sharp depth at every ratio in the cell. -/
theorem terminal_bound {a b c d K : ℕ} {r : ℝ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hb : a ≤ b) (hd : c ≤ d) (hK : 0 < K)
    (hdet : a*d = b*c+1) (stop : K ≤ a*c*(a+c) ∨ K ≤ (a+c)*(b+d))
    (lo : (b:ℝ) ≤ a*r) (hi : (c:ℝ)*r ≤ d) :
    min ((Real.sqrt ((a:ℝ)*r)-Real.sqrt b)^2)
      ((Real.sqrt ((c:ℝ)*r)-Real.sqrt d)^2)/Real.sqrt r < 1/(4*(K:ℝ)) := by
  exact terminal_of_scale ha hc hb hd hK hdet (prune ha hc hb hd hdet stop) lo hi

private lemma symmetric_root_gate {x y u v : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) :
    16 * (x^2*u^2*(x^2+u^2)*(y^2*v^2*(y^2+v^2))) <
      ((x+u)*(y+v)*(x*v+y*u)^2)^2 := by
  have hxu : x^2+u^2 < (x+u)^2 := by nlinarith [mul_pos hx hu]
  have hyv : y^2+v^2 < (y+v)^2 := by nlinarith [mul_pos hy hv]
  have ham : 4*x*y*u*v ≤ (x*v+y*u)^2 := by nlinarith [sq_nonneg (x*v-y*u)]
  calc
    _ = 16*x^2*u^2*y^2*v^2*((x^2+u^2)*(y^2+v^2)) := by ring
    _ < 16*x^2*u^2*y^2*v^2*((x+u)^2*(y+v)^2) := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      exact (mul_lt_mul_of_pos_right hxu (by positivity : 0 < y^2+v^2)).trans
        (mul_lt_mul_of_pos_left hyv (by positivity))
    _ = ((x+u)*(y+v)*(4*x*y*u*v))^2 := by ring
    _ ≤ _ := by gcongr

/-- The symmetric integer test applies uniformly to high ratios as well. -/
theorem terminal_bound_symmetric {a b c d K : ℕ} {r : ℝ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hb : a ≤ b) (hd : c ≤ d) (hK : 0 < K)
    (hdet : a*d = b*c+1)
    (stop : K^2 ≤ a*c*(a+c)*(b*d*(b+d)) ∨ K ≤ (a+c)*(b+d))
    (lo : (b:ℝ) ≤ a*r) (hi : (c:ℝ)*r ≤ d) :
    min ((Real.sqrt ((a:ℝ)*r)-Real.sqrt b)^2)
      ((Real.sqrt ((c:ℝ)*r)-Real.sqrt d)^2)/Real.sqrt r < 1/(4*(K:ℝ)) := by
  rcases stop with h | h
  · apply terminal_of_scale ha hc hb hd hK hdet _ lo hi
    have a0 : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
    have b0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    have c0 : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c by omega)
    have d0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have g := symmetric_root_gate (Real.sqrt_pos.2 a0) (Real.sqrt_pos.2 b0)
      (Real.sqrt_pos.2 c0) (Real.sqrt_pos.2 d0)
    simp only [Real.sq_sqrt a0.le, Real.sq_sqrt b0.le, Real.sq_sqrt c0.le,
      Real.sq_sqrt d0.le] at g
    have hh : (K:ℝ)^2 ≤ a*c*(a+c)*(b*d*(b+d)) := by exact_mod_cast h
    unfold cellScale
    rw [Real.sqrt_mul a0.le, Real.sqrt_mul b0.le]
    have pos : 0 < (Real.sqrt a+Real.sqrt c)*(Real.sqrt b+Real.sqrt d)*
        (Real.sqrt a*Real.sqrt d+Real.sqrt b*Real.sqrt c)^2 := by positivity
    apply (sq_lt_sq₀ (by positivity) pos.le).mp
    calc
      (4*(K:ℝ))^2 = (16:ℝ)*(K:ℝ)^2 := by ring
      _ ≤ (16:ℝ)*((a:ℝ)*c*(a+c)*((b:ℝ)*d*(b+d))) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ < _ := g
  · exact terminal_bound ha hc hb hd hK hdet (Or.inr h) lo hi

end Antiprime.SparseCells

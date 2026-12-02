import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace FactorError
open Real

/-- The product-only ratio estimate at a positive probe. -/
def ratio (N G : ℝ) := max (G^2 / N) (N / G^2)
def logError (p q G : ℝ) := log (ratio (p*q) G / (q/p))
def vertex (x c h : ℝ) := 2 * |x-c| - h

theorem log_ratio {N G : ℝ} (hn : 0 < N) (hg : 0 < G) :
    log (ratio N G) = 2 * |log G - log (sqrt N)| := by
  have ha : 0 < G^2/N := by positivity
  have hb : 0 < N/G^2 := by positivity
  have hmax : log (max (G^2/N) (N/G^2)) = max (log (G^2/N)) (log (N/G^2)) := by
    rcases le_total (G^2/N) (N/G^2) with h|h
    · rw [max_eq_right h, max_eq_right (log_le_log ha h)]
    · rw [max_eq_left h, max_eq_left (log_le_log hb h)]
  rw [ratio,hmax,log_div (ne_of_gt (sq_pos_of_pos hg)) hn.ne',
    log_div hn.ne' (ne_of_gt (sq_pos_of_pos hg)),log_pow,log_sqrt hn.le]
  rcases le_total (log G) (log N/2) with h|h
  · rw [abs_of_nonpos (by linarith),max_eq_right (by push_cast; linarith)]
    push_cast; ring
  · rw [abs_of_nonneg (by linarith),max_eq_left (by push_cast; linarith)]
    push_cast; ring

theorem error_curve {p q G : ℝ} (hp : 0 < p) (hq : 0 < q) (hg : 0 < G) :
    logError p q G = vertex (log G) (log (sqrt (p*q))) (log (q/p)) := by
  have hr : 0 < ratio (p*q) G :=
    lt_of_lt_of_le (by positivity : 0 < G^2/(p*q)) (le_max_left _ _)
  rw [logError,log_div hr.ne' (div_pos hq hp).ne',log_ratio (mul_pos hp hq) hg,vertex]

theorem left_line {x c h : ℝ} (hx : x ≤ c) : vertex x c h = -2*x+(2*c-h) := by
  rw [vertex, abs_of_nonpos (sub_nonpos.mpr hx)]; ring

theorem right_line {x c h : ℝ} (hx : c ≤ x) : vertex x c h = 2*x-(2*c+h) := by
  rw [vertex, abs_of_nonneg (sub_nonneg.mpr hx)]; ring

theorem vertex_minimum (x c h : ℝ) : -h ≤ vertex x c h := by
  unfold vertex; linarith [abs_nonneg (x-c)]

theorem vertex_minimum_iff (x c h : ℝ) : vertex x c h = -h ↔ x = c := by
  rw [vertex]; constructor
  · intro h; exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
  · rintro rfl; simp

theorem vertex_zeros (x c h : ℝ) : vertex x c h = 0 ↔
    (0 ≤ h ∧ (x = c-h/2 ∨ x = c+h/2)) := by
  unfold vertex
  rcases le_total x c with hl|hr
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)]; constructor
    · intro e; exact ⟨by linarith,Or.inl (by linarith)⟩
    · rintro ⟨_,hh|hh⟩ <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hr)]; constructor
    · intro e; exact ⟨by linarith,Or.inr (by linarith)⟩
    · rintro ⟨_,hh|hh⟩ <;> linarith

theorem factor_zeros {p q G : ℝ} (hp : 0 < p) (hq : p ≤ q) (hg : 0 < G) :
    logError p q G = 0 ↔ G = p ∨ G = q := by
  have hq' := hp.trans_le hq
  have hc : log (sqrt (p*q)) = (log p + log q)/2 := by
    rw [log_sqrt (mul_nonneg hp.le hq'.le), log_mul hp.ne' hq'.ne']
  have hh : log (q/p) = log q - log p := log_div hq'.ne' hp.ne'
  rw [error_curve hp hq' hg,vertex_zeros,hc,hh]
  have h0 : 0 ≤ log q - log p := sub_nonneg.mpr (log_le_log hp hq)
  have a : (log p + log q)/2 - (log q-log p)/2 = log p := by ring
  have b : (log p + log q)/2 + (log q-log p)/2 = log q := by ring
  simp [h0,a,b,log_injOn_pos.eq_iff hg hp,log_injOn_pos.eq_iff hg hq']

theorem probe_difference (x y c h : ℝ) :
    vertex x c h - vertex y c h = 2*(|x-c|-|y-c|) := by unfold vertex; ring

theorem anchored_height (x c h e : ℝ) (he : e = vertex x c h) :
    h = 2*|x-c| - e := by unfold vertex at he; linarith

theorem left_relative {p q G : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hg : 0 < G) (hl : G^2 ≤ p*q) :
    ratio (p*q) G / (q/p) = (p/G)^2 := by
  have a : G^2/(p*q) ≤ 1 := (div_le_one (mul_pos hp hq)).mpr hl
  have b : 1 ≤ p*q/G^2 := (one_le_div (sq_pos_of_pos hg)).mpr hl
  rw [ratio,max_eq_right (a.trans b)]
  field_simp

theorem higher_bit {p G : ℝ} (hp : 0 < p) (hg : 0 < G) :
    0 < 100*((p/G)^2-1) ↔ G < p := by
  have h : 0 < p/G := div_pos hp hg
  constructor
  · intro h'; apply (one_lt_div hg).mp; by_contra! h1
    nlinarith [mul_nonneg h.le (sub_nonneg.mpr h1)]
  · intro h'; have h1 := (one_lt_div hg).mpr h'
    nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < p/G+1 by linarith)]

theorem feasible_band {p q B : ℝ} (hp : 0 < p) (ho : p ≤ q) (hb : q < B) :
    (p*q)/B < p ∧ p ≤ sqrt (p*q) := by
  have hq := hp.trans_le ho
  constructor
  · exact (div_lt_iff₀ (hq.trans hb)).mpr (mul_lt_mul_of_pos_left hb hp)
  · have : sqrt (p*p) ≤ sqrt (p*q) := sqrt_le_sqrt (mul_le_mul_of_nonneg_left ho hp.le)
    simpa [Real.sqrt_mul_self hp.le] using this

theorem full_width_ratio {N B : ℝ} (hb : 0 < B) (h : B^2/2 ≤ N) :
    B / sqrt N ≤ sqrt 2 := by
  have hn : 0 < N := by nlinarith [sq_pos_of_pos hb]
  apply (div_le_iff₀ (sqrt_pos.2 hn)).mpr
  have eq0 : (sqrt 2 * sqrt N)^2 = 2*N := by rw [mul_pow,sq_sqrt (by norm_num),sq_sqrt hn.le]
  nlinarith [mul_nonneg (sqrt_nonneg 2) (sqrt_nonneg N),sq_nonneg (B-sqrt 2*sqrt N),
    mul_pos hb (show 0 < sqrt 2 * sqrt N by positivity)]

end FactorError

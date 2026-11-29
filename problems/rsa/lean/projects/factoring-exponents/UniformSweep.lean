import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace SemiprimeSweep

/-- One continuous balanced test ratio suffices. In the square-root ratio
coordinate x, the direction 1 and the next possible rational slope leave
an interval free of centers. H=t² and rootN is the square root of N. -/
theorem continuousSweep {u v : ℕ} {t a x rootN J : ℝ} (ht : 1 ≤ t)
    (hv : 1 ≤ v) (cap : (u:ℝ)*v ≤ t^2) (ha : 0≤a)
    (slope : a^2*(v:ℝ)=u) (chosen : x=1+1/(8*t)) (hN : 0≤rootN)
    (reach : (v:ℝ)*rootN*(x-a)^2 ≤ 2*J*x) :
    1 ≤ x ∧ x^2 ≤ 2 ∧ rootN ≤ 256*t^2*J := by
  have ht' : 0<t := by linarith
  have hv' : (1:ℝ)≤v := by exact_mod_cast hv
  have hx : 8*t*x=8*t+1 := by rw [chosen]; field_simp
  have hx₀ : 0<x := by rw [chosen]; positivity
  have hx₂ : x≤2 := by rw [chosen]; have := (div_le_one (by positivity : 0<8*t)).2 (show 1≤8*t by linarith); linarith
  have hxbal : x^2≤2 := by
    have e : 1/(8*t) ≤ (1/8:ℝ) := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have z : x≤9/8 := by linarith
    nlinarith [pow_le_pow_left₀ hx₀.le z 2]
  have dist : 1 ≤ (8*t*(x-a))^2 := by
    by_cases hs : u≤v
    · have cast : (u:ℝ)≤v := by exact_mod_cast hs
      have a1 : a≤1 := by
        by_contra! hh
        have gt : (1:ℝ)<a^2 := by nlinarith [sq_nonneg (a-1)]
        nlinarith [mul_pos (sub_pos.mpr gt) (show (0:ℝ)<v by linarith)]
      have := mul_nonneg ht'.le (sub_nonneg.mpr a1)
      have pos : 1≤8*t*(x-a) := by linarith only [hx,this]
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) pos 2
    · have uv : (v:ℝ)+1 ≤ u := by exact_mod_cast (show v+1≤u by omega)
      have vt : (v:ℝ)≤t := by
        have hsq : (v:ℝ)^2≤t^2 := by nlinarith [mul_nonneg (show 0≤(u:ℝ)-v by linarith) (show (0:ℝ)≤v by positivity)]
        exact (pow_le_pow_iff_left₀ (by positivity) ht'.le (by decide : 2≠0)).mp hsq
      have inc : 1≤t*(a^2-1) := by
        have av : 0≤a^2-1 := by
          by_contra! hh
          nlinarith [mul_neg_of_neg_of_pos hh (show (0:ℝ)<v by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.mpr vt) av]
      have sep : 1 ≤ 4*t*(a-1) := by
        by_contra! hh
        have a2 : a ≤ 2 := by
          by_contra! hh'
          nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0≤a-1 by linarith)]
        have a1 : 1≤a := by
          by_contra! lt
          have : a^2<1 := by simpa using pow_lt_one₀ ha lt (by decide : 2≠0)
          nlinarith [mul_neg_of_pos_of_neg ht' (sub_neg.mpr this)]
        have := mul_nonneg (mul_nonneg ht'.le (sub_nonneg.mpr a1)) (show 0≤2-a by linarith)
        nlinarith
      have neg : 1≤ -(8*t*(x-a)) := by nlinarith only [hx,sep]
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) neg 2
  have jpos : 0≤J := by
    by_contra! hn
    have := mul_neg_of_neg_of_pos (show 2*J<0 by linarith) hx₀
    have := mul_nonneg (mul_nonneg (show (0:ℝ)≤v by positivity) hN) (sq_nonneg (x-a))
    linarith
  have lhs : rootN ≤ (v:ℝ)*rootN*(8*t*(x-a))^2 :=
    le_trans (show rootN ≤ (v:ℝ)*rootN by nlinarith [mul_nonneg (sub_nonneg.mpr hv') hN])
      (by simpa using mul_le_mul_of_nonneg_left dist (mul_nonneg (show (0:ℝ)≤v by positivity) hN))
  have mult := mul_le_mul_of_nonneg_right reach (sq_nonneg (8*t))
  have mulx := mul_le_mul_of_nonneg_right hx₂ (mul_nonneg jpos (sq_nonneg t))
  have hxone : 1 ≤ x := by
    rw [chosen]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨hxone, hxbal, ?_⟩
  nlinarith only [lhs,mult,mulx]

end SemiprimeSweep

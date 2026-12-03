import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two adjacent primitive rational weights control the square-root residual. -/
namespace Antiprime.WeightEnvelope

private theorem sqrt_dominates {A B X Y h : ℝ}
    (hB : 0 ≤ B) (hAB : B ≤ A) (hY : 0 ≤ Y) (hh : 1 ≤ h)
    (hy : Y ≤ h*B) (hgap : h*(A-B) ≤ X-Y) :
    Real.sqrt A - Real.sqrt B ≤ Real.sqrt X - Real.sqrt Y := by
  have ha := Real.sqrt_le_sqrt hAB
  have hb := Real.sqrt_nonneg B
  have hA := hB.trans hAB
  have hh0 : 0 ≤ h := by linarith
  have hs : Real.sqrt h ≤ h := (Real.sqrt_le_left hh0).2 (by nlinarith [mul_nonneg hh0 (sub_nonneg.mpr hh)])
  have hy' : Real.sqrt Y ≤ h * Real.sqrt B :=
    (Real.sqrt_le_sqrt hy).trans ((Real.sqrt_mul hh0 B) ▸ mul_le_mul_of_nonneg_right hs hb)
  have hg : Real.sqrt A - Real.sqrt B + 2*Real.sqrt Y ≤ h*(Real.sqrt A + Real.sqrt B) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr ha)]
  have hid : (Real.sqrt A - Real.sqrt B)*(Real.sqrt A + Real.sqrt B) = A-B := by
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]
  have hsquare : (Real.sqrt Y + (Real.sqrt A - Real.sqrt B))^2 ≤ X := by
    have hprod := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ha)
    rw [show (Real.sqrt A - Real.sqrt B)*(h*(Real.sqrt A + Real.sqrt B)) =
      h*((Real.sqrt A - Real.sqrt B)*(Real.sqrt A + Real.sqrt B)) by ring, hid] at hprod
    nlinarith [Real.sq_sqrt hY]
  linarith [Real.le_sqrt_of_sq_le hsquare]

/-- A point on the left of a unimodular cell has coordinates H u - I v;
H is a positive integer and I is nonnegative. -/
theorem left_coordinates {a b c d e f : ℕ} (det : a*d=b*c+1) (he : 0<e)
    (left : f*a ≤ e*b) : ∃ H I : ℤ, 1≤H ∧ 0≤I ∧
      H*a = e + I*c ∧ H*b = f + I*d := by
  have hd : (a:ℤ)*d=b*(c:ℤ)+1 := by exact_mod_cast det
  let H : ℤ := (e:ℤ)*d-(f:ℤ)*c
  let I : ℤ := (e:ℤ)*b-(f:ℤ)*a
  have hi : 0≤I := by
    dsimp [I]
    exact sub_nonneg.mpr (by exact_mod_cast left)
  have h₁ : H*a=e+I*c := by dsimp [H,I]; linear_combination (e:ℤ)*hd
  have h₂ : H*b=f+I*d := by dsimp [H,I]; linear_combination (f:ℤ)*hd
  have hh : 0<H := by
    by_contra! hn
    have t := mul_nonpos_of_nonpos_of_nonneg hn (Int.natCast_nonneg a)
    have j0 := mul_nonneg hi (Int.natCast_nonneg c)
    have ep : 0<(e:ℤ) := by exact_mod_cast he
    linarith
  exact ⟨H,I,by omega,hi,h₁,h₂⟩

/-- Signed left-hand residual grows for every rational ray outside the cell. -/
theorem left_dominates {a b c d e f : ℕ} {r : ℝ}
    (det : a*d=b*c+1) (he : 0<e) (left : f*a≤e*b)
    (lo : (b:ℝ)≤a*r) (hi : c*r≤(d:ℝ)) :
    Real.sqrt (a*r)-Real.sqrt b ≤ Real.sqrt (e*r)-Real.sqrt f := by
  obtain ⟨H,I,hh,hi0,h₁,h₂⟩ := left_coordinates det he left
  have hH : (1:ℝ)≤H := by exact_mod_cast hh
  have hI : (0:ℝ)≤I := by exact_mod_cast hi0
  have hA : (H:ℝ)*a=e+(I:ℝ)*c := by exact_mod_cast h₁
  have hB : (H:ℝ)*b=f+(I:ℝ)*d := by exact_mod_cast h₂
  apply sqrt_dominates (h := (H:ℝ)) (by positivity) lo (by positivity) hH
  · nlinarith [mul_nonneg hI (Nat.cast_nonneg d : (0:ℝ)≤d)]
  · have hAr := congrArg (fun x : ℝ => x*r) hA
    nlinarith [mul_nonneg hI (sub_nonneg.mpr hi)]

/-- The same control by the right endpoint follows by reversing both coordinates. -/
theorem right_dominates {a b c d e f : ℕ} {r : ℝ} (hr : 0≤r)
    (det : a*d=b*c+1) (hf : 0<f) (right : e*d≤f*c)
    (lo : (b:ℝ)≤a*r) (hi : c*r≤(d:ℝ)) :
    Real.sqrt d-Real.sqrt (c*r) ≤ Real.sqrt f-Real.sqrt (e*r) := by
  have rev : d*a=c*b+1 := by simpa [Nat.mul_comm] using det
  obtain ⟨H,I,hh,hi0,h₁,h₂⟩ := left_coordinates rev hf right
  have hH : (1:ℝ)≤H := by exact_mod_cast hh
  have hI : (0:ℝ)≤I := by exact_mod_cast hi0
  have hD : (H:ℝ)*d=f+(I:ℝ)*b := by exact_mod_cast h₁
  have hC : (H:ℝ)*c=e+(I:ℝ)*a := by exact_mod_cast h₂
  have hCr := congrArg (fun x : ℝ => x*r) hC
  apply sqrt_dominates (h := (H:ℝ)) (by positivity) hi (by positivity) hH
  · have u := mul_nonneg (mul_nonneg hI (Nat.cast_nonneg a : (0:ℝ)≤a)) hr
    nlinarith
  · nlinarith [mul_nonneg hI (sub_nonneg.mpr lo)]

/-- Given the bracketing unimodular rays, every candidate outside the cell
has residual at least the minimum of the two endpoint residuals. -/
theorem two_endpoint_bound {a b c d e f : ℕ} {r : ℝ} (hr : 0≤r)
    (det : a*d=b*c+1) (he : 0<e) (hf : 0<f)
    (outside : f*a≤e*b ∨ e*d≤f*c)
    (lo : (b:ℝ)≤a*r) (hi : c*r≤(d:ℝ)) :
    min (Real.sqrt (a*r)-Real.sqrt b) (Real.sqrt d-Real.sqrt (c*r)) ≤
      |Real.sqrt (e*r)-Real.sqrt f| := by
  rcases outside with left | right
  · exact (min_le_left ..).trans ((left_dominates det he left lo hi).trans (le_abs_self _))
  · rw [abs_sub_comm]
    exact (min_le_right ..).trans ((right_dominates hr det hf right lo hi).trans (le_abs_self _))

/-- If the mediant exceeds the product cap, no allowed ray can lie strictly
between two determinant-one rays. -/
theorem outside_of_cap {a b c d e f K : ℕ} (det : a*d=b*c+1)
    (med : K<(a+c)*(b+d)) (cap : e*f≤K) : f*a≤e*b ∨ e*d≤f*c := by
  by_contra! inside
  obtain ⟨hl,hr⟩ := inside
  have hd : (a:ℤ)*d=b*(c:ℤ)+1 := by exact_mod_cast det
  have hl' : (e:ℤ)*b < (f:ℤ)*a := by exact_mod_cast hl
  have hr' : (f:ℤ)*c < (e:ℤ)*d := by exact_mod_cast hr
  let H : ℤ := (e:ℤ)*d-(f:ℤ)*c
  let I : ℤ := (f:ℤ)*a-(e:ℤ)*b
  have hH : 1≤H := by dsimp [H]; omega
  have hI : 1≤I := by dsimp [I]; omega
  have hX : (e:ℤ)=H*a+I*c := by dsimp [H,I]; linear_combination -(e:ℤ)*hd
  have hY : (f:ℤ)=H*b+I*d := by dsimp [H,I]; linear_combination -(f:ℤ)*hd
  have comp (l : ℕ) (u : ℤ) (hu : 1≤u) : (l:ℤ)≤u*l := by
    simpa using mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg l)
  have h1 : a+c≤e := by
    have hz : (a:ℤ)+c≤e := by linarith [comp a H hH, comp c I hI]
    exact_mod_cast hz
  have h2 : b+d≤f := by
    have hz : (b:ℤ)+d≤f := by linarith [comp b H hH, comp d I hI]
    exact_mod_cast hz
  exact (Nat.not_le_of_lt med) ((Nat.mul_le_mul h1 h2).trans cap)

/-- The two endpoint residuals bound every admissible weight. The mediant
condition and determinant certify the cell without enumerating any other ray. -/
theorem cap_two_endpoints {a b c d e f K : ℕ} {r : ℝ} (hr : 0≤r)
    (det : a*d=b*c+1) (med : K<(a+c)*(b+d)) (cap : e*f≤K)
    (he : 0<e) (hf : 0<f) (lo : (b:ℝ)≤a*r) (hi : c*r≤(d:ℝ)) :
    min (Real.sqrt (a*r)-Real.sqrt b) (Real.sqrt d-Real.sqrt (c*r)) ≤
      |Real.sqrt (e*r)-Real.sqrt f| :=
  two_endpoint_bound hr det he hf (outside_of_cap det med cap) lo hi

/-- Specialization to the first cell on the balanced interval. Both test
weights are allowed as soon as M(M+1)≤K and K≥1. -/
theorem first_cell {M K e f : ℕ} {r : ℝ}
    (med : K<(M+1)*(M+2)) (cap : e*f≤K) (he : 0<e) (hf : 0<f)
    (lo : 1≤r) (hi : (M:ℝ)*r≤(M:ℝ)+1) :
    min (Real.sqrt r-1) (Real.sqrt (M+1:ℕ)-Real.sqrt (M*r)) ≤
      |Real.sqrt (e*r)-Real.sqrt f| := by
  have hm : K<(1+M)*(1+(M+1)) := by
    rw [show 1+M=M+1 by omega, show 1+(M+1)=M+2 by omega]
    exact med
  have det : 1*(M+1)=1*M+1 := by simp
  simpa using cap_two_endpoints (a:=1) (b:=1) (c:=M) (d:=M+1) (by linarith : 0≤r)
    det hm cap he hf (by simpa using lo) (by simpa using hi)

end Antiprime.WeightEnvelope

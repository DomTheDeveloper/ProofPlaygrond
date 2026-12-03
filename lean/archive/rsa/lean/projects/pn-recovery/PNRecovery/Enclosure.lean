module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

public section

/-! # Exact hyperbola enclosures over ordered fields
By Dom the Developer. Square witnesses make these results applicable to both
rational and real points without assuming a numerical square-root oracle.
-/
namespace PNRecovery.Enclosure
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem support_of_square_certificate {N b r C t y : K}
    (hN : 0 < N) (hb : 0 < b) (hy : 0 ≤ y)
    (hy2 : y^2=N+t^2) (hC : C^2≤N*(b^2-r^2)) : r*t+C≤b*y := by
  have hrem : 0≤(N*(b^2-r^2)-C^2)*(N+t^2) :=
    mul_nonneg (sub_nonneg.mpr hC) (by positivity)
  have hid : N*((b*y)^2-(r*t+C)^2) =
      (N*r-C*t)^2+(N*(b^2-r^2)-C^2)*(N+t^2) := by
    rw [mul_pow b y, hy2]
    ring
  have hsq : (r*t+C)^2≤(b*y)^2 := by
    have hn : 0≤N*((b*y)^2-(r*t+C)^2) := by
      rw [hid]
      exact add_nonneg (sq_nonneg _) hrem
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hN).mp hn)
  exact le_of_sq_le_sq hsq (mul_nonneg hb.le hy)

/-- Cauchy's supporting line, including its exact square-root instance. -/
theorem support_line {N m t c y : K} (hN : 0<N)
    (hy : 0≤y) (hy2 : y^2=N+t^2) (hc : c^2=N*(1-m^2)) : m*t+c≤y := by
  have H := support_of_square_certificate (b := (1 : K)) (r := m) (C := c)
    hN zero_lt_one hy hy2 (by simpa using hc.le)
  simpa using H

/-- Upper endpoint square bounds enclose every intermediate hyperbola point. -/
theorem chord_above {N u v F G α β y : K}
    (hN : 0≤N) (hF : 0≤F) (hG : 0≤G)
    (hFu : N+u^2≤F^2) (hGv : N+v^2≤G^2)
    (hα : 0≤α) (hβ : 0≤β) (hab : α+β=1)
    (_hy : 0≤y) (hy2 : y^2=N+(α*u+β*v)^2) : y≤α*F+β*G := by
  have hcross : N+u*v≤F*G := by
    have hp1 := mul_nonneg (sub_nonneg.mpr hFu) (sq_nonneg G)
    have hp2 := mul_nonneg (by positivity : 0≤N+u^2) (sub_nonneg.mpr hGv)
    have hp3 := mul_nonneg hN (sq_nonneg (u-v))
    have hsq : (N+u*v)^2≤(F*G)^2 := by nlinarith only [hp1,hp2,hp3]
    exact le_of_sq_le_sq hsq (mul_nonneg hF hG)
  have hprod := mul_nonneg (mul_nonneg hα hβ) (sub_nonneg.mpr hcross)
  have h1 := mul_nonneg (sq_nonneg α) (sub_nonneg.mpr hFu)
  have h2 := mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hGv)
  have hsq : N+(α*u+β*v)^2≤(α*F+β*G)^2 := by
    have hsum := congrArg (fun x : K => N*x^2) hab
    nlinarith only [hprod,h1,h2,hsum]
  exact le_of_sq_le_sq (hy2.trans_le hsq)
    (add_nonneg (mul_nonneg hα hF) (mul_nonneg hβ hG))

theorem rounded_chord {N Q u h j A B y : K}
    (hN : 0≤N) (hQ : 0<Q) (hh : 0<h) (hj0 : 0≤j) (hjh : j≤h)
    (hA0 : 0≤A+1) (hB0 : 0≤B+1)
    (hA : Q^2*(N+u^2)≤(A+1)^2) (hB : Q^2*(N+(u+h)^2)≤(B+1)^2)
    (hy : 0≤y) (hy2 : y^2=N+(u+j)^2) :
    y≤((A+1)*h+(B-A)*j)/(Q*h) := by
  have hAu : N+u^2≤((A+1)/Q)^2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hQ)]
    nlinarith only [hA]
  have hBv : N+(u+h)^2≤((B+1)/Q)^2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hQ)]
    nlinarith only [hB]
  have hα : 0≤(h-j)/h := div_nonneg (by linarith) hh.le
  have hβ : 0≤j/h := div_nonneg hj0 hh.le
  have hab : (h-j)/h+j/h=1 := by field_simp [hh.ne']; ring
  have heq1 : (h-j)/h*u+j/h*(u+h)=u+j := by field_simp [hh.ne']; ring
  have heq2 : (h-j)/h*((A+1)/Q)+j/h*((B+1)/Q)=
      ((A+1)*h+(B-A)*j)/(Q*h) := by field_simp [hQ.ne',hh.ne']; ring
  have H := chord_above hN (div_nonneg hA0 hQ.le) (div_nonneg hB0 hQ.le)
    hAu hBv hα hβ hab hy (by simpa [heq1] using hy2)
  simpa [heq2] using H

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem parallel_area_identity {Q h J C : K} (hQ : Q≠0) (hh : h≠0) :
    h*((J-C)/(Q*h))=(J-C)/Q := by field_simp

theorem parallel_area_certificate {Q D J C : K} (hQ : 0<Q)
    (hc : 0≤2*(J-C)) (hb : 2*(J-C)<D*Q) :
    0≤(J-C)/Q ∧ (J-C)/Q<D/2 := by
  constructor
  · exact div_nonneg (by linarith) hQ.le
  · apply (div_lt_iff₀ hQ).2
    nlinarith only [hb]

end PNRecovery.Enclosure

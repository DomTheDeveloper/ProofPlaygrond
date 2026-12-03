module
public import PNRecovery.Enclosure
public import Mathlib.Algebra.Order.GroupWithZero.Basic

@[expose] public section

/-! Adaptive tangent-width bounds from square witnesses.
By Dom the Developer. The component inequalities are derived from the
scale and domain hypotheses, rather than supplied as budget assumptions. -/
namespace PNRecovery.WidthBounds
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem tangent_defect_identity {N u h a b : K}
    (ha : a^2=N+u^2) (hb : b^2=N+(u+h)^2) :
    (a*(b-a)-u*h)*((b+a)*a+u*h)=N*h^2 := by
  calc
    _ = a^2*b^2-(a^2+u*h)^2 := by ring
    _ = a^2*(N+(u+h)^2)-(a^2+u*h)^2 := by rw [hb]
    _ = _ := by rw [ha]; ring

/-- The exact tangent remainder, proved algebraically without derivatives. -/
theorem tangent_defect_bound {N u h a b : K}
    (hN : 0≤N) (hu : 0≤u) (hh : 0≤h) (ha : 0≤a) (hb : 0≤b)
    (ha2 : a^2=N+u^2) (hb2 : b^2=N+(u+h)^2) :
    0≤a*(b-a)-u*h ∧ 2*a^2*(a*(b-a)-u*h)≤N*h^2 := by
  have hid := tangent_defect_identity ha2 hb2
  have hsqid : (a*b)^2-(a^2+u*h)^2=N*h^2 := by
    calc
      _ = (a*(b-a)-u*h)*((b+a)*a+u*h) := by ring
      _ = _ := hid
  have hs : (a^2+u*h)^2≤(a*b)^2 := by
    have hn := mul_nonneg hN (sq_nonneg h)
    nlinarith only [hsqid,hn]
  have hk : 0≤a*(b-a)-u*h := by
    have hc := le_of_sq_le_sq hs (mul_nonneg ha hb)
    nlinarith only [hc]
  have hab : a≤b := by
    apply le_of_sq_le_sq _ hb
    nlinarith [mul_nonneg hu hh, sq_nonneg h]
  have hd : 2*a^2≤(b+a)*a+u*h := by
    have h1 := mul_nonneg (sub_nonneg.mpr hab) ha
    have h2 := mul_nonneg hu hh
    nlinarith only [h1,h2]
  have hp := mul_nonneg hk (sub_nonneg.mpr hd)
  exact ⟨hk, by nlinarith only [hp,hid]⟩

theorem tangent_remainder {N u h a b : K}
    (hN : 0≤N) (hu : 0≤u) (hh : 0≤h) (ha : 0<a) (hb : 0≤b)
    (ha2 : a^2=N+u^2) (hb2 : b^2=N+(u+h)^2) :
    b-a-u*h/a≤N*h^2/(2*a^3) := by
  have H := (tangent_defect_bound hN hu hh ha.le hb ha2 hb2).2
  apply (le_div_iff₀ (by positivity : 0<2*a^3)).2
  have he : (b-a-u*h/a)*(2*a^3)=2*a^2*(a*(b-a)-u*h) := by
    field_simp [ha.ne']
  rw [he]
  exact H

/-- The full half-gap domain bounds its left endpoint ordinate. -/
theorem ordinate_upper {N u a : K}
    (hN : 1≤N) (hu : 0≤u) (hfull : 2*u≤N-1)
    (ha2 : a^2=N+u^2) : 2*a≤N+1 := by
  have hs : (2*a)^2≤(N+1)^2 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hfull) (show 0≤N-1+2*u by linarith)
    nlinarith only [hmul,ha2]
  exact le_of_sq_le_sq hs (by linarith)

theorem scale_product {N c D : K}
    (hN : 64≤N) (hc : 0≤c) (hD : 1≤D) (hscale : N≤c^3*D) :
    4≤c*D := by
  have hD0 : 0≤D := by linarith
  have hD2 : 1≤D^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hD2 (mul_nonneg (pow_nonneg hc 3) hD0)
  have hp : (4:K)^3≤(c*D)^3 := by nlinarith only [hm,hscale,hN]
  exact (pow_le_pow_iff_left₀ (by norm_num) (mul_nonneg hc hD0) (by decide : (3:ℕ)≠0)).mp hp

theorem square_scale_product {N c D w : K}
    (hN : 64≤N) (hc : 0≤c) (hD : 1≤D) (hscale : N≤c^3*D)
    (hw2 : w^2=N) : 2*w≤c^2*D := by
  have hD0 : 0≤D := by linarith
  have hcd := scale_product hN hc hD hscale
  have hp := mul_le_mul hcd hscale (show 0≤N by linarith) (mul_nonneg hc hD0)
  have hs : (2*w)^2≤(c^2*D)^2 := by nlinarith only [hp,hw2]
  exact le_of_sq_le_sq hs (mul_nonneg (sq_nonneg c) hD0)

theorem tangent_main_bound {N c D h a : K}
    (hc : 0<c) (hD : 0≤D) (hh : 0≤h) (ha : 0<a)
    (hscale : N≤c^3*D) (hstep : 4*c*h≤5*a) :
    N*h^3/(4*a^3)≤125*D/256 := by
  have hp := pow_le_pow_left₀ (show 0≤4*c*h by positivity) hstep 3
  have hpD := mul_le_mul_of_nonneg_right hp hD
  have hn := mul_le_mul_of_nonneg_right hscale (show 0≤64*h^3 by positivity)
  apply (div_le_iff₀ (by positivity : 0<4*a^3)).2
  nlinarith only [hpD,hn]

theorem tangent_round_bound {N c D h a : K}
    (hN : 64≤N) (hc : 0≤c) (hD : 1≤D) (hh : 0≤h)
    (hscale : N≤c^3*D) (hstep : 4*c*h≤5*a) (ha : 2*a≤N+1) :
    3*h/(2*(32*N))≤D/128 := by
  have hD0 : 0≤D := by linarith
  have hcd := scale_product hN hc hD hscale
  have h1 := mul_le_mul_of_nonneg_right hstep (show 0≤2*D by positivity)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0≤5*D by positivity)
  have h3 := mul_le_mul_of_nonneg_right hcd (show 0≤8*h by positivity)
  have h4 := mul_nonneg hD0 (show 0≤N-15 by linarith)
  apply (div_le_iff₀ (by positivity : 0<2*(32*N))).2
  nlinarith only [h1,h2,h3,h4]

theorem tangent_tail_bound {N c D h a w : K}
    (hN : 64≤N) (hc : 0<c) (hD : 1≤D) (hh : 0≤h)
    (ha : 0≤a) (hw : 0<w) (hw2 : w^2=N)
    (hscale : N≤c^3*D) (hstep : 4*c*h≤5*a) (hupper : 2*a≤N+1) :
    h^2/(4*(32*N)*w)≤D/576 := by
  have hstep2 := pow_le_pow_left₀ (show 0≤4*c*h by positivity) hstep 2
  have hu2 := pow_le_pow_left₀ (show 0≤2*a by positivity) hupper 2
  have h64 : 64*c^2*h^2≤25*(N+1)^2 := by nlinarith only [hstep2,hu2]
  have hNsq := mul_nonneg (show 0≤N by linarith) (show 0≤N-64 by linarith)
  have h225 : 225*(N+1)^2≤256*N^2 := by nlinarith only [hNsq,hN]
  have hsc := square_scale_product hN hc.le hD hscale hw2
  have hmul := mul_le_mul_of_nonneg_right hsc (show 0≤128*N*w by positivity)
  have hw4 := congrArg (fun x : K => x*N) hw2
  have H : (64*c^2)*(9*h^2)≤(64*c^2)*(2*N*w*D) := by
    nlinarith only [h64,h225,hmul,hw4]
  have H' : 9*h^2≤2*N*w*D :=
    (mul_le_mul_iff_right₀ (by positivity : 0<64*c^2)).mp H
  apply (div_le_iff₀ (by positivity : 0<4*(32*N)*w)).2
  nlinarith only [H']

/-- All three tangent-budget components follow from the adaptive rule. -/
theorem tangent_budget_from_adaptive_rule {N c D u h a w : K}
    (hN : 64≤N) (hc : 0<c) (hD : 1≤D) (hu : 0≤u) (hh : 0≤h)
    (ha : 0<a) (hw : 0<w) (ha2 : a^2=N+u^2) (hw2 : w^2=N)
    (hfull : 2*(u+h)≤N-1) (hscale : N≤c^3*D) (hstep : 4*c*h≤5*a) :
    N*h^3/(4*a^3)+3*h/(2*(32*N))+h^2/(4*(32*N)*w)≤1147*D/2304 ∧
    N*h^3/(4*a^3)+3*h/(2*(32*N))+h^2/(4*(32*N)*w)<D/2 := by
  have hau := ordinate_upper (show 1≤N by linarith) hu
    (show 2*u≤N-1 by linarith) ha2
  have H₁ := tangent_main_bound hc (show 0≤D by linarith) hh ha hscale hstep
  have H₂ := tangent_round_bound hN hc.le hD hh hscale hstep hau
  have H₃ := tangent_tail_bound hN hc hD hh ha.le hw hw2 hscale hstep hau
  constructor <;> nlinarith only [H₁,H₂,H₃,hD]

/-- Error caused by rounding the denominator of the lower tangent slope. -/
theorem rounded_tangent_slope_error {N u a w Q A : K}
    (hu : 0≤u) (ha : 0<a) (hw : 0<w) (hQ : 0<Q)
    (ha2 : a^2=N+u^2) (hw2 : w^2=N)
    (hAlo : A≤Q*a) (hAhi : Q*a≤A+1) :
    u/a-u*Q/(A+1)≤1/(2*Q*w) := by
  have hAp : 0<A+1 := lt_of_lt_of_le (mul_pos hQ ha) hAhi
  have hid : u/a-u*Q/(A+1)=u*(A+1-Q*a)/(a*(A+1)) := by
    field_simp [ha.ne',hAp.ne']
  rw [hid]
  apply (div_le_div_iff₀ (mul_pos ha hAp) (by positivity : 0<2*Q*w)).2
  have hgap : A+1-Q*a≤1 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hgap (show 0≤2*Q*w*u by positivity)
  have hcross : 2*w*u≤a^2 := by nlinarith only [sq_nonneg (u-w),ha2,hw2]
  have h2 := mul_le_mul_of_nonneg_left hcross hQ.le
  have h3 := mul_le_mul_of_nonneg_left hAhi ha.le
  nlinarith only [h1,h2,h3]

/-- Rounding each endpoint upward by less than 1/Q gives this slope bound. -/
theorem rounded_chord_slope_bound {a b Q h A B : K}
    (hQ : 0<Q) (hh : 0<h) (hAhi : Q*a≤A+1) (hBlo : B≤Q*b) :
    (B-A)/(Q*h)≤(b-a)/h+1/(Q*h) := by
  apply (div_le_iff₀ (mul_pos hQ hh)).2
  have hid : ((b-a)/h+1/(Q*h))*(Q*h)=Q*(b-a)+1 := by
    field_simp [hQ.ne',hh.ne']
  rw [hid]
  nlinarith only [hAhi,hBlo]

/-- Exact trapezoid area of the rounded tangent and chord construction. -/
def roundedTangentArea (u h Q A B : K) : K :=
  h/Q+(h^2/2)*((B-A)/(Q*h)-u*Q/(A+1))

theorem rounded_tangent_area_bound {N u h a b w Q A B : K}
    (hN : 0≤N) (hu : 0≤u) (hh : 0<h) (ha : 0<a) (hb : 0≤b)
    (hw : 0<w) (hQ : 0<Q)
    (ha2 : a^2=N+u^2) (hb2 : b^2=N+(u+h)^2) (hw2 : w^2=N)
    (hAlo : A≤Q*a) (hAhi : Q*a≤A+1) (hBlo : B≤Q*b) :
    roundedTangentArea u h Q A B≤
      N*h^3/(4*a^3)+3*h/(2*Q)+h^2/(4*Q*w) := by
  have H₁ := rounded_chord_slope_bound hQ hh hAhi hBlo
  have H₂ := rounded_tangent_slope_error hu ha hw hQ ha2 hw2 hAlo hAhi
  have H₃ := tangent_remainder hN hu hh.le ha hb ha2 hb2
  have hslopes :
      (B-A)/(Q*h)-u*Q/(A+1)≤
        ((b-a)/h-u/a)+1/(Q*h)+1/(2*Q*w) := by linarith only [H₁,H₂]
  have hs := mul_le_mul_of_nonneg_left hslopes (show 0≤h^2/2 by positivity)
  have hr := mul_le_mul_of_nonneg_left H₃ (show 0≤h/2 by positivity)
  have eid : h/Q+(h^2/2)*(((b-a)/h-u/a)+1/(Q*h)+1/(2*Q*w)) =
      (h/2)*(b-a-u*h/a)+3*h/(2*Q)+h^2/(4*Q*w) := by
    field_simp [hQ.ne',hh.ne',ha.ne',hw.ne']; ring
  have er : (h/2)*(N*h^2/(2*a^3))=N*h^3/(4*a^3) := by
    field_simp [ha.ne']; ring
  rw [er] at hr
  unfold roundedTangentArea
  linarith only [hs,eid,hr]

/-- The safe 5/4 tangent width follows from the original scale, full domain,
and square-rounding hypotheses. No component budget is assumed. -/
theorem rounded_tangent_safe {N c D u h a b w A B : K}
    (hN : 64≤N) (hc : 0<c) (hD : 1≤D) (hu : 0≤u) (hh : 0<h)
    (ha : 0<a) (hb : 0≤b) (hw : 0<w)
    (ha2 : a^2=N+u^2) (hb2 : b^2=N+(u+h)^2) (hw2 : w^2=N)
    (hfull : 2*(u+h)≤N-1) (hscale : N≤c^3*D) (hstep : 4*c*h≤5*a)
    (hAlo : A≤(32*N)*a) (hAhi : (32*N)*a≤A+1) (hBlo : B≤(32*N)*b) :
    roundedTangentArea u h (32*N) A B≤1147*D/2304 ∧
      roundedTangentArea u h (32*N) A B<D/2 := by
  have hNp : 0<N := by linarith
  have H := rounded_tangent_area_bound hNp.le hu hh ha hb hw
    (show 0<32*N by positivity) ha2 hb2 hw2 hAlo hAhi hBlo
  have G := tangent_budget_from_adaptive_rule hN hc hD hu hh.le ha hw
    ha2 hw2 hfull hscale hstep
  exact ⟨H.trans G.1, H.trans_lt G.2⟩

/-- The computed rounded-width rule implies the exact-width rule. -/
theorem rounded_width_to_exact {k l c Q h A a : K}
    (hQ : 0<Q) (hl : 0≤l) (hA : A≤Q*a)
    (hstep : k*c*Q*h≤l*A) : k*c*h≤l*a := by
  have H := mul_le_mul_of_nonneg_left hA hl
  apply (mul_le_mul_iff_right₀ hQ).mp
  nlinarith only [H,hstep]

theorem rounded_tangent_below {N u j a y Q A : K}
    (hN : 0<N) (hu : 0≤u) (hj : 0≤j) (ha : 0<a) (hy : 0≤y)
    (hQ : 0<Q) (ha2 : a^2=N+u^2) (hy2 : y^2=N+(u+j)^2)
    (hAlo : A≤Q*a) (hAhi : Q*a≤A+1) :
    A/Q+(u*Q/(A+1))*j≤y := by
  have hAp : 0<A+1 := lt_of_lt_of_le (mul_pos hQ ha) hAhi
  have hb : A/Q≤a := (div_le_iff₀ hQ).2 (by nlinarith only [hAlo])
  have hs : u*Q/(A+1)≤u/a := by
    apply (div_le_div_iff₀ hAp ha).2
    have hp := mul_le_mul_of_nonneg_left hAhi hu
    nlinarith only [hp]
  have hm := mul_le_mul_of_nonneg_right hs hj
  have H := Enclosure.support_of_square_certificate
    (b := a) (r := u) (C := N) hN ha hy hy2 (by rw [ha2]; nlinarith)
  have ht : a+(u/a)*j≤y := by
    have hi : a+(u/a)*j=(a^2+u*j)/a := by field_simp [ha.ne']
    rw [hi]
    apply (div_le_iff₀ ha).2
    nlinarith only [H,ha2]
  exact (add_le_add hb hm).trans ht

theorem rounded_tangent_area_nonneg {N u h a b Q A B : K}
    (hN : 0<N) (hu : 0≤u) (hh : 0<h) (ha : 0<a) (hb : 0≤b) (hQ : 0<Q)
    (ha2 : a^2=N+u^2) (hb2 : b^2=N+(u+h)^2)
    (hAlo : A≤Q*a) (hAhi : Q*a≤A+1) (hBhi : Q*b≤B+1) :
    0≤roundedTangentArea u h Q A B := by
  have hAp : 0<A+1 := lt_of_lt_of_le (mul_pos hQ ha) hAhi
  have hlo := rounded_tangent_below hN hu hh.le ha hb hQ ha2 hb2 hAlo hAhi
  have hhi : b≤(B+1)/Q := (le_div_iff₀ hQ).2 (by nlinarith only [hBhi])
  have hr : 0≤(B+1)/Q-(A/Q+(u*Q/(A+1))*h) := by linarith only [hlo,hhi]
  have hid : roundedTangentArea u h Q A B =
      (h/2)*(1/Q+((B+1)/Q-(A/Q+(u*Q/(A+1))*h))) := by
    unfold roundedTangentArea
    field_simp [hQ.ne',hh.ne',hAp.ne']; ring
  rw [hid]
  positivity

end PNRecovery.WidthBounds

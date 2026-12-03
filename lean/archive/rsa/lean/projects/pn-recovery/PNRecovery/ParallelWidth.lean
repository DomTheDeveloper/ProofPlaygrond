module
public import PNRecovery.WidthBounds
public import PNRecovery.Questions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-! # Algebraic bounds for the parallel supporting strip
By Dom the Developer.
The interpolation and support-perturbation bounds below are proved from
square identities; neither a Taylor remainder nor a component budget is
assumed. -/
namespace PNRecovery.ParallelWidth
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Linear interpolation on the hyperbola loses at most `N*h^2/(8*a^3)`.
The statement uses square witnesses and is valid over every ordered field. -/
theorem interpolation_gap {N u h a b y l : K}
    (hN : 0≤N) (hu : 0≤u) (hh : 0<h) (ha : 0<a) (hb : 0≤b) (hy : 0≤y)
    (hl : 0≤l) (hl1 : l≤1)
    (ha2 : a^2=N+u^2) (hb2 : b^2=N+(u+h)^2)
    (hy2 : y^2=N+(u+l*h)^2) :
    (1-l)*a+l*b-y≤N*h^2/(8*a^3) := by
  have hua : u≤a := le_of_sq_le_sq (by nlinarith only [ha2,hN]) ha.le
  have hab : a≤b := le_of_sq_le_sq (by nlinarith [mul_nonneg hu hh.le]) hb
  have hba : b≤a+h := by
    apply le_of_sq_le_sq _ (by positivity)
    have H := mul_le_mul_of_nonneg_right hua hh.le
    nlinarith only [ha2,hb2,H]
  have hd : 0≤h^2-(b-a)^2 := by
    have H := pow_le_pow_left₀ (sub_nonneg.mpr hab) (show b-a≤h by linarith) 2
    nlinarith only [H]
  have ht := (WidthBounds.tangent_defect_bound hN hu hh.le ha.le hb ha2 hb2).1
  have hs := pow_le_pow_left₀ (mul_nonneg hu hh.le) (show u*h≤a*(b-a) by linarith) 2
  have haid : u^2*h^2=(a^2-N)*h^2 := by rw [ha2]; ring
  have hsl : a^2*(h^2-(b-a)^2)≤N*h^2 := by nlinarith only [hs,haid]
  let z := (1-l)*a+l*b
  have hza : a≤z := by
    dsimp [z]
    have H := mul_nonneg hl (sub_nonneg.mpr hab)
    linarith only [H]
  have hya : a≤y := by
    apply le_of_sq_le_sq _ hy
    have H := mul_nonneg hu (mul_nonneg hl hh.le)
    nlinarith only [ha2,hy2,H,sq_nonneg (l*h)]
  have hid : z^2-y^2=l*(1-l)*(h^2-(b-a)^2) := by
    dsimp [z]
    have H₁ := congrArg (fun x : K => x*(1-l)) ha2
    have H₂ := congrArg (fun x : K => x*l) hb2
    nlinarith only [H₁,H₂,hy2]
  have hlp : 0≤l*(1-l) := mul_nonneg hl (by linarith)
  have hsq : y^2≤z^2 := by nlinarith only [hid,mul_nonneg hlp hd]
  have hzy : y≤z := le_of_sq_le_sq hsq (ha.le.trans hza)
  have hmain := mul_le_mul_of_nonneg_left hsl hlp
  have hmain' : a^2*(z^2-y^2)≤l*(1-l)*N*h^2 := by
    rw [hid]
    nlinarith only [hmain]
  have hquarter : l*(1-l)≤1/4 := by nlinarith only [sq_nonneg (l-1/2)]
  have hsmall := mul_le_mul_of_nonneg_right hquarter (mul_nonneg hN (sq_nonneg h))
  have hgap := mul_nonneg (sub_nonneg.mpr hzy) (show 0≤z+y-2*a by linarith)
  have hgap' := mul_nonneg (sq_nonneg a) hgap
  apply (le_div_iff₀ (by positivity : 0<8*a^3)).2
  change (z-y)*(8*a^3)≤N*h^2
  nlinarith only [hmain',hsmall,hgap']

/-- The exact chord-support gap, evaluated at its contact point. -/
theorem chord_support_gap {N u h a b t y m c : K}
    (hN : 0≤N) (hu : 0≤u) (hh : 0<h) (ha : 0<a) (hb : 0≤b) (hy : 0≤y)
    (htlo : u≤t) (hthi : t≤u+h)
    (ha2 : a^2=N+u^2) (hb2 : b^2=N+(u+h)^2) (hy2 : y^2=N+t^2)
    (hm : m*h=b-a) (hc : c=y-m*t) :
    a-m*u-c≤N*h^2/(8*a^3) := by
  have hl : 0≤(t-u)/h := div_nonneg (sub_nonneg.mpr htlo) hh.le
  have hl1 : (t-u)/h≤1 := (div_le_iff₀ hh).2 (by linarith)
  have hyt : y^2=N+(u+((t-u)/h)*h)^2 := by
    simpa [div_mul_cancel₀ _ hh.ne'] using hy2
  have H := interpolation_gap hN hu hh ha hb hy hl hl1 ha2 hb2 hyt
  have he : (1-(t-u)/h)*a+((t-u)/h)*b-y=a-m*u-c := by
    rw [hc]
    apply (mul_right_cancel₀ hh.ne')
    field_simp [hh.ne']
    nlinarith only [hm,congrArg (fun x : K => x*t) hm,
      congrArg (fun x : K => x*u) hm]
  rwa [he] at H

/-- Rationalization of the support square root gives a quadratic slope
perturbation bound. The lower bounds on `c` and `c0` are explicit. -/
theorem support_perturbation {N m m0 c c0 t0 : K}
    (hN : 0≤N) (hm : 0≤m) (hm1 : m≤1) (_hm0 : 0≤m0) (hm01 : m0≤1)
    (hc : 1≤c) (hc0 : 1≤c0)
    (hc2 : c^2=N*(1-m^2)) (hc02 : c0^2=N*(1-m0^2))
    (ht : c0*t0=N*m0) :
    c0-t0*(m-m0)-c≤N^2*(m-m0)^2/2 := by
  let x := c0-t0*(m-m0)
  have hc0p : 0<c0 := by linarith
  have hid : x^2-c^2=(N+t0^2)*(m-m0)^2 := by
    have ht' := congrArg (fun z : K => z*(m-m0)) ht
    dsimp [x]
    nlinarith only [hc2,hc02,ht']
  have hmix : c0*x=N*(1-m0*m) := by
    have ht' := congrArg (fun z : K => z*(m-m0)) ht
    dsimp [x]
    nlinarith only [hc02,ht']
  have hmprod : m0*m≤1 := (mul_le_mul hm01 hm1 hm (by norm_num)).trans (by norm_num)
  have hx : 0≤x := by
    have H : 0≤c0*x := by rw [hmix]; exact mul_nonneg hN (by linarith)
    exact (mul_nonneg_iff_of_pos_left hc0p).mp H
  have hxc : c≤x := by
    apply le_of_sq_le_sq _ hx
    have H := mul_nonneg (show 0≤N+t0^2 by positivity) (sq_nonneg (m-m0))
    nlinarith only [hid,H]
  have hscale : (N+t0^2)*c0^2=N^2 := by
    have H₁ := congrArg (fun z : K => z^2) ht
    have H₂ := congrArg (fun z : K => z*N) hc02
    nlinarith only [H₁,H₂]
  have hc0sq : 1≤c0^2 := by nlinarith only [hc0]
  have hmul := mul_le_mul_of_nonneg_left hc0sq (show 0≤N+t0^2 by positivity)
  have hnt : N+t0^2≤N^2 := by nlinarith only [hmul,hscale]
  have hbound := mul_le_mul_of_nonneg_right hnt (sq_nonneg (m-m0))
  have hden := mul_nonneg (sub_nonneg.mpr hxc) (show 0≤x+c-2 by linarith)
  change x-c≤N^2*(m-m0)^2/2
  nlinarith only [hid,hbound,hden]

/-- Endpoint roundoff is correlated: its linear interpolation remains at
most one unit of rounding, rather than the sum of two independent errors. -/
theorem correlated_rounding {h j Q e0 e1 : K}
    (hh : 0<h) (hj : 0≤j) (hjh : j≤h) (_hQ : 0<Q)
    (he0 : e0≤1/Q) (he1 : e1≤1/Q) :
    e0+j*((e1-e0)/h)≤1/Q := by
  have H₀ := mul_le_mul_of_nonneg_right he0 (show 0≤h-j by linarith)
  have H₁ := mul_le_mul_of_nonneg_right he1 hj
  apply (mul_le_mul_iff_left₀ hh).mp
  have hid : (e0+j*((e1-e0)/h))*h=e0*(h-j)+e1*j := by
    field_simp [hh.ne']; ring
  rw [hid]
  linarith only [H₀,H₁]

theorem slope_rounding_square {h Q e0 e1 : K}
    (hh : 0<h) (hQ : 0<Q) (he0 : 0≤e0) (he1 : 0≤e1)
    (he0hi : e0≤1/Q) (he1hi : e1≤1/Q) :
    ((e1-e0)/h)^2≤1/(Q^2*h^2) := by
  have H := mul_nonneg (show 0≤1/Q-(e1-e0) by linarith)
    (show 0≤1/Q+(e1-e0) by linarith)
  have H' : (e1-e0)^2≤1/Q^2 := by
    have hid : (1/Q)^2=(1:K)/Q^2 := by ring
    nlinarith only [H,hid]
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hh)).2
  have hid : (1/(Q^2*h^2))*h^2=(1:K)/Q^2 := by field_simp [hQ.ne',hh.ne']
  rwa [hid]

/-- The main parallel-area term follows from the 63/40 adaptive rule. -/
theorem parallel_main_bound {N c D h a : K}
    (hc : 0<c) (hD : 0≤D) (hh : 0≤h) (ha : 0<a)
    (hscale : N≤c^3*D) (hstep : 40*c*h≤63*a) :
    N*h^3/(8*a^3)≤250047*D/512000 := by
  have hp := pow_le_pow_left₀ (show 0≤40*c*h by positivity) hstep 3
  have hpD := mul_le_mul_of_nonneg_right hp hD
  have hn := mul_le_mul_of_nonneg_right hscale (show 0≤64000*h^3 by positivity)
  apply (div_le_iff₀ (by positivity : 0<8*a^3)).2
  nlinarith only [hpD,hn]

theorem parallel_round_bound {N c D h a : K}
    (hN : 64≤N) (hc : 0≤c) (hD : 1≤D) (hh : 0≤h)
    (hscale : N≤c^3*D) (hstep : 40*c*h≤63*a) (ha : 2*a≤N+1) :
    h/(32*N)≤D/160 := by
  have hD0 : 0≤D := by linarith
  have hcd := WidthBounds.scale_product hN hc hD hscale
  have h1 := mul_le_mul_of_nonneg_right hstep (show 0≤2*D by positivity)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0≤63*D by positivity)
  have h3 := mul_le_mul_of_nonneg_right hcd (show 0≤80*h by positivity)
  have h4 := mul_nonneg hD0 (show 0≤N-63 by linarith)
  apply (div_le_iff₀ (by positivity : 0<32*N)).2
  nlinarith only [h1,h2,h3,h4]

theorem parallel_tail_bound {N D h : K} (hN : 64≤N) (hD : 1≤D) (hh : 1≤h) :
    N^2/(2*(32*N)^2*h)+1/(32*N)≤D/1024 := by
  have hNp : 0<N := by linarith
  have hhp : 0<h := by linarith
  have hid : N^2/(2*(32*N)^2*h)=1/(2048*h) := by
    field_simp [hNp.ne',hhp.ne']; ring
  rw [hid]
  have h1 : (1 : K)/(2048*h)≤1/2048 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith only [hh]
  have h2 : (1 : K)/(32*N)≤1/2048 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith only [hN]
  linarith only [h1,h2,hD]

/-- Every numeric component follows from the original scale and domain
hypotheses; this theorem does not yet identify the computed strip area. -/
theorem parallel_budget_from_adaptive_rule {N c D u h a : K}
    (hN : 64≤N) (hc : 0<c) (hD : 1≤D) (hu : 0≤u) (hh : 1≤h) (ha : 0<a)
    (ha2 : a^2=N+u^2) (hfull : 2*(u+h)≤N-1)
    (hscale : N≤c^3*D) (hstep : 40*c*h≤63*a) :
    N*h^3/(8*a^3)+h/(32*N)+N^2/(2*(32*N)^2*h)+1/(32*N)≤253747*D/512000 ∧
    N*h^3/(8*a^3)+h/(32*N)+N^2/(2*(32*N)^2*h)+1/(32*N)<D/2 := by
  have hhp : 0<h := by linarith
  have hau := WidthBounds.ordinate_upper (show 1≤N by linarith) hu
    (show 2*u≤N-1 by linarith) ha2
  have H₁ := parallel_main_bound hc (show 0≤D by linarith) hhp.le ha hscale hstep
  have H₂ := parallel_round_bound hN hc.le hD hhp.le hscale hstep hau
  have H₃ := parallel_tail_bound hN hD hh
  constructor <;> nlinarith only [H₁,H₂,H₃,hD]

/-- Exact area of the rounded parallel construction. -/
def roundedParallelArea (u h Q A B C : K) : K :=
  ((A+1)*h-(B-A)*u-C)/Q

/-- The complete parallel-area remainder follows from algebraic contact
and square witnesses. In particular it is not a presumed Taylor estimate. -/
theorem parallel_area_bound_from_contact {N u h a b t y Q A B C m m0 c c0 : K}
    (hN : 0≤N) (hu : 0≤u) (hh : 0<h) (ha : 0<a) (hb : 0≤b) (hy : 0≤y)
    (hQ : 0<Q) (htlo : u≤t) (hthi : t≤u+h)
    (ha2 : a^2=N+u^2) (hb2 : b^2=N+(u+h)^2) (hy2 : y^2=N+t^2)
    (hm : m*(Q*h)=B-A) (hm0 : m0*h=b-a)
    (hmlo : 0≤m) (hmhi : m≤1) (hm0lo : 0≤m0) (hm0hi : m0≤1)
    (hc : 1≤c) (hc0 : 1≤c0)
    (hc2 : c^2=N*(1-m^2)) (hc02 : c0^2=N*(1-m0^2))
    (hct : c0*t=N*m0) (hcontact : c0=y-m0*t)
    (hAlo : A≤Q*a) (hAhi : Q*a≤A+1)
    (hBlo : B≤Q*b) (hBhi : Q*b≤B+1) (hChi : Q*h*c≤C+1) :
    roundedParallelArea u h Q A B C≤
      N*h^3/(8*a^3)+h/Q+N^2/(2*Q^2*h)+1/Q := by
  let e0 := (A+1)/Q-a
  let e1 := (B+1)/Q-b
  have he0 : 0≤e0 := by
    dsimp [e0]
    have H : a≤(A+1)/Q := (le_div_iff₀ hQ).2 (by nlinarith only [hAhi])
    linarith only [H]
  have he1 : 0≤e1 := by
    dsimp [e1]
    have H : b≤(B+1)/Q := (le_div_iff₀ hQ).2 (by nlinarith only [hBhi])
    linarith only [H]
  have he0hi : e0≤1/Q := by
    dsimp [e0]
    apply (mul_le_mul_iff_left₀ hQ).mp
    field_simp [hQ.ne']
    nlinarith only [hAlo]
  have he1hi : e1≤1/Q := by
    dsimp [e1]
    apply (mul_le_mul_iff_left₀ hQ).mp
    field_simp [hQ.ne']
    nlinarith only [hBlo]
  have hdelta : (e1-e0)/h=m-m0 := by
    apply (mul_right_cancel₀ (mul_pos hQ hh).ne')
    dsimp [e0,e1]
    field_simp [hQ.ne',hh.ne']
    nlinarith only [hm,congrArg (fun z : K => Q*z) hm0]
  have H₁ := chord_support_gap hN hu hh ha hb hy htlo hthi ha2 hb2 hy2 hm0 hcontact
  have H₂ := correlated_rounding hh (show 0≤t-u by linarith) (show t-u≤h by linarith)
    hQ he0hi he1hi
  rw [hdelta] at H₂
  have H₃ := support_perturbation hN hmlo hmhi hm0lo hm0hi hc hc0 hc2 hc02 hct
  have hs := slope_rounding_square hh hQ he0 he1 he0hi he1hi
  rw [hdelta] at hs
  have hs' := mul_le_mul_of_nonneg_left hs (show 0≤N^2/2 by positivity)
  have H₃' : c0-t*(m-m0)-c≤N^2/(2*Q^2*h^2) := by
    have hid : (N^2/2)*(1/(Q^2*h^2))=N^2/(2*Q^2*h^2) := by field_simp
    rw [hid] at hs'
    nlinarith only [H₃,hs']
  have H₄ : c-C/(Q*h)≤1/(Q*h) := by
    apply (mul_le_mul_iff_left₀ (mul_pos hQ hh)).mp
    field_simp [hQ.ne',hh.ne']
    nlinarith only [hChi]
  have H := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add H₁ H₂) H₃') H₄) hh.le
  have hid : h*(a-m0*u-c0+(e0+(t-u)*(m-m0))+
      (c0-t*(m-m0)-c)+(c-C/(Q*h)))=roundedParallelArea u h Q A B C := by
    dsimp [e0,roundedParallelArea]
    field_simp [hQ.ne',hh.ne']
    nlinarith only [congrArg (fun z : K => z*u) hm]
  have hr : h*(N*h^2/(8*a^3)+1/Q+N^2/(2*Q^2*h^2)+1/(Q*h))=
      N*h^3/(8*a^3)+h/Q+N^2/(2*Q^2*h)+1/Q := by
    field_simp [ha.ne',hQ.ne',hh.ne']
  rwa [hid,hr] at H

/-- The exact chord slope lies between the two tangent slopes. -/
theorem chord_slope_bounds {N u h a b m0 : K}
    (hN : 0≤N) (hu : 0≤u) (hh : 0<h) (ha : 0<a) (hb : 0≤b)
    (ha2 : a^2=N+u^2) (hb2 : b^2=N+(u+h)^2) (hm0 : m0*h=b-a) :
    0≤m0 ∧ m0≤1 ∧ u≤a*m0 ∧ b*m0≤u+h := by
  have hua : u≤a := le_of_sq_le_sq (by nlinarith only [ha2,hN]) ha.le
  have hab : a≤b := le_of_sq_le_sq (by nlinarith [mul_nonneg hu hh.le]) hb
  have hba : b≤a+h := by
    apply le_of_sq_le_sq _ (by positivity)
    have H := mul_le_mul_of_nonneg_right hua hh.le
    nlinarith only [ha2,hb2,H]
  have ht := (WidthBounds.tangent_defect_bound hN hu hh.le ha.le hb ha2 hb2).1
  have hm0lo : 0≤m0 := by
    have H : 0≤m0*h := by rw [hm0]; linarith only [hab]
    exact (mul_nonneg_iff_of_pos_right hh).mp H
  have hm0hi : m0≤1 := (mul_le_mul_iff_left₀ hh).mp (by nlinarith only [hm0,hba])
  have htlo : u≤a*m0 := by
    apply (mul_le_mul_iff_left₀ hh).mp
    have H := congrArg (fun z : K => a*z) hm0
    nlinarith only [H,ht]
  have hthi : b*m0≤u+h := by
    apply (mul_le_mul_iff_left₀ hh).mp
    have H := congrArg (fun z : K => b*z) hm0
    nlinarith only [H,ht,ha2,hb2]
  exact ⟨hm0lo,hm0hi,htlo,hthi⟩

/-- Both the exact and rounded slopes stay in the controlled support domain.
This is derived from the full half-gap domain and the actual endpoint
rounding inequalities, with `Q=32*N` and `h≥1`. -/
theorem full_domain_slopes {N u h a b A B m m0 : K}
    (hN : 64≤N) (hu : 0≤u) (hh : 1≤h) (ha : 0<a) (hb : 0≤b)
    (ha2 : a^2=N+u^2) (hb2 : b^2=N+(u+h)^2) (hfull : 2*(u+h)≤N-1)
    (hm : m*((32*N)*h)=B-A) (hm0 : m0*h=b-a)
    (hAlo : A≤(32*N)*a) (hAhi : (32*N)*a≤A+1)
    (hBlo : B≤(32*N)*b) (hBhi : (32*N)*b≤B+1) :
    0≤m0 ∧ m0≤1-1/N ∧ 0≤m ∧ m≤1-1/N := by
  have hNp : 0<N := by linarith
  have hhp : 0<h := by linarith
  have H := chord_slope_bounds hNp.le hu hhp ha hb ha2 hb2 hm0
  have hau := WidthBounds.ordinate_upper (show 1≤N by linarith) hu
    (show 2*u≤N-1 by linarith) ha2
  have hbu := WidthBounds.ordinate_upper (show 1≤N by linarith)
    (show 0≤u+h by positivity) hfull hb2
  have hbvlo : u+h+1≤b := by
    apply le_of_sq_le_sq _ hb
    nlinarith only [hb2,hfull]
  have hbc : 1≤b*(1-m0) := by nlinarith only [hbvlo,H.2.2.2]
  have hbn : 3*b≤2*N := by linarith only [hbu,hN]
  have hstrong := mul_le_mul_of_nonneg_right hbn (show 0≤1-m0 by linarith only [H.2.1])
  have hstrong' : N*m0≤N-3/2 := by nlinarith only [hstrong,hbc]
  have hm0hi : m0≤1-1/N := by
    apply (mul_le_mul_iff_left₀ hNp).mp
    field_simp [hNp.ne']
    linarith only [hstrong']
  have hab : a≤b := by nlinarith only [hm0,mul_nonneg H.1 hhp.le]
  have hdelta := mul_nonneg (show 0≤N+1-(a+b) by linarith only [hau,hbu])
    (sub_nonneg.mpr hab)
  have hplus : 1≤(N+1)*(b-a) := by
    have hsq : 1≤h^2 := by nlinarith only [hh]
    have hcross := mul_nonneg hu hhp.le
    nlinarith only [hdelta,ha2,hb2,hsq,hcross]
  have hQplus := mul_nonneg (show 0≤32*N-(N+1) by linarith only [hN])
    (sub_nonneg.mpr hab)
  have hmlo : 0≤m := by
    have Hm : 0≤m*((32*N)*h) := by nlinarith only [hm,hplus,hQplus,hBhi,hAlo]
    exact (mul_nonneg_iff_of_pos_right (by positivity : 0<(32*N)*h)).mp Hm
  have hdeltaHi : 32*N*h*(m-m0)≤1 := by
    have Hm0 := congrArg (fun z : K => (32*N)*z) hm0
    nlinarith only [hm,Hm0,hAhi,hBlo]
  have hdeltaBound : 32*N*(m-m0)≤1 := by
    by_cases hd : m≤m0
    · have Hn := mul_nonpos_of_nonneg_of_nonpos (show 0≤32*N by positivity) (by linarith : m-m0≤0)
      linarith only [Hn]
    · have Hmul := mul_nonneg (show 0≤32*N*(h-1) by positivity)
        (show 0≤m-m0 by linarith)
      nlinarith only [hdeltaHi,Hmul]
  have hmhi : m≤1-1/N := by
    apply (mul_le_mul_iff_left₀ hNp).mp
    field_simp [hNp.ne']
    nlinarith only [hstrong',hdeltaBound]
  exact ⟨H.1,hm0hi,hmlo,hmhi⟩

/-- Every nonnegative support root in the controlled slope domain is at
least one. -/
theorem support_root_ge_one {N m c : K}
    (hN : 0<N) (hm : 0≤m) (hmhi : m≤1-1/N) (hc : 0≤c)
    (hc2 : c^2=N*(1-m^2)) : 1≤c := by
  have hm1 : m≤1 := le_trans hmhi (by
    have H : 0≤1/N := by positivity
    linarith only [H])
  have H := (mul_le_mul_iff_left₀ hN).2 hmhi
  have hi : (1-1/N)*N=N-1 := by field_simp [hN.ne']
  rw [hi] at H
  have Hmul := mul_nonneg (mul_nonneg hN.le hm) (show 0≤1-m by linarith only [hm1])
  apply le_of_sq_le_sq _ hc
  nlinarith only [H,Hmul,hc2]

/-- Construct the exact chord's contact point by division by its support
root. Its location and hyperbola equation follow from the square witnesses. -/
theorem chord_contact {N u h a b m0 c0 : K}
    (hN : 0<N) (hu : 0≤u) (hh : 0<h) (ha : 0<a) (hb : 0≤b)
    (ha2 : a^2=N+u^2) (hb2 : b^2=N+(u+h)^2) (hm0 : m0*h=b-a)
    (hc0 : 0<c0) (hc02 : c0^2=N*(1-m0^2)) :
    let t := N*m0/c0
    let y := N/c0
    0≤y ∧ u≤t ∧ t≤u+h ∧ y^2=N+t^2 ∧
      c0*t=N*m0 ∧ c0=y-m0*t := by
  dsimp only
  have H := chord_slope_bounds hN.le hu hh ha hb ha2 hb2 hm0
  have htl : u≤N*m0/c0 := by
    apply (le_div_iff₀ hc0).2
    apply le_of_sq_le_sq _ (mul_nonneg hN.le H.1)
    have Hs := pow_le_pow_left₀ hu H.2.2.1 2
    have Hs' := mul_le_mul_of_nonneg_left Hs hN.le
    have Ha := congrArg (fun z : K => z*(N*m0^2)) ha2
    have Hc := congrArg (fun z : K => z*u^2) hc02
    nlinarith only [Hs',Ha,Hc]
  have hth : N*m0/c0≤u+h := by
    apply (div_le_iff₀ hc0).2
    apply le_of_sq_le_sq _ (mul_nonneg (show 0≤u+h by positivity) hc0.le)
    have Hs := pow_le_pow_left₀ (mul_nonneg hb H.1) H.2.2.2 2
    have Hs' := mul_le_mul_of_nonneg_left Hs hN.le
    have Hb := congrArg (fun z : K => z*(N*m0^2)) hb2
    have Hc := congrArg (fun z : K => z*(u+h)^2) hc02
    nlinarith only [Hs',Hb,Hc]
  refine ⟨by positivity,htl,hth,?_,?_,?_⟩
  · apply (mul_right_cancel₀ (pow_ne_zero 2 hc0.ne'))
    field_simp [hc0.ne']
    have Hc := congrArg (fun z : K => z*N) hc02
    nlinarith only [Hc,hc02]
  · field_simp [hc0.ne']
  · apply (mul_right_cancel₀ hc0.ne')
    field_simp [hc0.ne']
    nlinarith only [hc02]

/-- The rounded support strip has nonnegative area. -/
theorem rounded_parallel_nonneg {N u h a Q A B C m c : K}
    (hN : 0<N) (hh : 0<h) (ha : 0≤a) (hQ : 0<Q)
    (ha2 : a^2=N+u^2) (hc2 : c^2=N*(1-m^2))
    (hm : m*(Q*h)=B-A) (hAhi : Q*a≤A+1) (hClo : C≤Q*h*c) :
    0≤roundedParallelArea u h Q A B C := by
  have hs := Enclosure.support_line hN ha ha2 hc2
  have hs' := mul_le_mul_of_nonneg_left hs (show 0≤Q*h by positivity)
  have hA := mul_le_mul_of_nonneg_right hAhi hh.le
  have hm' := congrArg (fun z : K => z*u) hm
  unfold roundedParallelArea
  apply div_nonneg _ hQ.le
  nlinarith only [hs',hA,hm',hClo]

/-- Safe 63/40 parallel width, with no assumed remainder or component
budget. All auxiliary values are characterized by exact square identities
and endpoint/support rounding inequalities. The slope-domain and contact
conditions are derived internally. -/
theorem rounded_parallel_safe {N k D u h a b A B C m m0 c c0 : K}
    (hN : 64≤N) (hk : 0<k) (hD : 1≤D) (hu : 0≤u) (hh : 1≤h)
    (ha : 0<a) (hb : 0≤b) (hc : 0≤c) (hc0 : 0≤c0)
    (ha2 : a^2=N+u^2) (hb2 : b^2=N+(u+h)^2)
    (hc2 : c^2=N*(1-m^2)) (hc02 : c0^2=N*(1-m0^2))
    (hfull : 2*(u+h)≤N-1) (hscale : N≤k^3*D) (hstep : 40*k*h≤63*a)
    (hm : m*((32*N)*h)=B-A) (hm0 : m0*h=b-a)
    (hAlo : A≤(32*N)*a) (hAhi : (32*N)*a≤A+1)
    (hBlo : B≤(32*N)*b) (hBhi : (32*N)*b≤B+1)
    (hClo : C≤(32*N)*h*c) (hChi : (32*N)*h*c≤C+1) :
    0≤roundedParallelArea u h (32*N) A B C ∧
    roundedParallelArea u h (32*N) A B C≤253747*D/512000 ∧
    roundedParallelArea u h (32*N) A B C<D/2 := by
  have hNp : 0<N := by linarith
  have hhp : 0<h := by linarith
  have hQ : 0<32*N := by positivity
  have Hs := full_domain_slopes hN hu hh ha hb ha2 hb2 hfull hm hm0 hAlo hAhi hBlo hBhi
  have Hc := support_root_ge_one hNp Hs.2.2.1 Hs.2.2.2 hc hc2
  have Hc0 := support_root_ge_one hNp Hs.1 Hs.2.1 hc0 hc02
  have Ht := chord_contact hNp hu hhp ha hb ha2 hb2 hm0 (by linarith : 0<c0) hc02
  dsimp only at Ht
  have Harea := parallel_area_bound_from_contact hNp.le hu hhp ha hb Ht.1 hQ
    Ht.2.1 Ht.2.2.1 ha2 hb2 Ht.2.2.2.1 hm hm0 Hs.2.2.1
    (show m≤1 by
      have H : 0≤1/N := by positivity
      linarith only [Hs.2.2.2,H])
    Hs.1 (show m0≤1 by
      have H : 0≤1/N := by positivity
      linarith only [Hs.2.1,H])
    Hc Hc0 hc2 hc02 Ht.2.2.2.2.1 Ht.2.2.2.2.2 hAlo hAhi hBlo hBhi hChi
  have Hb := parallel_budget_from_adaptive_rule hN hk hD hu hh ha ha2 hfull hscale hstep
  exact ⟨rounded_parallel_nonneg hNp hhp ha.le hQ ha2 hc2 hm hAhi hClo,
    Harea.trans Hb.1,Harea.trans_lt Hb.2⟩

/-- Bridge the executable natural square root to any real square witness. -/
theorem nat_sqrt_real_bounds (S : ℕ) {z : ℝ} (hz : 0≤z) (hz2 : z^2=S) :
    (Nat.sqrt S : ℝ)≤z ∧ z≤(Nat.sqrt S : ℝ)+1 := by
  constructor
  · apply le_of_sq_le_sq _ hz
    rw [hz2]
    exact_mod_cast Nat.sqrt_le' S
  · apply le_of_sq_le_sq _ (by positivity)
    rw [hz2]
    exact_mod_cast (Nat.lt_succ_sqrt' S).le

/-- The lower support's executable square root satisfies the required
rounding inequalities; nonnegativity of the integer radicand is derived. -/
theorem support_floor_bounds {N : ℕ} {z r : ℤ} {m c : ℝ}
    (hN : 0<N) (hz : 0≤z) (hc : 0≤c)
    (hc2 : c^2=(N:ℝ)*(1-m^2)) (hm : m*(z:ℝ)=r) :
    0≤z^2-r^2 ∧
    (Nat.sqrt (N*(z^2-r^2).toNat) : ℝ)≤(z:ℝ)*c ∧
    (z:ℝ)*c≤(Nat.sqrt (N*(z^2-r^2).toNat) : ℝ)+1 := by
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  have hid : ((z:ℝ)*c)^2=(N:ℝ)*((z:ℝ)^2-(r:ℝ)^2) := by
    have Hc := congrArg (fun x : ℝ => x*(z:ℝ)^2) hc2
    have Hm := congrArg (fun x : ℝ => x^2) hm
    nlinarith only [Hc,Hm]
  have hradR : 0≤(z:ℝ)^2-(r:ℝ)^2 := by
    have H : 0≤(N:ℝ)*((z:ℝ)^2-(r:ℝ)^2) := by rw [← hid]; positivity
    exact (mul_nonneg_iff_of_pos_left hNp).mp H
  have hrad : 0≤z^2-r^2 := by exact_mod_cast hradR
  have hcast : ((z^2-r^2).toNat : ℝ)=(z:ℝ)^2-(r:ℝ)^2 := by
    exact_mod_cast Int.toNat_of_nonneg hrad
  have hid' : ((z:ℝ)*c)^2=(N*(z^2-r^2).toNat : ℕ) := by
    rw [Nat.cast_mul,hcast]
    exact hid
  have Hz : 0≤(z:ℝ)*c := mul_nonneg (by exact_mod_cast hz) hc
  exact ⟨hrad,nat_sqrt_real_bounds _ Hz hid'⟩

/-- The complete original universal Nat.sqrt statement: every proposed
63/40 block within the full domain passes the exact integer area test. -/
theorem adaptive_parallel_width : Questions.AdaptiveParallelWidthStatement := by
  unfold Questions.AdaptiveParallelWidthStatement
  intro N D k u h hN hD hk hscale hh hfull
  let Q : ℕ := 32*N
  let A : ℕ := Nat.sqrt (Q^2*(N+u^2))
  let B : ℕ := Nat.sqrt (Q^2*(N+(u+h)^2))
  change 40*k*Q*h≤63*A → _
  intro hstep
  let z : ℤ := (Q:ℤ)*h
  let r : ℤ := (B:ℤ)-A
  let C : ℤ := Nat.sqrt (N*(z^2-r^2).toNat)
  let J : ℤ := ((A:ℤ)+1)*h-r*u
  change 0≤2*(J-C) ∧ 2*(J-C)<(D:ℤ)*Q
  have hNR : (64:ℝ)≤N := by exact_mod_cast hN
  have hNp : 0<(N:ℝ) := by linarith
  have hQ : 0<(Q:ℝ) := by dsimp [Q]; positivity
  have hQR : (Q:ℝ)=32*(N:ℝ) := by simp [Q]
  have hhR : (1:ℝ)≤h := by exact_mod_cast hh
  have hhp : 0<(h:ℝ) := by linarith
  have hu : (0:ℝ)≤u := by positivity
  have hfullR : 2*((u:ℝ)+h)≤(N:ℝ)-1 := by
    have H : 2*(u+h)+1≤N := by omega
    have HR : (2:ℝ)*((u:ℝ)+h)+1≤N := by exact_mod_cast H
    linarith only [HR]
  let a := Real.sqrt ((N:ℝ)+(u:ℝ)^2)
  let b := Real.sqrt ((N:ℝ)+((u:ℝ)+(h:ℝ))^2)
  have ha : 0<a := Real.sqrt_pos.2 (by positivity)
  have hb : 0≤b := Real.sqrt_nonneg _
  have ha2 : a^2=(N:ℝ)+(u:ℝ)^2 := Real.sq_sqrt (by positivity)
  have hb2 : b^2=(N:ℝ)+((u:ℝ)+(h:ℝ))^2 := Real.sq_sqrt (by positivity)
  have hsA : ((Q:ℝ)*a)^2=(Q^2*(N+u^2):ℕ) := by
    rw [mul_pow,ha2]
    push_cast
    rfl
  have hsB : ((Q:ℝ)*b)^2=(Q^2*(N+(u+h)^2):ℕ) := by
    rw [mul_pow,hb2]
    push_cast
    rfl
  have HA := nat_sqrt_real_bounds _ (by positivity : 0≤(Q:ℝ)*a) hsA
  have HB := nat_sqrt_real_bounds _ (by positivity : 0≤(Q:ℝ)*b) hsB
  change (A:ℝ)≤(Q:ℝ)*a ∧ (Q:ℝ)*a≤(A:ℝ)+1 at HA
  change (B:ℝ)≤(Q:ℝ)*b ∧ (Q:ℝ)*b≤(B:ℝ)+1 at HB
  let m := ((B:ℝ)-A)/((Q:ℝ)*h)
  let m0 := (b-a)/(h:ℝ)
  have hm : m*((Q:ℝ)*h)=(B:ℝ)-A := by dsimp [m]; field_simp
  have hm0 : m0*(h:ℝ)=b-a := by dsimp [m0]; field_simp
  have hmQ : m*((32*(N:ℝ))*(h:ℝ))=(B:ℝ)-A := by simpa [hQR] using hm
  have Hs := full_domain_slopes hNR hu hhR ha hb ha2 hb2 hfullR hmQ hm0
    (by simpa [hQR] using HA.1) (by simpa [hQR] using HA.2)
    (by simpa [hQR] using HB.1) (by simpa [hQR] using HB.2)
  have hmhi : m≤1 := by
    have Hp : 0≤1/(N:ℝ) := by positivity
    linarith only [Hs.2.2.2,Hp]
  have hm0hi : m0≤1 := by
    have Hp : 0≤1/(N:ℝ) := by positivity
    linarith only [Hs.2.1,Hp]
  have hrad : 0≤(N:ℝ)*(1-m^2) := by
    apply mul_nonneg hNp.le
    nlinarith only [Hs.2.2.1,hmhi]
  have hrad0 : 0≤(N:ℝ)*(1-m0^2) := by
    apply mul_nonneg hNp.le
    nlinarith only [Hs.1,hm0hi]
  let c := Real.sqrt ((N:ℝ)*(1-m^2))
  let c0 := Real.sqrt ((N:ℝ)*(1-m0^2))
  have hc : 0≤c := Real.sqrt_nonneg _
  have hc0 : 0≤c0 := Real.sqrt_nonneg _
  have hc2 : c^2=(N:ℝ)*(1-m^2) := Real.sq_sqrt hrad
  have hc02 : c0^2=(N:ℝ)*(1-m0^2) := Real.sq_sqrt hrad0
  have hzR : (z:ℝ)=(Q:ℝ)*(h:ℝ) := by simp [z]
  have hrR : (r:ℝ)=(B:ℝ)-(A:ℝ) := by simp [r]
  have HC := support_floor_bounds (N:=N) (z:=z) (r:=r)
    (by omega) (by dsimp [z]; positivity) hc hc2 (by rw [hzR,hrR]; exact hm)
  have HClo : (C:ℝ)≤(32*(N:ℝ))*(h:ℝ)*c := by
    simpa only [C,Int.cast_natCast,hzR,hQR] using HC.2.1
  have HChi : (32*(N:ℝ))*(h:ℝ)*c≤(C:ℝ)+1 := by
    simpa only [C,Int.cast_natCast,hzR,hQR] using HC.2.2
  have hstepR : 40*(k:ℝ)*(Q:ℝ)*(h:ℝ)≤63*(A:ℝ) := by exact_mod_cast hstep
  have hstep' := WidthBounds.rounded_width_to_exact hQ (by norm_num : (0:ℝ)≤63) HA.1 hstepR
  have Hsafe := rounded_parallel_safe hNR (show 0<(k:ℝ) by exact_mod_cast (by omega : 0<k))
    (show (1:ℝ)≤D by exact_mod_cast hD) hu hhR ha hb hc hc0 ha2 hb2 hc2 hc02
    hfullR (show (N:ℝ)≤(k:ℝ)^3*(D:ℝ) by exact_mod_cast hscale) hstep' hmQ hm0
    (by simpa [hQR] using HA.1) (by simpa [hQR] using HA.2)
    (by simpa [hQR] using HB.1) (by simpa [hQR] using HB.2) HClo HChi
  have harea : roundedParallelArea (u:ℝ) h (32*(N:ℝ)) A B C=
      ((J-C:ℤ):ℝ)/(Q:ℝ) := by
    simp [roundedParallelArea,J,r,hQR]
  rw [harea] at Hsafe
  have Hnonneg := mul_nonneg Hsafe.1 hQ.le
  have hcancel : (((J-C:ℤ):ℝ)/(Q:ℝ))*(Q:ℝ)=((J-C:ℤ):ℝ) := by field_simp
  rw [hcancel] at Hnonneg
  have Hupper := (div_lt_iff₀ hQ).1 Hsafe.2.2
  constructor
  · have H : (0:ℝ)≤2*((J-C:ℤ):ℝ) := by linarith only [Hnonneg]
    exact_mod_cast H
  · have H : 2*((J-C:ℤ):ℝ)<(D:ℝ)*(Q:ℝ) := by nlinarith only [Hupper]
    exact_mod_cast H

end PNRecovery.ParallelWidth

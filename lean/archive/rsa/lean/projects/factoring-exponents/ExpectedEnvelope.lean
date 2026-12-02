import GapRates
import FiniteModels
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Squeeze proof for the continuous supremum. The upper bound combines the
cubic tangent with log x ≤ log X+x/X. A single trial point gives the lower bound. -/
open Real Filter Topology
namespace SemiprimeRates
private noncomputable def cb (x : ℝ) := x^(1/3:ℝ)
private theorem cube {x : ℝ} (h : 0≤x) : (cb x)^3=x := by
  unfold cb
  rw [← Real.rpow_mul_natCast h]; norm_num

private theorem logShape {d x : ℝ} (hx : 1≤x) :
    expectedLogEnvelope (3*d^2) x = 3*d^2 * cb x * (cb (log x))^2 := by
  unfold expectedLogEnvelope cb
  rw [← Real.rpow_mul_natCast (Real.log_nonneg hx)]
  norm_num

private theorem topPoint {d s L x : ℝ} (hd : 0<d) (hs : 0<s) (hL : 1≤L)
    (hlog : L=2*log s) (hx : 1≤x) :
    rootLogPrefactor (3*d^2) (s^2) x ≤
      2*d^3*s*sqrt (1+1/L)*(3/2*L+log L+log (8*d^3)) := by
  let g := sqrt (1+1/L)
  let X := 8*d^3*s^3*L
  let B := 2*d^3*s*g
  have hLp : 0<L := by linarith
  have hg : 0<g := Real.sqrt_pos.2 (by positivity)
  have hg2 : g^2=1+1/L := Real.sq_sqrt (by positivity)
  have hgl : g≤2 := by have := (div_le_one hLp).2 hL; nlinarith
  have hX : 0<X := by dsimp [X]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  let z := cb x
  let w := cb (log x)
  have hz : 0≤z := Real.rpow_nonneg (by linarith) _
  have hw : 0≤w := Real.rpow_nonneg (Real.log_nonneg hx) _
  have hz3 : z^3=x := cube (by linarith)
  have hw3 : w^3=log x := cube (Real.log_nonneg hx)
  have cub := SemiprimeModels.cubicEnvelope z (d*s*g*w) hz (by positivity)
  have first : expectedLogEnvelope (3*d^2) x ≤ x/(s*g)^2+B*log x := by
    rw [logShape hx]
    change 3*d^2*z*w^2 ≤ x/(s*g)^2+B*log x
    rw [add_comm (x/(s*g)^2) (B*log x), ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    dsimp [B]
    nlinarith only [cub,hz3,hw3,show (d*s*g*w)^3=d^3*s^3*g^3*w^3 by ring,
      show 2*d^3*s*g*log x*(s*g)^2=2*(d*s*g*w)^3 by rw [← hw3]; ring]
  have slope : 1/(s*g)^2+B/X ≤ 1/s^2 := by
    have hsc : g*(L+1)≤4*L := by nlinarith [mul_nonneg (sub_nonneg.mpr hgl) (show 0≤L+1 by linarith)]
    have id : B/X=g/(4*s^2*L) := by dsimp [B,X]; field_simp; ring
    rw [id,mul_pow,hg2]
    field_simp
    nlinarith only [hsc,mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hsc)]
  have tan := Real.log_le_sub_one_of_pos (show 0<x/X by positivity)
  rw [Real.log_div (by linarith) hX.ne'] at tan
  have tx : B*log x ≤ B*log X+(B/X)*x := by
    nlinarith [mul_nonneg hB.le (show 0≤log X+x/X-log x by linarith),
      show B*(x/X)=(B/X)*x by ring]
  have logX : log X=3/2*L+log L+log (8*d^3) := by
    dsimp [X]; rw [Real.log_mul (by positivity) hLp.ne',Real.log_mul (by positivity) (by positivity),
      Real.log_pow,hlog]; ring
  change expectedLogEnvelope _ x - x/s^2 ≤ B*_
  rw [← logX]
  have combine := mul_le_mul_of_nonneg_right slope (show 0≤x by linarith)
  linarith only [first,tx, show x/(s*g)^2+(B/X)*x≤x/s^2 by convert combine using 1 <;> ring]

private theorem lowerPoint {d s L : ℝ} (hd : 0<d) (hs : 1≤s) (hL : 1≤L)
    (hlog : L=2*log s) (large : 1≤d^3*(3/2*L)) :
    ∃ x : ℝ, 1≤x ∧ 3*d^3*s*L ≤ rootLogPrefactor (3*d^2) (s^2) x := by
  let u := cb (3/2*L)
  have hu : 0≤u := Real.rpow_nonneg (by linarith) _
  have hu3 : u^3=3/2*L := cube (by linarith)
  let z := d*s*u
  have hz : 0≤z := by dsimp [z]; positivity
  have hdu : 1≤d*u := by
    by_contra! h
    have := pow_lt_one₀ (mul_nonneg hd.le hu) h (by decide : 3≠0)
    rw [mul_pow,hu3] at this
    norm_num at this
    linarith
  have hsz : s≤z := by dsimp [z]; nlinarith [mul_nonneg (show 0≤s by linarith) (sub_nonneg.mpr hdu)]
  have hx : 1≤z^3 := one_le_pow₀ (hs.trans hsz)
  have hlogx : 3/2*L ≤ log (z^3) := by
    rw [Real.log_pow,hlog]
    have := Real.log_le_log (by linarith) hsz
    linarith
  have hcb : cb (z^3)=z := by
    apply (pow_left_inj₀ (Real.rpow_nonneg (by positivity) _) hz (by decide : 3≠0)).mp
    exact cube (by positivity)
  have hw : u≤cb (log (z^3)) := Real.rpow_le_rpow (by linarith) hlogx (by norm_num)
  refine ⟨z^3,hx,?_⟩
  unfold rootLogPrefactor
  rw [logShape hx,hcb]
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hw 2) (show 0≤3*d^2*z by positivity)
  have hv : z^3/s^2 = d^3*s*u^3 := by dsimp [z]; field_simp
  rw [hv]
  dsimp [z] at hl ⊢
  nlinarith only [hl,show d^3*s*u^3=d^3*s*(3/2*L) by rw [hu3]]

/-- The sharp limit in the paper, for the continuous upper envelope.
The proof works across all input scales, including points far from a maximizer. -/
theorem sharpExpectedEnvelope : expectedEnvelopeLimit := by
  intro c hc
  let d := sqrt (c/3)
  have hd : 0<d := Real.sqrt_pos.2 (by positivity)
  have d2 : d^2=c/3 := Real.sq_sqrt (by positivity)
  have cEq : c=3*d^2 := by linarith
  let L : ℕ → ℝ := fun k => log k
  let G : ℕ → ℝ := fun k => sqrt (1+1/L k)
  let W : ℕ → Set ℝ := fun k => {r | ∃ x : ℝ, 1≤x ∧ r=rootLogPrefactor c k x}
  let upper : ℕ → ℝ := fun k => 2*d^3*G k*(3/2+(log (L k)+log (8*d^3))/L k)
  have ltop : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have linv : Tendsto (fun k => 1/L k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ltop
  have gtend : Tendsto G atTop (𝓝 1) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=(1:ℝ))).add linv)
    simpa [G,Function.comp_def] using hh
  have logL : Tendsto (fun k => log (L k)/L k) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ltop
  have constL : Tendsto (fun k => log (8*d^3)/L k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ltop
  have up : Tendsto upper atTop (𝓝 (3*d^3)) := by
    have hh := ((tendsto_const_nhds (x:=2*d^3)).mul gtend).mul
      ((tendsto_const_nhds (x:=(3/2:ℝ))).add (logL.add constL))
    convert hh using 1
    · funext k; dsimp [upper]; ring
    · congr 1; ring
  have bounds : ∀ᶠ k : ℕ in atTop,
      3*d^3 ≤ sSup (W k)/(sqrt k*L k) ∧ sSup (W k)/(sqrt k*L k)≤upper k := by
    filter_upwards [ltop.eventually_ge_atTop 1,ltop.eventually_ge_atTop (1/d^3),
      eventually_ge_atTop (1:ℕ)] with k hL big hk
    have hr : (1:ℝ)≤k := by exact_mod_cast hk
    let s := sqrt (k:ℝ)
    have hs : 1≤s := by simpa [s] using Real.sqrt_le_sqrt hr
    have hs2 : s^2=(k:ℝ) := Real.sq_sqrt (by positivity)
    have hlog : L k=2*log s := by simpa [hs2,L] using (Real.log_pow s 2)
    have sPos : 0<s := by linarith
    have lPos : 0<L k := by linarith
    have d3 : 0<d^3 := pow_pos hd _
    have large : 1≤d^3*(3/2*L k) := by
      have := (div_le_iff₀ d3).mp big
      nlinarith only [this, mul_nonneg d3.le lPos.le]
    have top (x : ℝ) (hx : 1≤x) : rootLogPrefactor c k x ≤
        2*d^3*s*G k*(3/2*L k+log (L k)+log (8*d^3)) := by
      simpa only [← cEq,hs2,G] using topPoint hd sPos hL hlog hx
    have bound : ∀ r ∈ W k, r ≤ 2*d^3*s*G k*(3/2*L k+log (L k)+log (8*d^3)) := by
      rintro r ⟨x,hx,rfl⟩; exact top x hx
    obtain ⟨x,hx,lower⟩ := lowerPoint hd hs hL hlog large
    rw [hs2,← cEq] at lower
    have mem : rootLogPrefactor c k x ∈ W k := ⟨x,hx,rfl⟩
    have den : 0<s*L k := mul_pos sPos lPos
    constructor
    · apply (le_div_iff₀ den).2
      exact le_trans (by linarith only [lower]) (le_csSup ⟨_,bound⟩ mem)
    · apply (div_le_iff₀ den).2
      apply le_trans (csSup_le ⟨_,mem⟩ bound)
      dsimp only [upper]
      field_simp; ring_nf; rfl
  have final := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=3*d^3)) up (bounds.mono fun _ h => h.1)
    (bounds.mono fun _ h => h.2)
  have coeff : limitingCoefficient c=3*d^3 := by
    unfold limitingCoefficient
    have base : c^(3/2:ℝ)=(sqrt c)^3 := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hc.le]; norm_num
    rw [base,cEq,Real.sqrt_mul (by norm_num), Real.sqrt_sq hd.le]
    have rt := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    rw [mul_pow, pow_succ (sqrt 3) 2, rt]
    field_simp
  rw [coeff]
  exact final

#print axioms sharpExpectedEnvelope

end SemiprimeRates

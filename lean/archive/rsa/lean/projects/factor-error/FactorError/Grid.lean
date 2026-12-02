import FactorError.Curve
import Mathlib.Data.Fintype.Card

noncomputable section
namespace FactorError
open Real

def harmonic (l u : ℝ) := 2*l*u/(l+u)
def radius (l u : ℝ) := (u-l)/(u+l)
def relative (c p : ℝ) := |c/p-1|

theorem endpoints {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    harmonic l u / l - 1 = radius l u ∧ 1 - harmonic l u / u = radius l u := by
  unfold harmonic radius
  constructor <;> field_simp <;> ring

theorem relative_iff {c p d : ℝ} (hp : 0 < p) :
    relative c p ≤ d ↔ p*(1-d) ≤ c ∧ c ≤ p*(1+d) := by
  rw [relative,abs_le]
  constructor
  · rintro ⟨h₁,h₂⟩
    have a := (le_div_iff₀ hp).mp (show 1-d ≤ c/p by linarith)
    have b := (div_le_iff₀ hp).mp (show c/p ≤ 1+d by linarith)
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨a,b⟩
    have h₁ := (le_div_iff₀ hp).mpr (show (1-d)*p ≤ c by linarith)
    have h₂ := (div_le_iff₀ hp).mpr (show c ≤ (1+d)*p by linarith)
    exact ⟨by linarith,by linarith⟩

theorem cell_cover {l u p : ℝ} (hl : 0 < l) (h₁ : l ≤ p) (h₂ : p ≤ u) :
    relative (harmonic l u) p ≤ radius l u := by
  have hu := hl.trans_le (h₁.trans h₂)
  have ends := endpoints hl hu
  have e₁ := (div_eq_iff hl.ne').mp (show harmonic l u/l = 1+radius l u by linarith [ends.1])
  have e₂ := (div_eq_iff hu.ne').mp (show harmonic l u/u = 1-radius l u by linarith [ends.2])
  have lpos : 0 ≤ 1-radius l u := by
    have : 0 < harmonic l u/u := by unfold harmonic; positivity
    linarith [ends.2]
  have upos : 0 ≤ 1+radius l u := by
    have : 0 < harmonic l u/l := by unfold harmonic; positivity
    linarith [ends.1]
  rw [relative_iff (hl.trans_le h₁)]
  constructor
  · rw [e₂,mul_comm (1-radius l u)]; exact mul_le_mul_of_nonneg_right h₂ lpos
  · rw [e₁,mul_comm (1+radius l u)]; exact mul_le_mul_of_nonneg_right h₁ upos

theorem cell_optimal {l u : ℝ} (hl : 0 < l) (hu : 0 < u) (c : ℝ) :
    radius l u ≤ max (relative c l) (relative c u) := by
  let d := max (relative c l) (relative c u)
  have a := ((relative_iff hl).mp (show relative c l ≤ d from le_max_left _ _)).2
  have b := ((relative_iff hu).mp (show relative c u ≤ d from le_max_right _ _)).1
  change (u-l)/(u+l) ≤ d
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem scaled_radius {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    radius x (x*r) = radius 1 r := by
  unfold radius; field_simp

private theorem in_cell {L r x : ℝ} (hL : 0 < L) (hr : 1 ≤ r) (hlo : L ≤ x)
    (M : ℕ) (hM : 0 < M) (hi : x ≤ L*r^M) :
    ∃ i < M, L*r^i ≤ x ∧ x ≤ (L*r^i)*r := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases e : x ≤ L*r^m
    · cases m with
      | zero => exact ⟨0,by omega,by simpa using hlo,by simpa [pow_succ] using hi⟩
      | succ k =>
        obtain ⟨i,ilt,i₁,i₂⟩ := ih (by omega) e
        exact ⟨i,by omega,i₁,i₂⟩
    · exact ⟨m,by omega,le_of_not_ge e,by simpa [pow_succ,mul_assoc] using hi⟩

theorem grid_covers {L r x : ℝ} (hL : 0 < L) (hr : 1 ≤ r) (M : ℕ) (hM : 0 < M)
    (lo : L ≤ x) (hi : x ≤ L*r^M) :
    ∃ i : Fin M, relative (harmonic (L*r^i.val) (L*r^i.val*r)) x ≤ radius 1 r := by
  obtain ⟨i,hi,h₁,h₂⟩ := in_cell hL hr lo M hM hi
  have hr' : 0 < r := by linarith
  have hx : 0 < L*r^i := by positivity
  exact ⟨⟨i,hi⟩, (cell_cover hx h₁ h₂).trans_eq (scaled_radius hx hr')⟩

/-- Adjacent boundary points need different guesses at every strictly smaller radius.
The endpoints themselves supply M+1 witnesses against M arbitrary guesses. -/
theorem grid_sharp {L r d : ℝ} (hL : 0 < L) (hr : 1 ≤ r) (M : ℕ)
    (guess : Fin M → ℝ) (cover : ∀ x, L ≤ x → x ≤ L*r^M →
      ∃ i, relative (guess i) x ≤ d) : radius 1 r ≤ d := by
  classical
  by_contra! h
  have hr' : 0 < r := by linarith
  let x (i : Fin (M+1)) := L*r^i.val
  have hcov (i : Fin (M+1)) : ∃ j, relative (guess j) (x i) ≤ d :=
    cover _ (by dsimp [x]; exact le_mul_of_one_le_right hL.le (one_le_pow₀ hr))
      (by dsimp [x]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) hL.le)
  choose f hf using hcov
  have d1 : d < 1 := by
    apply h.trans_le; unfold radius
    apply (div_le_iff₀ (by positivity)).mpr; linarith
  have sep (i j : Fin (M+1)) (ij : i.val < j.val) : f i ≠ f j := by
    intro eq
    have xi : 0 < x i := by dsimp [x]; positivity
    have xj : 0 < x j := by dsimp [x]; positivity
    have step : x i*r ≤ x j := by
      dsimp [x]; rw [mul_assoc,←pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) hL.le
    have l := ((relative_iff xj).mp (hf j)).1
    have u := ((relative_iff xi).mp (hf i)).2
    rw [eq] at u
    have z := (mul_le_mul_of_nonneg_right step (by linarith : 0 ≤ 1-d)).trans (l.trans u)
    have small := (mul_le_mul_iff_right₀ xi).mp (show x i*(r*(1-d)) ≤ x i*(1+d) by
      simpa [mul_assoc] using z)
    have hd : radius 1 r ≤ d := by
      unfold radius; apply (div_le_iff₀ (by positivity)).mpr; linarith
    linarith
  have inj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (sep _ _ lt he)
    · exact Fin.ext e
    · exact False.elim (sep _ _ gt he.symm)
  have card := Fintype.card_le_of_injective f inj
  simp at card

theorem tanh_radius (t : ℝ) : radius 1 (exp (2*t)) = tanh t := by
  rw [radius,tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,exp_neg,show 2*t=t+t by ring,exp_add]
  have h := exp_pos t
  field_simp

def stepRatio (L U : ℝ) (M : ℕ) := exp (log (U/L)/(M:ℝ))

theorem grid_span {L U : ℝ} (hl : 0 < L) (hu : 0 < U) {M : ℕ} (hm : 0 < M) :
    L*(stepRatio L U M)^M = U := by
  have hm' : (M:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [stepRatio,←exp_nat_mul, mul_div_cancel₀ (log (U/L)) hm',exp_log (div_pos hu hl)]
  field_simp

theorem grid_formula (L U : ℝ) (M : ℕ) :
    radius 1 (stepRatio L U M) = tanh (log (U/L)/(2*(M:ℝ))) := by
  rw [←tanh_radius,stepRatio]
  congr 2
  ring

/-- On the support, the signed-error CDF for a log-uniform factor. -/
def errorCDF (L U c e : ℝ) := (log U - log c + log (1+e))/log (U/L)
def density (L U e : ℝ) := 1 / ((1+e)*log (U/L))

theorem cdf_from_tail {L U c e : ℝ} (hc : 0 < c) (he : 0 < 1+e) :
    (log U - log (c/(1+e)))/log (U/L) = errorCDF L U c e := by
  rw [errorCDF,log_div hc.ne' he.ne']; ring

theorem cdf_derivative (L U c e : ℝ) (he : 0 < 1+e) :
    HasDerivAt (errorCDF L U c) (density L U e) e := by
  have a : HasDerivAt (fun y : ℝ => 1+y) 1 e := by simpa using (hasDerivAt_id e).const_add 1
  have b := ((Real.hasDerivAt_log he.ne').comp e a).const_add (log U-log c)
  change HasDerivAt (fun y => (log U-log c+log (1+y))/log (U/L)) _ e
  simpa only [density,Function.comp_def, mul_one,one_div, mul_inv_rev, div_eq_mul_inv, mul_comm, mul_assoc,one_mul] using b.div_const (log (U/L))

theorem harmonic_unique {l u c : ℝ} (hl : 0 < l) (hu : 0 < u)
    (a : relative c l ≤ radius l u) (b : relative c u ≤ radius l u) : c = harmonic l u := by
  have e := endpoints hl hu
  have left := (div_eq_iff hl.ne').mp (show harmonic l u/l = 1+radius l u by linarith [e.1])
  have right := (div_eq_iff hu.ne').mp (show harmonic l u/u = 1-radius l u by linarith [e.2])
  have cl := ((relative_iff hl).mp a).2
  have cu := ((relative_iff hu).mp b).1
  linarith

theorem absolute_error {p c : ℝ} (hp : 0 < p) : |c-p| = relative c p * p := by
  rw [relative,←abs_of_pos hp,←abs_mul]
  congr 1
  rw [abs_of_pos hp]; field_simp

theorem unique_integer {c : ℝ} {p z : ℤ} (hp : |c-(p:ℝ)| < 1/2)
    (hz : |c-(z:ℝ)| ≤ |c-(p:ℝ)|) : z=p := by
  have a := abs_lt.mp hp
  have b := abs_lt.mp (hz.trans_lt hp)
  have h₁ : (z:ℝ) < (p:ℝ)+1 := by linarith
  have h₂ : (p:ℝ) < (z:ℝ)+1 := by linarith
  have h₃ : z < p+1 := by exact_mod_cast h₁
  have h₄ : p < z+1 := by exact_mod_cast h₂
  omega

end FactorError

namespace FactorError
open Real
/-- Sharp minimax theorem in the original endpoints and number of guesses. -/
theorem minimax {L U : ℝ} (hL : 0<L) (hu : L≤U) (M : ℕ) (hm : 0<M) :
    (∀ p, L≤p → p≤U → ∃ i : Fin M,
      relative (harmonic (L*(stepRatio L U M)^i.val) (L*(stepRatio L U M)^i.val*stepRatio L U M)) p
        ≤ tanh (log (U/L)/(2*(M:ℝ)))) ∧
    (∀ (d : ℝ) (g : Fin M→ℝ), (∀ p, L≤p → p≤U → ∃ i, relative (g i) p≤d) →
      tanh (log (U/L)/(2*(M:ℝ))) ≤ d) := by
  have hr : 1≤stepRatio L U M := by
    apply one_le_exp_iff.mpr
    exact div_nonneg (log_nonneg ((one_le_div hL).mpr hu)) (Nat.cast_nonneg _)
  have span := grid_span hL (hL.trans_le hu) hm
  rw [←grid_formula L U M]
  constructor
  · intro p lo hi
    exact grid_covers hL hr M hm lo (by rw [span]; exact hi)
  · intro d g cover
    apply grid_sharp hL hr M g
    simpa only [span] using cover
end FactorError

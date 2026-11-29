import FactoringLean.Window
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace FactoringLean.Lehman

/-- Dirichlet supplies a positive integer direction inside the balanced coefficient triangle. -/
private theorem dirichlet_pair {p q Q : ℕ} (hq : 0<q) (hpq : q<p) (hb : p<2*q) (hQ : 0<Q) :
    ∃ c d : ℕ, 0<d ∧ d≤Q ∧ d≤c ∧ c≤2*d ∧
      (Q+1 : ℤ)^2*(c*q-d*p : ℤ)^2 ≤ (q : ℤ)^2 := by
  obtain ⟨a,b,hb0,hbQ,herr⟩ :=
    Real.exists_int_int_abs_mul_sub_le ((p : ℝ)/q) hQ
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hL : 0 < (Q : ℝ)+1 := by positivity
  have hdiff : (b:ℝ)*p-a*q=((b:ℝ)*((p:ℝ)/q)-a)*q := by field_simp
  have hr : |(b:ℝ)*p-a*q| *((Q:ℝ)+1) ≤ (q:ℝ) := calc
    _ = (|(b:ℝ)*((p:ℝ)/q)-a| *((Q:ℝ)+1))*q := by rw [hdiff,abs_mul,abs_of_pos hqr]; ring
    _ ≤ 1*(q:ℝ) := mul_le_mul_of_nonneg_right ((le_div_iff₀ hL).mp herr) hqr.le
    _ = _ := one_mul _
  let E : ℤ := b*p-a*q
  have hi : |E| *((Q:ℤ)+1) ≤ (q:ℤ) := by dsimp [E]; exact_mod_cast hr
  have hqq : (0:ℤ)<q := by exact_mod_cast hq
  have hll : (2:ℤ) ≤ Q+1 := by exact_mod_cast Nat.succ_le_succ hQ
  have hshort : |E| < (q:ℤ) := by
    by_contra! hh
    have := mul_le_mul hh hll (by decide : (0:ℤ) ≤ 2) (abs_nonneg E)
    nlinarith only [this,hi,hqq]
  have hlow : b≤a := by
    by_contra! hh
    have h := mul_le_mul_of_nonneg_right (show 1≤b-a by omega) hqq.le
    have hp' : (q:ℤ) < p := by exact_mod_cast hpq
    have h' := mul_nonneg hb0.le (sub_nonneg.mpr hp'.le)
    have hu := (abs_lt.mp hshort).2
    dsimp [E] at hu
    nlinarith only [h,h',hu]
  have hhigh : a≤2*b := by
    by_contra! hh
    have h := mul_le_mul_of_nonneg_right (show 1≤a-2*b by omega) hqq.le
    have hb' : (p:ℤ) < 2*q := by exact_mod_cast hb
    have h' := mul_nonneg hb0.le (sub_nonneg.mpr hb'.le)
    have hl := (abs_lt.mp hshort).1
    dsimp [E] at hl
    nlinarith only [h,h',hl]
  have ha0 : 0 ≤ a := by omega
  refine ⟨a.toNat,b.toNat, by omega, by omega, by omega, by omega, ?_⟩
  have hs := pow_le_pow_left₀ (show 0 ≤ |E| *((Q:ℤ)+1) by positivity) hi 2
  rw [mul_pow,sq_abs] at hs
  rw [Int.toNat_of_nonneg ha0,Int.toNat_of_nonneg hb0.le]
  dsimp [E] at hs
  nlinarith only [hs]

/-- At least one integer multiplier meets the public discriminant test. -/
theorem guaranteed_hit {p q Q : ℕ} (hq : 0<q) (hpq : q<p) (hb : p<2*q) (hQ : 0<Q) :
    ∃ k : ℕ, Hit (p*q) Q k := by
  obtain ⟨c,d,hd,hdQ,hdc,hcd,he⟩ := dirichlet_pair hq hpq hb hQ
  have hpos : 0<c*d := Nat.mul_pos (by omega) hd
  have hdom : c*d ≤ 2*Q^2 := calc
    c*d ≤ (2*Q)*Q := Nat.mul_le_mul (by omega) hdQ
    _ = _ := by ring
  have hN : (q : ℤ)^2 ≤ p*q := by
    have := Nat.mul_le_mul_right q hpq.le
    exact_mod_cast (show q^2 ≤ p*q by simpa [pow_two] using this)
  have herr := mul_le_mul_of_nonneg_left (le_trans he hN)
    (show 0 ≤ (16:ℤ)*(Q+1:ℤ)^2*(c*d : ℤ) by positivity)
  have hpair : PairOK p q Q c d := (pair_iff ..).2 ⟨hpos,hdom,by
    nlinarith only [herr,show (0:ℤ) ≤ p*q by positivity]⟩
  obtain ⟨v,hv⟩ := (square_iff_roots (c*q+d*p) ((c*d)*(p*q))).2 ⟨_,_,rfl,by ring⟩
  exact ⟨c*d,_,v,hpair,by simpa only [mul_assoc] using hv⟩

/-- Check that the cleared upper inequality is exactly the original real window. -/
theorem real_upper_iff {N Q k u : ℕ} (hk : 0<k) :
    (u : ℝ) ≤ 2*Real.sqrt (k*N) + Real.sqrt N / (4*(Q+1:ℝ)^2*Real.sqrt k) ↔
    (16 : ℤ)*(Q+1 : ℤ)^4*k*(u:ℤ)^2 ≤ N*(8*(Q+1:ℤ)^2*k+1)^2 := by
  have hkr : (0:ℝ)<k := by exact_mod_cast hk
  have hs := Real.sq_sqrt hkr.le
  have hN := Real.sq_sqrt (show 0≤(N:ℝ) by positivity)
  have hden : 0 < 4*(Q+1:ℝ)^2*Real.sqrt k := by positivity
  rw [Real.sqrt_mul hkr.le, add_div' (Real.sqrt N) (2*(Real.sqrt k*Real.sqrt N)) _ hden.ne']
  rw [le_div_iff₀ hden]
  have hright : 2*(Real.sqrt k*Real.sqrt N)*(4*(Q+1:ℝ)^2*Real.sqrt k)+Real.sqrt N =
      Real.sqrt N*(8*(Q+1:ℝ)^2*k+1) := by linear_combination (8*(Q+1:ℝ)^2*Real.sqrt N)*hs
  rw [hright]
  rw [← sq_le_sq₀ (by positivity : 0 ≤ (u:ℝ)*(4*(Q+1:ℝ)^2*Real.sqrt k))
    (by positivity : 0 ≤ Real.sqrt N*(8*(Q+1:ℝ)^2*k+1))]
  have hleft : ((u:ℝ)*(4*(Q+1:ℝ)^2*Real.sqrt k))^2 = 16*(Q+1:ℝ)^4*k*(u:ℝ)^2 := by
    linear_combination (16*(Q+1:ℝ)^4*(u:ℝ)^2)*hs
  rw [hleft,mul_pow,hN]
  exact_mod_cast Iff.rfl

end FactoringLean.Lehman

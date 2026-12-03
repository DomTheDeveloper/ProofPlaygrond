module

public import PNRecovery.Enclosure

public section

/-! # Exact arithmetic in the adaptive-width budgets
By Dom the Developer. Analytic remainder inequalities are explicit inputs
to the combination theorems, not conclusions established by this module. -/
namespace PNRecovery.Budget

theorem parallel_leading_constant :
    (63/40 : ℚ)^3/8=250047/512000 := by norm_num

theorem tangent_leading_constant :
    (5/4 : ℚ)^3/4=125/256 := by norm_num

theorem parallel_budget_constant :
    (250047/512000 : ℚ)+1/160+1/1024=253747/512000 ∧
    (253747/512000 : ℚ)<1/2 := by norm_num

theorem tangent_budget_constant :
    (125/256 : ℚ)+1/128+1/576=1147/2304 ∧ (1147/2304 : ℚ)<1/2 := by norm_num

theorem parallel_budget {area D main round tail : ℚ} (hD : 0<D)
    (ha : area≤main+round+tail) (hm : main≤250047*D/512000)
    (hr : round≤D/160) (ht : tail≤D/1024) :
    area≤253747*D/512000 ∧ area<D/2 := by constructor <;> linarith

theorem tangent_budget {area D main round tail : ℚ} (hD : 0<D)
    (ha : area≤main+round+tail) (hm : main≤125*D/256)
    (hr : round≤D/128) (ht : tail≤D/576) :
    area≤1147*D/2304 ∧ area<D/2 := by constructor <;> linarith

theorem parallel_tail {N h : ℚ} (hN : 64≤N) (hh : 1≤h) :
    N^2/(2*(32*N)^2*h)+1/(32*N)≤1/1024 := by
  have hNp : 0<N := by linarith
  have hhp : 0<h := by linarith
  have hid : N^2/(2*(32*N)^2*h)=1/(2048*h) := by
    field_simp [hNp.ne',hhp.ne']
    ring
  rw [hid]
  have h1 : (1 : ℚ)/(2048*h)≤1/2048 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith
  have h2 : (1 : ℚ)/(32*N)≤1/2048 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith
  linarith

end PNRecovery.Budget

import RSAMap.RealLTargets
import Research.CompressionFrontier
import Research.CompressionInteger
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A fixed positive-power model does not improve a literal L[1/3] envelope

Author: Dom the Developer

The results compare mathematical rate functions. They do not establish a lower
bound for arbitrary factoring algorithms. Applying the obstruction to a cost
function requires an explicit eventual lower bound on that cost. An upper
bound by a fixed power does not supply this hypothesis.
-/

noncomputable section

namespace Research.CompressionLBarrier

open Filter Asymptotics

/-- The logarithm of the conventional shape expressed in logarithmic size b. -/
def logBitL13 (c b : ℝ) : ℝ :=
  c * b ^ (1 / 3 : ℝ) * (Real.log b) ^ (2 / 3 : ℝ)

def bitL13 (c b : ℝ) : ℝ := Real.exp (logBitL13 c b)

theorem bitL13_positive (c b : ℝ) : 0 < bitL13 c b := Real.exp_pos _

/-- The subexponential envelope has a sublinear logarithm. -/
theorem logBitL13_isLittleO (c : ℝ) :
    (fun b : ℝ => logBitL13 c b) =o[atTop] (fun b : ℝ => b) := by
  have hlog := isLittleO_log_rpow_rpow_atTop (2 / 3 : ℝ)
    (show 0 < (2 / 3 : ℝ) by norm_num)
  have hmul := (isBigO_refl (fun b : ℝ => b ^ (1 / 3 : ℝ)) atTop).mul_isLittleO hlog
  have hright : (fun b : ℝ => b ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ)) =ᶠ[atTop]
      (fun b : ℝ => b) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    rw [← Real.rpow_add hb]
    norm_num
  have hbase := hmul.congr' (Filter.Eventually.of_forall fun _ => rfl) hright
  simpa only [logBitL13, mul_assoc] using hbase.const_mul_left c

theorem exponent_gap_tendsto {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun b : ℝ => a * b - logBitL13 c b) atTop atTop := by
  have hbound := (logBitL13_isLittleO c).bound (half_pos ha)
  have hdom : (fun b : ℝ => (a / 2) * b) ≤ᶠ[atTop]
      (fun b : ℝ => a * b - logBitL13 c b) := by
    filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with b hb hpos
    simp only [Real.norm_eq_abs, abs_of_nonneg hpos] at hb
    have hterm : logBitL13 c b ≤ a / 2 * b := (le_abs_self _).trans hb
    linarith
  exact tendsto_atTop_mono' atTop hdom (tendsto_id.const_mul_atTop (half_pos ha))

/-- Every fixed positive exponential in logarithmic size outruns this shape. -/
theorem exp_div_bitL13_tendsto {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun b : ℝ => Real.exp (a * b) / bitL13 c b) atTop atTop := by
  simpa only [Function.comp_def, bitL13, Real.exp_sub] using
    Real.tendsto_exp_atTop.comp (exponent_gap_tendsto ha c)

theorem eventually_bitL13_lt_exp {a : ℝ} (ha : 0 < a) (c C : ℝ) :
    ∀ᶠ b : ℝ in atTop, C * bitL13 c b < Real.exp (a * b) := by
  have h := (exp_div_bitL13_tendsto ha c).eventually (eventually_gt_atTop C)
  exact h.mono fun b hb => (lt_div_iff₀ (bitL13_positive c b)).mp hb

theorem exp_not_isBigO_bitL13 {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ¬ (fun b : ℝ => Real.exp (a * b)) =O[atTop] bitL13 c := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨b, hb, hstrict⟩ := (hC.and (eventually_bitL13_lt_exp ha c C)).exists
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (bitL13_positive c b).le] at hb
  exact (not_lt_of_ge hb) hstrict

/-- Exact agreement with the repository's literal real L definition. -/
theorem literalL13_eq (c : ℝ) (N : ℕ) :
    Better.RealTargets.L13 c N = bitL13 c (Real.log (N : ℝ)) := by
  unfold Better.RealTargets.L13 Better.RealTargets.L bitL13 logBitL13
  norm_num

/-- In the integer value N, every fixed positive power dominates literal L[1/3,c]. -/
theorem power_div_literalL13_tendsto {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ a / Better.RealTargets.L13 c N) atTop atTop := by
  have h := (exp_div_bitL13_tendsto ha c).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hpos : 0 < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ) < 1) hN)
  dsimp only [Function.comp_apply]
  rw [literalL13_eq, Real.rpow_def_of_pos hpos, mul_comm a (Real.log (N : ℝ))]

theorem eventually_literalL13_lt_power {a : ℝ} (ha : 0 < a) (c C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * Better.RealTargets.L13 c N < (N : ℝ) ^ a := by
  have h := (power_div_literalL13_tendsto ha c).eventually (eventually_gt_atTop C)
  exact h.mono fun N hN =>
    (lt_div_iff₀ (Better.RealTargets.L_positive (1 / 3) c N)).mp hN

/-- A cost obstruction requires this explicit lower-bound hypothesis. -/
theorem dominating_power_not_isBigO_literalL13 {a : ℝ} (ha : 0 < a) (c : ℝ)
    {cost : ℕ → ℝ} (lower : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ a ≤ cost N) :
    ¬ cost =O[atTop] Better.RealTargets.L13 c := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨N, hfloor, hstrict, hupper⟩ :=
    (lower.and ((eventually_literalL13_lt_power ha c C).and hC)).exists
  have hLpos : 0 < Better.RealTargets.L13 c N :=
    Better.RealTargets.L_positive (1 / 3) c N
  rw [Real.norm_of_nonneg hLpos.le] at hupper
  have hcost : cost N ≤ C * Better.RealTargets.L13 c N :=
    (le_abs_self _).trans hupper
  exact (not_lt_of_ge hcost) (hstrict.trans_le hfloor)

theorem power_not_isBigO_literalL13 {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ¬ (fun N : ℕ => (N : ℝ) ^ a) =O[atTop] Better.RealTargets.L13 c :=
  dominating_power_not_isBigO_literalL13 ha c (Filter.Eventually.of_forall fun _ => le_rfl)

/-- Every positive fixed compression exponent still yields a positive-power frontier. -/
theorem fixed_frontier_not_isBigO_literalL13 {theta : ℝ} (htheta : 0 < theta) (c : ℝ) :
    ¬ (fun N : ℕ => (N : ℝ) ^ CompressionFrontier.optimum theta) =O[atTop]
      Better.RealTargets.L13 c := by
  apply power_not_isBigO_literalL13 _ c
  unfold CompressionFrontier.optimum
  exact div_pos htheta (by linarith)

theorem real_sixth_root_le_budget {N t : ℕ} (h : N ≤ t ^ 6) :
    (N : ℝ) ^ (1 / 6 : ℝ) ≤ (t : ℝ) := by
  have hcast : (N : ℝ) ≤ (t : ℝ) ^ (6 : ℕ) := by exact_mod_cast h
  calc
    (N : ℝ) ^ (1 / 6 : ℝ) ≤ ((t : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) hcast (by norm_num)
    _ = (t : ℝ) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg t)]
      norm_num

/-- Model feasibility plus an actual charge floor gives the obstruction. -/
theorem sixth_model_cost_not_isBigO_literalL13 (c : ℝ)
    {family baby budget : ℕ → ℕ} {cost : ℕ → ℝ}
    (feasible : ∀ᶠ N : ℕ in atTop,
      CompressionInteger.Feasible N (family N) (baby N) (budget N))
    (charged : ∀ᶠ N : ℕ in atTop, (budget N : ℝ) ≤ cost N) :
    ¬ cost =O[atTop] Better.RealTargets.L13 c := by
  apply dominating_power_not_isBigO_literalL13 (by norm_num : 0 < (1 / 6 : ℝ)) c
  filter_upwards [feasible, charged] with N hfeasible hcharged
  exact (real_sixth_root_le_budget (CompressionInteger.feasible_boundary hfeasible)).trans hcharged

theorem ceilSixthRoot_not_isBigO_literalL13 (c : ℝ) :
    ¬ (fun N : ℕ => (CompressionInteger.ceilSixthRoot N : ℝ)) =O[atTop]
      Better.RealTargets.L13 c := by
  apply dominating_power_not_isBigO_literalL13 (by norm_num : 0 < (1 / 6 : ℝ)) c
  exact Filter.Eventually.of_forall fun N =>
    real_sixth_root_le_budget (CompressionInteger.ceilSixthRoot_covers N)

end Research.CompressionLBarrier

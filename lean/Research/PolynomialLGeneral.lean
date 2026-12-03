import RSAMap.RealLTargets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial bit-time implies the literal real L targets

Author: Dom the Developer

This module discharges the polynomial subclass of the analytic transport
obligation. It preserves the same finite-control machine, its actual successful
execution, and correctness on all admitted inputs. No general discrete-to-real
bridge is assumed. No polynomial factoring machine is constructed here.
-/

namespace Research.PolynomialLGeneral

open Filter RSAMap.MachineModel RSAMap.Rates RSAMap.ExecutionComparison
open Better.RealTargets

/-- Every fixed polynomial is eventually below a stretched exponential. -/
theorem eventually_polynomial_le_exp_rpow (k : ℕ) {alpha a c : ℝ}
    (halpha : 0 < alpha) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x ^ k ≤ Real.exp (c * (a * x) ^ alpha) := by
  have hsmall := (isLittleO_log_rpow_atTop halpha).const_mul_left (k : ℝ)
  have hconstant : 0 < c * a ^ alpha := mul_pos hc (Real.rpow_pos_of_pos ha _)
  filter_upwards [hsmall.bound hconstant, eventually_ge_atTop (1 : ℝ)] with x hbound hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog : (k : ℝ) * Real.log x ≤ (c * a ^ alpha) * x ^ alpha := by
    calc
      (k : ℝ) * Real.log x ≤ ‖(k : ℝ) * Real.log x‖ := le_abs_self _
      _ ≤ (c * a ^ alpha) * ‖x ^ alpha‖ := hbound
      _ = (c * a ^ alpha) * x ^ alpha := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)]
  apply (Real.log_le_iff_le_exp (pow_pos hxpos k)).mp
  rw [Real.log_pow]
  calc
    (k : ℝ) * Real.log x ≤ (c * a ^ alpha) * x ^ alpha := hlog
    _ = c * (a * x) ^ alpha := by rw [Real.mul_rpow ha.le hxpos.le]; ring

/-- The extra log-log factor only enlarges the eventual envelope. -/
theorem eventually_polynomial_le_L_kernel (k : ℕ) {alpha a c : ℝ}
    (halpha : 0 < alpha) (halphaOne : alpha ≤ 1) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, a * x ≤ y →
      x ^ k ≤ Real.exp (c * y ^ alpha * (Real.log y) ^ (1 - alpha)) := by
  filter_upwards [eventually_polynomial_le_exp_rpow k halpha ha hc,
    eventually_ge_atTop (Real.exp 1 / a)] with x hpoly hx
  intro y hxy
  have hax : Real.exp 1 ≤ a * x := by
    have h := (div_le_iff₀ ha).mp hx
    nlinarith
  have haxpos : 0 < a * x := lt_of_lt_of_le (Real.exp_pos 1) hax
  have hypos : 0 < y := lt_of_lt_of_le haxpos hxy
  have hlog : 1 ≤ Real.log y :=
    (Real.le_log_iff_exp_le hypos).mpr (hax.trans hxy)
  have hfactor : 1 ≤ (Real.log y) ^ (1 - alpha) :=
    Real.one_le_rpow hlog (sub_nonneg.mpr halphaOne)
  have hpower : (a * x) ^ alpha ≤ y ^ alpha :=
    Real.rpow_le_rpow haxpos.le hxy halpha.le
  have hnonneg : 0 ≤ c * y ^ alpha :=
    mul_nonneg hc.le (Real.rpow_nonneg hypos.le _)
  apply hpoly.trans
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_left hpower hc.le).trans
    (le_mul_of_one_le_right hnonneg hfactor)

/-- Canonical binary encoding supplies a uniform natural-log lower bound. -/
theorem canonical_log_lower {input : List Bool} (canonical : Canonical input)
    (large : 2 ≤ input.length) :
    (Real.log 2 / 3) * ((input.length : ℝ) + 1) ≤ Real.log (decode input : ℝ) := by
  have hcast : (2 : ℝ) ^ (input.length - 1) ≤ (decode input : ℝ) := by
    exact_mod_cast canonical_lower_bound canonical
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hcast
  rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ input.length), Nat.cast_one] at hlog
  have hlen : (2 : ℝ) ≤ (input.length : ℝ) := by exact_mod_cast large
  have hlogTwo : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  calc
    (Real.log 2 / 3) * ((input.length : ℝ) + 1) =
        (((input.length : ℝ) + 1) / 3) * Real.log 2 := by ring
    _ ≤ ((input.length : ℝ) - 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hlogTwo
    _ ≤ Real.log (decode input : ℝ) := hlog

/-- Polynomial bit-length envelopes fit the literal real L expression. -/
theorem canonical_polynomial_eventually_realL (k : ℕ) {alpha c : ℝ}
    (halpha : 0 < alpha) (halphaOne : alpha ≤ 1) (hc : 0 < c) :
    ∃ threshold : ℕ, ∀ input : List Bool, Canonical input → threshold ≤ input.length →
      ((input.length : ℝ) + 1) ^ k ≤ L alpha c (decode input) := by
  have ha : 0 < Real.log 2 / 3 :=
    div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (by norm_num)
  obtain ⟨x₀, hbound⟩ := Filter.eventually_atTop.mp
    (eventually_polynomial_le_L_kernel k halpha halphaOne ha hc)
  obtain ⟨n, hn⟩ := exists_nat_ge x₀
  refine ⟨max n 2, ?_⟩
  intro input canonical large
  have hnlen : n ≤ input.length := (Nat.le_max_left _ _).trans large
  have htwo : 2 ≤ input.length := (Nat.le_max_right _ _).trans large
  have hcast : (n : ℝ) ≤ (input.length : ℝ) := by exact_mod_cast hnlen
  have hx : x₀ ≤ (input.length : ℝ) + 1 := by linarith
  exact hbound _ hx _ (canonical_log_lower canonical htwo)

/-- The same correct machine and its actual traces inherit every positive L rate. -/
theorem polynomial_machine_implies_realL {M : Machine} {T : ℕ → ℕ}
    (machineBound : FactorsWithin M T) (polynomial : PolynomialTime T)
    {alpha c : ℝ} (halpha : 0 < alpha) (halphaOne : alpha ≤ 1) (hc : 0 < c) :
    FactorsWithinRealL M alpha c := by
  obtain ⟨C, k, hC, d₀, hT⟩ := polynomial
  obtain ⟨d₁, hL⟩ := canonical_polynomial_eventually_realL k halpha halphaOne hc
  refine ⟨factorsWithin_correct machineBound, (C : ℝ), ?_, max d₀ d₁, ?_⟩
  · exact_mod_cast hC
  · intro input admissible large
    obtain ⟨steps, finish, trace, halt, factors, stepsBound⟩ :=
      machineBound input admissible.1 admissible.2
    refine ⟨steps, ⟨finish, trace, halt, factors⟩, ?_⟩
    have hd₀ : d₀ ≤ input.length := (Nat.le_max_left _ _).trans large
    have hd₁ : d₁ ≤ input.length := (Nat.le_max_right _ _).trans large
    have hnat : steps ≤ C * (input.length + 1) ^ k := stepsBound.trans (hT _ hd₀)
    have hreal : (steps : ℝ) ≤ (C : ℝ) * ((input.length : ℝ) + 1) ^ k := by
      exact_mod_cast hnat
    exact hreal.trans (mul_le_mul_of_nonneg_left (hL input admissible.1 hd₁)
      (Nat.cast_nonneg C))

/-- No discrete-to-real bridge premise is needed for polynomial factoring. -/
theorem polynomial_implies_everyPositive_realL13
    (h : RSAMap.Goals.PolynomialConjecture) : EveryPositiveL13Constant := by
  obtain ⟨M, T, bound, polynomial⟩ := h
  refine ⟨M, ?_⟩
  intro c hc
  exact polynomial_machine_implies_realL bound polynomial (by norm_num) (by norm_num) hc

theorem polynomial_implies_real_main (h : RSAMap.Goals.PolynomialConjecture) :
    BetterThanConventionalL13 :=
  everyPositive_implies_conventional (polynomial_implies_everyPositive_realL13 h)

/-- Polynomial bit-time also implies a strictly smaller literal L exponent. -/
theorem polynomial_implies_smaller_real_exponent
    (h : RSAMap.Goals.PolynomialConjecture) : SmallerLExponent := by
  obtain ⟨M, T, bound, polynomial⟩ := h
  refine ⟨M, (1 : ℝ) / 4, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  exact polynomial_machine_implies_realL bound polynomial (by norm_num) (by norm_num)
    (by norm_num)

end Research.PolynomialLGeneral

module
public import PNRecovery.Endpoint
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.NatSqrt
@[expose] public section
/-! Kernel-checked examples. Author: Dom the Developer. -/
namespace PNRecovery.Endpoint
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem endpoint_15 : endpoint 15=5 := by
  have h := endpoint_eq_sqrt_add_gap (show Nat.Prime 5 by norm_num)
    (show Nat.Prime 3 by norm_num) (by decide)
  exact h.trans (by norm_num)

theorem endpoint_77 : endpoint 77=12 := by
  have h := endpoint_eq_sqrt_add_gap (show Nat.Prime 11 by norm_num)
    (show Nat.Prime 7 by norm_num) (by decide)
  exact h.trans (by norm_num)

theorem endpoint_143 : endpoint 143=13 := by
  have h := endpoint_eq_sqrt_add_gap (show Nat.Prime 13 by norm_num)
    (show Nat.Prime 11 by norm_num) (by decide)
  exact h.trans (by norm_num)

theorem endpoint_2021 : endpoint 2021=48 := by
  have h := endpoint_eq_sqrt_add_gap (show Nat.Prime 47 by norm_num)
    (show Nat.Prime 43 by norm_num) (by decide)
  exact h.trans (by norm_num)

theorem endpoint_37399 : endpoint 37399=295 := by
  have h := endpoint_eq_sqrt_add_gap (show Nat.Prime 251 by norm_num)
    (show Nat.Prime 149 by norm_num) (by decide)
  exact h.trans (by norm_num)

theorem endpoint_32743 : endpoint 32743=282 := by
  have h := endpoint_eq_sqrt_add_gap (show Nat.Prime 239 by norm_num)
    (show Nat.Prime 137 by norm_num) (by decide)
  exact h.trans (by norm_num)

theorem endpoint_36391 : endpoint 36391=280 := by
  have h := endpoint_eq_sqrt_add_gap (show Nat.Prime 241 by norm_num)
    (show Nat.Prime 151 by norm_num) (by decide)
  exact h.trans (by norm_num)

theorem endpoint_906136522757 : endpoint 906136522757=1027348 := by
  have h := endpoint_eq_sqrt_add_gap (show Nat.Prime 990377 by norm_num)
    (show Nat.Prime 914941 by norm_num) (by decide)
  exact h.trans (by norm_num)

theorem example_40bit_factors : 990377*914941=(906136522757 : ℕ) := by decide
theorem example_40bit_sqrt : Nat.sqrt 906136522757=951912 := by norm_num
theorem example_40bit_gap : endpoint 906136522757-Nat.sqrt 906136522757=75436 := by
  rw [endpoint_906136522757,example_40bit_sqrt]

theorem original_table_recovery :
    (Nat.sqrt (2^2+4*15)+2)/2=5 ∧ (Nat.sqrt (2^2+4*15)-2)/2=3 ∧
    (Nat.sqrt (4^2+4*77)+4)/2=11 ∧ (Nat.sqrt (4^2+4*77)-4)/2=7 ∧
    (Nat.sqrt (2^2+4*143)+2)/2=13 ∧ (Nat.sqrt (2^2+4*143)-2)/2=11 ∧
    (Nat.sqrt (4^2+4*2021)+4)/2=47 ∧ (Nat.sqrt (4^2+4*2021)-4)/2=43 := by norm_num

theorem forward_cycle_15 :
    (List.range 13).map (fun k => (pn 15)^[k] 0) =
      [0,1,2,5,6,7,8,9,10,11,12,13,14] := by decide

theorem backward_cycle_15 :
    (List.range 13).map (fun k => (pnBackward 15)^[k] 0) =
      [0,14,13,12,11,10,9,8,7,6,5,2,1] := by decide

theorem endpoints_2_through_40 :
    (List.range 39).map (fun i => endpoint (i+2)) =
      [1,1,2,2,3,2,4,3,6,3,7,3,8,5,10,4,11,4,12,8,13,4,14,5,16,11,17,5,
       18,5,19,13,20,7,22,6,23,16,24] := by
  norm_num [List.range_succ,endpoint,Function.iterate_succ_apply',pn,PnScaling.step,
    divisorSwap,PnScaling.divisorSwap]
end PNRecovery.Endpoint

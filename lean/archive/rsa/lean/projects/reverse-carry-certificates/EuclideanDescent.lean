import Std

/-!
# A logarithmic bound on Euclidean division stages

By Dom the Developer.

`euclideanSteps` counts the successive divisions in the ordinary Euclidean
recurrence. The count is a control-stage bound. It does not charge the bit cost
of a division or imply a bound on global factor selection.
-/

namespace ReverseCarryCertificates

/-- The number of nonterminal Euclidean divisions, well-founded on the second input. -/
def euclideanSteps (m a : Nat) : Nat :=
  if ha : a = 0 then 0 else 1 + euclideanSteps a (m % a)
termination_by a
decreasing_by exact Nat.mod_lt m (Nat.pos_of_ne_zero ha)

/-- A zero second input is already terminal. -/
theorem euclideanSteps_zero (m : Nat) : euclideanSteps m 0 = 0 := by
  rw [euclideanSteps]
  simp

/-- A positive second input incurs one division and advances to its remainder. -/
theorem euclideanSteps_step (m a : Nat) (ha : 0 < a) :
    euclideanSteps m a = 1 + euclideanSteps a (m % a) := by
  rw [euclideanSteps]
  simp [Nat.ne_of_gt ha]

/-- Only a terminal input has a zero division count. -/
theorem euclideanSteps_eq_zero_iff (m a : Nat) :
    euclideanSteps m a = 0 ↔ a = 0 := by
  by_cases ha : a = 0
  · simp [ha, euclideanSteps_zero]
  · rw [euclideanSteps_step m a (Nat.pos_of_ne_zero ha)]
    omega

/-- A positive exact divisor gives exactly one division stage. -/
theorem euclideanSteps_of_dvd (m a : Nat) (ha : 0 < a) (hdiv : a ∣ m) :
    euclideanSteps m a = 1 := by
  rw [euclideanSteps_step m a ha, Nat.mod_eq_zero_of_dvd hdiv, euclideanSteps_zero]

/-- Two consecutive Euclidean remainders reduce the earlier positive input by half. -/
theorem two_step_remainder_half (a r : Nat) (hr : 0 < r) (hra : r < a) :
    2 * (a % r) < a := by
  by_cases hhalf : 2 * r ≤ a
  · have hmod := Nat.mod_lt a hr
    omega
  · have hsub : a - r < r := by omega
    rw [Nat.mod_eq_sub_mod (Nat.le_of_lt hra), Nat.mod_eq_of_lt hsub]
    omega

/-- Every pair of division stages removes at least one binary size level. -/
theorem euclideanSteps_lt_two_pow (k m a : Nat) (ha : a < 2 ^ k) :
    euclideanSteps m a ≤ 2 * k := by
  induction k generalizing m a with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    simp [ha0, euclideanSteps_zero]
  | succ k ih =>
    by_cases ha0 : a = 0
    · simp [ha0, euclideanSteps_zero]
    · have haPos : 0 < a := Nat.pos_of_ne_zero ha0
      rw [euclideanSteps_step m a haPos]
      by_cases hr0 : m % a = 0
      · rw [hr0, euclideanSteps_zero]
        omega
      · have hrPos : 0 < m % a := Nat.pos_of_ne_zero hr0
        have hrLt := Nat.mod_lt m haPos
        have hhalf := two_step_remainder_half a (m % a) hrPos hrLt
        have hnext : a % (m % a) < 2 ^ k := by
          rw [Nat.pow_succ'] at ha
          omega
        rw [euclideanSteps_step a (m % a) hrPos]
        have hbound := ih (m % a) (a % (m % a)) hnext
        omega

/-- Symbolic 8192-bit precision bound: at most 16384 Euclidean divisions. -/
theorem euclideanSteps_8192 (m a : Nat) (ha : a < 2 ^ 8192) :
    euclideanSteps m a ≤ 16384 := by
  exact euclideanSteps_lt_two_pow 8192 m a ha

end ReverseCarryCertificates

module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Certified initial half-gap brackets. By Dom the Developer. -/
namespace PNRecovery.Brackets

/-- The ceiling square root, including the zero input. -/
def ceilingSqrt (n : ℕ) : ℕ := if n = 0 then 0 else Nat.sqrt (n - 1) + 1

theorem ceilingSqrt_le_iff (n t : ℕ) : ceilingSqrt n ≤ t ↔ n ≤ t^2 := by
  by_cases hn : n = 0
  · simp [ceilingSqrt, hn]
  · rw [ceilingSqrt, ite_eq_right hn]
    have e : Nat.sqrt (n - 1) < t ↔ n - 1 < t^2 := Nat.sqrt_lt'
    omega

/-- The midpoint of a nonsquare input lies at or above the next integer. -/
theorem midpoint_at_least_next {N s y t : ℤ} (hs : 0 ≤ s) (hy : 0 ≤ y)
    (hlo : s^2 < N) (heq : y^2 - t^2 = N) : s + 1 ≤ y := by
  by_contra h
  have hys : y ≤ s := by omega
  have hp := mul_nonneg (show 0 ≤ s - y by omega) (show 0 ≤ s + y by omega)
  have ht := sq_nonneg t
  nlinarith

/-- The lower half-gap bound uses integrality of the midpoint. -/
theorem lower_square_bound {N s y t : ℤ} (hs : 0 ≤ s) (hy : 0 ≤ y)
    (hlo : s^2 < N) (heq : y^2 - t^2 = N) : (s + 1)^2 - N ≤ t^2 := by
  have hb := midpoint_at_least_next hs hy hlo heq
  have hp := mul_nonneg (show 0 ≤ y - (s + 1) by omega)
    (show 0 ≤ y + (s + 1) by omega)
  nlinarith

/-- A lower bound for the smaller factor gives the exact midpoint inequality. -/
theorem midpoint_linear_bound {N y t a : ℤ} (ht : 0 ≤ t) (ha : a ≤ y - t)
    (heq : y^2 - t^2 = N) : 2 * a * y ≤ N + a^2 := by
  have hp := mul_nonneg (show 0 ≤ y - a - t by omega)
    (show 0 ≤ y - a + t by omega)
  nlinarith

/-- Positive division rounds the midpoint upper bound down, exactly. -/
theorem midpoint_floor_bound {N y t a : ℤ} (ha0 : 0 < a) (ht : 0 ≤ t)
    (ha : a ≤ y - t) (heq : y^2 - t^2 = N) :
    y ≤ (N + a^2) / (2 * a) := by
  apply (Int.le_ediv_iff_mul_le (show 0 < 2 * a by omega)).mpr
  have h := midpoint_linear_bound ht ha heq
  nlinarith

/-- Squaring a nonnegative midpoint bound gives the upper half-gap bound. -/
theorem upper_square_bound {N y t Y : ℤ} (hy : 0 ≤ y) (hY : y ≤ Y)
    (heq : y^2 - t^2 = N) : t^2 ≤ Y^2 - N := by
  have hp := mul_nonneg (show 0 ≤ Y - y by omega) (show 0 ≤ Y + y by omega)
  nlinarith

/-- The complete integer square-bracket certificate. -/
theorem integer_bracket {N s y t a : ℤ} (hs : 0 ≤ s) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (ha0 : 0 < a) (ha : a ≤ y - t)
    (hlo : s^2 < N) (heq : y^2 - t^2 = N) :
    (s + 1)^2 - N ≤ t^2 ∧ t^2 ≤ ((N + a^2) / (2 * a))^2 - N := by
  exact ⟨lower_square_bound hs hy hlo heq,
    upper_square_bound hy (midpoint_floor_bound ha0 ht ha heq) heq⟩

def lowerHalfGap (N : ℕ) : ℕ := ceilingSqrt ((Nat.sqrt N + 1)^2 - N)
def upperMidpoint (N a : ℕ) : ℕ := (N + a^2) / (2 * a)
def upperHalfGap (N a : ℕ) : ℕ := Nat.sqrt ((upperMidpoint N a)^2 - N)

/-- Natural-number version with genuine ceiling/floor square roots. -/
theorem halfGap_bracket {N s y t a : ℕ} (ha0 : 0 < a) (ha : a ≤ y - t)
    (hlo : s^2 < N) (heq : y^2 = N + t^2) :
    ceilingSqrt ((s + 1)^2 - N) ≤ t ∧
      t ≤ Nat.sqrt (((N + a^2) / (2 * a))^2 - N) := by
  have e : (y : ℤ)^2 - (t : ℤ)^2 = N := by
    have h : (y : ℤ)^2 = (N : ℤ) + (t : ℤ)^2 := by exact_mod_cast heq
    linarith
  have hs : (s : ℤ)^2 < (N : ℤ) := by exact_mod_cast hlo
  have hlow := lower_square_bound (N := (N : ℤ)) (s := (s : ℤ))
    (y := (y : ℤ)) (t := (t : ℤ)) (by omega) (by omega) hs e
  have hlowNat : (s + 1)^2 ≤ N + t^2 := by
    have h : ((s : ℤ) + 1)^2 ≤ (N : ℤ) + (t : ℤ)^2 := by linarith
    exact_mod_cast h
  have haa : (a : ℤ) ≤ (y : ℤ) - (t : ℤ) := by omega
  have hmid := midpoint_linear_bound (N := (N : ℤ)) (y := (y : ℤ))
    (t := (t : ℤ)) (a := (a : ℤ)) (by omega) haa e
  have hmidNat : 2 * a * y ≤ N + a^2 := by exact_mod_cast hmid
  have hym : y ≤ (N + a^2) / (2 * a) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith [hmidNat])
  have hsquare := Nat.mul_le_mul hym hym
  constructor
  · apply (ceilingSqrt_le_iff _ _).mpr
    omega
  · apply Nat.le_sqrt'.mpr
    have hb : N + t^2 ≤ ((N + a^2) / (2 * a))^2 := by nlinarith
    omega

/-- The public input and the stated smaller-factor lower bound certify this bracket. -/
theorem initial_bracket {N y t a : ℕ} (ha0 : 0 < a) (ha : a ≤ y - t)
    (hnonsquare : (Nat.sqrt N)^2 ≠ N) (heq : y^2 = N + t^2) :
    lowerHalfGap N ≤ t ∧ t ≤ upperHalfGap N a := by
  have hsq := Nat.sqrt_le' N
  have hlo : (Nat.sqrt N)^2 < N := by omega
  exact halfGap_bracket ha0 ha hlo heq

set_option maxRecDepth 100000 in
/-- Exact initial brackets used by the three recorded examples. -/
theorem bracket_values_37399 : lowerHalfGap 37399 = 16 ∧ upperHalfGap 37399 147 = 51 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bracket_values_32743 : lowerHalfGap 32743 = 5 ∧ upperHalfGap 32743 129 = 61 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bracket_values_36391 : lowerHalfGap 36391 = 10 ∧ upperHalfGap 36391 143 = 53 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem square_root_values : Nat.sqrt 37399 = 193 ∧ Nat.sqrt 32743 = 180 ∧
    Nat.sqrt 36391 = 190 := by decide +kernel

end PNRecovery.Brackets

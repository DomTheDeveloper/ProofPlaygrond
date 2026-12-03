import Std
import Init.Data.Dyadic.Basic

/-!
# A residual collision at the same product and depth
By Dom the Developer.

Both prefixes are sorted. Their integer completions may use either
orientation, since the existential factors are not ordered.
-/
namespace Research.ResidualCompletion

/-- Two residues extend to proper integer factors of the supplied product. -/
def Extends (N depth a b : Nat) : Prop :=
  ∃ x y : Nat, 1 < x ∧ 1 < y ∧ x * y = N ∧
    x % 2 ^ depth = a ∧ y % 2 ^ depth = b

/-- A sorted, odd residue pair passing the product congruence at this depth. -/
def Compatible (N depth a b : Nat) : Prop :=
  a ≤ b ∧ b < 2 ^ depth ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
    (a * b) % 2 ^ depth = N % 2 ^ depth

/-- The carry residual is signed so that prefixes with product above N are covered. -/
def observation (N depth a b : Nat) : Nat × Nat × Int × Nat :=
  (N, depth, ((N : Int) - (a : Int) * b) / (2 : Int) ^ depth,
    Int.trailingZeros ((a : Int) - b))

theorem same_observation :
    observation 589 4 3 15 = observation 589 4 5 9 ∧
    observation 589 4 3 15 = (589, 4, 34, 2) := by decide

theorem compatible_both :
    Compatible 589 4 3 15 ∧ Compatible 589 4 5 9 := by
  unfold Compatible
  decide

theorem live_prefix : Extends 589 4 3 15 :=
  ⟨19, 31, by decide, by decide, by decide, by decide, by decide⟩

set_option maxRecDepth 4096 in
private theorem no_divisor_in_dead_class :
    ∀ d : Fin 590, d.val % 16 = 5 → ¬ d.val ∣ 589 := by decide

theorem dead_prefix : ¬ Extends 589 4 5 9 := by
  rintro ⟨x, y, _, hy, hxy, hx, _⟩
  have hxle : x ≤ 589 := hxy ▸ Nat.le_mul_of_pos_right x (by omega : 0 < y)
  exact no_divisor_in_dead_class ⟨x, by omega⟩ hx ⟨y, hxy.symm⟩

/-- Even on locally compatible inputs the full product, depth, carry residual
and number of shared low bits do not decide existence of a proper completion. -/
theorem no_exact_completion_predicate :
    ¬ ∃ test : Nat × Nat × Int × Nat → Prop,
      ∀ N depth a b, Compatible N depth a b →
        (test (observation N depth a b) ↔ Extends N depth a b) := by
  rintro ⟨test, htest⟩
  have h := (htest 589 4 3 15 compatible_both.1).mpr live_prefix
  rw [same_observation.1] at h
  exact dead_prefix ((htest 589 4 5 9 compatible_both.2).mp h)

end Research.ResidualCompletion

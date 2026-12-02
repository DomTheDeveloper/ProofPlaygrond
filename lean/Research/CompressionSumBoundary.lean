import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp sum boundary for the square-root compression cost model

Author: Dom the Developer

The nonnegative costs u, v, c, d satisfy c*d = u^2 and N = u^4*v^2.
Their sum S satisfies 59049*N <= 16*S^6, with equality at
c = d = u and 2*v = 3*u. The exact natural family is (2*k,3*k,2*k,2*k).

This algebraic cost-model theorem does not implement compressed evaluation
or establish a factoring runtime. Sum and common-cap minimization differ.
-/

namespace Research.CompressionSumBoundary

/-- Polynomial certificate for the weighted cubic bound. -/
theorem cubic_gap_certificate (u v : ℝ) :
    4 * (3 * u + v) ^ 3 - 243 * u ^ 2 * v =
      (2 * v - 3 * u) ^ 2 * (v + 12 * u) := by
  ring

/-- Paired costs cannot have sum below twice the trial cost. -/
theorem paired_cost_lower_bound {u c d : ℝ} (hu : 0 ≤ u)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c * d = u ^ 2) :
    2 * u ≤ c + d := by
  apply (sq_le_sq₀ (by linarith : 0 ≤ 2 * u) (by linarith : 0 ≤ c + d)).mp
  nlinarith [sq_nonneg (c - d)]

/-- Cubic inequality with its sharp integer coefficient. -/
theorem weighted_cubic_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    243 * u ^ 2 * v ≤ 4 * (3 * u + v) ^ 3 := by
  have hgap : 0 ≤ (2 * v - 3 * u) ^ 2 * (v + 12 * u) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith [cubic_gap_certificate u v]

/-- Squaring the nonnegative cubic inequality gives the sixth-power bound. -/
theorem weighted_sixth_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    59049 * (u ^ 4 * v ^ 2) ≤ 16 * (3 * u + v) ^ 6 := by
  have hleft : 0 ≤ 243 * u ^ 2 * v :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg u)) hv
  calc
    59049 * (u ^ 4 * v ^ 2) = (243 * u ^ 2 * v) ^ 2 := by ring
    _ ≤ (4 * (3 * u + v) ^ 3) ^ 2 :=
      pow_le_pow_left₀ hleft (weighted_cubic_bound hu hv) 2
    _ = 16 * (3 * u + v) ^ 6 := by ring

/-- Sharp real sum boundary for all four costs. -/
theorem sum_sixth_lower_bound {u v c d : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c * d = u ^ 2) :
    59049 * (u ^ 4 * v ^ 2) ≤ 16 * (u + v + c + d) ^ 6 := by
  have hpair := paired_cost_lower_bound hu hc hd hcd
  have hbase : 3 * u + v ≤ u + v + c + d := by linarith
  have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 3 * u + v) hbase 6
  calc
    59049 * (u ^ 4 * v ^ 2) ≤ 16 * (3 * u + v) ^ 6 :=
      weighted_sixth_bound hu hv
    _ ≤ 16 * (u + v + c + d) ^ 6 := by linarith

/-- Boundary with explicit input mass and total-cost variables. -/
theorem model_sum_boundary {u v c d N S : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c * d = u ^ 2) (hN : N = u ^ 4 * v ^ 2)
    (hS : S = u + v + c + d) : 59049 * N ≤ 16 * S ^ 6 := by
  rw [hN, hS]
  exact sum_sixth_lower_bound hu hv hc hd hcd

/-- The boundary is attained when paired costs balance and v/u = 3/2. -/
theorem sum_equality_when_balanced {u v c d : ℝ}
    (hc : c = u) (hd : d = u) (hv : 2 * v = 3 * u) :
    16 * (u + v + c + d) ^ 6 = 59049 * (u ^ 4 * v ^ 2) := by
  have hv' : v = 3 * u / 2 := by linarith
  rw [hc, hd, hv']
  ring

/-- No larger coefficient of input mass works uniformly in this model. -/
theorem boundary_coefficient_is_sharp {C : ℝ}
    (hbound : ∀ u v c d : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ c → 0 ≤ d →
      c * d = u ^ 2 → C * (u ^ 4 * v ^ 2) ≤ 16 * (u + v + c + d) ^ 6) :
    C ≤ 59049 := by
  have hw := hbound 2 3 2 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hw
  linarith

/-- Exact natural family, including mass, sum, equality, and r = v^2. -/
theorem integer_family_certificate (k : ℕ) :
    (2 * k) * (2 * k) = (2 * k) ^ 2 ∧
    (2 * k) ^ 4 * (3 * k) ^ 2 = 144 * k ^ 6 ∧
    2 * k + 3 * k + 2 * k + 2 * k = 9 * k ∧
    16 * (9 * k) ^ 6 = 59049 * (144 * k ^ 6) ∧
    (3 * k) ^ 2 = 9 * k ^ 2 := by
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Rounded family capacities for arbitrary natural input mass N. -/
theorem rounded_family_capacity {N k : ℕ} (hN : N ≤ 144 * k ^ 6) :
    N ≤ (2 * k) ^ 4 * (9 * k ^ 2) ∧
    N ≤ (2 * k) ^ 2 * (2 * k) ^ 2 * (9 * k ^ 2) ∧
    9 * k ^ 2 = (3 * k) ^ 2 ∧
    2 * k + 3 * k + 2 * k + 2 * k = 9 * k := by
  have htrial : (2 * k) ^ 4 * (9 * k ^ 2) = 144 * k ^ 6 := by ring
  have hcollision : (2 * k) ^ 2 * (2 * k) ^ 2 * (9 * k ^ 2) =
      144 * k ^ 6 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htrial]
    exact hN
  · rw [hcollision]
    exact hN
  · ring
  · ring

end Research.CompressionSumBoundary

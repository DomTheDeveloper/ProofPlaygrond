import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# An executable integer construction at the sixth-root cost boundary

Author: Dom the Developer

`Feasible N r B t` is the exact integer version of bounding each of the
four theta=1/2 model terms by t. It is a cost-model predicate, not a
factorization specification. The executable `construct` returns an optimal
integer common cap and a feasible parameter pair. This minimizes the maximum
of the four charged terms, not their sum. It uses Mathlib's existing
Newton-based `Nat.nthRoot`; no new factoring algorithm or bit-time theorem
for the root routine is asserted here.
-/

namespace Research.CompressionInteger

/-- Integer inequalities for the four charged model terms. -/
def Feasible (N r B t : ℕ) : Prop :=
  N ≤ t ^ 4 * r ∧ r ≤ t ^ 2 ∧ B ≤ t ∧ N ≤ t ^ 2 * B ^ 2 * r

instance (N r B t : ℕ) : Decidable (Feasible N r B t) :=
  inferInstanceAs (Decidable (N ≤ t ^ 4 * r ∧ r ≤ t ^ 2 ∧ B ≤ t ∧
    N ≤ t ^ 2 * B ^ 2 * r))

/-- The first two model terms alone force the sixth-power boundary. -/
theorem boundary_from_trial {N r t : ℕ}
    (htrial : N ≤ t ^ 4 * r) (hfamily : r ≤ t ^ 2) : N ≤ t ^ 6 := by
  calc
    N ≤ t ^ 4 * r := htrial
    _ ≤ t ^ 4 * t ^ 2 := Nat.mul_le_mul_left _ hfamily
    _ = t ^ 6 := by ring

/-- The last three model terms independently force the same boundary. -/
theorem boundary_from_collision {N r B t : ℕ}
    (hfamily : r ≤ t ^ 2) (hbaby : B ≤ t)
    (hcollision : N ≤ t ^ 2 * B ^ 2 * r) : N ≤ t ^ 6 := by
  have hp : B ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hbaby _
  calc
    N ≤ t ^ 2 * B ^ 2 * r := hcollision
    _ ≤ (t ^ 2 * t ^ 2) * t ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hfamily
    _ = t ^ 6 := by ring

theorem feasible_boundary {N r B t : ℕ} (h : Feasible N r B t) : N ≤ t ^ 6 :=
  boundary_from_trial h.1 h.2.1

/-- Exact integer construction: no real arithmetic or rounding error is used. -/
theorem balanced_feasible_iff (N t : ℕ) :
    Feasible N (t ^ 2) t t ↔ N ≤ t ^ 6 := by
  constructor
  · exact feasible_boundary
  · intro h
    refine ⟨?_, le_rfl, le_rfl, ?_⟩
    · simpa only [← pow_add] using h
    · simpa only [← pow_add] using h

/-- The complete integer parameter-feasibility problem has a sharp boundary. -/
theorem exists_feasible_iff (N t : ℕ) :
    (∃ r B, Feasible N r B t) ↔ N ≤ t ^ 6 := by
  constructor
  · rintro ⟨r, B, h⟩
    exact feasible_boundary h
  · intro h
    exact ⟨t ^ 2, t, (balanced_feasible_iff N t).mpr h⟩

/-- Ceiling sixth root, implemented using the proved executable floor root. -/
def ceilSixthRoot (N : ℕ) : ℕ :=
  if N = 0 then 0 else Nat.nthRoot 6 (N - 1) + 1

@[simp] theorem ceilSixthRoot_zero : ceilSixthRoot 0 = 0 := by
  simp [ceilSixthRoot]

/-- Exact rounding characterization, including N=0 and t=0. -/
theorem ceilSixthRoot_le_iff (N t : ℕ) :
    ceilSixthRoot N ≤ t ↔ N ≤ t ^ 6 := by
  by_cases hN : N = 0
  · simp [hN]
  · simp only [ceilSixthRoot, ite_eq_right hN, Nat.add_one_le_iff,
      Nat.nthRoot_lt_iff (by decide : 6 ≠ 0)]
    omega

theorem ceilSixthRoot_covers (N : ℕ) : N ≤ ceilSixthRoot N ^ 6 :=
  (ceilSixthRoot_le_iff N _).mp le_rfl

theorem ceilSixthRoot_pos {N : ℕ} (hN : 0 < N) : 0 < ceilSixthRoot N := by
  have h := ceilSixthRoot_covers N
  by_contra hn
  have hz : ceilSixthRoot N = 0 := by omega
  simp [hz] at h
  omega

/-- The immediately preceding integer budget fails for positive inputs. -/
theorem predecessor_fails {N : ℕ} (hN : 0 < N) :
    (ceilSixthRoot N - 1) ^ 6 < N := by
  by_contra h
  have smaller := (ceilSixthRoot_le_iff N (ceilSixthRoot N - 1)).mpr
    (Nat.le_of_not_gt h)
  have positive := ceilSixthRoot_pos hN
  omega

@[simp] theorem ceilSixthRoot_pow (t : ℕ) : ceilSixthRoot (t ^ 6) = t := by
  apply le_antisymm ((ceilSixthRoot_le_iff _ _).mpr le_rfl)
  exact (Nat.pow_left_strictMono (by decide : 6 ≠ 0)).le_iff_le.mp
    (ceilSixthRoot_covers (t ^ 6))

theorem ceilSixthRoot_mono {N M : ℕ} (h : N ≤ M) :
    ceilSixthRoot N ≤ ceilSixthRoot M :=
  (ceilSixthRoot_le_iff _ _).mpr (h.trans (ceilSixthRoot_covers M))

/-- A positive input lies in exactly one sixth-power interval. -/
theorem ceilSixthRoot_eq_iff {N t : ℕ} (hN : 0 < N) :
    ceilSixthRoot N = t ↔ (t - 1) ^ 6 < N ∧ N ≤ t ^ 6 := by
  constructor
  · intro h
    simpa [h] using And.intro (predecessor_fails hN) (ceilSixthRoot_covers N)
  · rintro ⟨hlo, hhi⟩
    apply le_antisymm ((ceilSixthRoot_le_iff _ _).mpr hhi)
    by_contra h
    have hlt : ceilSixthRoot N < t := Nat.lt_of_not_ge h
    have hle : ceilSixthRoot N ≤ t - 1 := by omega
    have hp := Nat.pow_le_pow_left hle 6
    have hc := ceilSixthRoot_covers N
    omega

theorem next_power_boundary (t : ℕ) :
    ceilSixthRoot (t ^ 6 + 1) = t + 1 := by
  apply (ceilSixthRoot_eq_iff (by omega)).mpr
  constructor
  · simp
  · exact (Nat.pow_left_strictMono (by decide : 6 ≠ 0)) (Nat.lt_succ_self t)

/-- A concrete model schedule, containing no factor or factor hint. -/
structure Schedule where
  budget : ℕ
  family : ℕ
  baby : ℕ
  deriving Repr, DecidableEq

def construct (N : ℕ) : Schedule :=
  let t := ceilSixthRoot N
  ⟨t, t ^ 2, t⟩

theorem construct_feasible (N : ℕ) :
    Feasible N (construct N).family (construct N).baby (construct N).budget := by
  exact (balanced_feasible_iff N (ceilSixthRoot N)).mpr (ceilSixthRoot_covers N)

theorem construct_minimal {N r B t : ℕ} (h : Feasible N r B t) :
    (construct N).budget ≤ t :=
  (ceilSixthRoot_le_iff N t).mpr (feasible_boundary h)

theorem optimal_budget_iff (N t : ℕ) :
    (∃ r B, Feasible N r B t) ↔ (construct N).budget ≤ t := by
  rw [exists_feasible_iff, ← ceilSixthRoot_le_iff]
  rfl

theorem lower_budget_impossible {N t : ℕ} (h : t < (construct N).budget) :
    ¬ ∃ r B, Feasible N r B t := by
  rw [optimal_budget_iff]
  omega

theorem construct_positive {N : ℕ} (hN : 0 < N) :
    0 < (construct N).budget ∧ 0 < (construct N).family ∧ 0 < (construct N).baby := by
  have ht := ceilSixthRoot_pos hN
  exact ⟨ht, Nat.pow_pos ht, ht⟩

@[simp] theorem construct_on_power (t : ℕ) : construct (t ^ 6) = ⟨t, t ^ 2, t⟩ := by
  simp [construct]

theorem construct_on_next_power (t : ℕ) :
    construct (t ^ 6 + 1) = ⟨t + 1, (t + 1) ^ 2, t + 1⟩ := by
  simp only [construct, next_power_boundary]

/-- Integer rounding creates multiple parameter choices at the same optimum. -/
theorem integer_parameters_not_unique :
    Feasible 2 1 1 2 ∧ Feasible 2 4 2 2 ∧
    (1, 1) ≠ (4, 2) ∧ ceilSixthRoot 2 = 2 := by
  decide

/-- Kernel-checked small boundary examples; not timing benchmarks. -/
theorem integer_examples :
    construct 0 = ⟨0, 0, 0⟩ ∧
    construct 1 = ⟨1, 1, 1⟩ ∧
    construct 2 = ⟨2, 4, 2⟩ ∧
    construct 64 = ⟨2, 4, 2⟩ ∧
    construct 65 = ⟨3, 9, 3⟩ ∧
    construct 729 = ⟨3, 9, 3⟩ ∧
    construct 730 = ⟨4, 16, 4⟩ := by
  exact ⟨construct_on_power 0, construct_on_power 1, construct_on_next_power 1,
    construct_on_power 2, construct_on_next_power 2, construct_on_power 3,
    construct_on_next_power 3⟩

end Research.CompressionInteger
